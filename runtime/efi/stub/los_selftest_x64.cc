/*
 * Kraken EFI stub, x86-64: LOS_SELFTEST=1 (build.sh), the large-object
 * space's self-test (heap_x64.h, HeapLosAlloc and the rest, and L's frames),
 * for qemu_smoke.py --los-test. A test build only; not trusted.
 *
 * The unit's main thread (stack_x64.h, KRAKEN_LOS_MAIN_ENTRY), interrupts
 * on, on the boot CPU, which L's zeroer (los_zero_x64.cc) shares. CPU 1
 * runs one compute-bound kernel thread alone, as TLB_SELFTEST=3's does
 * (tlb_selftest_x64.cc): it neither blocks, yields nor idles, so ArmSlice
 * stops its slice (thread_x64.cc, ArmSlice: StopSlice with nothing else
 * queued) and it takes no tick; a retire's tag stays unflushed there until
 * TlbLaggards wakes it. That wake's interrupt returns to the same lone
 * thread, whose slice ArmSlice stops again, so every class's retire meets a
 * CPU 1 that has not flushed [I: the slice re-stopped after each wake; a
 * later class whose tag passes with no wake shows as the 200 ms line's
 * FAILED]. The other CPUs idle (idle counts as flushed).
 *
 * First the promise: P frames, all ready and reading zero. Before every
 * take the test waits (at most 200 ms) for the zeroer to empty the dirty
 * stack. For each class j: a slot of 2^j pages taken, a pattern written
 * over it, published, its header found at its first and last byte and not
 * one past; released, a second release refused; its tag not passed with no
 * wake, a reap then moving no frame; the laggard wake, then a reap moving
 * its frames from held to dirty; once the zeroer has zeroed them, the slot
 * taken again (the ready stack is LIFO, so over the same frames), read
 * zero, released and reaped. LOS_NEG=no_zeroer walks class 0 only (without
 * a zeroer every class spends 2^(j+1) ready frames). Then the race: a
 * second taker on CPU 2 and this thread take, write, publish, release, wake
 * and reap classes 0 .. min(2, top - 1) for 300 ms, this thread checking
 * the frame count every 1 ms. Then one short taker (class 1, one frame made
 * ready to it): nothing popped, nothing mapped, the slot Free. Then the
 * tag re-arm drill, on a kernel thread on CPU 1 (beside the spinner; both
 * preemptible): two slots released (tags
 * tA < tB), tA armed, the tag thread held once between its reap and its
 * clear, tB armed inside that hold (over tA's word), the hold released;
 * once the thread parks, the largest tag it cleared must be tB and its word
 * 0 (and its own check before the park PANICs on a dropped tag). Each line
 * ANDs its check over the classes; then "los self-test ok" or "los
 * self-test FAILED", and the unit exits (its side-map report follows).
 */
#include "stack_x64.h"

#if defined(KRAKEN_LOS_SELFTEST) && KRAKEN_LOS_SELFTEST
#include "debug.h"
#include "frame_alloc_x64.h"  // FramesFree
#include "heap_x64.h"
#include "ord_x64.h"      // OrdLoad64, OrdStore64, IrqSaveCli, IrqRestore
#include "ord_cpu_x64.h"  // TlbGateSelf
#include "thread_x64.h"   // CpuCall
#include "x64.h"          // rdtsc, TlbAllFlushedSince, TlbLaggards
#include "smp_ord_x64.h"  // Xadd64

extern "C" uint32_t gCpuCount;
extern uint64_t gTicksPerUsec;                                         // stub_x64.cc
[[noreturn]] KRAKEN_SCC_ABI void SccRtExitProcess(uint64_t status);  // runtime_x64.cc
SccTcb* KernelSpawnDetached(const void* entry, uint64_t arg);         // thread_x64.cc
void TrimPark();                                                       // stack_x64.cc
void LosZeroerRearmAsk(uint64_t tag);                                  // los_zero_x64.cc: the re-arm drill's words
uint64_t LosZeroerRearmHeld();
void LosZeroerRearmGo();
void LosZeroerRearmCounts(uint64_t out[4]);  // armed over, parks, largest tag cleared, the word
#if defined(KRAKEN_LOS_NEG_no_zeroer) && KRAKEN_LOS_NEG_no_zeroer
#define KRAKEN_LOS_NEG_NO_ZEROER 1
#else
#define KRAKEN_LOS_NEG_NO_ZEROER 0
#endif

namespace {
uint64_t gSpinGo = 0, gSpinRuns = 0;
bool gLosOk = true;
// The first taking's frames of the class being tested (at most 2n pages for a budget of n).
uint64_t gFirst[2 * ((kLosBudgetBytes + kHeapPageBytes - 1) / kHeapPageBytes)];
constexpr uint64_t kStride = 256;  // the pattern's and the zero check's step

void Line(const char* what, bool ok) {
  DisplayString("los self-test: ");
  DisplayString(what);
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
  gLosOk = gLosOk && ok;
}
[[noreturn]] KRAKEN_SCC_ABI void Spinner(uint64_t) {  // homed on CPU 1, the only thread there
  while (OrdLoad64(&gSpinGo) == 0) OrdStore64(&gSpinRuns, OrdLoad64(&gSpinRuns) + 1);
  for (;;) TrimPark();
}
void SpawnFn(const uint64_t in[3], uint64_t out[3]) {
  out[0] = reinterpret_cast<uint64_t>(KernelSpawnDetached(reinterpret_cast<const void*>(&Spinner), in[0]));
}
void GateSelf() {
  const uint64_t rflags = IrqSaveCli();
  TlbGateSelf();
  IrqRestore(rflags);
}
// Whether every CPU flushed for g within ticks, this CPU gated first in each try.
bool FlushedWithin(uint64_t g, uint64_t ticks) {
  const uint64_t start = rdtsc();
  for (;;) {
    GateSelf();
    if (TlbAllFlushedSince(g)) return true;
    if (rdtsc() - start > ticks) return false;
    cpu_relax();
  }
}
// The laggards' wake for g, then up to 20 ms for it to pass.
void Wake(uint64_t g, uint64_t ms) {
  GateSelf();
  TlbLaggards(g);
  FlushedWithin(g, 20 * ms);
}
void Pattern(uint64_t base, uint64_t bytes, uint64_t v) {
  for (uint64_t off = 0; off < bytes; off += kStride) OrdStore64(reinterpret_cast<uint64_t*>(base + off), v ^ off);
}
bool ReadsZero(uint64_t base, uint64_t bytes) {
  for (uint64_t off = 0; off < bytes; off += kStride) {
    if (OrdLoad64(reinterpret_cast<const uint64_t*>(base + off)) != 0) return false;
  }
  return true;
}
uint64_t FramesHeld() { return HeapLosCountsOf().frames_held; }
uint64_t Movable(const HeapLosFrames& f) { return f.ready + f.dirty + f.zeroing; }
bool Invariant() {
  const HeapLosFrames f = HeapLosReadyCounts();
  return f.promise == kLosPromise && f.ready + f.mapped + f.held + f.dirty + f.zeroing == f.promise;
}
// Up to 200 ms for the zeroer to empty the dirty stack; false if it did not.
bool ZeroerDrained(uint64_t ms) {
  const uint64_t until = rdtsc() + 200 * ms;
  for (;;) {
    const HeapLosFrames f = HeapLosReadyCounts();
    if (f.dirty == 0 && f.zeroing == 0) return true;
    if (rdtsc() > until) return false;
    cpu_relax();
  }
}

// The race (its own phase): two takers, this thread on the boot CPU and one on CPU 2.
struct RaceTaker {
  uint64_t ok, short_takes, bad, checks;
  bool inv;
};
uint64_t gRaceStop = 0, gRaceDone = 0;
uint64_t gRaceMs = 0;
RaceTaker gRaceB = {0, 0, 0, 0, true};
unsigned RaceClasses() { return kLosClasses - 1 < 3 ? kLosClasses - 1 : 3; }  // classes 0 .. min(2, top - 1)
// One check of the frame count if a millisecond passed since *last (the checking taker only).
void RaceCheck(RaceTaker& t, bool checking, uint64_t* last) {
  if (!checking || rdtsc() - *last < gRaceMs) return;
  *last = rdtsc();
  t.inv = t.inv && Invariant();
  ++t.checks;
}
void RaceStep(RaceTaker& t, unsigned j, uint64_t v, bool checking, uint64_t* last) {
  const uint64_t bytes = (uint64_t{1} << j) * kHeapPageBytes;
  uint64_t wait = 0;
  LosShort why = kLosTaken;
  const uint64_t b = HeapLosAlloc(bytes, &wait, &why);
  RaceCheck(t, checking, last);
  if (b == 0) {
    if (why == kLosShortReady || why == kLosShortVa) {
      ++t.short_takes;
    } else {
      ++t.bad;
    }
    HeapLosReap();
    return;
  }
  ++t.ok;
  for (uint64_t off = 0; off < bytes; off += 4096) OrdStore64(reinterpret_cast<uint64_t*>(b + off), v ^ off);
  HeapLosPublish(b, b);
  HeapLosRelease(b);
  RaceCheck(t, checking, last);
  const uint64_t tag = HeapLosLastTag();
  GateSelf();
  TlbLaggards(tag);
  for (const uint64_t start = rdtsc(); rdtsc() - start < 20 * gRaceMs;) {
    GateSelf();
    if (TlbAllFlushedSince(tag)) break;
    RaceCheck(t, checking, last);
    cpu_relax();
  }
  HeapLosReap();
  RaceCheck(t, checking, last);
}
[[noreturn]] KRAKEN_SCC_ABI void RaceTakerB(uint64_t) {  // homed on CPU 2
  uint64_t last = 0;
  for (uint64_t i = 0; OrdLoad64(&gRaceStop) == 0; ++i) RaceStep(gRaceB, static_cast<unsigned>(i % RaceClasses()), 0xb0b0 + i, false, &last);
  OrdStore64(&gRaceDone, 1);
  for (;;) TrimPark();
}
// The re-arm drill (its own phase), on a kernel thread on CPU 1: the tag thread (CPU 0) holds between its reap and
// its clear while tB is armed over tA. Results: tB's arm met tA's word (the armed-over delta across it), and once
// the thread parked, the largest tag it cleared and its word.
uint64_t gRearmA = 0, gRearmB = 0, gRearmDone = 0, gRearmOver = 0, gRearmServed = 0, gRearmWord = 0;
[[noreturn]] KRAKEN_SCC_ABI void RearmDrill(uint64_t) {
  LosZeroerRearmAsk(gRearmA);
  LosZeroerWaitFor(gRearmA);
  while (LosZeroerRearmHeld() != gRearmA) cpu_relax();
  uint64_t c0[4], c1[4], c2[4];
  LosZeroerRearmCounts(c0);
  LosZeroerWaitFor(gRearmB);
  LosZeroerRearmCounts(c1);
  LosZeroerRearmGo();
  do {
    cpu_relax();
    LosZeroerRearmCounts(c2);
  } while (c2[1] == c1[1]);
  OrdStore64(&gRearmOver, c1[0] - c0[0]);
  OrdStore64(&gRearmServed, c2[2]);
  OrdStore64(&gRearmWord, c2[3]);
  OrdStore64(&gRearmDone, 1);
  for (;;) TrimPark();
}
void SpawnRearmFn(const uint64_t in[3], uint64_t out[3]) {
  out[0] = reinterpret_cast<uint64_t>(KernelSpawnDetached(reinterpret_cast<const void*>(&RearmDrill), in[0]));
}
void SpawnRaceFn(const uint64_t in[3], uint64_t out[3]) {
  out[0] = reinterpret_cast<uint64_t>(KernelSpawnDetached(reinterpret_cast<const void*>(&RaceTakerB), in[0]));
}
}  // namespace

KRAKEN_SCC_ABI void LosSelfTestMain(SccTcb*, const SccStartBlock*) {
  const uint64_t ms = gTicksPerUsec * 1000;
  if (gCpuCount < 2) {
    DisplayString("los self-test: skipped (1 CPU)\n");
    SccRtExitProcess(0);
  }
  uint64_t out[3] = {};
  CpuCall(1, &SpawnFn, 0, 0, 0, out);
  const uint64_t until = rdtsc() + 500 * ms;
  while (OrdLoad64(&gSpinRuns) == 0 && rdtsc() < until) cpu_relax();
  const bool spinning = out[0] != 0 && OrdLoad64(&gSpinRuns) != 0;
  DisplayString("los self-test: begin (classes ");
  DisplayUint64(kLosClasses);
  DisplayString(")\n");
  const uint64_t lbase = HeapLBase();
  const SccTcb* const zeroer = LosZeroerTcb();
  const bool homed = zeroer != nullptr && zeroer->cpu_home == 0;
  const HeapLosFrames f0 = HeapLosReadyCounts();
  bool promised = f0.promise == kLosPromise && f0.ready == kLosPromise && f0.mapped + f0.held + f0.dirty + f0.zeroing == 0;
  for (uint64_t i = 0; promised && i < kLosPromise; ++i) {
    const uint64_t pa = HeapLosReadyAt(i);
    promised = pa != 0 && ReadsZero(pa, kHeapPageBytes);
  }
  bool got = true, headers = true, refused = true, retired = true, held = true, unpassed = true, early = true;
  bool reaped = true, dirty = true, zero = true, drained = true;
  uint64_t base1 = 0;  // class 1's slot, the top of its free stack after its rows
  const unsigned walk = KRAKEN_LOS_NEG_NO_ZEROER ? 1 : kLosClasses;
  for (unsigned j = 0; j < walk; ++j) {
    const uint64_t p = uint64_t{1} << j, bytes = p * kHeapPageBytes;
    uint64_t wait = 0;
    const uint64_t held0 = FramesHeld();
    drained = ZeroerDrained(ms) && drained;
    const uint64_t b = HeapLosAlloc(bytes, &wait);
    if (b == 0 || ((b - lbase) >> kLosRegionShift) != j || HeapLosStateOf(b) != kLosTaking) {
      got = false;
      break;
    }
    if (j == 1) base1 = b;
    Pattern(b, bytes, 0x5a5a5a5a00000000 | j);
    HeapLosPublish(b, b);
    got = got && HeapRegionState(b) == kRegLosHead && HeapRegionState(b + bytes - 1) == kRegLosHead && IsHeap(b);
    headers = headers && HeapLosHeaderOf(b) == b && HeapLosHeaderOf(b + bytes - 1) == b && HeapLosHeaderOf(b + bytes) == 0;
    for (uint64_t k = 0; k < p; ++k) gFirst[k] = HeapLosFrameOf(b + k * kHeapPageBytes);
    got = got && HeapLosRelease(b) == bytes;
    refused = refused && HeapLosRelease(b) == 0;
    const uint64_t tag = HeapLosLastTag();
    retired = retired && tag != 0 && HeapLosStateOf(b) == kLosRetired && HeapLosPendingTag(j) == tag;
    bool shadowed = true;
    for (uint64_t k = 0; k < p; ++k) shadowed = shadowed && HeapLosFrameOf(b + k * kHeapPageBytes) != 0;
    held = held && shadowed && FramesHeld() == held0 + p;
    unpassed = unpassed && !FlushedWithin(tag, j == 0 ? 200 * ms : 0);
    const HeapLosFrames e0 = HeapLosReadyCounts();
    const uint8_t st0 = HeapLosStateOf(b);
    HeapLosReap();
    const HeapLosFrames e1 = HeapLosReadyCounts();
    early = early && HeapLosStateOf(b) == st0 && e1.held == e0.held && Movable(e1) == Movable(e0);
    Wake(tag, ms);
    const HeapLosFrames r0 = HeapLosReadyCounts();
    HeapLosReap();
    const HeapLosFrames r1 = HeapLosReadyCounts();
    reaped = reaped && r1.held + p == r0.held && Movable(r1) == Movable(r0) + p && HeapLosStateOf(b) == kLosFree;
    drained = ZeroerDrained(ms) && drained;
    const uint64_t b2 = HeapLosAlloc(bytes, &wait);
    bool over = false;
    for (uint64_t k = 0; b2 != 0 && k < p && !over; ++k) {
      const uint64_t pa = HeapLosFrameOf(b2 + k * kHeapPageBytes);
      for (uint64_t i = 0; i < p && !over; ++i) over = pa == gFirst[i];
    }
    dirty = dirty && over;
    zero = zero && b2 != 0 && ReadsZero(b2, bytes);
    if (b2 != 0) {
      HeapLosPublish(b2, b2);
      HeapLosRelease(b2);
      Wake(HeapLosLastTag(), ms);
      HeapLosReap();
    }
  }
  // The race: its own phase, after the walk's rows (the 200 ms line is measured above).
  bool race = false;
  RaceTaker a = {0, 0, 0, 0, true};
  uint64_t reaps = 0, pushes = 0;
  drained = ZeroerDrained(ms) && drained;
  if (gCpuCount >= 3 && kLosClasses > 1) {
    gRaceMs = ms;
    const uint64_t reaps0 = HeapLosCountsOf().reaps, pushes0 = LosZeroerPushes();
    uint64_t rout[3] = {};
    CpuCall(2, &SpawnRaceFn, 0, 0, 0, rout);
    uint64_t last = rdtsc();
    for (uint64_t i = 0, end = rdtsc() + 300 * ms; rdtsc() < end; ++i) {
      RaceStep(a, static_cast<unsigned>((i + 1) % RaceClasses()), 0xa0a0 + i, true, &last);
    }
    OrdStore64(&gRaceStop, 1);
    for (const uint64_t until = rdtsc() + 500 * ms; OrdLoad64(&gRaceDone) == 0 && rdtsc() < until;) {
      a.inv = a.inv && Invariant();
      ++a.checks;
      cpu_relax();
    }
    drained = ZeroerDrained(ms) && drained;
    a.inv = a.inv && Invariant();
    ++a.checks;
    // Each taker's last retire may still wait for its tag: woken and reaped here, so the later rows start clean.
    for (unsigned j = 0; j < RaceClasses(); ++j) {
      for (const uint64_t until = rdtsc() + 200 * ms; HeapLosPendingTag(j) != 0 && rdtsc() < until;) {
        Wake(HeapLosPendingTag(j), ms);
        HeapLosReap();
      }
    }
    reaps = HeapLosCountsOf().reaps - reaps0;
    pushes = LosZeroerPushes() - pushes0;
    race = rout[0] != 0 && OrdLoad64(&gRaceDone) != 0 && a.inv && a.bad == 0 && gRaceB.bad == 0 && a.ok >= 1 &&
           gRaceB.ok >= 1 && reaps >= 1 && pushes >= 1;
  }
  DisplayString("los race: takes ");
  DisplayUint64(a.ok);
  DisplayString("/");
  DisplayUint64(gRaceB.ok);
  DisplayString(" ok (short ");
  DisplayUint64(a.short_takes);
  DisplayString("/");
  DisplayUint64(gRaceB.short_takes);
  DisplayString("), reaps ");
  DisplayUint64(reaps);
  DisplayString(", zeroer pushes ");
  DisplayUint64(pushes);
  DisplayString(", invariant checks ");
  DisplayUint64(a.checks);
  DisplayString("\n");
  bool short_free = false, short_unmapped = false;
  if (kLosClasses > 1 && base1 != 0) {
    drained = ZeroerDrained(ms) && drained;
    const HeapLosFrames s0 = HeapLosReadyCounts();
    HeapLosShortAfter(1);
    uint64_t wait = 0;
    LosShort why = kLosTaken;
    LosShortAt at = {};
    const uint64_t r = HeapLosAlloc(2 * kHeapPageBytes, &wait, &why, &at);
    const HeapLosFrames s1 = HeapLosReadyCounts();
    bool none_taking = true;  // the slot it took, whichever: Free again
    for (uint64_t i = 0; i < LosClassSlots(1); ++i) none_taking = none_taking && HeapLosStateOf(lbase + kLosRegionBytes + (i << 22)) == kLosFree;
    // at: the counts of the hold where the pop failed (at most the one frame made ready to it; no take ran beside)
    short_free = r == 0 && why == kLosShortReady && none_taking && s1.ready == s0.ready && at.ready <= 1 &&
                 at.mapped == s0.mapped && at.retired == 0 && at.reaping == 0;
    short_unmapped = r == 0 && s1.mapped == s0.mapped && HeapLosFrameOf(base1) == 0 &&
                     HeapLosFrameOf(base1 + kHeapPageBytes) == 0 && HeapRegionState(base1) != kRegLosHead;
  }
  bool rearm_raise = false, rearm_served = false;
  if (!KRAKEN_LOS_NEG_NO_ZEROER && kLosClasses > 1) {  // LOS_NEG=no_zeroer: no tag thread to hold
    drained = ZeroerDrained(ms) && drained;
    uint64_t wait = 0;
    const uint64_t ba = HeapLosAlloc(kHeapPageBytes, &wait), bb = HeapLosAlloc(2 * kHeapPageBytes, &wait);
    if (ba != 0 && bb != 0) {
      HeapLosPublish(ba, ba);
      HeapLosPublish(bb, bb);
      const bool ra = HeapLosRelease(ba) == kHeapPageBytes;
      const uint64_t ta = HeapLosLastTag();
      const bool rb = HeapLosRelease(bb) == 2 * kHeapPageBytes;
      const uint64_t tb = HeapLosLastTag();
      if (ra && rb && ta != 0 && ta < tb) {
        OrdStore64(&gRearmA, ta);
        OrdStore64(&gRearmB, tb);
        uint64_t rout[3] = {};
        CpuCall(1, &SpawnRearmFn, 0, 0, 0, rout);  // preemptible kernel threads (thread_x64.h): beside the spinner
        const uint64_t rearm_until = rdtsc() + 500 * ms;
        while (rout[0] != 0 && OrdLoad64(&gRearmDone) == 0 && rdtsc() < rearm_until) cpu_relax();
        if (OrdLoad64(&gRearmDone) != 0) {  // not done in 500 ms: both lines FAILED, the raise's a VOID
          rearm_raise = OrdLoad64(&gRearmOver) == 1;
          rearm_served = OrdLoad64(&gRearmServed) == tb && OrdLoad64(&gRearmWord) == 0;
        }
      }
    }
  }
  bool all_free = true;
  for (unsigned j = 0; j < kLosClasses; ++j) {
    for (uint64_t i = 0; i < LosClassSlots(j); ++i) {
      all_free = all_free && HeapLosStateOf(lbase + j * kLosRegionBytes + (i << (21 + j))) == kLosFree;
    }
  }
  drained = ZeroerDrained(ms) && drained;
  const HeapLosFrames fe = HeapLosReadyCounts();
  const bool end_inv = Invariant() && fe.mapped == 0 && fe.held == 0;
  Line("CPU 1 runs one compute-bound thread", spinning);
  Line("zeroer homed on CPU 0", homed);
  Line("the promise is P frames, all ready and zero at the start", promised);
  Line("each class's alloc gives a mapped slot of its class", got);
  Line("header found at first and last byte, none one past", got && headers);
  Line("second release refused", got && refused);
  Line("release leaves its slot Retired with its tag", got && retired);
  Line("frames held until the tag", got && held);
  Line("tag not passed in 200 ms with no wake", got && unpassed);
  Line("reap before the tag returns nothing", got && early);
  Line("reap after the laggard wakes returns the slot's frames", got && reaped);
  Line("the reuse took dirtied frames", got && dirty);
  Line("a reused slot's pages read zero", got && zero);
  Line("the zeroer drained dirty", drained);
  Line("shortage leaves the slot Free and the ready pool unchanged", short_free);
  Line("a short take maps no frame", short_unmapped);
  Line("a concurrent taker keeps the frame invariant", race);
  Line("rearm raise", rearm_raise);
  Line("rearm served", rearm_served);
  Line("every slot Free at the end", all_free);
  Line("the frame invariant holds at the end", end_inv);
  OrdStore64(&gSpinGo, 1);
  DisplayString(gLosOk ? "los self-test ok\n" : "los self-test FAILED\n");
  SccRtExitProcess(0);
}
#endif
