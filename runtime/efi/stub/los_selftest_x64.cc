/*
 * Kraken EFI stub, x86-64: LOS_SELFTEST=1 (build.sh), the large-object
 * space's self-test (heap_x64.h, HeapLosAlloc and the rest), for
 * qemu_smoke.py --los-test. A test build only; not trusted.
 *
 * The unit's main thread (stack_x64.h, KRAKEN_LOS_MAIN_ENTRY), interrupts
 * on, on the boot CPU, the only CPU that allocates or retires in L here.
 * CPU 1 runs one compute-bound kernel thread alone, as TLB_SELFTEST=3's
 * does (tlb_selftest_x64.cc): it neither blocks, yields nor idles, so
 * ArmSlice stops its slice (thread_x64.cc, ArmSlice: StopSlice with nothing
 * else queued) and it takes no tick; a retire's tag stays unflushed there
 * until TlbLaggards wakes it. That wake's interrupt returns to the same lone
 * thread, whose slice ArmSlice stops again, so every class's retire meets a
 * CPU 1 that has not flushed [I: the slice re-stopped after each wake; a
 * later class whose tag passes with no wake shows as the 200 ms line's
 * FAILED]. The other CPUs idle (idle counts as flushed).
 *
 * For each class j: a slot of 2^j pages taken, a pattern written over it,
 * published, its header found at its first and last byte and not one past;
 * released, a second release refused; its tag not passed with no wake, a
 * reap then returning nothing; the laggard wake, then a reap giving its
 * frames back; the slot taken again (over the same, dirtied frames), read
 * zero, released and reaped. Then one short taker (class 1, its second
 * frame refused): the slot retired with its one frame held until a wake.
 * Each line ANDs its check over the classes; then "los self-test ok" or
 * "los self-test FAILED", and the unit exits (its side-map report follows).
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

extern "C" uint32_t gCpuCount;
extern uint64_t gTicksPerUsec;                                         // stub_x64.cc
[[noreturn]] KRAKEN_SCC_ABI void SccRtExitProcess(uint64_t status);  // runtime_x64.cc
SccTcb* KernelSpawnDetached(const void* entry, uint64_t arg);         // thread_x64.cc
void TrimPark();                                                       // stack_x64.cc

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
  bool got = true, headers = true, refused = true, retired = true, held = true, unpassed = true, early = true;
  bool reaped = true, dirty = true, zero = true;
  uint64_t base1 = 0;  // class 1's slot, the top of its free stack after its rows
  for (unsigned j = 0; j < kLosClasses; ++j) {
    const uint64_t p = uint64_t{1} << j, bytes = p * kHeapPageBytes;
    uint64_t wait = 0;
    const uint64_t held0 = FramesHeld();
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
    const uint64_t free0 = FramesFree();
    const uint8_t st0 = HeapLosStateOf(b);
    HeapLosReap();
    early = early && HeapLosStateOf(b) == st0 && FramesFree() == free0;
    Wake(tag, ms);
    const uint64_t free1 = FramesFree();
    HeapLosReap();
    reaped = reaped && FramesFree() == free1 + p && HeapLosStateOf(b) == kLosFree;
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
  bool short_retired = false, short_reaped = false;
  if (kLosClasses > 1 && base1 != 0) {
    HeapLosShortAfter(1);
    uint64_t wait = 0;
    const uint64_t r = HeapLosAlloc(2 * kHeapPageBytes, &wait);
    short_retired = r == 0 && wait != 0 && wait == HeapLosLastTag() && HeapLosStateOf(base1) == kLosRetired &&
                    HeapLosFrameOf(base1) != 0 && HeapLosFrameOf(base1 + kHeapPageBytes) == 0;
    Wake(wait != 0 ? wait : HeapLosLastTag(), ms);
    const uint64_t free1 = FramesFree();
    HeapLosReap();
    short_reaped = FramesFree() == free1 + 1 && HeapLosStateOf(base1) == kLosFree;
  }
  bool all_free = true;
  for (unsigned j = 0; j < kLosClasses; ++j) {
    for (uint64_t i = 0; i < LosClassSlots(j); ++i) {
      all_free = all_free && HeapLosStateOf(lbase + j * kLosRegionBytes + (i << (21 + j))) == kLosFree;
    }
  }
  Line("CPU 1 runs one compute-bound thread", spinning);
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
  Line("shortage undo leaves the slot Retired with its tag and frame held", short_retired);
  Line("shortage slot Free with its frame returned after the wake", short_reaped);
  Line("every slot Free at the end", all_free);
  OrdStore64(&gSpinGo, 1);
  DisplayString(gLosOk ? "los self-test ok\n" : "los self-test FAILED\n");
  SccRtExitProcess(0);
}
#endif
