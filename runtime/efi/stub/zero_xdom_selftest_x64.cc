/*
 * Kraken EFI stub, x86-64: the zeroers' cross-domain self-test (build.sh
 * ZERO_XDOM_TEST=1, or 2 for its variant without writes, with DOMAINS=1;
 * qemu_smoke.py --zero-xdom), in place of the raw unit's main thread.
 *
 * Two domains under root, H (heavy) and L (light). H: one kernel-code
 * thread on every CPU, interrupts on, taking runs of three groups by
 * HeapCpuRun's zero wait (ZeroRun: a direct caller's, which charges the
 * heap budget only), storing every word of each (none with
 * ZERO_XDOM_TEST=2), and giving the oldest back by HeapReclaimGroup once it
 * holds more than 16 MiB, so free groups turn dirty all run long. L: the
 * raw unit zxl (runtime/efi/units/zxl; build.sh's RAW_UNIT under
 * ZERO_XDOM_TEST), unit code, so its allocations take slot 0's product
 * path and its zero waits are a unit thread's (D:3208: kernel code may not
 * wait on the heap). This thread spawns zxl's main under L's HOME; main
 * spawns three workers, which inherit it (DomTcbHomeSpawn). Each of the
 * four makes kLightObjs objects of about 16 KiB, parking before each; its
 * CPU's H thread unparks it once its 2 ms of TSC time has come (pacing),
 * and reads its count (cell i of the buffer the workers' spawns pass,
 * which ZeroXdomSpawned records). Each zero wait is counted by the waiting
 * thread's home domain (ZeroXdomNote), before and after the warm-up: the
 * groups taken on all CPUs above S's groups, then 50 ms. The run ends when
 * every L thread has set its done flag; then the H threads give back what
 * they hold and exit, this thread prints one line, "zero: cross-domain
 * ...", which the smoke judges, and sets the unit's end flag (cell 8):
 * zxl's main then exits 0.
 *
 * Placement: a spawn from a thread alone on its CPU stays on that CPU
 * (thread_x64.cc SpawnTarget), so each CPU's seeder (the main thread on
 * CPU 0, a test thread on each AP) spawns its H thread and waits until it
 * has parked. scc cannot pin a spawn, so L's placement is read, not set:
 * once all four L threads have parked at their first object (bound 1 s;
 * else "light threads started k of 4", VOID) the homes are printed; if a
 * CPU does not home exactly one H and one L thread, the line says so
 * (VOID).
 *
 * A peer's unpark during a zero wait: while an L thread is blocked in one
 * (its request armed), its CPU's H thread unparks it once and withholds
 * its pacing. That wakes it early (it retries), and the unpark must stay
 * L's: after the allocation, L's next park returns at once, so it makes the
 * next object unpaced. If instead it is parked (not armed) 1 s after that
 * allocation with no further object, H unparks it and counts the unpark
 * lost. The line prints both counts.
 *
 * ZERO_XDOM_KNEG=1 (with ZERO_NEG=no_low_water): also one kernel-code
 * thread in L, spawned at the warm-up's end (every never-used group taken,
 * so zeroed groups come only from hand-offs), allocating through slot 0
 * until a zero wait: the zero wait's PANIC ("kernel code waited on the
 * heap"), the row's declared end. If none comes in kKnegObjs objects, the
 * line says so (VOID).
 */
#include "debug.h"
#include "domain_x64.h"
#include "heap_budget_x64.h"  // HeapBudgetChargeOf
#include "heap_x64.h"
#include "ord_cpu_x64.h"      // IrqEnable, IrqDisable
#include "ord_x64.h"
#include "runtime_x64.h"
#include "stack_x64.h"
#include "thread_x64.h"
#include "windows_x64.h"  // kColourMask
#include "x64.h"
#include "zero_x64.h"

#if defined(KRAKEN_ZERO_XDOM_TEST) && KRAKEN_ZERO_XDOM_TEST

extern uint64_t gTicksPerSecond;                            // stub_x64.cc
extern "C" uint32_t gCpuCount;                              // stub_x64.cc
extern Cpu gCpus[kMaxCpus];                                 // stub_x64.cc
extern "C" KRAKEN_SCC_ABI void ThreadUnparkTcb(SccTcb* t);  // smp_ord_x64.asm

namespace {
constexpr unsigned kHeaderNShift = 8;
constexpr uint64_t kHeader = 3 | (kSccTcbFieldBytes / 8 + 1) << kHeaderNShift;
constexpr uint64_t kHeavyRun = 3 * kBlockBytes;           // above kRunThreshold: a run of three groups
constexpr uint32_t kRing = 32;                            // H's runs held, at most
constexpr uint64_t kHeavyHold = uint64_t{16} << 20;       // H gives back above this
constexpr uint64_t kLightPeriodUs = 2000;
constexpr uint32_t kLight = 4;                            // zxl's threads: main (0) and three workers
constexpr uint64_t kCells = 9;                            // zxl's buffer: counts 0-3, done flags 4-7, the end flag 8
constexpr uint64_t kEndCell = 8;
constexpr uint64_t kWarmMs = 50;
constexpr uint64_t kHeavyBudget = uint64_t{8} << 20;      // its threads' slots and stacks only
#if defined(KRAKEN_ZERO_XDOM_KNEG) && KRAKEN_ZERO_XDOM_KNEG
constexpr bool kKneg = true;
#else
constexpr bool kKneg = false;
#endif
constexpr uint64_t kKnegObjs = 2000;                      // ZERO_XDOM_KNEG's bound: 2000 x 16 KiB
// The KNEG thread's objects: 8 x (1 + 292 x 7) = 16360 bytes.
constexpr uint64_t kLightN = 7, kLightK = 292, kLightU = 1024;
// Above 4 x 1500 x 16 KiB plus an allowance per CPU (and the KNEG thread's objects).
constexpr uint64_t kLightBudget = (uint64_t{160} << 20) + (kKneg ? kKnegObjs * 16384 : 0);
constexpr bool kHeavyWrites = KRAKEN_ZERO_XDOM_TEST != 2;

using ParkFn = KRAKEN_SCC_ABI void (*)();
using ReserveFn = KRAKEN_SCC_ABI uint64_t (*)();
using AllocFn = KRAKEN_SCC_ABI uint64_t (*)(uint64_t, uint64_t, uint64_t);
using AllocTcbFn = KRAKEN_SCC_ABI uint64_t (*)(uint64_t, uint64_t);
using InitFn = KRAKEN_SCC_ABI uint64_t (*)(uint64_t);
using SpawnFn = KRAKEN_SCC_ABI int64_t (*)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
using ExitThreadFn = KRAKEN_SCC_ABI void (*)();
using ExitFn = KRAKEN_SCC_ABI void (*)(uint64_t);
template <typename F>
F Routine(uint64_t n) {
  return reinterpret_cast<F>(const_cast<void*>(gKabi.routine[n]));
}

SccTcb* Self() {
  SccTcb* t;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(t));
  return t;
}
uint64_t Load(const uint64_t* p) { return OrdLoad64(p); }
uint64_t Ticks(uint64_t us) { return gTicksPerSecond / 1000000 * us; }
void Park() { Routine<ParkFn>(kSccRtPark)(); }
// Lets the others on this CPU run (this thread stays runnable: its own unpark, then park).
void Yield() {
  Routine<KRAKEN_SCC_ABI void (*)(uint64_t)>(kSccRtUnpark)(reinterpret_cast<uint64_t>(Self()));
  Park();
}
[[noreturn]] void ExitSelf() {
  OrdStore64(&Self()->exited, 1);
  Routine<ExitThreadFn>(kSccRtExitThread)();
  for (;;) {
  }
}

DomRecord* gHeavyDom = nullptr;
DomRecord* gLightDom = nullptr;
uint64_t gGo = 0, gStop = 0, gWarm = 0;

// zxl's threads (0: main, which this thread spawns; 1-3: its workers, which ZeroXdomSpawned records) and its
// buffer's first cell (the workers' spawn argument plus its offset), each stored once.
SccTcb* gUnitMain = nullptr;
SccTcb* gLt[kLight] = {};
uint64_t gCells = 0;
uint64_t gWarmK[kLight] = {};

struct alignas(64) XCpu {
  SccTcb* heavy;
  SccTcb* light;              // the L thread homed here (pacing), and its zxl index
  uint64_t slot;
  uint64_t seeded;            // 1: H spawned and parked, homed here or not; 2: its seed failed
  uint64_t heavy_runs, heavy_refused, heavy_given;
  uint64_t next;              // the light thread's next pacing time (TSC); masked, this CPU
  uint64_t peer;              // 1: H unparked it during its zero wait (count peer_k then); masked, this CPU
  uint64_t peer_k, peer_at;   // peer_at: TSC when its count reached peer_k + 1 (0: not yet)
  uint64_t peer_unparks, peer_lost;
  uint64_t waits[2][2], rewaits[2][2];  // [H, L][before, after the warm-up]: ZeroXdomNote, masked, this CPU
};
XCpu gX[kMaxCpus];

// Cell j of zxl's buffer (acquire), and a store to it (release).
uint64_t Cell(uint64_t j) { return OrdLoad64(reinterpret_cast<const uint64_t*>(Load(&gCells) + 8 * j)); }
void SetCell(uint64_t j, uint64_t v) { OrdStore64(reinterpret_cast<uint64_t*>(Load(&gCells) + 8 * j), v); }

// t's domain: 0 for H, 1 for L, 2 for neither.
uint32_t DomIndex(const SccTcb* t) {
  const uint64_t home = OrdLoad64(&t->home);
  return home == DomNameOf(gHeavyDom) ? 0 : home == DomNameOf(gLightDom) ? 1 : 2;
}

// A thread of d's at entry f, given arg (self_arg: its own ThreadId, as a unit's main takes, and it is zxl's main).
SccTcb* SpawnIn(DomRecord* d, uint64_t f, uint64_t arg, bool self_arg) {
  SccTcb* me = Self();
  const uint64_t old = Load(&me->home);
  OrdStore64(&me->home, DomNameOf(d));
  Routine<ReserveFn>(kSccRtThreadReserve)();
  const uint64_t tcb = Routine<AllocTcbFn>(kSccRtAllocTcb)(kHeader, 1);
  const uint64_t top = Routine<InitFn>(kSccRtThreadInit)(tcb);
  SccTcb* const t = reinterpret_cast<SccTcb*>(tcb & ~kColourMask);
  if (self_arg) {
    arg = ThreadIdOf(t, Self()->bad_mask);
    OrdStore64(reinterpret_cast<uint64_t*>(&gUnitMain), reinterpret_cast<uint64_t>(t));  // before it can spawn
  }
  const int64_t r = Routine<SpawnFn>(kSccRtSpawn)(tcb, top, f, arg, 0, 0);
  OrdStore64(&me->home, old);
  return r > 0 ? t : nullptr;
}

// Until t has parked (bounded: 2 s), letting it run.
bool UntilParked(const SccTcb* t) {
  const uint64_t end = rdtsc() + Ticks(2000000);
  while (t != nullptr && OrdLoad32(reinterpret_cast<const uint32_t*>(&t->state)) != kThreadBlocked && rdtsc() < end) {
    Yield();
  }
  return t != nullptr && t->state == kThreadBlocked;
}

// The light thread homed on x's CPU (interrupts masked): paced while parked, not in a zero wait and not done.
void Pace(XCpu& x) {
  SccTcb* const l = x.light;
  if (Cell(4 + x.slot) != 0) return;  // done: main's join parks are neither paced nor counted
  const uint64_t k = Cell(x.slot), now = rdtsc();
  const bool armed = ThreadStackOf(l)->zero.armed != 0;
  const bool parked = l->state == kThreadBlocked;
  if (x.peer == 0) {
    if (armed) {  // blocked in a zero wait: one unpark, which must stay L's (it withholds the pacing)
      x.peer = 1;
      x.peer_k = k;
      x.peer_at = 0;
      ++x.peer_unparks;
      ThreadUnparkTcb(l);
    } else if (parked && now >= x.next) {
      x.next += Ticks(kLightPeriodUs);
      ThreadUnparkTcb(l);
    }
    return;
  }
  // Kept, the unpark returns L's park after object peer_k + 1 at once: object peer_k + 2 comes unpaced.
  if (k >= x.peer_k + 2) {
    x.peer = 0;
    return;
  }
  if (k == x.peer_k + 1 && x.peer_at == 0) x.peer_at = now;
  if (x.peer_at != 0 && parked && !armed && now - x.peer_at >= Ticks(1000000)) {
    x.peer = 0;
    ++x.peer_lost;
    ThreadUnparkTcb(l);
  }
}

KRAKEN_SCC_ABI void Heavy(uint64_t c) {
  while (Load(&gGo) == 0) Park();
  XCpu& x = gX[c];
  uint64_t ring[kRing] = {};
  uint32_t head = 0, n = 0;
  while (Load(&gStop) == 0) {
    const uint64_t fl = IrqSaveCli();
    if (x.light != nullptr) Pace(x);
    IrqRestore(fl);
    const uint64_t a = ZeroRun(kHeavyRun);
    if (a == 0) {
      OrdStore64(&x.heavy_refused, x.heavy_refused + 1);
      continue;
    }
    if (kHeavyWrites) {
      uint64_t* const w = reinterpret_cast<uint64_t*>(a);
      for (uint64_t i = 0; i < kHeavyRun / 8; ++i) w[i] = i ^ c;
    }
    OrdStore64(&x.heavy_runs, x.heavy_runs + 1);
    ring[(head + n) % kRing] = a;
    ++n;
    while (n * kHeavyRun > kHeavyHold) {
      if (HeapReclaimGroup(ring[head]) == 3) OrdStore64(&x.heavy_given, x.heavy_given + 1);
      head = (head + 1) % kRing;
      --n;
    }
  }
  for (; n != 0; --n, head = (head + 1) % kRing) {
    if (HeapReclaimGroup(ring[head]) == 3) OrdStore64(&x.heavy_given, x.heavy_given + 1);
  }
  ExitSelf();
}

// ZERO_XDOM_KNEG: kernel code in L allocating through slot 0 until a zero wait, whose PANIC ends the run.
KRAKEN_SCC_ABI void Kneg(uint64_t) {
  for (uint64_t i = 0; i < kKnegObjs; ++i) {
    const uint64_t p = Routine<AllocFn>(kSccRtAlloc)(1 | kLightN << kHeaderNShift, kLightK, kLightU) & ~kColourMask;
    uint64_t* const w = reinterpret_cast<uint64_t*>(p);
    for (uint64_t j = 0; j < kLightK * kLightN; ++j) w[j] = j ^ i;
  }
  DisplayString("zero: cross-domain kneg: no zero wait in ");
  DisplayUint64(kKnegObjs);
  DisplayString(" objects (VOID)\n");
  ExitSelf();
}

// This CPU's H thread, spawned while its seeder is alone here.
void SeedHere() {
  const uint32_t c = ThisCpuIndex();
  XCpu& x = gX[c];
  x.heavy = SpawnIn(gHeavyDom, reinterpret_cast<uint64_t>(&Heavy), c, false);
  OrdStore64(&x.seeded, UntilParked(x.heavy) ? 1 : 2);
}

void SeedJob() {
  IrqEnable();
  SeedHere();
  IrqDisable();
}

// zxl's four threads, each parked at its first object, not in a zero wait (bounded: 1 s from main's spawn).
uint32_t LightStarted(uint64_t end) {
  uint32_t k = 0;
  for (;;) {
    k = 0;
    for (uint32_t i = 0; i < kLight; ++i) {
      SccTcb* const t = reinterpret_cast<SccTcb*>(Load(reinterpret_cast<const uint64_t*>(&gLt[i])));
      k += t != nullptr && Load(&gCells) != 0 && Cell(i) == 0 && t->state == kThreadBlocked &&
           ThreadStackOf(t)->zero.armed == 0;
    }
    if (k == kLight || rdtsc() >= end) return k;
    Yield();
  }
}

uint64_t FreeGroups() {
  const uint64_t s = HeapSBase();
  uint64_t n = 0;
  for (uint64_t a = s; a < s + HeapMappedBytes(); a += kBlockBytes) {
    const HeapRegion st = HeapRegionState(a);
    n += st == kRegFreeZeroed || st == kRegFreeDirty || st == kRegZeroing;
  }
  return n;
}

uint64_t GroupsTaken() {
  uint64_t n = 0;
  for (uint32_t c = 0; c < gCpuCount; ++c) n += HeapCountsOf(c).takes + 3 * Load(&gX[c].heavy_runs);
  return n;
}

void Say(const char* what, uint64_t v) {
  DisplayString(what);
  DisplayUint64(v);
}
}  // namespace

const void* gZeroXdomUnit = nullptr;

void ZeroXdomNote(const SccTcb* t, bool rewait) {
  if (gHeavyDom == nullptr) return;
  const uint32_t d = DomIndex(t);
  if (d == 2) return;
  XCpu& x = gX[ThisCpuIndex()];
  const uint32_t after = OrdLoad64(&gWarm) != 0 ? 1 : 0;
  ++(rewait ? x.rewaits : x.waits)[d][after];
}

// SccRtSpawn's (thread_x64.cc, before the child is published): zxl's main spawning worker i with its buffer
// (arg plus the offset off; nv cells). zxl/raw.s, wc_main's spawns: rcx the buffer, r8 0, r9 9, then on the
// stack 9 (len), i, main's id.
void ZeroXdomSpawned(SccTcb* t, const SccTcb* self, uint64_t arg, uint64_t off, uint64_t nv, uint64_t i) {
  if (self != reinterpret_cast<const SccTcb*>(Load(reinterpret_cast<const uint64_t*>(&gUnitMain))) || nv != kCells ||
      i == 0 || i >= kLight) {
    return;
  }
  OrdStore64(&gCells, (arg & ~kColourMask) + off);
  OrdStore64(reinterpret_cast<uint64_t*>(&gLt[i]), reinterpret_cast<uint64_t>(t));
}

KRAKEN_SCC_ABI void ZeroXdomSelfTestMain(SccTcb*, const SccStartBlock*) {
  DomRecord* root = DomRoot();
  const bool made = gZeroXdomUnit != nullptr && DomNew(root, true, kHeavyBudget, &gHeavyDom) == kDomOk &&
                    DomNew(root, true, kLightBudget, &gLightDom) == kDomOk;
  bool seeded = made;
  if (made) {
    for (uint32_t c = 1; c < gCpuCount; ++c) TestThreadOn(c, &SeedJob);
    SeedHere();
    const uint64_t end = rdtsc() + Ticks(10000000);
    for (uint32_t c = 0; c < gCpuCount; ++c) {
      while (Load(&gX[c].seeded) == 0 && rdtsc() < end) __asm__ volatile("pause");
      seeded = seeded && Load(&gX[c].seeded) == 1;
    }
  }
  // zxl's main under L's HOME; its workers inherit it (DomTcbHomeSpawn). This thread stays runnable meanwhile, so
  // main's spawns are placed by SpawnTarget's scan (read below, not set).
  uint32_t started = 0;
  if (seeded) {
    const uint64_t end = rdtsc() + Ticks(1000000);
    gLt[0] = SpawnIn(gLightDom, reinterpret_cast<uint64_t>(gZeroXdomUnit), 0, true);
    started = gLt[0] != nullptr ? LightStarted(end) : 0;
  }
  bool homes = seeded && started == kLight && gCpuCount == kLight;
  for (uint32_t c = 0; homes && c < gCpuCount; ++c) {
    uint32_t n = 0;
    for (uint32_t i = 0; i < kLight; ++i) {
      if (gLt[i]->cpu_home == c) {
        ++n;
        gX[c].light = gLt[i];
        gX[c].slot = i;
      }
    }
    homes = gX[c].heavy->cpu_home == c && n == 1;
  }
  if (seeded) {
    Say("zero: cross-domain light threads started ", started);
    Say(" of ", kLight);
    DisplayString("\n");
  }
  DisplayString("zero: cross-domain homes:");
  for (uint32_t c = 0; seeded && c < gCpuCount; ++c) Say(" ", gX[c].heavy->cpu_home);
  DisplayString(";");
  for (uint32_t i = 0; seeded && i < kLight; ++i) {
    if (gLt[i] != nullptr) Say(" ", gLt[i]->cpu_home);
  }
  DisplayString(homes ? " (one heavy and one light per CPU)\n" : " (not one per CPU)\n");
  uint64_t free_warm = 0, groups = HeapMappedBytes() / kBlockBytes;
  if (homes) {
    for (uint32_t c = 0; c < gCpuCount; ++c) gX[c].next = rdtsc();
    OrdStore64(&gGo, 1);
    for (uint32_t c = 0; c < gCpuCount; ++c) ThreadUnparkTcb(gX[c].heavy);
    uint64_t warm_at = 0;
    for (bool done = false; !done;) {
      for (const uint64_t t = rdtsc() + Ticks(1000); rdtsc() < t;) __asm__ volatile("pause");
      if (warm_at == 0 && GroupsTaken() > groups) warm_at = rdtsc() + Ticks(kWarmMs * 1000);
      if (warm_at != 0 && Load(&gWarm) == 0 && rdtsc() >= warm_at) {
        free_warm = FreeGroups();
        for (uint32_t i = 0; i < kLight; ++i) gWarmK[i] = Cell(i);
        OrdStore64(&gWarm, 1);
        if (kKneg) SpawnIn(gLightDom, reinterpret_cast<uint64_t>(&Kneg), 0, false);
      }
      done = true;
      for (uint32_t i = 0; i < kLight; ++i) done = done && Cell(4 + i) != 0;
    }
    // ZERO_XDOM_KNEG: no warm-up, so its thread was never spawned.
    if (kKneg && Load(&gWarm) == 0) DisplayString("zero: cross-domain kneg: no zero wait in 0 objects (VOID)\n");
    OrdStore64(&gStop, 1);
    for (uint32_t c = 0; c < gCpuCount; ++c) {
      while (OrdLoad64(&gX[c].heavy->exited) == 0) __asm__ volatile("pause");
    }
  }
  uint64_t w[2][2] = {}, r[2][2] = {}, la_min = ~uint64_t{0}, runs = 0, given = 0, charge = 0, q = 0, pu = 0, pl = 0;
  for (uint32_t c = 0; c < gCpuCount; ++c) {
    const XCpu& x = gX[c];
    for (uint32_t d = 0; d < 2; ++d) {
      for (uint32_t a = 0; a < 2; ++a) {
        w[d][a] += x.waits[d][a];
        r[d][a] += x.rewaits[d][a];
      }
    }
    runs += x.heavy_runs;
    pu += x.peer_unparks;
    pl += x.peer_lost;
    given += x.heavy_given;
    charge += HeapBudgetChargeOf(c);
    if (gCpus[c].rq.max_quantum > q) q = gCpus[c].rq.max_quantum;
  }
  for (uint32_t i = 0; homes && i < kLight; ++i) {
    const uint64_t la = Load(&gWarm) != 0 ? Cell(i) - gWarmK[i] : 0;
    if (la < la_min) la_min = la;
  }
  DisplayString(kHeavyWrites ? "zero: cross-domain (write)" : "zero: cross-domain (nowrite)");
  Say(": light waits ", w[1][0] + w[1][1]);
  Say(" (after warm-up ", w[1][1]);
  Say("), rewaits ", r[1][1]);
  Say(", light objects after warm-up ", homes ? la_min : 0);
  Say(" (min per CPU); heavy waits ", w[0][0] + w[0][1]);
  Say(", rewaits ", r[0][0] + r[0][1]);
  Say(", groups taken ", GroupsTaken());
  Say(" of ", groups);
  Say("; free at warm-up ", free_warm);
  Say(" groups, at the end ", FreeGroups());
  Say(", N x L = ", gCpuCount * ZeroLowGroups());
  Say(" groups; max quantum ", q / (gTicksPerSecond / 1000000));
  Say(" us; heavy runs ", runs);
  Say(", given back ", given);
  Say(", heap charge at the end ", charge);
  Say("; peer unparks during a zero wait ", pu);
  Say(", lost ", pl);
  DisplayString(made && seeded ? "\n" : " (not run: the unit, the domains or the seeds failed)\n");
  if (!homes) Routine<ExitFn>(kSccRtExitProcess)(0);  // VOID: zxl's threads stay parked
  // zxl's end flag: its main's join ends, and main exits 0 (the unit's end).
  SetCell(kEndCell, 1);
  ThreadUnparkTcb(gLt[0]);
  for (;;) Park();
}

#endif
