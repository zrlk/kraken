/*
 * Kraken EFI stub, x86-64: the zeroers' orphan self-test (build.sh
 * ZERO_ORPHAN_TEST=1, with DOMAINS=1; qemu_smoke.py --zero-orphan), in
 * place of the raw unit's main thread.
 *
 * A reaped waiter's pending run, never stepped, goes on its CPU's orphan
 * list (zero_x64.cc OrphanPush), which has no fixed size. This test puts
 * kVictims of them on one CPU's list at once. Every zeroer is held
 * (ZeroHold: each parks at its loop's top), then this thread, on the boot
 * CPU, takes one-group runs and gives each back until S holds no
 * free-zeroed group, so the next run is pending (its groups free-dirty and
 * held for zeroing). A test thread on CPU 1 spawns kVictims kernel-code
 * threads in domain V, each alone there when spawned, so each is homed on
 * CPU 1; each takes a one-group run by ZeroRun, which is pending, and
 * parks queued on CPU 1's FIFO. V is killed and each victim unparked, so
 * CPU 1 reaps each (thread_x64.cc Reap, then ZeroDrop): kVictims queued
 * runs, none in service, go on CPU 1's list while its zeroer is held.
 * Then the zeroers are let go, CPU 1's zeroer zeroes and gives back every
 * orphan, and this thread prints one line,
 *   zero orphan test: victims N homed on CPU 1, pending and queued P,
 *   reaped R, drained ok
 * and ends the unit (exit 0). The zero report's line then reads
 * "waiters reaped R, their runs given back R (listed R, longest list R)".
 * A precondition not met (fewer than 2 CPUs, no domain, a free-zeroed
 * group left, a victim not homed on CPU 1 or not pending and queued) ends
 * the line in "(VOID: ...)" and the unit at once; so does a test bound
 * (seeding 10 s, each victim's park 2 s, the reaps 2 s, the drain 5 s)
 * running out: these bound the test, never a product path, and a miss is
 * never a pass.
 *
 * kVictims (128) is a test count, not a limit: four times the ring of 32
 * the list replaced, so the old ring's PANIC ("more reaped waiters' runs
 * than a CPU's orphan ring holds") is the tooth.
 */
#include "debug.h"
#include "domain_x64.h"
#include "heap_x64.h"
#include "ord_cpu_x64.h"  // IrqEnable, IrqDisable
#include "ord_x64.h"
#include "runtime_x64.h"
#include "stack_x64.h"
#include "thread_x64.h"
#include "windows_x64.h"  // kColourMask
#include "x64.h"
#include "zero_x64.h"

#if defined(KRAKEN_ZERO_ORPHAN_TEST) && KRAKEN_ZERO_ORPHAN_TEST

extern uint64_t gTicksPerSecond;                            // stub_x64.cc
extern "C" uint32_t gCpuCount;                              // stub_x64.cc
extern "C" KRAKEN_SCC_ABI void ThreadUnparkTcb(SccTcb* t);  // smp_ord_x64.asm

namespace {
constexpr unsigned kHeaderNShift = 8;
constexpr uint64_t kHeader = 3 | (kSccTcbFieldBytes / 8 + 1) << kHeaderNShift;
constexpr uint32_t kVictims = 128;
constexpr uint32_t kCpu = 1;                          // the CPU whose list holds them
constexpr uint64_t kRun = kBlockBytes;                // above kRunThreshold: a run of one group
constexpr uint64_t kVictimBudget = uint64_t{8} << 20;   // V's threads' slots and stacks (32 KiB each: 4 MiB)

using ParkFn = KRAKEN_SCC_ABI void (*)();
using ReserveFn = KRAKEN_SCC_ABI uint64_t (*)();
using AllocTcbFn = KRAKEN_SCC_ABI uint64_t (*)(uint64_t, uint64_t);
using InitFn = KRAKEN_SCC_ABI uint64_t (*)(uint64_t);
using SpawnFn = KRAKEN_SCC_ABI int64_t (*)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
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
ThreadState StateOf(const SccTcb* t) {
  return static_cast<ThreadState>(OrdLoad32(reinterpret_cast<const uint32_t*>(&t->state)));
}

DomRecord* gV = nullptr;
SccTcb* gVictim[kVictims] = {};
uint64_t gSpawned = 0, gHomed = 0, gQueued = 0, gSeeded = 0;  // each stored by CPU 1's test thread, once

// A thread of d's at entry f, given arg.
SccTcb* SpawnIn(DomRecord* d, uint64_t f, uint64_t arg) {
  SccTcb* me = Self();
  const uint64_t old = Load(&me->home);
  OrdStore64(&me->home, DomNameOf(d));
  Routine<ReserveFn>(kSccRtThreadReserve)();
  const uint64_t tcb = Routine<AllocTcbFn>(kSccRtAllocTcb)(kHeader, 1);
  const uint64_t top = Routine<InitFn>(kSccRtThreadInit)(tcb);
  SccTcb* const t = reinterpret_cast<SccTcb*>(tcb & ~kColourMask);
  const int64_t r = Routine<SpawnFn>(kSccRtSpawn)(tcb, top, f, arg, 0, 0);
  OrdStore64(&me->home, old);
  return r > 0 ? t : nullptr;
}

// Until t has parked (bounded: 2 s), letting it run.
bool UntilParked(const SccTcb* t) {
  const uint64_t end = rdtsc() + Ticks(2000000);
  while (t != nullptr && StateOf(t) != kThreadBlocked && rdtsc() < end) Yield();
  return t != nullptr && StateOf(t) == kThreadBlocked;
}

// A victim: one run by the zero wait. It is pending (S holds no free-zeroed group) and every zeroer is held, so the
// thread parks queued until V's kill reaps it; a run that comes back at once is counted short (not pending).
KRAKEN_SCC_ABI void Victim(uint64_t) {
  ZeroRun(kRun);
  for (;;) Park();
}

// CPU 1's side: kVictims victims spawned while this thread is alone here (thread_x64.cc SpawnTarget keeps each
// on this CPU), each let run until it parks; then each read: homed here, its run pending and queued.
void SeedJob() {
  IrqEnable();
  uint64_t spawned = 0, homed = 0, queued = 0;
  for (uint32_t i = 0; i < kVictims; ++i) {
    SccTcb* const t = SpawnIn(gV, reinterpret_cast<uint64_t>(&Victim), i);
    if (!UntilParked(t)) break;
    gVictim[i] = t;
    ++spawned;
  }
  const uint64_t fl = IrqSaveCli();
  for (uint32_t i = 0; i < spawned; ++i) {
    const ZeroReq& r = ThreadStackOf(gVictim[i])->zero;
    homed += gVictim[i]->cpu_home == kCpu;
    queued += r.queued != 0 && r.base != 0;
  }
  IrqRestore(fl);
  OrdStore64(&gSpawned, spawned);
  OrdStore64(&gHomed, homed);
  OrdStore64(&gQueued, queued);
  OrdStore64(&gSeeded, 1);
  IrqDisable();
}

// S's free-zeroed groups (a scan of S's region states).
uint64_t FreeZeroed() {
  uint64_t n = 0;
  for (uint64_t a = HeapSBase(), e = HeapSBase() + HeapMappedBytes(); a < e; a += kBlockBytes) {
    n += HeapRegionState(a) == kRegFreeZeroed;
  }
  return n;
}

void Say(const char* what, uint64_t v) {
  DisplayString(what);
  DisplayUint64(v);
}

[[noreturn]] void End(const char* why) {
  if (why != nullptr) {
    DisplayString(" (VOID: ");
    DisplayString(why);
    DisplayString(")");
  }
  DisplayString("\n");
  Routine<ExitFn>(kSccRtExitProcess)(0);
  for (;;) {
  }
}
}  // namespace

KRAKEN_SCC_ABI void ZeroOrphanSelfTestMain(SccTcb*, const SccStartBlock*) {
  DisplayString("zero orphan test:");
  if (gCpuCount <= kCpu) End("fewer than 2 CPUs");
  if (DomNew(DomRoot(), true, kVictimBudget, &gV) != kDomOk) End("no domain");
  ZeroHold(true);
  // Every free-zeroed group taken once and given back dirty: no zeroer runs, so none turns zeroed again.
  for (uint64_t left = FreeZeroed(); left != 0; left = FreeZeroed()) {
    const uint64_t a = ZeroRun(kRun);
    if (a == 0 || HeapReclaimGroup(a) == 0) End("a run refused while S held free-zeroed groups");
  }
  TestThreadOn(kCpu, &SeedJob);
  for (const uint64_t end = rdtsc() + Ticks(10000000); Load(&gSeeded) == 0 && rdtsc() < end;) Yield();
  const uint64_t spawned = Load(&gSpawned), homed = Load(&gHomed), queued = Load(&gQueued);
  Say(" victims ", spawned);
  Say(" homed on CPU ", kCpu);
  Say(" (", homed);
  Say("), pending and queued ", queued);
  if (Load(&gSeeded) == 0 || spawned != kVictims || homed != kVictims || queued != kVictims) {
    End("not every victim spawned, homed on the CPU, and pending and queued there");
  }
  // V killed (this thread's HOME is the root's, so the kill returns), then each victim unparked: its home reaps it.
  if (DomKill(gV, gV, Self()) != kDomOk) End("V's kill refused");
  for (uint32_t i = 0; i < kVictims; ++i) ThreadUnparkTcb(gVictim[i]);
  uint64_t reaped = 0;
  for (const uint64_t end = rdtsc() + Ticks(2000000); rdtsc() < end;) {
    reaped = 0;
    for (uint32_t i = 0; i < kVictims; ++i) reaped += StateOf(gVictim[i]) == kThreadKilled;
    if (reaped == kVictims) break;
    Yield();
  }
  Say(", reaped ", reaped);
  if (reaped != kVictims) End("not every victim reaped within 2 s");
  ZeroHold(false);
  // Drained: CPU 1's zeroer has given back every victim's run (its count, written at each orphan's finish).
  bool drained = false;
  for (const uint64_t end = rdtsc() + Ticks(5000000); !drained && rdtsc() < end;) {
    drained = ZeroOrphansGiven(kCpu) >= kVictims;
    if (!drained) Yield();
  }
  if (!drained) End("CPU 1's list not drained within 5 s");
  DisplayString(", drained ok");
  End(nullptr);
}

#endif
