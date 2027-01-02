/*
 * Kraken EFI stub, x86-64: rule L's test (TLB_SELFTEST=1, build.sh): the trim
 * drill as the unit's main thread and the line at the stack report, for
 * qemu_smoke.py --tlb-test; and its bound's test (TLB_SELFTEST=3), for
 * qemu_smoke.py --tlb-test 3.
 */
#include "stack_x64.h"

#include "debug.h"
#include "x64.h"  // Cpu: tlb_seen's offset; rdtsc, TlbAllFlushedSince, TlbLaggards

#if KRAKEN_TLB_SELFTEST == 1
#include "windows_x64.h"  // kColourMask

extern "C" const uint64_t gTlbSeenAsm;  // ord_x64.asm: TLB_SEEN

namespace {
uint64_t gRunTrims = 0;
StackTlbRingState gRing = {};
}  // namespace

/* On the unit's thread, interrupts as the unit runs, before its exit (SccRtExitProcess): first the trims the run
   made, then the rest trimmed here (a pass of its own; a pass the trimmer is in leaves busy 1), then the ring's
   ranges and their mapped pages (StackTlbRing). The end path takes no lock for it: the report prints these. */
void StackTlbPreExit() {
  gRunTrims = StackTrims();
  while (StackTlbTrimOne()) {
  }
  gRing = StackTlbRing();
}

/* The trimmed ones must have no mapped page, no free one may be left, the held
   count must be the free ones' mapped pages (no reservation is live at the
   exit), and tlb_seen's offset must be the assembler's (qemu_smoke.py). */
void StackTlbSelfTestReport() {
  const StackTlbRingState& s = gRing;
  const uint64_t v[] = {offsetof(Cpu, tlb_seen), gTlbSeenAsm, gRunTrims, StackTrims(), StackTrimPages(),
                        s.v[0], s.v[1], s.v[2], s.v[3], s.v[4], s.v[5], s.v[6], s.v[7], s.v[8], s.v[9]};
  const char* const name[] = {"tlb: tlb_seen offset ", ", TLB_SEEN ", ", trims in the run ", ", trims ", ", pages ",
                              ", trimmed ", " (mapped ", "), free ", " (mapped ", "), busy ", ", held ",
                              ", trimmed reuses ", ", made ", ", live ", ", self-gates "};
  for (int i = 0; i < 15; ++i) {
    DisplayString(name[i]);
    DisplayUint64(v[i]);
  }
  DisplayString("\n");
}

/* The trim drill, the unit's main thread (KRAKEN_TLB_MAIN_ENTRY): it makes the run the line above judges. Thread A
   is put on a tier-2 reservation (StackSelfTestTier2: its top 32 KiB committed) and exits, which gives the
   reservation back with its pages and asks for a pass (StackTrimKick); main waits for that exit, for the trim, and
   until a take would reuse the trimmed reservation (StackTlbTrimmedReady). Thread B then takes it the same way
   (a trimmed reuse), exits, and main waits for B's trim, so the report's own pass finds the trimmer out of its
   pass. Under TLB_NEG=no_unpark no pass is ever asked for: main skips the trim and ready waits, B takes A's
   reservation with its pages, and the line's trim and reuse checks must fail. Under TLB_NEG=off8 (TLB_SEEN 8 off in
   the assembler, so no CPU's tlb_seen ever advances as read here) main skips the ready wait and B takes fresh
   addresses. Each wait yields (main unparks
   itself and parks, so a thread queued on its CPU runs) and has no bound of its own: its "wait" line names it,
   its "ok" line ends it, and a boot that stops in between is ended by the smoke's own wait. */
namespace {
using ParkFn = KRAKEN_SCC_ABI void (*)();
using UnparkFn = KRAKEN_SCC_ABI void (*)(uint64_t);
using ReserveFn = KRAKEN_SCC_ABI uint64_t (*)();
using AllocTcbFn = KRAKEN_SCC_ABI uint64_t (*)(uint64_t, uint64_t);
using InitFn = KRAKEN_SCC_ABI uint64_t (*)(uint64_t);
using SpawnFn = KRAKEN_SCC_ABI int64_t (*)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
using ExitThreadFn = KRAKEN_SCC_ABI void (*)();
using ExitFn = KRAKEN_SCC_ABI void (*)(uint64_t);
template <typename F>
F Routine(uint64_t n) {
  return reinterpret_cast<F>(const_cast<void*>(gKabi.routine[n]));
}
uint64_t gDrillMain = 0;  // main's ThreadId: the drill threads wake it

[[noreturn]] KRAKEN_SCC_ABI void DrillThread(uint64_t) {
  Routine<UnparkFn>(kSccRtUnpark)(gDrillMain);
  Routine<ExitThreadFn>(kSccRtExitThread)();
  for (;;) {
  }
}
template <typename Done>
void DrillWait(const char* what, Done done) {
  DisplayString("tlb drill: wait ");
  DisplayString(what);
  DisplayString("\n");
  while (!done()) {
    Routine<UnparkFn>(kSccRtUnpark)(gDrillMain);
    Routine<ParkFn>(kSccRtPark)();
  }
  DisplayString("tlb drill: ");
  DisplayString(what);
  DisplayString(" ok\n");
}
// One drill thread: made, initialised, moved onto a tier-2 reservation (the line after the spawn says which kind
// of reservation its take got, from the ring's reuse and made counts around it), spawned; then its exit waited for.
void DrillOne(const char* name, const char* spawned, const char* exited, uint64_t live0) {
  constexpr uint64_t kHeader = 3 | (kSccTcbFieldBytes / 8 + 1) << 8;  // scc's object header: n at bit 8
  Routine<ReserveFn>(kSccRtThreadReserve)();
  const uint64_t tcb = Routine<AllocTcbFn>(kSccRtAllocTcb)(kHeader, 1);
  Routine<InitFn>(kSccRtThreadInit)(tcb);
  const StackTlbRingState before = StackTlbRing();
  const uint64_t top = StackSelfTestTier2(reinterpret_cast<SccTcb*>(tcb & ~kColourMask));
  const StackTlbRingState after = StackTlbRing();
  const bool ok = Routine<SpawnFn>(kSccRtSpawn)(tcb, top, reinterpret_cast<uint64_t>(&DrillThread), 0, 0, 0) > 0;
  DisplayString("tlb drill: ");
  DisplayString(spawned);
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
  DisplayString("tlb drill: ");
  DisplayString(name);
  DisplayString(after.v[6] > before.v[6]   ? " took a trimmed reservation\n"   // trimmed reuses
                : after.v[7] > before.v[7] ? " took fresh addresses\n"         // made
                                           : " took a given-back reservation with its pages\n");
  if (ok) DrillWait(exited, [live0] { return StackGetCounts().reservations_live == live0; });
}
}  // namespace

KRAKEN_SCC_ABI void TlbTrimMain(SccTcb* me, const SccStartBlock*) {
  gDrillMain = reinterpret_cast<uint64_t>(me);
  const uint64_t live0 = StackGetCounts().reservations_live;
  DrillOne("A", "A spawned on a tier-2 reservation", "A's exit counted", live0);
#if KRAKEN_TLB_NEG_no_unpark
  DisplayString("tlb drill: trim and ready waits skipped (no_unpark)\n");
#else
  DrillWait("A's reservation trimmed", [] { return StackTrims() >= 1; });
#if defined(KRAKEN_TLB_NEG_off8) && KRAKEN_TLB_NEG_off8
  DisplayString("tlb drill: ready wait skipped (off8)\n");
#else
  DrillWait("a take would reuse it", [] { return StackTlbTrimmedReady(); });
#endif
#endif
  DrillOne("B", "B spawned on a tier-2 reservation", "B's exit counted", live0);
#if !KRAKEN_TLB_NEG_no_unpark
  DrillWait("B's reservation trimmed", [] { return StackTrims() >= 2; });
#endif
  Routine<ExitFn>(kSccRtExitProcess)(0);
}

#elif KRAKEN_TLB_SELFTEST == 3
#include "ord_x64.h"      // OrdLoad64, OrdStore64, IrqSaveCli, IrqRestore
#include "ord_cpu_x64.h"  // TlbRetire, TlbGateSelf
#include "thread_x64.h"   // CpuCall

extern "C" uint32_t gCpuCount;
extern uint64_t gTicksPerUsec;                                         // stub_x64.cc
[[noreturn]] KRAKEN_SCC_ABI void SccRtExitProcess(uint64_t status);  // runtime_x64.cc
SccTcb* KernelSpawnDetached(const void* entry, uint64_t arg);         // thread_x64.cc
void TrimPark();                                                       // stack_x64.cc

/* TLB_SELFTEST=3 (build.sh; qemu_smoke --tlb-test 3): rule L's bound, as the unit's main thread on the boot CPU
   (kernel code). CPU 1 runs one compute-bound kernel thread alone, which neither blocks, yields nor idles, so it
   has no tick (ArmSlice stops its slice). A retire's tag must stay unflushed there for 200 ms (the test is not
   vacuous), then pass within 20 ms of the laggard wakes (TlbLaggards: CPU 1's, and any other CPU's that is out
   of its idle wait with an older generation at that moment), whose interrupt end gates
   (ThreadPreemptCheck). The negative control TLB_NEG=no_tlb_bound (that gate removed) must FAIL it. */
namespace {
uint64_t gSpinGo = 0, gSpinRuns = 0;
bool gBoundOk = true;

void BoundLine(const char* what, bool ok, uint64_t v) {
  DisplayString("tlb bound: ");
  DisplayString(what);
  DisplayString(" ");
  DisplayUint64(v);
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
  gBoundOk = gBoundOk && ok;
}
[[noreturn]] KRAKEN_SCC_ABI void BoundSpinner(uint64_t) {  // homed on CPU 1, the only thread there
  while (OrdLoad64(&gSpinGo) == 0) OrdStore64(&gSpinRuns, OrdLoad64(&gSpinRuns) + 1);
  for (;;) TrimPark();
}
void SpawnFn(const uint64_t in[3], uint64_t out[3]) {
  out[0] = reinterpret_cast<uint64_t>(KernelSpawnDetached(reinterpret_cast<const void*>(&BoundSpinner), in[0]));
}
// Whether every CPU flushed for g within ticks, this CPU gated first in each try, as a waiter does; *took: the
// ticks until the answer.
bool FlushedWithin(uint64_t g, uint64_t ticks, uint64_t* took) {
  const uint64_t start = rdtsc();
  for (;;) {
    const uint64_t rflags = IrqSaveCli();
    TlbGateSelf();
    IrqRestore(rflags);
    const bool ok = TlbAllFlushedSince(g);
    const uint64_t now = rdtsc();
    if (ok || now - start > ticks) {
      *took = now - start;
      return ok;
    }
    cpu_relax();
  }
}
}  // namespace

KRAKEN_SCC_ABI void TlbBoundMain(SccTcb*, const SccStartBlock*) {
  const uint64_t ms = gTicksPerUsec * 1000;
  if (gCpuCount < 2) {
    DisplayString("tlb bound: skipped (1 CPU)\n");
    SccRtExitProcess(0);
  }
  uint64_t out[3] = {}, took = 0;
  CpuCall(1, &SpawnFn, 0, 0, 0, out);
  const uint64_t end = rdtsc() + 500 * ms;
  while (OrdLoad64(&gSpinRuns) == 0 && rdtsc() < end) cpu_relax();
  BoundLine("CPU 1 runs one compute-bound thread", out[0] != 0 && OrdLoad64(&gSpinRuns) != 0, out[0]);
  const uint64_t t = TlbRetire();
  BoundLine("tag not passed in 200 ms with no wake", !FlushedWithin(t, 200 * ms, &took), t);
  const uint32_t sent = TlbLaggards(t);
  BoundLine("laggard wakes sent (want at least 1)", sent >= 1, sent);
  const bool ok = FlushedWithin(t, 20 * ms, &took);
  BoundLine("tag passed within 20 ms of the wake, ticks", ok, took);
  OrdStore64(&gSpinGo, 1);
  DisplayString(gBoundOk ? "tlb bound ok\n" : "tlb bound FAILED\n");
  SccRtExitProcess(0);
}
#endif
