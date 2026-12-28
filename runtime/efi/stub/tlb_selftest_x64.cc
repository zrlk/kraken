/*
 * Kraken EFI stub, x86-64: rule L's test line (TLB_SELFTEST=1, build.sh), at
 * the stack report, for qemu_smoke.py --tlb-test; and its bound's test
 * (TLB_SELFTEST=3), for qemu_smoke.py --tlb-test 3.
 */
#include "stack_x64.h"

#include "debug.h"
#include "x64.h"  // Cpu: tlb_seen's offset; rdtsc, TlbAllFlushedSince, TlbLaggards

#if KRAKEN_TLB_SELFTEST == 1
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
