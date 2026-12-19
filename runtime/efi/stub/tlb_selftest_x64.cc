/*
 * Kraken EFI stub, x86-64: rule L's test line (TLB_SELFTEST=1, build.sh), at
 * the stack report, for qemu_smoke.py --tlb-test.
 */
#include "stack_x64.h"

#include "debug.h"
#include "x64.h"  // Cpu: tlb_seen's offset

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
