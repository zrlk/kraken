/*
 * Kraken EFI stub, x86-64: DOMAINS K7b's thread walk (build.sh K7B, with DOMAINS=1 DOM_SELFTEST=3
 * only; stub/dom_k7b_x64.cc). One domgc cycle (domgc_x64.h) whose roots come from the real TCBs:
 * the slot window walked below its high-water mark (slots are handed out by a bump and never
 * reused), live threads' HOME, ACTING and build-chain names in the first phase; in the second,
 * the victims' names (record-only) and every stack-charge word (each TCB's tier-2 word, whatever
 * its state; the tier-1 pool ranges'; each CPU's charge record). The records the second phase
 * reached first are the victim-only list; after the cycle's end, with no lock held, each victim
 * still live whose HOME or ACTING is listed is handed to its home CPU (DomHandOffVictim).
 * No stop-the-world: every root here only keeps a record alive, and a hand-off is safe for any
 * victim. A K7B cycle traces no stack, register or handle, so it must never feed the record
 * reclaim: build.sh refuses K7B with DOM_RECLAIM=1.
 * Coverage: every real thread's TCB comes from AllocSlot, so it is in the slot window
 * (runtime_x64.cc AllocThread and the unit's main TCB, thread_x64.cc KernelSpawn and
 * SccRtAllocTcb). A self-test's own TCB outside the window (devmem, kmsi, alloc self-tests;
 * gK3Tcb) is not walked: REVISIT if such a TCB, wearing a HOME, ever takes a tier-2 stack
 * (its charge word would then go unread).
 */
#ifndef KRAKEN_EFI_DOM_K7B_X64_H_
#define KRAKEN_EFI_DOM_K7B_X64_H_

#include <stdint.h>  // clang's own header

#include "domain_x64.h"
#include "domgc_x64.h"

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS && defined(KRAKEN_K7B) && KRAKEN_K7B
constexpr uint64_t kDomK7bVictimCap = 64;  // victims remembered per cycle; one more is an error
struct DomK7bResult {
  uint64_t walked;        // slots below the mark, every one visited
  uint64_t live_roots;    // first-phase names: live threads' HOME, ACTING and build chain
  uint64_t victims;       // victims in states Init..Blocked (remembered for the hand-off)
  uint64_t never_run;     // victims in state Allocated: record-only roots, never handed off
  uint64_t charge_words;  // nonzero TCB stack-charge words taken (any state)
  uint64_t charge_roots;  // every stack-charge root (TCB, pool range, CPU)
  uint64_t handoffs;      // victims handed to their home CPU
  uint64_t skipped;       // victims read KILLED or EXITED at the hand-off: not handed off
  uint64_t errors;        // domgc's FAILs this cycle, plus the walk's (a victim list full)
  uint64_t overflow;      // victims past the list's cap: their names taken, not handed off
  uint64_t n;             // records in list
  DomRecord* list[kDomGcVictimOnlyCap];  // the victim-only records (DomGcVictimOnly)
};
/* One K7B cycle on the calling thread (any CPU, interrupts on, no lock held). false, and nothing
   done, while another domgc cycle runs (DomGcTryBegin: "busy"). Errors do not stop the hand-off:
   a hand-off is safe for any victim, and a wrong list costs only a later reap. */
bool DomGcThreadsCycle(DomK7bResult* out);
/* Every nonzero tier-1 pool range's charge word and CPU charge record, as a record name
   (dom_alloc_x64.cc). */
void DomK7bChargeWords(void (*f)(uint64_t name));
#if defined(KRAKEN_DOM_SELFTEST) && KRAKEN_DOM_SELFTEST
/* Self-test hooks: inside the cycle (the owner word held), and between the cycle's end and the
   hand-off. */
extern void (*gDomK7bInCycleHook)();
extern void (*gDomK7bPreHandOffHook)();
#endif
#endif

#endif  // KRAKEN_EFI_DOM_K7B_X64_H_
