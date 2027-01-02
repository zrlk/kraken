/*
 * Kraken EFI stub, x86-64: the closure-check debug lever (GC_CLOSURE_CHECK=1, -ccheck; the marker's
 * test image with the heal's mark mode only). Untrusted, debug-only, never product: removing it is
 * deleting this file and closure_check_x64.cc, the five tokens below and their build.sh/qemu_smoke arms.
 *
 * At each marker term g it judges the closure the marker reached, K = M' + Y' (M' the marker's bits as
 * copied at the term: the heal's set for generation g + 1, HealMarkBitsOf; Y' the heal's young table,
 * copied): (R) every root the lever's own walker found for g is in K; (F) every trace word of every
 * object of K points into K or outside S. A target outside K is re-read against the live young table
 * first (a group taken after the copy is young-late, legal). A violation PANICs at the term, before g's
 * list can arm. Coverage: every unit thread whose ckpt reached g had a walk recorded for g (a miss is
 * cause C). A walk the lever's walker refuses makes the generation incomplete: counted, and a gate word
 * of reclaim (KRAKEN_CC_GATE), so no list armed after it is released.
 * With DOMAINS the walker reads each frame's pair records (gctab_x64.h, SccGcEntryPairs) and roots a
 * pair's target unless its name is a record's dead at the generation's cycle start and the pair is not
 * scoped (the marker's rule, marker_dom_x64.h MarkDomFramePair); records it cannot use refuse the walk.
 * The report adds `pairs read R followed F dead skipped D refused X`.
 * With DOMAINS it also judges the records the closure names, R: at each term, every record R holds whose
 * slot was in use at the generation's cycle start (KRAKEN_CC_START's snapshot) must be reached in g, by its
 * slab page's {reached, reached_ep} at the heal set's cycle start + 1; a miss is a line naming the record and
 * the root kind that put it in R, then a PANIC. R takes the marker's edge rules (marker_dom_x64.cc, NameEdge
 * and its callers): every frame pair's name, dead or not (`frame`; a never-run thread's spawn words `spawn`, a
 * yielded thread's result registers `yield`); the name of a pair in a marked object (M') whose record is alive at
 * the start (`heap`); a walked thread's HOME, ACTING and build chain (`tcb`); at the term, a victim's HOME, ACTING
 * and build chain (`tcb`), every TCB's tier-2 stack-charge word and slot charge word, DomK7bChargeWords' and, with
 * the alarm slots, the timer domain's word (`kernel`); from each, the parent chain up to a record dead at the
 * start. A victim's walk (HOME dead at the start, not in its kill) puts nothing in R, as the marker walks none.
 * Every report carries `records checked C missing M` (both 0 without DOMAINS).
 *
 * The tokens, each on an existing line (no __LINE__ of a PANIC moves in the file a token sits in; this
 * file's and closure_check_x64.cc's are in no product image):
 *   KRAKEN_CC_ROOTS(t)   marker_roots_x64.cc, the first statement of MarkThreadRoots: t's walk for its
 *                        ckpt's generation, by the lever's own walker (TCB + gctab maps; not gcroots).
 *   KRAKEN_CC_TERM(gen)  marker_roots_x64.cc, MarkFlipDone's last line: the judgement of gen.
 *   KRAKEN_CC_REPORT()   marker_roots_x64.cc, MarkReport: the `closure:` line (hex).
 *   KRAKEN_CC_GATE()     reclaim_x64.cc GateNow, after KRAKEN_RECLAIM_HEAL_GATE() in the same word.
 *   KRAKEN_CC_START()    marker_heal_x64.cc MarkHealFlip, on DomCycleBeginRead's line (DOMAINS): each slab
 *                        page's slots word, read before the cycle-start count moves.
 * GC_CLOSURE_CHECK_NEG=drop_root (-ccheckneg1): the teeth; at the first term with a root that is marked
 * and not young, its bit is cleared in the copy M', so that term must PANIC with cause R.
 * GC_CLOSURE_CHECK_NEG=drop_pair (-ccheckneg2; DOMAINS): the pair arm's teeth; at the first term whose
 * generation's first followed pair target is marked and not young, its bit is cleared in M' (cause R).
 * GC_CLOSURE_CHECK_NEG=drop_name (-ccheckneg3; DOMAINS): the record arm's teeth; at the first term with a
 * record of R that is reached, its bit is cleared in the term's copy of its page's reached word.
 */
#ifndef KRAKEN_EFI_CLOSURE_CHECK_X64_H_
#define KRAKEN_EFI_CLOSURE_CHECK_X64_H_

#include <stdint.h>  // clang's own header

struct SccTcb;  // runtime_x64.h

#if defined(KRAKEN_GC_CLOSURE_CHECK) && KRAKEN_GC_CLOSURE_CHECK
void CcRoots(const SccTcb* t);
void CcTerm(uint64_t gen);
void CcReport();
uint64_t CcIncomplete();
#define KRAKEN_CC_ROOTS(t) CcRoots(t);
#define KRAKEN_CC_TERM(gen) CcTerm(gen);
#define KRAKEN_CC_REPORT() CcReport();
#define KRAKEN_CC_GATE() + CcIncomplete()
#else
#define KRAKEN_CC_ROOTS(t)
#define KRAKEN_CC_TERM(gen)
#define KRAKEN_CC_REPORT()
#define KRAKEN_CC_GATE()
#endif
#if defined(KRAKEN_GC_CLOSURE_CHECK) && KRAKEN_GC_CLOSURE_CHECK && defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
void CcStart();
#define KRAKEN_CC_START() CcStart();
#else
#define KRAKEN_CC_START()
#endif

/* With DOMAINS (closure_check_x64.cc Walk, each hook on an existing line): a never-run unit thread is walked
   from its saved registers (its entry at rip, the frameless block entry; its pairs through FramePairs); a
   yielded thread's result registers are readable at its first frame, the call entry at its return address
   (loc names their TCB words there, and only there), so that entry's result pairs go through FramePairs; the
   result words no pair names stay plain roots (CcUnlistedResults). Without DOMAINS the six spawn words and the
   three results are roots. */
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
struct SccTcb;
void CcUnlistedResults(const SccTcb* t, const uint64_t (&w)[3], bool names);
void CcResultLocs(const SccTcb* t, uint64_t** loc);  // a yield's first frame: loc[0-2] at the TCB's results
#define KRAKEN_CC_FULL(t, r)   \
  if ((t)->kernel_code == 0) { \
    SccGcRegsFromTcb(t, &(r)); \
    break;                     \
  }
#define KRAKEN_CC_RESULTS(t, w) CcUnlistedResults(t, w, names);
#define KRAKEN_CC_RESULT_LOCS(t, loc) CcResultLocs(t, loc);
#define KRAKEN_CC_RESULT_LOCS_END(loc, r) \
  (loc)[0] = &(r).gpr[0];                 \
  (loc)[1] = &(r).gpr[1];                 \
  (loc)[2] = &(r).gpr[2];
#define KRAKEN_CC_RESULT_AT(t, loc, n)                                                      \
  (((n) == 0 && (loc)[0] == &(t)->gprs.rax) || ((n) == 1 && (loc)[1] == &(t)->gprs.rcx) || \
   ((n) == 2 && (loc)[2] == &(t)->gprs.rdx))
#else
#define KRAKEN_CC_FULL(t, r)
#define KRAKEN_CC_RESULTS(t, w) for (uint64_t v : w) Root(v);
#define KRAKEN_CC_RESULT_LOCS(t, loc)
#define KRAKEN_CC_RESULT_LOCS_END(loc, r)
#endif

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
// RecCheck's first step: true when generation gen is not judged because its heal set lost a name to a
// full log (closure_check_x64.cc, at the end); the records it skipped, for the report.
bool CcNameOverflowSkip(uint64_t gen);
uint64_t CcRecordsSkipped();
#define KRAKEN_CC_NAME_OVERFLOW_SKIP(gen) \
  if (CcNameOverflowSkip(gen)) return;
#endif

/* With DOMAINS, a domain handle (domain_x64.h, DomIsHandleWord) that a names walk or a marked object's scan
   reads puts its record into R (closure_check_x64.cc RecReach) with that word's root kind, whatever its colour
   and whether the record is dead: the marker's record arm (marktrace_x64.h, kTraceHandle) must have edged it.
   The word is then a plain root as before (it is no heap base, so it marks nothing). */
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
#define KRAKEN_CC_HANDLE_REACH(v, names, kind) \
  if ((names) && DomIsHandleWord(v)) RecReach(DomRecordOfHandle(v), kind, gStart);
#else
#define KRAKEN_CC_HANDLE_REACH(v, names, kind)
#endif

#endif  // KRAKEN_EFI_CLOSURE_CHECK_X64_H_
