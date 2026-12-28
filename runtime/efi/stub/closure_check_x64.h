/*
 * Kraken EFI stub, x86-64: the closure-check debug lever (GC_CLOSURE_CHECK=1, -ccheck; the marker's
 * test image with the heal's mark mode only). Untrusted, debug-only, never product: removing it is
 * deleting this file and closure_check_x64.cc, the four tokens below and their build.sh/qemu_smoke arms.
 *
 * At each marker term g it judges the closure the marker reached, K = M' + Y' (M' the marker's bits as
 * copied at the term: the heal's set for generation g + 1, HealMarkBitsOf; Y' the heal's young table,
 * copied): (R) every root the lever's own walker found for g is in K; (F) every trace word of every
 * object of K points into K or outside S. A target outside K is re-read against the live young table
 * first (a group taken after the copy is young-late, legal). A violation PANICs at the term, before g's
 * list can arm. Coverage: every unit thread whose ckpt reached g had a walk recorded for g (a miss is
 * cause C). A walk the lever's walker refuses makes the generation incomplete: counted, and a gate word
 * of reclaim (KRAKEN_CC_GATE), so no list armed after it is released.
 *
 * The tokens, each on an existing line (no __LINE__ of a PANIC moves):
 *   KRAKEN_CC_ROOTS(t)   marker_roots_x64.cc, the first statement of MarkThreadRoots: t's walk for its
 *                        ckpt's generation, by the lever's own walker (TCB + gctab maps; not gcroots).
 *   KRAKEN_CC_TERM(gen)  marker_roots_x64.cc, MarkFlipDone's last line: the judgement of gen.
 *   KRAKEN_CC_REPORT()   marker_roots_x64.cc, MarkReport: the `closure:` line (hex).
 *   KRAKEN_CC_GATE()     reclaim_x64.cc GateNow, after KRAKEN_RECLAIM_HEAL_GATE() in the same word.
 * GC_CLOSURE_CHECK_NEG=drop_root (-ccheckneg1): the teeth; at the first term with a root that is marked
 * and not young, its bit is cleared in the copy M', so that term must PANIC with cause R.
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

#endif  // KRAKEN_EFI_CLOSURE_CHECK_X64_H_
