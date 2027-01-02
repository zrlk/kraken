/*
 * Kraken EFI stub, x86-64: mark-and-verify (GC_VERIFY=1, build.sh), the
 * first step towards a collector for raw units. It reclaims nothing and
 * writes no object: each time the unit calls scc_rt_alloc (or
 * scc_rt_print), with the thread blocked in that routine (the stack
 * reader's blocked case), it
 *
 * 1. walks the thread's root locations (gcroots_x64.h) and checks every
 *    root: a heap reference must be null, the base of an object that
 *    scc_rt_alloc returned (a recorded base), or pinned runtime memory (a
 *    TCB, the start block, a device object, device memory); a stack
 *    address must lie in the thread's stack;
 * 2. marks every object reachable from the heap roots through trace words
 *    (Scc/LAYOUT.md sections 2 and 3: the header at base - 8 gives n, m and
 *    len; trace word j is at base - 16 - 8j for j < len * m), checking that
 *    every non-null trace word is a recorded base; it counts the objects
 *    and bytes marked;
 * 3. scans the thread's stack from its sp to stack_top, and its saved
 *    callee-saved registers, conservatively: a word equal to a recorded
 *    base that the exact walk did not mark is a candidate, reported with
 *    the frame (pc, fp) it lies in and its offset from that frame's fp.
 *
 * A root or trace word in the device-memory pool (devmem_x64.h; a `Ptr dev`)
 * is valid and not traced, like the other pinned runtime memory (the TCB,
 * the start block, device objects); such words are counted.
 *
 * Failures are only: a root or trace word that is neither null nor a
 * recorded base (nor pinned runtime memory), a stack-address root outside
 * the stack, and a refused walk. A candidate is a warning: the maps list
 * only live values, so a dead slot may still hold an old reference. A
 * program whose every stack reference is live at each allocation has no
 * candidates, so a candidate there means a root the maps (or the walk)
 * missed.
 *
 * Maps version 2 (gctab_x64.h): register roots of suspended frames are read
 * where the walk finds them (a callee's save slot, or the saved block), and
 * each derived pair is checked: its base must be a recorded base and the
 * derived address must lie in the base's object (else an ERROR).
 *
 * Each collection also prints a line of time-stamp-counter cycles: the walk
 * alone (and per frame), the walk with the iterator's return-address cache,
 * the root checks, the mark and the scan. The walk is timed only on stacks
 * of at most 256 frames. Under TCG the cycles depend on the image's layout,
 * so they are not comparable across builds; with QEMU's -icount shift=0 the
 * counter counts guest instructions and they are. GC_VERIFY_EVERY=N collects
 * at every Nth call only, for long runs.
 *
 * Negative controls: GC_VERIFY=2 makes the walk leave out the map entry of
 * the innermost frame (all its roots), as if the tables had lost it;
 * GC_VERIFY=3 makes it ignore save words, as if a frame's save list had
 * been dropped, so a caller's callee-saved register root is read from the
 * wrong word.
 *
 * Partial walks (gcroots_x64.h): GC_VERIFY=4 also walks the roots again in
 * pieces of 1 to 7 frames, each piece a new iterator started at the last
 * one's resume point, and checks that the pieces list the same multiset of
 * root locations (frame, kind, place, value) as the whole walk; a
 * difference is an ERROR. GC_VERIFY=5 is its negative control: each piece
 * starts with the register locations reset to the saved block, so on a
 * unit with save words the pieces differ. The thread stays stopped across
 * the pieces; nothing yet would keep a running thread out of the frames
 * not yet walked (the frontier lock, its watchpoint and the boundary log
 * are later stages).
 *
 * Where it runs: slots 0 and 2 of the routine targets (gSccKabiTarget,
 * runtime_x64.cc) are SccGcVerifyAlloc and SccGcVerifyPrint. The slot entry
 * (SccKabiEntry<n>) has stored the unit's callee-saved registers and its rsp
 * in tcb->gprs and called the wrapper on the CPU's kernel stack, so the
 * collector never runs on, or writes below, the unit's stack. The wrapper
 * collects, then calls the routine.
 *
 * And at each call of scc_rt_grow (slot 10, from scc_rt_morestack): the
 * slot's table word is SccGcVerifyGrowEntry, which stores the registers as
 * the slot entries do, collects on the kernel stack (SccGcVerifyGrow), and
 * jumps to SccRtGrow. The thread is stopped in morestack, called from a
 * function's grow stub: the walk starts at morestack's caller, the stub's
 * call entry (its return address and frame record, from morestack's own
 * record at the fp it passes), which lists the save words of the
 * function's parameters. A heap reference the stub saved and that entry
 * does not list is unmarked, and the conservative scan reports it as a
 * candidate in that frame (the stale-root bug of the root-map fix).
 *
 * And at breakpoints: GC_VERIFY_BP="off ..." (build.sh) names text offsets
 * of the unit (a function's symbol, its stack check). SccGcBpInstall plants
 * an int3 at each before the unit runs; when the unit reaches one, vector 3
 * (SccGcBpEntry, on IST 1, which SccGcBpInstall sets for vector 3 in place
 * of the exceptions' IST 5) collects for the thread running at that pc, from
 * the trap frame's registers (the trap case, so the frameless entry at a
 * symbol is walked as the reader walks it), then restores the byte and
 * resumes there. Each site fires once.
 *
 * The marks and the record of bases are side bitmaps over this CPU's heap
 * slab (one bit per word), allocated at the first call, not the header's gc
 * bits, so no object word changes. Lines start "gcverify: ". Single thread:
 * the unit's thread is the only one that allocates (the raw runtime has one
 * thread today).
 */
#ifndef KRAKEN_EFI_GCMARK_X64_H_
#define KRAKEN_EFI_GCMARK_X64_H_

#if KRAKEN_GC_VERIFY
#include <stdint.h>  // clang's own header

#include "runtime_x64.h"  // KRAKEN_SCC_ABI

// The routine targets of slots 0 and 2 (gSccKabiTarget, runtime_x64.cc):
// verify, then run scc_rt_alloc or scc_rt_print.
KRAKEN_SCC_ABI uint64_t SccGcVerifyAlloc(uint64_t h, uint64_t k, uint64_t u);
KRAKEN_SCC_ABI void SccGcVerifyPrint(const uint8_t* p, uint64_t n);
// The table word of slot 10 (assembler, gcmark_x64.cc): collect at
// morestack's call of scc_rt_grow(fp, need), then run SccRtGrow.
extern "C" void SccGcVerifyGrowEntry();
// GC_VERIFY_BP (build.sh): plant the breakpoints at the unit's sites, and
// collect when the unit reaches one (gcmark_x64.cc). Before the unit runs.
extern "C" void SccGcBpInstall();
#endif

// GC_VERIFY_ALLTHREADS=1 (build.sh; gcmark_x64.cc, at the end): every unit thread's roots, not the
// collector's alone, so a release after a spawn is judged by a complete oracle (or refused).
#if defined(KRAKEN_GC_VERIFY_ALLTHREADS) && KRAKEN_GC_VERIFY_ALLTHREADS
struct Collection;  // gcmark_x64.cc
struct SccTcb;      // runtime_x64.h
void SccGcPeerRoots(Collection* c, const SccTcb* self, bool kernel_caller);
void SccGcKAllocNote();
#define KRAKEN_GC_PEER_ROOTS(c, t, k) SccGcPeerRoots(c, t, k);
#define KRAKEN_GC_KALLOC_SEEN() SccGcKAllocNote();
#else
#define KRAKEN_GC_PEER_ROOTS(c, t, k)
#define KRAKEN_GC_KALLOC_SEEN()
#endif

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
/* With DOMAINS the oracle classifies a scanned object's trace words before it follows any, in its own
   code (not the marker's): a word in record space is a domain-pointer pair's name, its target the next
   trace word, followed only if the name is not dead_at_start. The start is the published heal set's
   cycle-start in the marker's image (the set whose colour is the phase colour, read once per
   collection under GcLock: the leaf's for that colour), else DomCycleStarts(). A dom unit's frame
   pairs are read by every walk that marks for the oracle (below); a frame whose pairs a walk cannot
   read refuses it (an ERROR: the collection is incomplete, no release). A name that is the object's
   last trace word is a Fail (no scc-dom layout makes one). A null pair (name 0) is skipped as any 0
   word, and its target word is then read as a plain trace word (an over-mark if nonzero,
   conservative). gcmark_x64.cc, at the end. */
struct Collection;
uint64_t SccGcDomPair(Collection* c, uint64_t b, uint64_t j, uint64_t trace, uint64_t t0);
void SccGcDomReport();
void SccGcDomStartNow();
#define KRAKEN_GC_DOM_PAIR(c, b, j, trace, t0) \
  if (const uint64_t dom_k_ = SccGcDomPair(c, b, j, trace, t0); dom_k_ != 0) { j += dom_k_ - 1; continue; }
#define KRAKEN_GC_DOM_REPORT() SccGcDomReport();
#define KRAKEN_GC_DOM_START() SccGcDomStartNow();
#if defined(KRAKEN_DOM_CYCLE_NEG) && KRAKEN_DOM_CYCLE_NEG
/* DOM_CYCLE_NEG (a test build, the marker's image): the oracle also drives a domain cycle around each
   collection, a second driver. overlap (1): domain_x64.cc's one-driver check is compiled out, so the
   cycles overlap; drive (2): the check stays, and the first collection inside a marker
   generation must PANIC "a cycle begun while one is in progress". */
void DomCycleBegin();
void DomCycleEnd();
#define KRAKEN_GC_DOM_CYCLE_BEGIN() DomCycleBegin();
#define KRAKEN_GC_DOM_CYCLE_END() DomCycleEnd();
#else
#define KRAKEN_GC_DOM_CYCLE_BEGIN()
#define KRAKEN_GC_DOM_CYCLE_END()
#endif
#else
#define KRAKEN_GC_DOM_CYCLE_BEGIN()
#define KRAKEN_GC_DOM_CYCLE_END()
#define KRAKEN_GC_DOM_PAIR(c, b, j, trace, t0)
#define KRAKEN_GC_DOM_REPORT()
#define KRAKEN_GC_DOM_START()
#endif

/* The collector's own walk and the all-thread oracle's peer walk (gcmark_x64.cc Collect, AtWalk):
   how they begin, and what they do at a frame's event. With DOMAINS each reads the frame's pair
   records itself (gcroots_x64.h, frame pairs), with its own copy of the classification
   (SccGcDomFramePairs, gcmark_x64.cc, at the end): the name's dead test before the target is read;
   a name in record space that is no record's, or a followed target that is no recorded base, is a
   Fail; a pair the walk cannot read refuses the walk, which then ends (no root of that frame is
   read). Without DOMAINS the walks are unchanged. */
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
struct SccGcRootIter;
int SccGcDomFramePairs(Collection* c, SccGcRootIter* it);
#define KRAKEN_GC_ROOTS_BEGIN(it, t, regs) SccGcRootsBeginPairs(it, t, regs)
#define KRAKEN_GC_FRAME_EVENT(r, c, it) \
  if (r == kSccGcRootsFrame) { if ((r = SccGcDomFramePairs(c, it)) < 0) break; continue; }
#else
#define KRAKEN_GC_ROOTS_BEGIN(it, t, regs) SccGcRootsBegin(it, t, regs)
#define KRAKEN_GC_FRAME_EVENT(r, c, it) if (r == kSccGcRootsFrame) continue;
#endif
/* GC_VERIFY_DOM_NEG=fp_skip_dead (1; a test build, the marker's image): the oracle's pair rule (AtDomPair,
   gcmark_x64.cc: frame pairs, a never-run thread's pairs and a yield's result pairs) counts a dead unscoped
   pair dead as before, then follows it as a live one, so the oracle reaches what the marker rightly leaves and
   the audit must PANIC. */
#if defined(KRAKEN_GC_VERIFY_DOM_NEG) && KRAKEN_GC_VERIFY_DOM_NEG == 1
#define KRAKEN_GC_VERIFY_DOM_NEG1_RETURN
#define KRAKEN_GC_VERIFY_DOM_NEG1_IF_SCOPED if (scoped)
#else
#define KRAKEN_GC_VERIFY_DOM_NEG1_RETURN return;
#define KRAKEN_GC_VERIFY_DOM_NEG1_IF_SCOPED
#endif
/* The all-thread oracle's never-run threads and yield results (gcmark_x64.cc SccGcPeerRoots), each hook on
   an existing line. With DOMAINS a never-run unit thread is walked strictly from its saved registers (its
   entry at rip; frame pairs by SccGcDomFramePairs), a yielded thread's result pairs, listed by the call entry
   at its return address, are classified strictly by the same rule (SccGcAtResults), and only the result words
   no such pair names stay conservative (SccGcAtConsDom). Without DOMAINS the six spawn words and the three
   results are conservative words. */
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
struct SccTcb;
void SccGcAtResults(Collection* c, const SccTcb* t);
bool SccGcAtConsDom(const SccTcb* t);
#define KRAKEN_GC_AT_RESULTS(c, t) SccGcAtResults(c, t);
#define KRAKEN_GC_AT_CONS(t) \
  if (SccGcAtConsDom(t)) continue;
#if !defined(KRAKEN_GC_ALLTHREADS_NEG) || KRAKEN_GC_ALLTHREADS_NEG != 1
#define KRAKEN_GC_AT_FULL(c, t, regs, n) \
  ++n.walked;                            \
  SccGcRegsFromTcb(t, &regs);            \
  AtWalk(c, t, &regs);
#else
#define KRAKEN_GC_AT_FULL(c, t, regs, n) ++n.walked;
#endif
#else
#define KRAKEN_GC_AT_RESULTS(c, t)
#define KRAKEN_GC_AT_CONS(t)
#define KRAKEN_GC_AT_FULL(c, t, regs, n) ++n.cons;
#endif
/* With DOMAINS a domain handle (domain_x64.h, DomIsHandleWord) is a trace word: colour1 wants exactly one colour bit
   on it, as on a heap reference, and counts it in the heap bucket ("gcverify: colour1 FAIL: a domain handle
   without exactly one colour bit: " otherwise); a root or trace word that is one is then done (a name edge, no
   object). gcmark_x64.cc, at the end. */
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
bool SccGcHandleWord(uint64_t w);
#define KRAKEN_GC_HANDLE_ROOT(w) if (SccGcHandleWord(w)) continue;
#define KRAKEN_GC_HANDLE_OR(w) || SccGcHandleWord(w)
#define KRAKEN_GC_HANDLE_FAIL_TEXT(w) \
  SccGcHandleWord(w) ? "gcverify: colour1 FAIL: a domain handle without exactly one colour bit: " :
#else
#define KRAKEN_GC_HANDLE_ROOT(w)
#define KRAKEN_GC_HANDLE_OR(w)
#define KRAKEN_GC_HANDLE_FAIL_TEXT(w)
#endif

#endif  // KRAKEN_EFI_GCMARK_X64_H_
