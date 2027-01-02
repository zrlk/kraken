/*
 * Kraken EFI stub, x86-64: the marker's dead groups, released. Two builds,
 * refused together (build.sh): GC_RECLAIM_TEST=1, the marker's test image
 * with GC_VERIFY, releases at the unit's next collection with the oracle
 * first; GC_RECLAIM=1, the product release, releases on the flipper with no
 * oracle (ReclaimRelease, below). Untrusted code; the release itself is the
 * landed HeapReclaimGroup (runtime_x64.h), unchanged.
 *
 * - ReclaimSnapshot(gen), in MarkFlip after round A and before PhaseFlip
 *   publishes gen: the candidates, every group whose first region is
 *   kRegAllocated (a retired block) or kRegRunHead (a run's head). Groups
 *   retired or taken after it are never candidates (allocate-black). Within
 *   a cycle nothing but this file frees a candidate (HeapReleaseGroup's other
 *   caller, the rollback, frees only groups its claimer holds), so a
 *   candidate keeps its state until released: no generation byte is needed.
 * - ReclaimMarkEnd(gen), right after MarkFlipDone(gen): the cycle gate, then
 *   the dead list. The gate refuses the whole cycle (nothing released) if any
 *   counter that means "a reference was not traced" moved since the snapshot:
 *   the trace's refusals (alignment, header, extent, mark), its overflows
 *   left unrepaired and late marks, MarkBit's refusals and unmarked charges,
 *   and the root walk's routine args, refused vectors, walks and registers
 *   and late roots; or if a frontier is open. A block is dead if its live
 *   bytes are 0; a run if the live bytes of its head and every following
 *   kRegRunTail group sum to 0.
 * - ReclaimAtCollection(marks, bases, lo), in the unit thread's next GC_VERIFY
 *   collection after its own mark (gcmark_x64.cc, the oracle before every release): if any
 *   object the oracle marked has its header in a listed group, PANIC before
 *   anything is released. Otherwise each listed group's recorded bases are
 *   cleared, then HeapReclaimGroup releases it and credits its charge. Cycle
 *   g's list is armed at the first snapshot of g + 2 or later, after
 *   MarkHealFlip's checks (no heal push after g's term; no append to g's set
 *   after the rollover froze it) and only if no gate word moved since its mark
 *   end; it is then consumed by the next collection, however many flips
 *   later (at most three lists pend; a mark end that finds three lists none).
 *   Listed groups are no later snapshot's
 *   candidates. Snapshot, dead list and consumption hold one lock with
 *   interrupts masked, so a release never overlaps a snapshot. "oracle vetoes
 *   0" in the report is constant: a veto PANICs. The only line during the run
 *   is the unit thread's "released the list" (its own CPU, between its
 *   collection's lines); the flipper prints nothing, since a line from another
 *   CPU interleaves with gcverify's (DisplayString has no line lock). Its
 *   events are counted in the end report.
 * - The oracle walks the collecting unit thread only (gcmark's single-thread
 *   premise): the oracle is complete for single-thread units only, so a list is not
 *   released once the unit has spawned (counted as a refused cycle, mask bit
 *   17). A candidate is read Allocated or RunHead by the snapshot, before h1c:
 *   every object in it predates every CPU's TAMS for its generation, so none is
 *   young in that cycle and a reachable one is traced and charged (white from
 *   the roots, or grey-pushed by MarkBirth under the clamp). MarkEnd asserts
 *   that no dead candidate reads young (MarkYoung).
 * - GC_RECLAIM=1: ReclaimRelease(), in MarkFlipDone right after the heal's
 *   TAMS and h1c (marker_roots_x64.cc), on the flipper, releases every list
 *   the snapshot armed, oldest first, so a block take of a released group in
 *   its release's generation finds that generation's TAMS armed and reads it
 *   young from its start. It takes the list under the lock, releases its
 *   groups outside it (each HeapReclaimGroup masked on this CPU only,
 *   interrupts on between groups), then clears the list under the lock.
 *   The list cannot change meanwhile: its only other writers, the snapshot
 *   and the mark end, run on the same flipper, and its groups stay off the
 *   candidates until it is cleared. Its group counts are stored after each
 *   group, so a unit end inside a list reports every group released so far.
 *   A release concurrent with other CPUs' takes is the heap's
 *   (heap_x64.cc: a search that a release overlapped runs again, and a
 *   refusal after the rescan cap is counted). No gDemand, no oracle, no
 *   bases (the oracle's table), and no line during the run; the end report
 *   adds the driver's line (lists and groups released, armed lists refused
 *   for pair coverage or a held victim) and the heap's rescan counts.
 *   - A DOMAINS image releases as any other: the marker reads a dom unit's
 *     frame pairs, and the closure-check lever's walk reads them too
 *     (reclaim_x64.cc, kPairsCovered; closure_check_x64.h).
 *   - Under MARKER_DOM_HOLD every armed list is refused and counted (a held
 *     victim's objects are never marked), where the test build PANICs.
 *   - A never-run child (a unit thread Runnable with kSavedFull) has its six
 *     spawn words as its roots (marker_roots_x64.cc GreySpawnArgs). One
 *     published after a cycle's last root walk is greyed by the next cycle's
 *     walk, not this one's, and moves no gate word; the oracle that GC_RECLAIM_TEST
 *     has to refuse after a spawn is absent here. So the mark end reads every
 *     never-run child's spawn words (before the lock, with no claim) and, if
 *     one names an object's base that is unmarked and not young, lists
 *     nothing for that cycle (a refused cycle, mask bit 18, counted on the
 *     driver's line as refused (unrun child)). The test peeks with
 *     MarkPeekQuiet: a spawn word may be any integer, and a non-base word is
 *     no reference, so it is ignored and moves no gate word. While the parent
 *     held each word until the publication, such an object is marked; the
 *     test is for when that does not hold. A child published after the read
 *     is the same case as a parent's own word after the walk.
 *     Reading with no claim is safe only because a thread slot is never
 *     reused or unmapped (MarkStoppedWalk relies on the same); slot reuse
 *     has to revisit this read.
 *     It guards two cases. For a pointer word, a marking gap (a root walk
 *     or barrier that missed it): the cycle lists nothing, and the next
 *     cycle marks the object. For a scalar word that equals such a base (the
 *     read is conservative, as GreySpawnArgs' is), the refusal is false but
 *     never unsafe, so a correct program may meet it and is not stopped.
 *     Each child refuses at most the cycle whose last root walk round came
 *     before its publication: MarkStoppedWalk, re-run each round, claims a
 *     Runnable kSavedFull thread (StoppedNow) and greys its spawn words, so
 *     the next cycle marks what they name. Only children published in that
 *     window, cycle after cycle, refuse cycle after cycle. Such a refusal
 *     is a refused cycle like a moved gate word's, and a waiter is served as
 *     after one.
 */
#ifndef KRAKEN_EFI_RECLAIM_X64_H_
#define KRAKEN_EFI_RECLAIM_X64_H_

#include <stdint.h>  // clang's own header

void ReclaimSnapshot(uint64_t gen);
void ReclaimMarkEnd(uint64_t gen);
void ReclaimAtCollection(const uint64_t* marks, uint64_t* bases, uint64_t lo);
void ReclaimReport();
// SccGcVerifyAt (gcmark_x64.cc), on a call GC_VERIFY_EVERY skips: true while an armed list waits, so the
// unit's next call collects (the oracle, then the release) at any flip rate; it counts that collection.
bool ReclaimDemand();
// GC_RECLAIM=1: MarkFlipDone, on the flipper, after the heal's TAMS and h1c: every armed list released (above).
void ReclaimRelease();

// UnrunWords' count of one never-run unit thread's words (reclaim_x64.cc). With DOMAINS: the words its entry
// declares (mark_x64.h, MarkTcbWords), a dead pair's target skipped as the marker's walk skips it
// (ReclaimUnrunTcb, at the end of reclaim_x64.cc); without: its six argument words.
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
struct SccTcb;
uint64_t ReclaimUnrunTcb(const SccTcb* t, const uint64_t (&w)[6]);
#define KRAKEN_RECLAIM_UNRUN_COUNT(t, w, k) k += ReclaimUnrunTcb(t, w);
#else
#define KRAKEN_RECLAIM_UNRUN_COUNT(t, w, k) for (uint64_t v : w) k += UnrunOld(v) ? 1 : 0;
#endif

#endif  // KRAKEN_EFI_RECLAIM_X64_H_
