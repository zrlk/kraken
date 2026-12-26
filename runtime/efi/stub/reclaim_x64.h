/*
 * Kraken EFI stub, x86-64: the marker's dead groups, released (the first
 * reclaim; GC_RECLAIM_TEST=1, the marker's test image only, with
 * GC_VERIFY). Untrusted, test-image code; the release itself is the landed
 * HeapReclaimGroup (runtime_x64.h), unchanged.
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
 *   the trace's refusals (alignment, header, extent, mark), its overflows and
 *   late marks, MarkBit's refusals and unmarked charges, and the root walk's
 *   routine args, refused vectors, walks and registers, late roots and lost
 *   claims; or if a frontier is open. A block is dead if its live bytes are
 *   0; a run if the live bytes of its head and every following kRegRunTail
 *   group sum to 0.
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

#endif  // KRAKEN_EFI_RECLAIM_X64_H_
