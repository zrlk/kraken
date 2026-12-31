/*
 * Kraken EFI stub, x86-64: the marker's tracing (the marker's test image
 * only, GC_MARKER_TEST=2; nothing here is built in any other image).
 * Untrusted, test-image code. Built on marker_x64.h (MarkBit, MarkTest),
 * which owns the bitmap and the live bytes.
 *
 * An object is named by its BASE b (scc_rt_alloc's result, the first scalar
 * word). Its header is the word at b - 8 (scc's object layout; the constants
 * are gcmark_x64.cc's and runtime_x64.cc's): tag 3
 * bits (all ones), kind 2, gc 3, n 14 (bits 8..21), m 14 (22..35), len 28
 * (36..63). The object has len elements of m trace words and n scalar words
 * each: its trace words are the len*m words BELOW the header, word j at
 * b - 16 - 8j (j = 0 .. len*m - 1), and it spans [lo, hi) with
 * lo = b - 8 - 8*len*m and hi = b + 8*len*n (gcmark_x64.cc Scan).
 *
 * MarkObject(v) takes a reference as a root or a trace word holds it. It
 * takes BASES only: an interior address (a routine's slice argument) has no
 * header at v - 8 and is refused (refused_header); callers skip and count
 * those (the root walk's kSccGcRootRoutineArg), so the refused counts stay
 * a signal.
 * Any context: it pushes under an IRQ spinlock, so MarkCheckpoint (masked
 * interrupts) may call it.
 * - the colour (bits 46:44, windows_x64.h kColourMask) is stripped from a
 *   lower-half word first;
 * - 0 and the niches (below 256: a niche slot is at most 6, a niche arm's
 *   index is below 256; gcmark IsHeader's comment) are skipped (kTraceSkip);
 * - a word outside S's mapped part is not the heap's (a TCB, the start
 *   block, a device object or the device-memory pool, all pinned and never
 *   collected; gcmark RuntimeBlock/InDevMem): counted, not traced
 *   (kTraceNotHeap). It is NOT an error here: telling a pinned block from a
 *   wild word is the GC_VERIFY oracle's job;
 * - inside S, REFUSED and counted (kTraceRefused), never traced: a word not
 *   8-aligned, a base below S + 8, a word at b - 8 that is not a header
 *   (low 3 bits 111 and >= 2^8), an object whose [lo, hi) leaves S or whose
 *   len*m would wrap below S's base, and whatever MarkBit refuses
 *   (header region holding no objects);
 * - otherwise MarkBit(b - 8, lo, hi): the one caller that wins (kMarkNew)
 *   queues b (kTraceQueued); a loser does nothing (kTraceOld).
 * Only the winner reads b's trace words, and only in MarkDrain.
 *
 * The queue: ONE work queue for all CPUs, kMarkQueueEntries
 * bases under one IRQ spinlock (SpinAcquireIrq32). A push that finds it full
 * sets the overflow flag instead (the object stays marked, unscanned), and
 * MarkDrain then rescans every marked object (MarkTest over S's words) until
 * no push was lost, as gcmark's Drain does. Pushers: any CPU (roots at
 * MarkCheckpoint; buffer flushes at MarkRound). Drainer: one thread
 * at a time (gDrainOwner, a try-lock): a second MarkDrain returns at once.
 *
 * MarkDrain: THREAD CONTEXT WITH INTERRUPTS ENABLED ONLY (it scans without
 * bound and may rescan all of S); never from MarkCheckpoint or any masked
 * path. A false return means another drainer runs: the caller retries later
 * or relies on that drainer; the termination round owns the final drain.
 * MarkDrain returns true when it saw, under the queue lock, the queue empty
 * and no overflow. That is NOT termination of the mark: a later root or a
 * mutator's buffer may still push. Termination is the second handshake's
 * (rounds in which every CPU's buffer is flushed and the pushed/drained
 * counts are equal at a round's start and end).
 *
 * Named, NOT built (the per-CPU form that replaces the one queue): per-CPU
 * Chase-Lev deques of bases (DOMAINS images, refused today with
 * GC_MARKER_TEST=2: of whole packets), owner push/pop at the bottom,
 * thieves steal at the top:
 *   void MarkQueuePushOn(uint32_t cpu, uint64_t b);     // owner only
 *   uint64_t MarkQueuePopOn(uint32_t cpu);              // owner only, 0 = empty
 *   uint64_t MarkQueueSteal(uint32_t thief, uint32_t victim);  // 0 = empty or lost race
 * with the same overflow fallback per deque. MarkObject/MarkDrain keep
 * their signatures.
 *
 * Reads while mutators run: a trace word is read with one plain aligned
 * 64-bit load (atomic on x86-64); under marking, a mutator's store is seen
 * either before or after, and the barrier (the heal, in its push mode, and
 * the mark buffers) covers the "after" case. Without the barrier on, this
 * is correct only over stopped threads (rows on raw test units).
 * A queued target's header is published before its reference (scc_rt_alloc
 * writes it before returning; x86 TSO keeps the order).
 */
#ifndef KRAKEN_EFI_MARKTRACE_X64_H_
#define KRAKEN_EFI_MARKTRACE_X64_H_

#include <stdint.h>  // clang's own header

#ifndef KRAKEN_MARK_QUEUE_ENTRIES
#define KRAKEN_MARK_QUEUE_ENTRIES 4096  // 32 KiB of bases; a host test sets it small
#endif
constexpr uint64_t kMarkQueueEntries = KRAKEN_MARK_QUEUE_ENTRIES;

enum TraceResult : uint8_t {
  kTraceSkip = 0,     // 0 or a niche
  kTraceNotHeap = 1,  // outside S: pinned runtime memory, not traced
  kTraceRefused = 2,  // inside S but not an object's base (counted)
  kTraceOld = 3,      // already marked
  kTraceQueued = 4,   // this call marked it and queued it (or overflowed)
  kTraceLate = 5,     // this call marked it after the cycle's term: not queued (counted late_marked)
  kTraceUnmarked = 6, // MarkPeek and MarkPeekQuiet only: an object's base, not marked
};

// A root or trace word v (any CPU; interrupts as the caller has them).
TraceResult MarkObject(uint64_t v);
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
// MarkObject charging to rec (a record's name word; 0: none, which makes the generation's charges
// INEXACT, marker_dom_x64.h): when this call marks v's object and queues it before the term, the
// object's size goes to rec and its entry carries rec (its scan charges its ordinary edges to rec).
// MarkObject(v) is MarkObjectUnder(v, 0).
TraceResult MarkObjectUnder(uint64_t v, uint64_t rec);
#endif
// Thread context, interrupts enabled only. Scans queued objects until the
// queue is empty with no overflow (true), or returns false at once if another
// thread is draining (retry, or rely on it).
bool MarkDrain();
// MarkObject's tests without marking: kTraceOld (marked), kTraceUnmarked, or
// MarkObject's refusals (each counted as there).
TraceResult MarkPeek(uint64_t v);
// MarkPeek's tests and results with no counter moved: for a word that need not be a
// reference at all (reclaim_x64.cc's never-run children), whose refusals must move no
// word of the reclaim gate.
TraceResult MarkPeekQuiet(uint64_t v);
// A base whose bit another writer set (the heal's log): queued without
// MarkBit, counted as a push (false: the cycle is closed).
bool MarkEnqueueMarked(uint64_t b);
// The termination test, under the queue's lock: true,
// and the cycle closed before the unlock, when no frontier is open, the queue
// is empty with no overflow, and queued + heal_pushes == s. Every later push
// sees the cycle closed and is dropped (kTraceLate).
bool MarkTryTerminate(uint64_t s, uint64_t heal_pushes, bool frontiers_open);
// MarkFlip: PANICs unless the queue is empty with no overflow; reopens it.
void MarkQueueOpen();

struct TraceCounts {
  uint64_t skipped, not_heap, refused_align, refused_header, refused_extent, refused_mark;
  uint64_t queued, old, overflows, rescans, scanned, trace_words;
  uint64_t late_marked;
  uint64_t overflow_unrepaired;  // lost pushes a term closed over without their Rescan (marktrace_x64.cc)
};
TraceCounts TraceCountsOf();
#if defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK  // a heal push's object a (its bit already set by the heal): charged and queued
bool MarkAdoptHealed(uint64_t a);  // for its scan, never re-marked. False if a is no object's base in S, or its bit is clear
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
bool MarkAdoptHealedUnder(uint64_t a, uint64_t rec);  // the same, a's size charged to rec (the log entry's record; 0: none)
#endif
#endif

#endif  // KRAKEN_EFI_MARKTRACE_X64_H_
