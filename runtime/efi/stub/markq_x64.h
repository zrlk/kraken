/*
 * Kraken EFI stub, x86-64: the marker's work queues. Untrusted, marker
 * images only (KRAKEN_MARKER): per-CPU statistics, a chunk pool, per-CPU
 * deques with stealing, per-CPU mark buffers for masked producers, slice
 * tasks for large arrays, and a backstop bitmap for when no memory is left.
 *
 * Tasks. A task is one object to scan, or one slice of a large array:
 *   w0 = b | kind   b the object's base (8-aligned: bits 2:0 free);
 *                   kind 0 an object, 1 a slice
 *   w1 = start      a slice's first trace-word index, a multiple of the
 *                   object's step L = m * max(1, kMarkSliceWords / m)
 *                   (m its trace words per element; whole elements, so a
 *                   DOMAINS pair is never cut); 0 for an object
 *   rec             DOMAINS: the record its ordinary edges charge to
 *
 * Who pushes where:
 *   masked producers (roots at MarkCheckpoint, grey births)  -> MarkBufAppend
 *   the flipper and the workers (thread context)             -> MarkDequePush
 *   a full deque spills a chunk                              -> MarkPoolFullPush
 *   no chunk and no frame (the pool cannot grow)             -> MarkBackstop
 *
 * Only a CPU's own code writes its deque bottom, its buffer, its stats
 * line and its closed/late words; every such write is masked or on the
 * CPU's own worker. Sums across CPUs are read with one load per word.
 *
 * Premise: no thread moves between CPUs (thread_x64.cc's "any future
 * migration or steal site" rule). A thread-context update reads
 * ThisCpuIndex() and then writes that CPU's word with one unlocked
 * instruction (MarkAddLocal64), which is correct only while the thread
 * cannot resume on another CPU between the two. A migration site must
 * mask around such updates or make them LOCK'd.
 */
#ifndef KRAKEN_EFI_MARKQ_X64_H_
#define KRAKEN_EFI_MARKQ_X64_H_

#include <stdint.h>  // clang's own header

constexpr uint64_t kMarkTaskObject = 0, kMarkTaskSlice = 1, kMarkTaskKindMask = 7;
constexpr uint64_t kMarkRing = 4096;        // tasks per CPU deque (a power of two)
constexpr uint64_t kMarkChunkTasks = 4096;  // tasks per pool chunk (2048 with DOMAINS: same 64 KiB)
constexpr uint64_t kMarkChunkBytes = uint64_t{64} << 10;
constexpr uint64_t kMarkReserveChunks = 2;  // per CPU, in side-map slot kSmMarkQ
constexpr uint64_t kMarkBufTasks = 1024;    // a mark buffer
constexpr uint64_t kMarkBufSpares = 4;      // per CPU
constexpr uint64_t kMarkSliceWords = 512;   // trace words per slice task

struct MarkTask {
  uint64_t w0, w1;
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  uint64_t rec, pad;
#endif
};

/* ---- per-CPU statistics, summed on read ------------------------------- */
// One line set per CPU; only that CPU increments its words (MarkAddLocal64:
// one unlocked ADD, atomic against interrupts on the same CPU).
enum MarkStat : uint32_t {
  kMsSkipped, kMsNotHeap, kMsRefAlign, kMsRefHeader, kMsRefExtent, kMsRefMark,
  kMsQueued, kMsOld, kMsScanned, kMsTraceWords,
  kMsLateMarked, kMsYoung, kMsYoungBytes,
  // the pool's, the deques' and the buffers' counts
  kMsSteals, kMsStealFails, kMsSpills, kMsRefills, kMsSlices, kMsDone,
  kMsBackstopObjs, kMsBackstopGroups, kMsBufFlushes, kMsBufBackstop,
  kMsTasks,  // tasks made (pushed, or a group's repair); kMsDone counts them finished
  kMsMaxTaskWords,  // a maximum (MarkStatMax / MarkStatMaxOf), not a sum
  kMsCount
};
// *p += n, one unlocked ADD: an interrupt on this CPU comes before or after
// it, never inside; not atomic against another CPU's write, so p is a word
// only this CPU writes (and see the premise above).
static inline void MarkAddLocal64(uint64_t* p, uint64_t n) {
  __asm__ volatile("addq %1, %0" : "+m"(*p) : "r"(n) : "memory");
}
void MarkStatAdd(MarkStat s, uint64_t n);  // this CPU
uint64_t MarkStatSum(MarkStat s);          // every started CPU, one load each
void MarkStatMax(MarkStat s, uint64_t v);  // this CPU's word := max(word, v), Cas64 on its own line
uint64_t MarkStatMaxOf(MarkStat s);        // the maximum over started CPUs
uint64_t MarkStatOn(uint32_t c, MarkStat s);  // CPU c's word, one load

/* ---- the chunk pool (markq_pool_x64.cc) ------------------------------- */
struct MarkChunk {
  MarkChunk* next;
  uint64_t n;  // tasks held
  MarkTask t[(kMarkChunkBytes - 16) / sizeof(MarkTask)];
};
void MarkPoolSetup();                    // once, after SideMapInit: the reserve onto the empty list
MarkChunk* MarkPoolTakeEmpty();          // an empty chunk: the list, else a FrameAlloc frame carved; nullptr if neither
void MarkPoolPutEmpty(MarkChunk* c);
void MarkPoolFullPush(MarkChunk* c);     // Cas128 {ptr, tag}
MarkChunk* MarkPoolFullPop();            // nullptr if empty
bool MarkPoolFullEmpty();
void MarkPoolCycleEnd(uint64_t gen);     // at the term: grown frames returned (FrameFreeChecked), the pool line printed

/* ---- deques, workers, steal, termination and the close (markq_x64.cc) - */
enum MarkPush : uint32_t {
  kMarkPushed,        // in this CPU's deque (or spilled with its oldest tasks to the pool)
  kMarkPushLate,      // dropped: this CPU's close committed; the caller counts it late
  kMarkPushBackstop,  // no chunk: in the backstop bitmap, repaired before the term
};
uint64_t MarkqWorkPages(uint64_t s, uint32_t cpus);  // side-map slot kSmMarkQWork: rings and backstop words for S of s bytes
void MarkqInit();                        // once, after SideMapInit (KRAKEN_MARK_INIT): the slot, then the pool
MarkPush MarkDequePush(const MarkTask& t);  // this CPU, any context (masks itself); a masked push never grows the pool
void MarkDequeReserve();                 // thread context: an empty chunk ahead for a masked spill, if the ring is nearly full
bool MarkDequePop(MarkTask* t);          // this CPU
bool MarkDequeSteal(uint32_t victim, MarkTask* t);  // any worker
void MarkWorkersStart();                 // per CPU, beside ZeroersStartHere (KRAKEN_MARK_WORKERS_START)
void MarkWorkersWake();                  // every parked worker
void MarkqOpen(uint64_t gen);            // the flip: every ring and the full list empty (else PANIC); the close's generation
void MarkqScanOpen(uint64_t gen);        // from here the workers scan
void MarkqWorkHere();                    // the flipper works beside the workers until no task is outstanding
void MarkDrainHere();                    // the same, scanning whether or not the scan is open (a single step)
// The term test: no task outstanding, the full list empty, the count delta s = queued + heal_pushes
// unchanged, no frontier open; then the seal round. true = closed for gen.
bool MarkqTryTerminate(uint64_t gen, uint64_t s, uint64_t heal_pushes, bool frontiers_open);
void MarkqTermEnd(uint64_t gen);         // after the term: flags left counted (PANIC if any), spares back, the pool line
uint64_t MarkqFlagsLeft();               // flags found set at terms, summed (the reclaim gate's word 4)
void MarkBackstop(uint64_t b);           // LOCK OR into the object's bit, then its group's flag; counted
bool MarkBackstopClear();                // no flag set
uint64_t MarkLateSum();                  // pushes that found their CPU sealed, summed

/* ---- the backstop bitmaps --------------------------------------------- */
// grey: one bit per word of S (the object's header word); flag: one bit per
// heap group (kBlockBytes); with LOS, one bit per L slot, its own flag (L has
// no group flag). MarkBackstop on an L address sets the slot's bit; the repair
// clears a group's flag, then takes its grey words by XCHG and pushes, and
// takes L words the same way. "flags left set" (the reclaim gate's word 4)
// and MarkBackstopClear read the flags and the L words.

/* ---- mark buffers (masked producers) ---------------------------------- */
void MarkBufAppend(const MarkTask& t);   // masked, this CPU; late[c] if sealed; backstop if no spare
void MarkBufFlushHere();                 // the round's function on each CPU: filled buffers to its worker

/* ---- slices ----------------------------------------------------------- */
// Scan of a task: an object of T > L trace words (L its step, above) pushes
// {b, L} and scans [0, L); a slice {b, j} pushes {b, j + L} if j + L < T, then
// scans [j, min(j + L, T)). Counts: kMsScanned once per object (the kind-0
// task), kMsTraceWords per range, kMsSlices per slice pushed, kMsMaxTaskWords
// the largest range.
void MarkScanTask(const MarkTask& t);

// MARKQ_SELFTEST=5 (build.sh; the DOMAINS marker image): the slice drill's hooks (markq_slice_selftest_x64.cc),
// each a statement: the array held by the kernel roots, every slice's range and the pairs cut in it, and each
// generation's term. MARKQ_SELFTEST=3/4 (the same image): the close drills' roots and term
// (markq_close_selftest_x64.cc). Empty without the knob.
#if defined(KRAKEN_MARKQ_SELFTEST) && KRAKEN_MARKQ_SELFTEST == 5
void MarkqSliceTestRoots();
void MarkqSliceTestRange(uint64_t b, uint64_t j0, uint64_t j1, uint64_t trace, uint64_t split);
void MarkqSliceTestTerm(uint64_t gen);
#define KRAKEN_MARKQ_TEST_ROOTS() MarkqSliceTestRoots();
#define KRAKEN_MARKQ_SLICE_RANGE(b, j0, j1, trace, split) MarkqSliceTestRange(b, j0, j1, trace, split);
#define KRAKEN_MARKQ_TEST_TERM(gen) MarkqSliceTestTerm(gen);
#elif defined(KRAKEN_MARKQ_SELFTEST) && (KRAKEN_MARKQ_SELFTEST == 3 || KRAKEN_MARKQ_SELFTEST == 4)
void MarkqCloseTestRoots();
void MarkqCloseTestTerm(uint64_t gen);
#define KRAKEN_MARKQ_TEST_ROOTS() MarkqCloseTestRoots();
#define KRAKEN_MARKQ_SLICE_RANGE(b, j0, j1, trace, split)
#define KRAKEN_MARKQ_TEST_TERM(gen) MarkqCloseTestTerm(gen);
#else
#define KRAKEN_MARKQ_TEST_ROOTS()
#define KRAKEN_MARKQ_SLICE_RANGE(b, j0, j1, trace, split)
#define KRAKEN_MARKQ_TEST_TERM(gen)
#endif

// MARKQ_SELFTEST=2 (build.sh; a marker image): the steal drill's hold points (markq_steal_selftest_x64.cc), each
// a statement: the owner's pop right after its load of top, and a steal after it read the task, before its CAS.
// MarkqStealTestReset sets this CPU's bottom to its top (the drill's tasks are never run). Empty without the knob.
#if defined(KRAKEN_MARKQ_SELFTEST) && KRAKEN_MARKQ_SELFTEST == 2
void MarkqStealTestPopPoint();
void MarkqStealTestStealPoint();
void MarkqStealTestReset();
#define KRAKEN_MARKQ_DEQUE_POP_POINT() MarkqStealTestPopPoint();
#define KRAKEN_MARKQ_DEQUE_STEAL_POINT() MarkqStealTestStealPoint();
#else
#define KRAKEN_MARKQ_DEQUE_POP_POINT()
#define KRAKEN_MARKQ_DEQUE_STEAL_POINT()
#endif

// MARKQ_SELFTEST=3/4: the close drills' points in MarkqTryTerminate (markq_close_selftest_x64.cc): before the seal
// round, after it with its dirty count, after it when it aborts (the clean CPUs still sealed), and at the commit
// with the late sum; a CPU forced dirty in the seal round, and one task treated as finding its ring full.
// MarkqSealedHere: this CPU's seal is gen's (the caller masked). Empty (or false) without the knob.
#if defined(KRAKEN_MARKQ_SELFTEST) && (KRAKEN_MARKQ_SELFTEST == 3 || KRAKEN_MARKQ_SELFTEST == 4)
void MarkqCloseTestBeforeSeal(uint64_t gen);
void MarkqCloseTestRound(uint64_t gen, uint64_t dirty);
void MarkqCloseTestAfterSeal(uint64_t gen);
void MarkqCloseTestCommit(uint64_t gen, uint64_t late);
bool MarkqCloseTestForceDirty(uint64_t gen, uint32_t c);
bool MarkqCloseTestRingFull(const MarkTask& t);
bool MarkqSealedHere(uint64_t gen);
#define KRAKEN_MARKQ_CLOSE_BEFORE_SEAL(gen) MarkqCloseTestBeforeSeal(gen);
#define KRAKEN_MARKQ_CLOSE_ROUND(gen, dirty) MarkqCloseTestRound(gen, dirty);
#define KRAKEN_MARKQ_CLOSE_AFTER_SEAL(gen) MarkqCloseTestAfterSeal(gen);
#define KRAKEN_MARKQ_CLOSE_COMMIT(gen, late) MarkqCloseTestCommit(gen, late);
#define KRAKEN_MARKQ_SEAL_FORCED(gen, c) MarkqCloseTestForceDirty(gen, c)
#define KRAKEN_MARKQ_RING_FULL(t) MarkqCloseTestRingFull(t)
#else
#define KRAKEN_MARKQ_CLOSE_BEFORE_SEAL(gen)
#define KRAKEN_MARKQ_CLOSE_ROUND(gen, dirty)
#define KRAKEN_MARKQ_CLOSE_AFTER_SEAL(gen)
#define KRAKEN_MARKQ_CLOSE_COMMIT(gen, late)
#define KRAKEN_MARKQ_SEAL_FORCED(gen, c) false
#define KRAKEN_MARKQ_RING_FULL(t) false
#endif

#endif  // KRAKEN_EFI_MARKQ_X64_H_
