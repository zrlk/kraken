/*
 * Kraken EFI stub, x86-64: the marker's interface to the phase layer (the
 * marker's test image only: GC_MARKER_TEST=2; nothing here is built in any
 * other image). Four calls, the only places where the phase layer
 * (phase_x64.cc, thread_x64.cc) reaches the marker, so that the marker
 * itself does not depend on the drive policy (`always` or in-cycle).
 * Untrusted, test-image code.
 *
 * The calls, in a generation's order:
 *
 * 1. MarkFlip(gen): PhaseFlip, before gen is stored: clears the mark bitmap
 *    and the live bytes (MarkBitmapClear), then publishes marking on. Thread
 *    context, one flipper at a time (PhaseFlip's own rule).
 * 2. MarkCheckpoint(c, t): EXACTLY ONCE per thread per generation, and ONLY
 *    with t stopped at a safe point: a drive stop, a yield, a park, or a
 *    dispatch-time flip of a thread that was saved at a safe point. Never
 *    for a thread saved in the middle of a block. Interrupts masked, on c.
 *    It marks t's roots (gcroots_x64.h, the stopped thread's walk).
 *    A second caller covers stopped threads that may never run again in this
 *    generation (parked before MarkFlip and never resumed; a lazy queued
 *    thread never dispatched without the eager walk): they flip only at
 *    resume or dispatch (phase_x64.h), so without it the pending set never
 *    empties. MarkFlipDone's collector-side walk makes call 2 for each such
 *    thread, which is at a safe point already, in thread context, NOT on t's
 *    CPU with interrupts masked; the once-per-generation rule holds across
 *    both callers (the thread's flip word decides who makes it).
 * 3. MarkFlipDone(gen): when PhaseFlip returns. Every CPU has acknowledged
 *    gen; threads that are still unflipped (queued, lazy, or parked) have
 *    NOT been checkpointed yet and stay PENDING roots (phase_x64.h: "a
 *    collector must still treat those as unflipped until then"). It then
 *    walks the stopped ones (call 2's second caller, above).
 * 4. MarkRound(c): the second handshake's drain on c inside CpuRound: c's
 *    mark buffer is flushed into the marker's queue (the round compares c's
 *    pushed and drained counts at its start and end).
 * Allocation colour (marker_colour_x64.cc):
 * MarkFlip runs round A (every CPU's lim := cur, the clamp) before gen is
 * published; Place colours each object by its entry reads (grey from the
 * publish to MarkFlipDone: pushed after its header, interrupts masked to the
 * push; black after: TAMS recorded, clamp cleared, never pushed). MarkFlipDone
 * owns termination: rounds of MarkRound until no push crossed a whole round
 * (Z-1), decided under the queue's lock; then every joined CPU has its TAMS.
 * Two more reach the marker from the phase layer: MarkScanWait(t, ...), in
 * PhaseDispatch before it reads t's generation for its checks, waits while
 * the collector-side walk (call 2's second caller) holds t's claim
 * (marker_roots_x64.h, B); MarkReport, in PhaseReport, prints the marker's
 * line.
 *
 * The policy difference is only WHEN call 2 happens:
 * - `always`: every switch-out is at a safe point and there is no residue
 *   (phase_x64.h), so every thread gets call 2 at its first switch-out or
 *   dispatch after call 1.
 * - in-cycle: a thread switched out mid-block (residue) gets call 2 only at
 *   its next stop. Until then it is a pending root.
 * The quiescent point the oracle (GC_VERIFY's set) compares against is
 * therefore defined for both policies as: after MarkFlipDone, once the
 * pending set is EMPTY (every thread has had call 2) and every CPU's mark
 * buffer and the trace queue are drained. A comparison made earlier, with
 * residue threads still pending, is wrong under in-cycle.
 */
#ifndef KRAKEN_EFI_MARK_X64_H_
#define KRAKEN_EFI_MARK_X64_H_

#include <stdint.h>  // clang's own header

struct Cpu;     // x64.h
struct SccTcb;  // runtime_x64.h

#if defined(KRAKEN_GC_MARKER_TEST) && KRAKEN_GC_MARKER_TEST == 2
void MarkFlip(uint64_t gen);
void MarkCheckpoint(Cpu& c, SccTcb* t);
void MarkFlipDone(uint64_t gen);
void MarkRound(Cpu& c);
void MarkScanWait(const SccTcb* t, bool pending, uint64_t seen, uint64_t gen);
void MarkReport();
#define KRAKEN_MARK_FLIP(gen) MarkFlip(gen);
#define KRAKEN_MARK_CHECKPOINT(c, t) MarkCheckpoint(c, t);
#define KRAKEN_MARK_FLIP_DONE(gen) MarkFlipDone(gen);
#define KRAKEN_MARK_ROUND(c) MarkRound(c);
#define KRAKEN_MARK_SCAN_WAIT(t, pending, seen, gen) MarkScanWait(t, pending, seen, gen);
#define KRAKEN_MARK_REPORT() MarkReport();

struct MarkTams {
  uint64_t tams, tams_block, tams_gen;  // c's cursor and block at its record, and the generation
};
struct MarkColourCounts {
  uint64_t clamps, tolerated, grey_pushes, tams_place, tams_round, round_calls, young_groups, max_grey_masked_ticks;
};
void MarkColourInit();                // MarkBitmapInit: the young-group stamps
void MarkColourClamp(uint64_t gen);   // MarkFlip: gMarkClamp := gen, then round A
void MarkColourDone(uint64_t gen);    // MarkFlipDone's first statement: gMarkDone := gen (`h1c`)
void MarkColourRound();               // one termination round (CpuRound of MarkRound's handler)
bool MarkYoung(uint64_t hdr);         // the untrusted young test (O-e mirror)
uint64_t MarkCycleGen();              // gMarkClamp: the cycle's generation from MarkFlip on
bool MarkTamsAll(uint64_t gen);       // every joined CPU has its TAMS for gen
MarkTams MarkTamsOf(uint32_t cpu);
MarkColourCounts MarkColourCountsOf();
// The open-frontier count (termination needs it 0): 0 until frontiers exist.
extern uint64_t gMarkOpenFrontiers;
// The marker's wiring to the heal's mark mode (KRAKEN_HEAL_MARK, =2+COLOURS=1; marker_heal_x64.cc):
// each hook is a statement (its own semicolon) or empty without the heal's mark mode.
#if defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK
enum TraceResult : uint8_t;  // marktrace_x64.h
struct SccGcThreadRegs;      // gctab_x64.h
uint64_t MarkHealColourOf(uint64_t gen);  // generation gen's marking colour: bit 44 + gen mod 3
void MarkHealInit();                      // MarkBitmapInit: the drained-grey bitmap
void MarkHealFlip(uint64_t gen);          // MarkFlip: the term check, the rollover, the bind, PhasePublish
void MarkHealTams(uint64_t gen);          // MarkFlipDone at h1c: HealMarkTams(gen + 1)
void MarkHealDrain();                     // each termination round: the set's logs and grey bits
void MarkHealTerm(uint64_t gen);          // at the term: the heal's push total kept, the census
void MarkHealField(uint64_t* p, uint64_t v, TraceResult r);           // Scan: (a), the field CAS
void MarkHealRoot(SccTcb* t, const SccGcThreadRegs& r, uint64_t* where);  // a walked root: (b)
void MarkHealTcb(SccTcb* t);              // a never-run thread's spawn words, a yield's results: (b)
int MarkHealYoung(uint64_t hdr);          // the heal's young test: 1, 0, or -1 before the first rollover
void MarkHealReport();
void MarkHealStaleCheck(uint64_t v);  // (b) at the walk: a root with neither colour(g) nor colour(g - 1)
void MarkHealStaleTcb(SccTcb* t);     // the same, for MarkHealTcb's words
void MarkHealSrcmap(SccTcb* t, const SccGcThreadRegs& r);  // a walked thread's register source map
void MarkHealReportStale();          // the heal line's stale roots and source maps checked
void HealMarkPlace();  // heal_mark_x64.h
#define KRAKEN_MARK_HEAL_PLACE() HealMarkPlace();
#define KRAKEN_MARK_HEAL_LOG_DRAIN() MarkHealDrain();
#define KRAKEN_MARK_HEAL_INIT() MarkHealInit();
#define KRAKEN_MARK_HEAL_FLIP(gen) MarkHealFlip(gen);
#define KRAKEN_MARK_HEAL_TAMS(gen) MarkHealTams(gen);
#define KRAKEN_MARK_HEAL_TERM(gen) MarkHealTerm(gen);
#define KRAKEN_MARK_HEAL_FIELD(p, v, r) MarkHealField(p, v, r);
#define KRAKEN_MARK_HEAL_ROOT(t, regs, where) MarkHealRoot(t, regs, where);
#define KRAKEN_MARK_HEAL_TCB(t) MarkHealTcb(t);
#define KRAKEN_MARK_HEAL_YOUNG(hdr) { const int heal_young = MarkHealYoung(hdr); if (heal_young >= 0) return heal_young != 0; }
#define KRAKEN_MARK_HEAL_REPORT() MarkHealReport();
#define KRAKEN_MARK_BITS_GUARD gMarkLive  // MarkBitmapInit's twice-guard: gMarkBits is the heal's, bound later
#define KRAKEN_MARK_HEAL_SRCMAP(t, regs) MarkHealSrcmap(t, regs);
#else
#define KRAKEN_MARK_HEAL_PLACE()
#define KRAKEN_MARK_HEAL_LOG_DRAIN()
#define KRAKEN_MARK_HEAL_INIT()
#define KRAKEN_MARK_HEAL_FLIP(gen)
#define KRAKEN_MARK_HEAL_TAMS(gen)
#define KRAKEN_MARK_HEAL_TERM(gen)
#define KRAKEN_MARK_HEAL_FIELD(p, v, r)
#define KRAKEN_MARK_HEAL_ROOT(t, regs, where)
#define KRAKEN_MARK_HEAL_TCB(t)
#define KRAKEN_MARK_HEAL_YOUNG(hdr)
#define KRAKEN_MARK_HEAL_REPORT()
#define KRAKEN_MARK_BITS_GUARD gMarkBits
#define KRAKEN_MARK_HEAL_SRCMAP(t, regs)
#endif
#else
// Empty outside the marker's test image, so every other image is unchanged
// and every hook sits on an existing line (no __LINE__ of a PANIC moves).
#define KRAKEN_MARK_FLIP(gen)
#define KRAKEN_MARK_CHECKPOINT(c, t)
#define KRAKEN_MARK_FLIP_DONE(gen)
#define KRAKEN_MARK_ROUND(c)
#define KRAKEN_MARK_SCAN_WAIT(t, pending, seen, gen)
#define KRAKEN_MARK_REPORT()
#define KRAKEN_MARK_BITS_GUARD gMarkBits
#endif

#endif  // KRAKEN_EFI_MARK_X64_H_
