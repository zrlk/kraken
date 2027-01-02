/*
 * Kraken EFI stub, x86-64: the marker's interface to the phase layer (the
 * marker's image only: KRAKEN_MARKER (build.sh); nothing here is built in any
 * other image). Four calls, the only places where the phase layer
 * (phase_x64.cc, thread_x64.cc) reaches the marker, so that the marker
 * itself does not depend on the drive policy (`always` or in-cycle).
 * Untrusted code.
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
 * 4. MarkRound(c): the second handshake's step on c inside CpuRound (empty:
 *    every push goes straight into its CPU's deque, markq_x64.h).
 * The scan order. Compiled code has no write barrier: a reference is stored with a plain store. No
 * object's fields are read in a generation until every unit thread has been checkpointed in it (call
 * 2) or is switched out and will flip at its dispatch (tracing starts only once every thread is
 * checkpointed). Before that point an unflipped thread may move a reference from one object into
 * another and drop its own copy; nothing has been scanned yet, so the later scan finds it. What
 * keeps the order: Scan (marktrace_x64.cc) is reached only from a mark task's scan, and the workers
 * and the flipper scan only once MarkFlipDone (call 3) opens the scan (MarkqScanOpen), after its first
 * stopped walk; MarkFlipDone runs when PhaseFlip returns with no running thread pending, each of its
 * rounds runs the stopped walk before it works, and the term PANICs if a thread is still pending. The
 * test drivers' forced drain (MarkDrainHere) is the one scan outside it. A scan anywhere else can lose
 * a live object.
 * Allocation colour (marker_colour_x64.cc):
 * MarkFlip runs round A (every CPU's lim := cur, the clamp) before gen is
 * published; Place colours each object by its entry reads (grey from the
 * publish to MarkFlipDone: pushed after its header, interrupts masked to the
 * push; black after: TAMS recorded, clamp cleared, never pushed). MarkFlipDone
 * owns termination: rounds of MarkRound until no push crossed a whole round,
 * decided by the seal round (markq_x64.cc); then every joined CPU has its TAMS.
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
#include "closure_check_x64.h"  // the closure-check lever's tokens (empty without GC_CLOSURE_CHECK)

struct Cpu;     // x64.h
struct SccTcb;  // runtime_x64.h

#if defined(KRAKEN_MARKER) && KRAKEN_MARKER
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
void MarkColourDone(uint64_t gen);    // MarkFlipDone, right after the heal's TAMS arm: gMarkDone := gen (`h1c`)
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
void MarkHealTams(uint64_t gen);          // MarkFlipDone, just before h1c: HealMarkTams(gen + 1)
void MarkHealDrain();                     // each termination round: the set's logs and grey bits
void MarkHealTerm(uint64_t gen);          // at the term: the heal's push total kept, the census
void MarkHealField(uint64_t* p, uint64_t v, TraceResult r);           // Scan: (a), the field CAS
void MarkHealRoot(SccTcb* t, const SccGcThreadRegs& r, uint64_t* where);  // a walked root: (b)
void MarkHealTcb(SccTcb* t);              // a never-run thread's spawn words, a yield's results: (b)
// A bound line's env, after the walk marked it: one 16-byte CAS {code, env} -> {code, env
// with the marking colour}, only if code != 0 and env is a coloured heap reference to a marked object
// with another colour (Stale); never retried (a loss: an exchange or HealLineEnv wrote, and its value
// stands). A cleared slot never gets a colour. LINE_ENV_NEG=no_walk_recolour (a test build): nothing.
void MarkHealLineEnv(uint64_t* closure, uint64_t code, uint64_t env);
int MarkHealYoung(uint64_t hdr);          // the heal's young test: 1, 0, or -1 before the first rollover
#if defined(KRAKEN_LOS) && KRAKEN_LOS
bool MarkHealLosYoung(uint64_t s);        // LOS=1: L slot s young for the bound heal generation (HealMarkLosYoung)
#endif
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
#define KRAKEN_MARK_HEAL_TCB(t) KRAKEN_MARK_HEAL_TCB_OF(t);  // DOMAINS: MarkHealTcbWords (below)
#define KRAKEN_MARK_HEAL_LINE_ENV(closure, code, env) MarkHealLineEnv(closure, code, env);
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
#define KRAKEN_MARK_HEAL_LINE_ENV(closure, code, env)
#define KRAKEN_MARK_HEAL_YOUNG(hdr)
#define KRAKEN_MARK_HEAL_REPORT()
#define KRAKEN_MARK_BITS_GUARD gMarkBits
#define KRAKEN_MARK_HEAL_SRCMAP(t, regs)
#endif
#else
// Empty outside the marker's image, so every other image is unchanged
// and every hook sits on an existing line (no __LINE__ of a PANIC moves).
#define KRAKEN_MARK_FLIP(gen)
#define KRAKEN_MARK_CHECKPOINT(c, t)
#define KRAKEN_MARK_FLIP_DONE(gen)
#define KRAKEN_MARK_ROUND(c)
#define KRAKEN_MARK_SCAN_WAIT(t, pending, seen, gen)
#define KRAKEN_MARK_REPORT()
#define KRAKEN_MARK_BITS_GUARD gMarkBits
#endif

// The marker-vs-heal TAMS tripwire at the term (marker_heal_x64.cc; the heal's mark mode only): each
// joined CPU's TAMS block, and every group the marker stamped young, read against the heal's young
// table. A disagreement that leaves a marker-young object heal-old refuses the cycle (the heal gate).
#if defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK
void MarkHealTw(uint64_t gen);
void MarkHealTwReport();
uint64_t MarkGroupGenOf(uint64_t g);  // marker_colour_x64.cc: the generation group g was stamped young in
#define KRAKEN_MARK_HEAL_TW(gen) MarkHealTw(gen);
#define KRAKEN_MARK_HEAL_TW_REPORT() MarkHealTwReport();
#else
#define KRAKEN_MARK_HEAL_TW(gen)
#define KRAKEN_MARK_HEAL_TW_REPORT()
#endif

// HEAL_TAG_PERIOD=N (build.sh, -tagpN; the heal's mark mode): the young tags repeat every N generations.
// After each rollover the marker counts ythr words that already carry the new generation's tag (the
// rollover's sweep must leave none), and the marker heal line adds the counts (marker_heal_x64.cc).
#if defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK && defined(KRAKEN_HEAL_TAG_PERIOD) && KRAKEN_HEAL_TAG_PERIOD
void MarkHealTagAlias(uint64_t gen);
void MarkHealTagReport();
#define KRAKEN_MARK_HEAL_TAG_ALIAS(gen) MarkHealTagAlias(gen);
#define KRAKEN_MARK_HEAL_TAG_REPORT() MarkHealTagReport();
#else
#define KRAKEN_MARK_HEAL_TAG_ALIAS(gen)
#define KRAKEN_MARK_HEAL_TAG_REPORT()
#endif

// MARKER_TAMS_GAP_US=N (build.sh, -tamsgapN; a test build: the marker's image with the heal's mark mode): a
// test knob. MarkFlipDone spins N us on the flipper between its first two statements (marker_roots_x64.cc),
// and Place's black arm counts a Place that finds the published heal set's TAMS not yet armed; the marker
// line reports both. Empty otherwise, so every other image is unchanged.
// LINE_HEAL_CHAIN_NEG=1 (build.sh, a test build with LINE_HEAL_TEST=1): the termination round's handler makes the
// domain self-test's one delayed chain store (dom_pub_selftest_x64.cc, LhChainNegRound); empty elsewhere.
#if defined(KRAKEN_LINE_HEAL_CHAIN_NEG) && KRAKEN_LINE_HEAL_CHAIN_NEG
void LhChainNegRound();
#define KRAKEN_LINE_HEAL_CHAIN_NEG_ROUND() LhChainNegRound();
#else
#define KRAKEN_LINE_HEAL_CHAIN_NEG_ROUND()
#endif
#if defined(KRAKEN_MARKER_TAMS_GAP_US) && KRAKEN_MARKER_TAMS_GAP_US
void MarkTamsGap();
void MarkTamsGapCount();
void MarkTamsGapReport();
#define KRAKEN_MARK_TAMS_GAP() MarkTamsGap();
#define KRAKEN_MARK_TAMS_GAP_COUNT() MarkTamsGapCount();
#define KRAKEN_MARK_TAMS_GAP_REPORT() MarkTamsGapReport();
#else
#define KRAKEN_MARK_TAMS_GAP()
#define KRAKEN_MARK_TAMS_GAP_COUNT()
#define KRAKEN_MARK_TAMS_GAP_REPORT()
#endif

// MARKER_CENSUS=1 (build.sh, -mkcen; a test build: the marker's image with the heal's mark mode and PHASE_HS): two
// untrusted detectors for the trusted review's per-CPU young record and young-from-start window.
// - The young window, at MarkNewGroup (marker_colour_x64.cc): a group taken while the heal's published set is armed
//   (its tams != 0: the heal stamps the group young) by a CPU with no TAMS record of its own for the
//   cycle (the marker does not) must come from a grey Place (grey_held: the object is pushed, an
//   over-mark). Otherwise counted: `young window not grey` on the colour line.
// - The young record, at the term after the tripwire (marker_heal_x64.cc): each joined CPU's heal record classed by its
//   end state (read order: block_start, the heal's block, its young word, then cur): recorded, young
//   from start, no block, stale (a stale tag, the CPU elsewhere: a legal skip), stale live (a stale tag
//   while the CPU still bumps in that block: the record lost), not placed (no heal TAMS record for the
//   armed generation). On the heal line, after the tripwire.
// young window not grey and stale live feed the heal gate (reclaim's word 15): the cycle is refused.
// MARKER_NEG=skip_tams_if_pending (19): Place's black arm makes no TAMS record (the round's still does).
#if defined(KRAKEN_MARKER_CENSUS) && KRAKEN_MARKER_CENSUS
void MarkYoungWindowCheck(uint64_t tams_gen, uint64_t grey_held, uint64_t k);
void MarkYoungWindowReport();
void MarkCensus(uint64_t gen);
void MarkCensusReport();
uint64_t MarkCensusGate();
#define KRAKEN_MARK_YOUNG_WINDOW_CHECK(tams_gen, grey_held, k) MarkYoungWindowCheck(tams_gen, grey_held, k);
#define KRAKEN_MARK_YOUNG_WINDOW_REPORT() MarkYoungWindowReport();
#define KRAKEN_MARK_CENSUS(gen) MarkCensus(gen);
#define KRAKEN_MARK_CENSUS_REPORT() MarkCensusReport();
#define KRAKEN_MARK_CENSUS_GATE_ADD + MarkCensusGate()
#else
#define KRAKEN_MARK_YOUNG_WINDOW_CHECK(tams_gen, grey_held, k)
#define KRAKEN_MARK_YOUNG_WINDOW_REPORT()
#define KRAKEN_MARK_CENSUS(gen)
#define KRAKEN_MARK_CENSUS_REPORT()
#define KRAKEN_MARK_CENSUS_GATE_ADD
#endif
#if defined(KRAKEN_MARKER_NEG) && KRAKEN_MARKER_NEG == 19
#define KRAKEN_MARK_NEG19_SKIP(from_round) if (from_round)
#else
#define KRAKEN_MARK_NEG19_SKIP(from_round)
#endif
// MARKER_NEG=skip_one_walk (18; build.sh -mkneg18): one stopped claim is not walked, though its ckpt
// still advances to the generation (marker_roots_x64.cc MarkStoppedWalk). Without MARKER_NEG18_GEN, the
// run's first claim; with MARKER_NEG18_GEN=K (-mkneg18gK), the first claim at a generation >= K whose
// roots hold a base in a kRegAllocated group (a reclaim candidate). A test build. The closure-check
// lever's coverage (cause C) detects the walk breach; reclaim's release-time oracle veto
// (reclaim_x64.cc) catches a reference the skip hid only if it is still live at the release. The run's
// first claim on lvbloop hid none (the unit thread at generation 2).
#if defined(KRAKEN_MARKER_NEG) && KRAKEN_MARKER_NEG == 18
bool MarkNeg18Skip(const SccTcb* t, uint64_t gen);  // marker_roots_x64.cc
void MarkNeg18Report();  // the marker line's tail
#define KRAKEN_MARK_NEG18_REPORT() MarkNeg18Report();
uint64_t MarkNeg18Base();  // the skipped walk's allocated-group base (0: none yet, or MARKER_NEG18_GEN unset)
#define KRAKEN_MARK_NEG18_SKIP(t, gen) if (!MarkNeg18Skip(t, gen))
#else
#define KRAKEN_MARK_NEG18_SKIP(t, gen)
#define KRAKEN_MARK_NEG18_REPORT()
#endif

// MARKER_NEG18_GEN (mark_x64.h): the skipped walk's group, followed. Listed: the generation whose dead
// list took it (0: none). Its release after the oracle passed it PANICs: a hole if the unit still holds
// the object (the row's unit, retain, holds its chain to the end), else a benign late death (other units).
// An oracle veto first names the vetoed group and whether it is the hidden one, so a caught row is tied
// to the skip by the serial, not by a control.
#if defined(KRAKEN_MARKER_NEG) && KRAKEN_MARKER_NEG == 18 && defined(KRAKEN_EFI_HEAP_X64_H_)
inline uint64_t gNeg18Listed;  // reclaim_x64.cc only (gLock)
inline uint64_t gNeg18ListedLen, gNeg18Released;  // the listed run's group count; 1 once ReclaimRelease freed it
inline bool Neg18In(uint64_t g, uint64_t e) {
  const uint64_t b = MarkNeg18Base();
  if (b == 0) return false;
  const uint64_t x = (b - HeapSBase()) / kBlockBytes;  // heap_x64.h: the includer (reclaim_x64.cc)
  return x >= g && x < e;
}
#define KRAKEN_RECLAIM_NEG18_LISTED(g, e, gen) if (Neg18In(g, e)) { gNeg18Listed = gen; gNeg18ListedLen = (e) - (g); }
// The product release (ReclaimRelease, no oracle): the hidden run's groups are zero-filled before
// HeapReclaimGroup, as the next take would leave them, so a unit's check of the hidden object fails at once
// whether or not the group is reused before it reads; then marked released.
#define KRAKEN_RECLAIM_NEG18_ZERO(first, len) \
  if (Neg18In(first, (first) + (len))) { \
    volatile uint64_t* w = reinterpret_cast<volatile uint64_t*>(HeapSBase() + uint64_t{first} * kBlockBytes); \
    for (uint64_t k = 0; k < uint64_t{len} * kBlockBytes / 8; ++k) w[k] = 0; \
  }
#define KRAKEN_RECLAIM_NEG18_RELEASED(first, len) if (Neg18In(first, (first) + (len))) OrdStore64(&gNeg18Released, 1);
#define KRAKEN_RECLAIM_NEG18_RELEASE(g, e) \
  if (Neg18In(g, e)) PANIC("reclaim: neg18's hidden group released, the oracle passing it");
#define KRAKEN_RECLAIM_NEG18_VETO(g, e, m) \
  if ((m) != 0) { \
    DisplayString("reclaim: neg18 veto group "); DisplayUint64(g); \
    DisplayString(Neg18In(g, e) ? " (the hidden group)\n" : " (not the hidden group)\n"); \
  }
#define KRAKEN_RECLAIM_NEG18_REPORT() \
  DisplayString("reclaim: neg18 listed "); DisplayUint64(OrdLoad64(&gNeg18Listed)); \
  DisplayString(" len "); DisplayUint64(OrdLoad64(&gNeg18ListedLen)); \
  DisplayString(" released "); DisplayUint64(OrdLoad64(&gNeg18Released)); DisplayString("\n");
#else
#define KRAKEN_RECLAIM_NEG18_VETO(g, e, m)
#define KRAKEN_RECLAIM_NEG18_LISTED(g, e, gen)
#define KRAKEN_RECLAIM_NEG18_ZERO(first, len)
#define KRAKEN_RECLAIM_NEG18_RELEASED(first, len)
#define KRAKEN_RECLAIM_NEG18_RELEASE(g, e)
#define KRAKEN_RECLAIM_NEG18_REPORT()
#endif
// SccRtAllocFast in the marker's test image (marker_colour_x64.cc, at the end): the clamp check
// at a termination round, a hook on an existing line, and its report line.
#if defined(KRAKEN_COLOUR_ALLOC_FAST) && KRAKEN_COLOUR_ALLOC_FAST && defined(KRAKEN_MARKER) && KRAKEN_MARKER
void MarkClampLost(bool clamped);
void MarkClampLostReport();
#define KRAKEN_MARK_CLAMP_LOST(clamped) MarkClampLost(clamped);
#define KRAKEN_MARK_CLAMP_REPORT() MarkClampLostReport();
#else
#define KRAKEN_MARK_CLAMP_LOST(clamped)
#define KRAKEN_MARK_CLAMP_REPORT()
#endif

// MARK_TW_TIME=1 (build.sh, -twt; the heal's mark mode; a diagnostic knob, never in a gate image): the
// marker TSC-times the tripwire (MarkHealTw), the whole HealMarkRollover call (Round, the tag sweep and the
// idle set's two bitmaps), an untrusted load-only twin of the tag sweep, round A (MarkColourClamp: the twin
// of the rollover's Round), MarkHealFlip's gGreyDone zeroing, MarkHealDrain's grey scan per termination
// round, the census's marks scan and the generation (flip to flip), and records per generation the
// termination rounds, the drained grey bits and the live bytes at the term. The rollover, the grey-done
// zeroing, the grey scan, the census scan and the generation also get their run time: the flipper's
// wall time less its time switched out (Resume's hook), so a pass that shares its CPU is not charged
// for the other thread's slices. A check at the flipper's start times one fixed work alone and beside a
// spinning thread on the same CPU, and compares the switched-out time with the gaps the work itself saw;
// it reports whether the spinner's spawn armed the CPU's slice, and the interrupts that ended on that CPU
// while the shared phase was open (ThreadPreemptCheck's hook).
// One "marker tw time" line follows the marker heal line (marker_heal_x64.cc). Every hook sits on an
// existing line and is empty (or the plain statement) otherwise, so every other image is unchanged.
#if defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK && defined(KRAKEN_MARK_TW_TIME) && KRAKEN_MARK_TW_TIME
enum MarkTwSeries : uint32_t {
  kTwTripwire, kTwRollover, kTwSweepTwin, kTwRoundA, kTwGreyDone, kTwDrainGrey, kTwCensus, kTwGeneration,
  kTwRounds, kTwGrey, kTwLive, kTwRolloverRun, kTwGreyDoneRun, kTwDrainGreyRun, kTwCensusRun,
  kTwGenerationRun, kTwSeries
};
// A timer's start: the TSC and the flipper's switched-out total then; owned is false when the caller is
// not the flipper (its run time is not taken).
struct MarkTwClock {
  uint64_t tsc, off;
  bool owned;
};
void MarkHealTwTimed(uint64_t gen);
MarkTwClock MarkTwTimeStart();
void MarkTwTimeEnd(uint32_t series, const MarkTwClock& t0);
void MarkTwTimeAdd(uint32_t series, uint64_t v);
void MarkTwTimeSweepTwin(uint64_t gen);
void MarkTwTimeFlip();
void MarkTwTimeFlipDone();
void MarkTwTimeTerm();
void MarkTwTimeTermDone(uint64_t rounds);
void MarkTwTimeStage(uint32_t series, const MarkTwClock& t0);
void MarkTwTimeReport();
void MarkTwTimeSwitch(const void* from, const void* to);
void MarkTwTimeBlock(const void* self);
void MarkTwTimeInterrupt();
#undef KRAKEN_MARK_HEAL_TW
#define KRAKEN_MARK_HEAL_TW(gen) MarkHealTwTimed(gen);
#define KRAKEN_MARK_TW_TIME_CALL(series, ...) { const MarkTwClock tw_t0_ = MarkTwTimeStart(); __VA_ARGS__; MarkTwTimeEnd(series, tw_t0_); }
#define KRAKEN_MARK_TW_TIME_ROLLOVER(...) { const MarkTwClock tw_t0_ = MarkTwTimeStart(); __VA_ARGS__; MarkTwTimeFlipDone(); MarkTwTimeEnd(kTwRollover, tw_t0_); }
#define KRAKEN_MARK_TW_TIME_ROUND_A(...) KRAKEN_MARK_TW_TIME_CALL(kTwRoundA, __VA_ARGS__)
#define KRAKEN_MARK_TW_TIME_GREYDONE(...) KRAKEN_MARK_TW_TIME_CALL(kTwGreyDone, __VA_ARGS__)
#define KRAKEN_MARK_TW_TIME_TWIN(gen) MarkTwTimeSweepTwin(gen);
#define KRAKEN_MARK_TW_TIME_BEGIN() const MarkTwClock tw_t0_ = MarkTwTimeStart();
#define KRAKEN_MARK_TW_TIME_END(series) MarkTwTimeStage(series, tw_t0_);
#define KRAKEN_MARK_TW_TIME_FLIP() MarkTwTimeFlip();
#define KRAKEN_MARK_TW_TIME_TERM() MarkTwTimeTerm();
#define KRAKEN_MARK_TW_TIME_ROUNDS(n) MarkTwTimeTermDone(n);
#define KRAKEN_MARK_TW_TIME_REPORT() MarkTwTimeReport();
#define KRAKEN_MARK_TW_TIME_SWITCH(c, t) MarkTwTimeSwitch(c.current, t);
#define KRAKEN_MARK_TW_TIME_BLOCK(self) MarkTwTimeBlock(self);
#define KRAKEN_MARK_TW_TIME_INTERRUPT() MarkTwTimeInterrupt();
#else
#define KRAKEN_MARK_TW_TIME_ROLLOVER(...) __VA_ARGS__;
#define KRAKEN_MARK_TW_TIME_ROUND_A(...) __VA_ARGS__;
#define KRAKEN_MARK_TW_TIME_GREYDONE(...) __VA_ARGS__
#define KRAKEN_MARK_TW_TIME_TWIN(gen)
#define KRAKEN_MARK_TW_TIME_BEGIN()
#define KRAKEN_MARK_TW_TIME_END(series)
#define KRAKEN_MARK_TW_TIME_FLIP()
#define KRAKEN_MARK_TW_TIME_TERM()
#define KRAKEN_MARK_TW_TIME_ROUNDS(n)
#define KRAKEN_MARK_TW_TIME_REPORT()
#define KRAKEN_MARK_TW_TIME_SWITCH(c, t)
#define KRAKEN_MARK_TW_TIME_BLOCK(self)
#define KRAKEN_MARK_TW_TIME_INTERRUPT()
#endif

// The marker's thread walk (marker_roots_x64.cc WalkThread): how it begins, and what it does at a
// frame's event. With DOMAINS it reads the frame's pair records (gcroots_x64.h, frame pairs; the
// classification is marker_dom_x64.cc's MarkDomFramePair): each pair's name is classified before
// its target is read; a followed target is a root of the frame, charged to the record the
// classification returns (gWalkRec swapped around the Root call: the walk runs masked on one CPU)
// and recoloured as any root. A refused pair read ends the walk as refused (r). Without DOMAINS the
// walk is unchanged.
// Two test builds (build.sh MARKER_DOM_NEG) change it. no_frame_pairs (7): the walk opts in but reads
// no frame's pairs, so their targets go unmarked and the all-thread oracle must fail the collection.
// plain_begin (8): the walk fills its iterator with 0xff bytes and begins with SccGcRootsBegin, which
// must clear the opt-in, so a frame with pairs refuses the walk ("frame pairs, and this walk does not
// read them").
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS && defined(KRAKEN_MARKER_DOM_NEG) && KRAKEN_MARKER_DOM_NEG == 7
#define KRAKEN_MARK_ROOTS_BEGIN(it, t, regs) SccGcRootsBeginPairs(it, t, regs)
#define KRAKEN_MARK_FRAME_EVENT(r, it, t, regs, late) if (r == kSccGcRootsFrame) continue;
#elif defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS && defined(KRAKEN_MARKER_DOM_NEG) && KRAKEN_MARKER_DOM_NEG == 8
inline void MarkDomNeg8Fill(void* p, uint64_t n) {
  volatile unsigned char* const b = static_cast<volatile unsigned char*>(p);
  for (uint64_t i = 0; i < n; ++i) b[i] = 0xff;
}
#define KRAKEN_MARK_ROOTS_BEGIN(it, t, regs) (MarkDomNeg8Fill(it, sizeof(*(it))), SccGcRootsBegin(it, t, regs))
#define KRAKEN_MARK_FRAME_EVENT(r, it, t, regs, late) if (r == kSccGcRootsFrame) continue;
#elif defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
#define KRAKEN_MARK_ROOTS_BEGIN(it, t, regs) SccGcRootsBeginPairs(it, t, regs)
#define KRAKEN_MARK_FRAME_EVENT(r, it, t, regs, late)                                                   \
  if (r == kSccGcRootsFrame) {                                                                          \
    for (uint64_t fp_i = 0, fp_n = SccGcRootsFramePairCount(it); fp_i < fp_n; ++fp_i) {               \
      SccGcPairLoc fp_p;                                                                                \
      if (SccGcRootsFramePair(it, fp_i, &fp_p) < 0) {                                                  \
        r = kSccGcWalkRefused;                                                                          \
        break;                                                                                          \
      }                                                                                                 \
      if (fp_p.skipped) continue;                                                                       \
      uint64_t* const fp_w = &gWalkRec[ThisCpuIndex()];                                                 \
      const uint64_t fp_rec = MarkDomFramePair(OrdLoad64(fp_p.name_where), fp_p.scoped, *fp_w, late); \
      if (fp_rec == kMarkDomNoFollow) {                                                                 \
        KRAKEN_MARK_HEAL_DEAD_TARGET(t, regs, fp_p.target_where)                                        \
        continue;                                                                                       \
      }                                                                                                 \
      const uint64_t fp_save = *fp_w;                                                                   \
      *fp_w = fp_rec;                                                                                   \
      Root(*fp_p.target_where, late);                                                                   \
      *fp_w = fp_save;                                                                                  \
      KRAKEN_MARK_HEAL_ROOT(t, regs, fp_p.target_where)                                                \
    }                                                                                                   \
    if (r == kSccGcRootsFrame) continue;                                                                \
  }
#else
#define KRAKEN_MARK_ROOTS_BEGIN(it, t, regs) SccGcRootsBegin(it, t, regs)
#define KRAKEN_MARK_FRAME_EVENT(r, it, t, regs, late) if (r == kSccGcRootsFrame) continue;
#endif

// A stopped unit thread's TCB words by its entry's declared layout (DOMAINS; marker_roots_x64.cc, at the
// end): the one classifier of a never-run thread's spawn words and of a yield's results, for the marker's walk
// (MarkThreadRoots), the heal's stale check and recolour (MarkHealTcbWords) and the reclaim gate's count of
// a never-run child's words (UnrunWords). Classification comes from the declared layout, never from a scan
// of values, so a word that merely equals a record's name is no pair name.
// - kSavedFull, a unit thread: the kind-256 entry at rip (a frameless block entry at the trampoline's or
//   scc_rt_main's first instruction, rbp 0). Its register roots are plain roots; its pair records are
//   classified as a frame's pairs are (MarkDomFramePair). Words it does not declare are not taken. No such
//   entry, a refused entry, a slot word or a register taken twice: false (the walk is refused, never an
//   under-mark). A kernel-code thread has no maps: its six argument words are plain roots.
// - kSavedAtYield: the call entry at the return address lists the routine's result pairs in rax, rcx and
//   rdx (caller-saved registers, which the frame walk does not read at a call entry): a pair with both
//   words there is classified; every other result word stays a plain root. A result pair the walk cannot
//   read (a register taken twice, a vector register): false.
// - Any other saved state: true, nothing taken.
// f(cx, word, rec) gets each word to take as a root, in place in the TCB, and the record its target is
// charged to (walk_rec for a plain root). A pair's target dead at start and not SCOPED is not passed
// (NoFollow) and is counted as a tcb dead target. late: MarkDomFramePair's (no name edge, nothing counted);
// the heal and the gate pass true. The thread is stopped (the gate: as UnrunWords reads it).
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
struct SccTcb;
using MarkTcbFn = void (*)(void* cx, uint64_t* word, uint64_t rec);
bool MarkTcbWords(const SccTcb* t, uint64_t walk_rec, bool late, MarkTcbFn f, void* cx);
// MarkThreadRoots' spawn words or yield results: MarkTcbWords' words as roots, each charged to its record
// (0, or kSccGcWalkRefused, counted and noted as a refused walk).
int MarkTcbRoots(SccTcb* t, bool late);
void MarkTcbReport();  // the marker line's spawn and yield pair counts and tcb dead targets
void MarkHealTcbWords(SccTcb* t);  // marker_heal_x64.cc: MarkHealTcb's check and recolour on MarkTcbWords' words
#if defined(KRAKEN_NAME_EDGE_NEG) && KRAKEN_NAME_EDGE_NEG == 1  // NAME_EDGE_NEG=spawn_plain: the six words, no pairs
#define KRAKEN_MARK_SPAWN_ROOTS(t, late) GreySpawnArgs(t, late);
#else
#define KRAKEN_MARK_SPAWN_ROOTS(t, late) \
  if (const int tw_r = MarkTcbRoots(t, late); tw_r != 0) return tw_r;
#endif
#if defined(KRAKEN_NAME_EDGE_NEG) && KRAKEN_NAME_EDGE_NEG == 2  // NAME_EDGE_NEG=yield_plain: the results, no pairs
#define KRAKEN_MARK_YIELD_ROOTS(t, late)                                       \
  if (t->saved == kSavedAtYield) {                                             \
    const uint64_t yw[3] = {t->gprs.rax, t->gprs.rdx, t->gprs.rcx};            \
    for (uint64_t v : yw) {                                                    \
      Count(&MarkRootCounts::yield_results);                                   \
      Root(v, late);                                                           \
    }                                                                          \
  }
#elif !defined(KRAKEN_MARKER_NEG) || KRAKEN_MARKER_NEG != 9  // MARKER_NEG=no_yield_results: not greyed
#define KRAKEN_MARK_YIELD_ROOTS(t, late) \
  if (t->saved == kSavedAtYield) {       \
    if (const int tw_r = MarkTcbRoots(t, late); tw_r != 0) return tw_r; \
  }
#else
#define KRAKEN_MARK_YIELD_ROOTS(t, late)
#endif
#define KRAKEN_MARK_TCB_REPORT() MarkTcbReport();
#define KRAKEN_MARK_HEAL_TCB_OF(t) MarkHealTcbWords(t)
#else
#define KRAKEN_MARK_SPAWN_ROOTS(t, late) GreySpawnArgs(t, late);
#define KRAKEN_MARK_YIELD_ROOTS(t, late)
#define KRAKEN_MARK_TCB_REPORT()
#define KRAKEN_MARK_HEAL_TCB_OF(t) MarkHealTcb(t)
#endif

// A dead pair's name and colour with DOMAINS and the heal's mark mode (marker_heal_x64.cc and
// marker_roots_x64.cc, at the end; heal_mark_x64.h HealMarkNameIn, HealMarkNamesClose).
// - A name-only log entry {0, rec} is the record's edge alone (MarkDomNameEdge), nothing adopted.
// - At the term: the published set's name window closed (a round), then one last drain, in which a
//   drained push (a != 0, or a grey bit) PANICs "a heal pushed after the termination"; a name lost to a
//   full log makes the generation INEXACT (MarkDomCharge(0, ...)).
// - A dead pair's target not followed by the walk (frame or TCB, not SCOPED) gets the walk's colour in
//   its colour bits, the name untouched and the target not read, so no copy a thread holds is three
//   generations old (period 3: such a colour would read good again).
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS && defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK
struct SccGcThreadRegs;  // gctab_x64.h (DOM_SELFTEST=7 links the heal's mark mode without the marker)
void MarkHealNameAdopt(uint64_t rec);
void MarkHealLastDrainCheck(uint64_t a);
void MarkHealNamesTerm(uint64_t gen);  // MarkHealTerm(gen), first
void MarkHealNamesFlip(uint64_t gen);  // MarkHealFlip(gen), before the rollover: the retired set's counts
void MarkHealNamesReport();
void MarkHealDeadTarget(SccTcb* t, const SccGcThreadRegs& r, uint64_t* where);
void MarkHealDeadTcbWords(SccTcb* t, uint64_t colour);
// MarkTcbWords' classification, passing only the targets of dead pairs that are not SCOPED (late: nothing
// counted, no name edge). False where MarkTcbWords is false.
bool MarkTcbDeadTargets(const SccTcb* t, MarkTcbFn f, void* cx);
#define KRAKEN_HEAL_NAMES_OF(h) +(h).names
#define KRAKEN_MARK_HEAL_NAME_ADOPT(a, rec) \
  if ((a) == 0) {                           \
    MarkHealNameAdopt(rec);                 \
    return;                                 \
  }
#define KRAKEN_MARK_HEAL_LAST_DRAIN(a) MarkHealLastDrainCheck(a);
#define KRAKEN_MARK_HEAL_NAMES_TERM(gen) MarkHealNamesTerm(gen);
#define KRAKEN_MARK_HEAL_NAMES_FLIP(gen) MarkHealNamesFlip(gen);
#define KRAKEN_MARK_HEAL_NAMES_REPORT() MarkHealNamesReport();
#if defined(KRAKEN_MARKER_DOM_NEG) && KRAKEN_MARKER_DOM_NEG == 11  // MARKER_DOM_NEG=no_dead_recolour
#define KRAKEN_MARK_HEAL_DEAD_TARGET(t, regs, where)
#else
#define KRAKEN_MARK_HEAL_DEAD_TARGET(t, regs, where) MarkHealDeadTarget(t, regs, where);
#endif
#else
#define KRAKEN_HEAL_NAMES_OF(h)
#define KRAKEN_MARK_HEAL_NAME_ADOPT(a, rec)
#define KRAKEN_MARK_HEAL_LAST_DRAIN(a)
#define KRAKEN_MARK_HEAL_NAMES_TERM(gen)
#define KRAKEN_MARK_HEAL_NAMES_FLIP(gen)
#define KRAKEN_MARK_HEAL_NAMES_REPORT()
#define KRAKEN_MARK_HEAL_DEAD_TARGET(t, regs, where)
#endif

// The name-edge step driver (build.sh NE_STEP, the DOMAINS marker image; ne_step_x64.h): marker_roots_x64.cc's hooks,
// each on an existing line, a statement or empty. The walk log after MarkThreadRoots (path 0: the checkpoint; 1: the
// stopped sweep); the flipper's points at MarkFlip's end, before MarkFlipDone's loop and after the term.
#if defined(KRAKEN_NE_STEP) && KRAKEN_NE_STEP
#include "ne_step_x64.h"
#define KRAKEN_NE_STEP_WALK(t, gen, path) NeStepWalk(t, gen, path);
#define KRAKEN_NE_STEP_FLIP(gen) NeStepFlip(gen);
#define KRAKEN_NE_STEP_FLIP_DONE(gen) NeStepFlipDone(gen);
#define KRAKEN_NE_STEP_TERM(gen) NeStepTerm(gen);
#else
#define KRAKEN_NE_STEP_WALK(t, gen, path)
#define KRAKEN_NE_STEP_FLIP(gen)
#define KRAKEN_NE_STEP_FLIP_DONE(gen)
#define KRAKEN_NE_STEP_TERM(gen)
#endif

#endif  // KRAKEN_EFI_MARK_X64_H_
