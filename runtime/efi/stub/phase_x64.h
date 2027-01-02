/*
 * Kraken EFI stub, x86-64: the phase handshake's first slice (PHASE_HS=1,
 * build.sh; phase_x64.cc). Off by default; no default image changes.
 *
 * What it provides: a generation word (the target phase), each CPU's
 * acknowledgement of it (Cpu::phase_ack) and each thread's (SccTcb::ckpt,
 * the platform-owned checkpoint word, here the generation the thread was
 * last flipped to). A thread is flipped lazily, at its dispatch: Resume (and
 * Schedule's self-resume) compares the thread's generation with the target;
 * if it is older, the CPU acknowledges the target first if it has not yet,
 * then the thread is flipped (one compare-exchange on its word), so that a
 * thread never runs with a generation other than its CPU's. Queued and parked
 * threads are therefore never waited for: each is flipped when it next runs.
 *
 * A flip (PhaseFlip) publishes the next generation and runs the round
 * (CpuRound): every CPU in the scheduler acknowledges it in its handler, and
 * PhaseFlip returns once each has (it checks that each did).
 *
 * Queued threads flip at their dispatch (lazy).
 *
 * Running threads: the round's function also arms its CPU
 * (Cpu::ckpt_pending = the generation) when the CPU's current thread is a
 * unit thread below the generation, and counts it pending. While armed the
 * CPU forces that thread's next switch-out (the slice's preemption, which
 * the drive policy `always` takes to a stop, or a routine's return), and the
 * switch-out resolves it: at a safe point (a drive's stop, a yield, a park)
 * the thread is checkpointed (the same compare-exchange as the dispatch's);
 * left mid-block or exiting, it is counted, and flips at its dispatch (or
 * never runs again). PhaseFlip returns only when nothing is pending, then
 * marks the generation complete. A unit thread switched out below the last
 * complete generation PANICs: it ran across a complete flip unchecked.
 *
 * A unit thread is switched out only at a safe point (the drive PANICs at any
 * other save), so no queued thread is left mid-block. A thread handed to
 * another CPU (ThreadDrainHand) switched out mid-block while below the target
 * still PANICs: such a thread would be its own CPU's to drive to a stop.
 *
 * What it does not provide, by design of this slice:
 * - The checkpoint is the word alone: colourless, it walks no roots (the
 *   count-mode stack walk and its oracle are a later stage).
 * - One flipper at a time (the self-test's), and kernel code only (a PANIC
 *   from a unit thread): a second flipper may see another flip's pending
 *   threads and wait for them too.
 * - "Complete" covers the threads running at the flip: each is checkpointed,
 *   or, left mid-block, flips at its dispatch. Lazy queued threads (and
 *   eager-skipped mid-block ones) also flip only at their dispatch, so a
 *   collector must still treat those as unflipped until then.
 * - Colours: the images are colourless (build.sh refuses PHASE_HS with COLOURS or
 *   DOMAINS), so a flip changes no bad mask and walks no roots.
 *
 * The rules a flip at dispatch checks (each a PANIC):
 * - a thread switched out in the middle of a block (kSavedPreempted without
 *   at_safe_point, unit code) is never flipped asleep: the build needs the
 *   drive policy `always`, under which no such thread exists;
 * - an unflipped thread is not dispatched while its stack frontier is open
 *   (no frontier exists yet: the predicate is constant false outside its
 *   negative control);
 * - after the flip, the thread's generation is at least the target read at
 *   the dispatch's start, and equals its CPU's.
 */
#ifndef KRAKEN_EFI_PHASE_X64_H_
#define KRAKEN_EFI_PHASE_X64_H_

#if defined(KRAKEN_PHASE_HS) && KRAKEN_PHASE_HS
#include "runtime_x64.h"  // SccTcb
#include "x64.h"          // Cpu

// Resume's and Schedule's hook (interrupts masked, on c; t is not running).
void PhaseDispatch(Cpu& c, SccTcb* t);
// The flip: publishes the next generation and runs the round in which every
// CPU in the scheduler acknowledges it; returns once each has (a PANIC if one
// did not). Thread context, interrupts enabled, no spin lock held, as
// CpuRound. Then waits (interrupts enabled, so the slice preempts it) until
// every armed running thread is resolved (a PANIC past the bound); complete.
void PhaseFlip();
// A thread's switch-out (interrupts masked, on c; t is c.current, its saved
// kind and at_safe_point already set): the resolution of an armed CPU, then
// the check. exiting: t's exit (resolved, not checkpointed; checked too).
void PhaseSwitchOut(Cpu& c, SccTcb* t, bool exiting);
// thread_x64.cc: ThreadPreemptCheck's retry kRetryUs from now (interrupts masked, on c).
void ThreadRetrySoon(Cpu& c);
// PhaseFlip's progress bound (phase_x64.cc, the file's end; interrupts masked, on c,
// except PhaseProgressOver and PhaseProgressLine, the flipper's): a dispatch; a preemption check
// that could switch; a start (the round's arm, base 0, or its put-off, base = the queued count) and
// a reset (a resolved residue thread, the arm's clear, the late acknowledgement); the wait's test
// of CPU j and its line before the PANIC. PhaseTickLink (thread_x64.cc): c's tick, a slice away.
void PhaseProgressDispatch(Cpu& c, const SccTcb* t);
void PhaseProgressAccrue(Cpu& c);
void PhaseProgressStart(Cpu& c, uint64_t q0);
void PhaseProgressReset(Cpu& c);
bool PhaseProgressOver(uint32_t j);
void PhaseProgressLine(uint32_t j);
void PhaseTickLink(Cpu& c);
// c is armed or pending (its own words, on c): its tick re-links, its checks add progress.
inline bool PhaseWdLive(const Cpu& c) { return c.ckpt_pending != 0 || c.phase_defer_gen > c.phase_ack; }
// A driver's weight, as PhaseProgressDispatch's assert admits it; thread_x64.cc static_asserts
// kDriverWeight equal to it, so the two never part silently.
constexpr uint64_t kPhaseDriverWeight = 8 * kRqW0;
// ThreadPreemptCheck past both refusals (a switch could start): progress.
#define KRAKEN_PHASE_ACCRUE(c) PhaseProgressAccrue(c);
// ThreadDrainHand's check of a thread handed to c (interrupts masked, on c):
// a PANIC if t was switched out mid-block and is below the target.
void PhaseHandOver(const Cpu& c, const SccTcb* t);
#define KRAKEN_PHASE_HAND_OVER(c, t) PhaseHandOver(c, t);
#define KRAKEN_PHASE_DISPATCH(c, t) PhaseDispatch(c, t);
#define KRAKEN_PHASE_SWITCH_OUT(c, t) PhaseSwitchOut(c, t, false);
#define KRAKEN_PHASE_EXIT(c, t) PhaseSwitchOut(c, t, true);
// c runs its residue thread (Cpu::residue_cur; never set today), which must be driven to a stop.
inline bool PhaseRunsResidue(const Cpu& c) { return c.residue_cur != nullptr && c.residue_cur == c.current; }
// An armed CPU, or one running its residue thread, switches its thread out even if the
// queue would not (ThreadPreemptCheck, ThreadYieldAtReturn, beside KRAKEN_STOP_FORCED):
// a residue thread alone on its CPU (tickless) is still driven.
#define KRAKEN_PHASE_FORCED && c.ckpt_pending == 0 && !PhaseRunsResidue(c)
// While armed or running the residue thread, every interrupt's check relinks the
// retry, so that a check that switches nothing out (a drive under way, a leaf's
// trampoline, no save area) is followed by another even with no slice (ThreadPreemptCheck).
#define KRAKEN_PHASE_RETRY(c) \
  if ((c).ckpt_pending != 0 || PhaseRunsResidue(c)) ThreadRetrySoon(c);
#if (defined(KRAKEN_PHASE_SELFTEST) && KRAKEN_PHASE_SELFTEST) || (defined(KRAKEN_GC_RECLAIM) && KRAKEN_GC_RECLAIM)
// The phase lines: the self-test's flipper, or the collection driver (GC_RECLAIM, gc_driver_x64.h), one per image.
#define KRAKEN_PHASE_REPORTS 1
// The unit's end (interrupts masked, the other CPUs stopped): the lines.
void PhaseReport();
// Its "phase: flips" line alone; also the abort's end under GC_RECLAIM (debug.h).
void PhaseFlipsLine();
// PhaseReport's last line: the progress bound's.
void PhaseProgressReport();
#define KRAKEN_PHASE_REPORT() PhaseReport();
#if defined(KRAKEN_PHASE_SELFTEST) && KRAKEN_PHASE_SELFTEST
// The boot CPU, before the unit runs: starts the flipping thread.
void PhaseSelfTestStart();
#define KRAKEN_PHASE_START() PhaseSelfTestStart();
#define KRAKEN_PHASE_FLIPS_OF() uint64_t{KRAKEN_PHASE_FLIPS}  // the report's "of K": the flips it makes
#else
// The boot CPU, before the unit runs: starts the collection driver, the image's one flipper.
void GcDriverStart();
uint64_t GcDriverCycles();
// The driver's flips so far (gc_driver_x64.cc, after each PhaseFlip).
void PhaseFlipsDone(uint64_t n);
#define KRAKEN_PHASE_START() GcDriverStart();
#define KRAKEN_PHASE_FLIPS_OF() GcDriverCycles()  // the report's "of K": the cycles the driver started
#endif
#else
#define KRAKEN_PHASE_REPORTS 0
#define KRAKEN_PHASE_START()
#define KRAKEN_PHASE_REPORT()
#endif
#else
#define KRAKEN_PHASE_DISPATCH(c, t)
#define KRAKEN_PHASE_SWITCH_OUT(c, t)
#define KRAKEN_PHASE_EXIT(c, t)
#define KRAKEN_PHASE_HAND_OVER(c, t)
#define KRAKEN_PHASE_FORCED
#define KRAKEN_PHASE_RETRY(c)
#define KRAKEN_PHASE_START()
#define KRAKEN_PHASE_REPORT()
#define KRAKEN_PHASE_ACCRUE(c)
#endif
// PHASE_COLOURS=1 (build.sh; a test build): the colour drill on the handshake (phase_colour_x64.cc).
#if defined(KRAKEN_PHASE_COLOURS) && KRAKEN_PHASE_COLOURS
#if !(defined(KRAKEN_PHASE_HS) && KRAKEN_PHASE_HS)
#error "PHASE_COLOURS needs PHASE_HS"
#endif
#include <stdint.h>
struct HealCycleDesc;
// The colour of generation gen: bit 46 at gen mod 4 = 3, else bit 44 + (gen - gen / 4) mod 2.
uint64_t PhaseColourOf(uint64_t gen);
// PhaseFlip, before gen is stored: the phase word gets gen's colour; the heal cycle stays open.
void PhaseColourFlip(uint64_t gen);
// PhaseDispatch, after the flip (interrupts masked, t not running): t's mask for its generation gen.
void PhaseColourDispatch(SccTcb* t, uint64_t gen);
// The flipper, before its first flip: waits for HealDrillBegin's open cycle.
void PhaseColourWaitOpen();
// PhaseSelfTestStart: the mutators. PhaseReport: their lines.
void PhaseColourStart();
void PhaseColourReport();
// SmpTestJobsStart, after HealDrillBegin: each AP spawns its share of the mutators (TestThreadOn).
void PhaseColourApJobs();
// HealDrillBegin, after S's range: narrow_range's narrowing (a no-op otherwise).
void PhaseColourRange(HealCycleDesc& d);
#define KRAKEN_PHASE_COLOUR_FLIP(gen) PhaseColourFlip(gen);
#define KRAKEN_PHASE_COLOUR_DISPATCH(t, gen) PhaseColourDispatch(t, gen);
#define KRAKEN_PHASE_COLOUR_WAIT_OPEN() PhaseColourWaitOpen();
#define KRAKEN_PHASE_COLOUR_START() PhaseColourStart();
#define KRAKEN_PHASE_COLOUR_REPORT() PhaseColourReport();
#define KRAKEN_PHASE_COLOUR_AP_JOBS() PhaseColourApJobs();
#define KRAKEN_PHASE_COLOUR_RANGE(d) PhaseColourRange(d);
#else
#define KRAKEN_PHASE_COLOUR_FLIP(gen)
#define KRAKEN_PHASE_COLOUR_DISPATCH(t, gen)
#define KRAKEN_PHASE_COLOUR_WAIT_OPEN()
#define KRAKEN_PHASE_COLOUR_START()
#define KRAKEN_PHASE_COLOUR_REPORT()
#define KRAKEN_PHASE_COLOUR_AP_JOBS()
#define KRAKEN_PHASE_COLOUR_RANGE(d)
#endif

// The marker's calls (empty outside KRAKEN_MARKER): phase_x64.cc's hooks.
#include "mark_x64.h"

// The heal's mark mode (KRAKEN_HEAL_MARK; PHASE_COLOURS is refused with it): the dispatch's colour line
// sets t's mask for its generation (marker_heal_x64.cc).
#if defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK && defined(KRAKEN_PHASE_HS) && KRAKEN_PHASE_HS
void MarkHealDispatch(SccTcb* t, uint64_t gen);
#undef KRAKEN_PHASE_COLOUR_DISPATCH
#define KRAKEN_PHASE_COLOUR_DISPATCH(t, gen) MarkHealDispatch(t, gen);
#endif

// The CPU's mask word (x64.h, Cpu::bad_mask), in the heal's mark mode: PhaseAckLocal sets it to the acknowledged
// generation's mask (MarkHealDispatch's expression; MarkHealColourOf from mark_x64.h above), and the dispatch checks
// it against the thread's, which the line above has just set from the same generation. CPU_MASK_NEG=no_write (a
// test build): the word is never written after Handoff, so the first dispatch after a flip must PANIC.
#if defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK && defined(KRAKEN_PHASE_HS) && KRAKEN_PHASE_HS
#if defined(KRAKEN_CPU_MASK_NEG) && KRAKEN_CPU_MASK_NEG == 1
#define KRAKEN_PHASE_CPU_MASK(c, gen)
#else
#define KRAKEN_PHASE_CPU_MASK(c, gen) OrdStore64(&(c).bad_mask, kColourMask & ~MarkHealColourOf(gen));
#endif
#define KRAKEN_PHASE_CPU_MASK_CHECK(c, t)                                                                   \
  if (OrdLoad64(&(c).bad_mask) != (t)->bad_mask) PANIC("phase: a CPU's mask word is not its acknowledged generation's");
#else
#define KRAKEN_PHASE_CPU_MASK(c, gen)
#define KRAKEN_PHASE_CPU_MASK_CHECK(c, t)
#endif
// CPU_MASK_PROBE=1 (a test build, with the heal's mark mode): the word read back where no dispatch checks it: at
// each of the three idle waits, before sti (thread_x64.cc; site 0 Schedule, 1 ThreadsApIdle, 2 ScheduleIdle), and on
// the flipper after PhaseFlip's wait, before MarkFlipDone (every CPU's acknowledgement is gen there, and none moves
// before the next flip), against its CPU's acknowledged generation's mask, interrupts masked; a difference PANICs.
#if defined(KRAKEN_CPU_MASK_PROBE) && KRAKEN_CPU_MASK_PROBE
void PhaseCpuMaskProbe(unsigned site);  // 0 to 2: the idle waits; 3: the flipper
void PhaseCpuMaskReport();
#define KRAKEN_PHASE_CPU_MASK_PROBE_IDLE(site) PhaseCpuMaskProbe(site);
#define KRAKEN_PHASE_CPU_MASK_PROBE_FLIP() PhaseCpuMaskProbe(3);
#define KRAKEN_PHASE_CPU_MASK_REPORT() PhaseCpuMaskReport();
#else
#define KRAKEN_PHASE_CPU_MASK_PROBE_IDLE(site)
#define KRAKEN_PHASE_CPU_MASK_PROBE_FLIP()
#define KRAKEN_PHASE_CPU_MASK_REPORT()
#endif


// MARK_TW_TIME=1 (mark_x64.h): the run-time check, on the flipper before its first flip
// (marker_heal_x64.cc).
#if defined(KRAKEN_MARK_TW_TIME) && KRAKEN_MARK_TW_TIME
void MarkTwTimeCheck();
#define KRAKEN_MARK_TW_TIME_CHECK() MarkTwTimeCheck();
#else
#define KRAKEN_MARK_TW_TIME_CHECK()
#endif

// PHASE_FLIPPER_CPU=N (build.sh; with PHASE_SELFTEST=1, a test build): PhaseSelfTestStart spawns no
// flipper; SmpTestJobsStart asks CPU N's test thread to queue it there (phase_x64.cc's end), so the
// boot CPU takes each round by IPI. PhaseFlip records its CPU; PhaseReport says where flips were made.
#if defined(KRAKEN_PHASE_FLIPPER_CPU) && KRAKEN_PHASE_FLIPPER_CPU
#if !(defined(KRAKEN_PHASE_SELFTEST) && KRAKEN_PHASE_SELFTEST)
#error "PHASE_FLIPPER_CPU needs PHASE_SELFTEST"
#endif
#include <stdint.h>
constexpr bool kPhaseFlipperAp = true;
void PhaseFlipperSpawnHere();
void PhaseFlipperSeen(uint32_t cpu);
void PhaseFlipperReport();
#define KRAKEN_PHASE_FLIPPER_AP_JOB() TestThreadOn(KRAKEN_PHASE_FLIPPER_CPU, &PhaseFlipperSpawnHere);
#define KRAKEN_PHASE_FLIPPER_SEEN(cpu) PhaseFlipperSeen(cpu);
#define KRAKEN_PHASE_FLIPPER_REPORT() PhaseFlipperReport();
#else
constexpr bool kPhaseFlipperAp = false;
#define KRAKEN_PHASE_FLIPPER_AP_JOB()
#define KRAKEN_PHASE_FLIPPER_SEEN(cpu)
#define KRAKEN_PHASE_FLIPPER_REPORT()
#endif

#endif  // KRAKEN_EFI_PHASE_X64_H_
