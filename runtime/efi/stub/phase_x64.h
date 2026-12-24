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
 * Queued threads (PHASE_QUEUED, build.sh): lazy, each flips at its dispatch;
 * eager (KRAKEN_PHASE_EAGER), each CPU also checkpoints the threads of its own
 * run queue asleep in the round's function, right after it acknowledges, so
 * that a queued thread at a safe point is at the generation when PhaseFlip
 * returns. A thread switched out in the middle of a block is never
 * checkpointed asleep; it is skipped and flips at its dispatch.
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
 * Residue: the round's function also counts the CPU's queued unit threads
 * below the generation that were switched out in the middle of a block (the
 * report's residue line). Under the drive policy `always` there are none. A
 * thread handed to another CPU (ThreadDrainHand) must not be one of them
 * while it is below the target (a PANIC): such a thread is its own CPU's to
 * drive to a stop.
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
// ThreadDrainHand's check of a thread handed to c (interrupts masked, on c):
// a PANIC if t was switched out mid-block and is below the target.
void PhaseHandOver(const Cpu& c, const SccTcb* t);
#define KRAKEN_PHASE_HAND_OVER(c, t) PhaseHandOver(c, t);
// In-cycle's test hook stays off (DriveCycleStart): the round arms the drive.
#define KRAKEN_PHASE_NO_CYCLE || true
#if defined(KRAKEN_PHASE_C3A_TEST) && KRAKEN_PHASE_C3A_TEST
// PHASE_C3A_TEST: DriveStart declines the armed running thread once per generation.
bool PhaseC3aDecline(Cpu& c);
#define KRAKEN_PHASE_C3A(c) || PhaseC3aDecline(c)
#else
#define KRAKEN_PHASE_C3A(c)
#endif
#define KRAKEN_PHASE_DISPATCH(c, t) PhaseDispatch(c, t);
#define KRAKEN_PHASE_SWITCH_OUT(c, t) PhaseSwitchOut(c, t, false);
#define KRAKEN_PHASE_EXIT(c, t) PhaseSwitchOut(c, t, true);
// In-cycle: c runs its residue thread (PhaseCycleDispatch), which must be driven to a stop.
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
// Resume of a thread switched out mid-block, after ArmSlice (which, with nothing else
// queued, unlinks the retry): a residue thread's retry is linked here, so that it is
// interrupted, driven to its stop and switched out even with no slice.
#define KRAKEN_PHASE_RESUME_MID(c) \
  if (PhaseRunsResidue(c)) ThreadRetrySoon(c);
#if defined(KRAKEN_PHASE_SELFTEST) && KRAKEN_PHASE_SELFTEST
// The boot CPU, before the unit runs: starts the flipping thread.
void PhaseSelfTestStart();
// The unit's end (interrupts masked, the other CPUs stopped): the lines.
void PhaseReport();
#define KRAKEN_PHASE_START() PhaseSelfTestStart();
#define KRAKEN_PHASE_REPORT() PhaseReport();
#else
#define KRAKEN_PHASE_START()
#define KRAKEN_PHASE_REPORT()
#endif
#else
#define KRAKEN_PHASE_DISPATCH(c, t)
#define KRAKEN_PHASE_SWITCH_OUT(c, t)
#define KRAKEN_PHASE_EXIT(c, t)
#define KRAKEN_PHASE_HAND_OVER(c, t)
#define KRAKEN_PHASE_NO_CYCLE
#define KRAKEN_PHASE_C3A(c)
#define KRAKEN_PHASE_FORCED
#define KRAKEN_PHASE_RETRY(c)
#define KRAKEN_PHASE_RESUME_MID(c)
#define KRAKEN_PHASE_START()
#define KRAKEN_PHASE_REPORT()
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
// HeapCarveApSlabs: the APs' slabs from the carved top of the boot CPU's. HealDrillBegin: the range.
void PhaseColourApSlabs(uint64_t ap_bytes);
void PhaseColourRange(HealCycleDesc& d);
#define KRAKEN_PHASE_COLOUR_FLIP(gen) PhaseColourFlip(gen);
#define KRAKEN_PHASE_COLOUR_DISPATCH(t, gen) PhaseColourDispatch(t, gen);
#define KRAKEN_PHASE_COLOUR_WAIT_OPEN() PhaseColourWaitOpen();
#define KRAKEN_PHASE_COLOUR_START() PhaseColourStart();
#define KRAKEN_PHASE_COLOUR_REPORT() PhaseColourReport();
#define KRAKEN_PHASE_COLOUR_AP_JOBS() PhaseColourApJobs();
#define KRAKEN_PHASE_COLOUR_AP_SLABS(ap_bytes) PhaseColourApSlabs(ap_bytes);
#define KRAKEN_PHASE_COLOUR_RANGE(d) PhaseColourRange(d);
#else
#define KRAKEN_PHASE_COLOUR_FLIP(gen)
#define KRAKEN_PHASE_COLOUR_DISPATCH(t, gen)
#define KRAKEN_PHASE_COLOUR_WAIT_OPEN()
#define KRAKEN_PHASE_COLOUR_START()
#define KRAKEN_PHASE_COLOUR_REPORT()
#define KRAKEN_PHASE_COLOUR_AP_JOBS()
#define KRAKEN_PHASE_COLOUR_AP_SLABS(ap_bytes)
#define KRAKEN_PHASE_COLOUR_RANGE(d)
#endif

#endif  // KRAKEN_EFI_PHASE_X64_H_
