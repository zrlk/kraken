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
// PhaseFlip's progress bound (phase_x64.cc, the file's end; interrupts masked, on c,
// except PhaseProgressOver and PhaseProgressLine, the flipper's): a dispatch; a preemption check
// that could switch; a start (the round's arm, base 0, or its put-off, base = the queued count) and
// a reset (a resolved residue thread, the arm's clear, the late acknowledgement); the wait's test
// of CPU j and its line before the PANIC. PhaseTickLink (thread_x64.cc): c's tick, a slice away.
void PhaseProgressDispatch(Cpu& c, const SccTcb* t);
void PhaseProgressAccrue(Cpu& c);
void PhaseProgressStart(Cpu& c, uint64_t q0);
void PhaseProgressReset(Cpu& c);
bool PhaseProgressOver(uint32_t j, uint64_t gen);
void PhaseProgressLine(uint32_t j, uint64_t gen);
void PhaseTickLink(Cpu& c);
// c is armed or pending (its own words, on c): its tick re-links, its checks add progress.
inline bool PhaseWdLive(const Cpu& c) { return c.ckpt_pending != 0 || c.phase_defer_gen > c.phase_ack; }
// A driver's weight, as PhaseProgressDispatch's assert admits it; thread_x64.cc static_asserts
// kDriverWeight equal to it, so the two never part silently.
constexpr uint64_t kPhaseDriverWeight = 8 * kRqW0;
// ThreadPreemptCheck past both refusals (a switch could start): progress. PHASE_NEG=arm_no_switch:
// an armed CPU's check adds it but never switches (the bound must PANIC by count, :424).
#if defined(KRAKEN_PHASE_NEG) && KRAKEN_PHASE_NEG == 23
#define KRAKEN_PHASE_ACCRUE(c) \
  PhaseProgressAccrue(c);      \
  if ((c).ckpt_pending != 0) return;
#else
#define KRAKEN_PHASE_ACCRUE(c) PhaseProgressAccrue(c);
#endif
// PHASE_NEG=residue_starve: PickNext never runs a counted residue thread of a pending CPU (:427).
#if defined(KRAKEN_PHASE_NEG) && KRAKEN_PHASE_NEG == 22
SccTcb* PhaseStarvePick(Cpu& c);
#define KRAKEN_PHASE_PICK(c) return PhaseStarvePick(c);
#else
#define KRAKEN_PHASE_PICK(c)
#endif
// ThreadDrainHand's check of a thread handed to c (interrupts masked, on c):
// a PANIC if t was switched out mid-block and is below the target.
void PhaseHandOver(const Cpu& c, const SccTcb* t);
#define KRAKEN_PHASE_HAND_OVER(c, t) PhaseHandOver(c, t);
// In-cycle's test hook stays off (DriveCycleStart): the round arms the drive.
#define KRAKEN_PHASE_NO_CYCLE || true
#if defined(KRAKEN_PHASE_C3A_TEST) && KRAKEN_PHASE_C3A_TEST
// PHASE_C3A_TEST: DriveStart declines the armed running thread once per generation.
bool PhaseC3aDecline(Cpu& c);
#define KRAKEN_PHASE_C3A(c) || PhaseC3aDecline(c) KRAKEN_PHASE_RF_DECLINE(c)
#else
#define KRAKEN_PHASE_C3A(c) KRAKEN_PHASE_RF_DECLINE(c)
#endif
// In-cycle (DRIVE_POLICY=in-cycle), fix (A): a dispatch's target is its CPU's
// acknowledgement, pending or not, so a dispatch never acknowledges; only the round
// and the late acknowledgement raise it. Invariant: no unit thread of a CPU is switched
// out mid-block below the CPU's acknowledgement, so the lazy path never meets one. A
// dispatch on a CPU whose round has not landed yet runs a thread unflipped at the
// acknowledgement (a mid-block one included); a new child (ckpt 0, a remote one too)
// flips to the acknowledgement, not to gPhaseGen. A reused thread slot must zero
// SccTcb::ckpt (a reused TCB keeps its old generation otherwise).
// PHASE_NEG=dispatch_ack restores the old target (gPhaseGen on a CPU not pending, and
// its acknowledgement at the dispatch), with the self-test's checks below off;
// dispatch_ack_trip does the same with the checks on.
#if defined(KRAKEN_DRIVE_POLICY) && KRAKEN_DRIVE_POLICY == 3 && \
    !(defined(KRAKEN_PHASE_NEG) && (KRAKEN_PHASE_NEG == 20 || KRAKEN_PHASE_NEG == 21))
#define KRAKEN_PHASE_A true
#else
#define KRAKEN_PHASE_A false
#endif
#if defined(KRAKEN_DRIVE_POLICY) && KRAKEN_DRIVE_POLICY == 3 && defined(KRAKEN_PHASE_SELFTEST) && KRAKEN_PHASE_SELFTEST
// The in-cycle self-test's counts and checks of (A) (phase_x64.cc, at its end; interrupts
// masked, on c, except PhaseRoundDelay, the flipper's).
void PhaseARound(Cpu& c, uint64_t gen);  // the round's entry
void PhaseAAcked(Cpu& c);                // after an acknowledgement
void PhaseAPutOff(const Cpu& c, uint64_t gen);  // the round left the CPU pending
void PhaseALate(const Cpu& c);           // before the late acknowledgement
void PhaseASwitched(const Cpu& c, const SccTcb* t, bool exiting);
void PhaseADispatch(Cpu& c, const SccTcb* t, bool pending, uint64_t target, uint64_t seen);
void PhaseAHandOver(const Cpu& c, const SccTcb* t);
void PhaseAReport();
#define KRAKEN_PHASE_A_ROUND(c, gen) PhaseARound(c, gen);
#define KRAKEN_PHASE_A_ACKED(c) PhaseAAcked(c);
#define KRAKEN_PHASE_A_PUTOFF(c, gen) PhaseAPutOff(c, gen);
#define KRAKEN_PHASE_A_LATE(c) PhaseALate(c);
#define KRAKEN_PHASE_A_SWITCHED(c, t, exiting) PhaseASwitched(c, t, exiting);
#define KRAKEN_PHASE_A_DISPATCH(c, t, pending, target, seen) PhaseADispatch(c, t, pending, target, seen);
#define KRAKEN_PHASE_A_HAND_OVER(c, t) PhaseAHandOver(c, t);
#define KRAKEN_PHASE_A_REPORT() PhaseAReport();
#if defined(KRAKEN_PHASE_ROUND_DELAY_US) && KRAKEN_PHASE_ROUND_DELAY_US
// PHASE_ROUND_DELAY_US: PhaseFlip waits this long between storing gPhaseGen and its round,
// widening the window in which a CPU dispatches before its round lands.
void PhaseRoundDelay();
#define KRAKEN_PHASE_ROUND_DELAY() PhaseRoundDelay();
#else
#define KRAKEN_PHASE_ROUND_DELAY()
#endif
#else
#define KRAKEN_PHASE_A_ROUND(c, gen)
#define KRAKEN_PHASE_A_ACKED(c)
#define KRAKEN_PHASE_A_PUTOFF(c, gen)
#define KRAKEN_PHASE_A_LATE(c)
#define KRAKEN_PHASE_A_SWITCHED(c, t, exiting)
#define KRAKEN_PHASE_A_DISPATCH(c, t, pending, target, seen)
#define KRAKEN_PHASE_A_HAND_OVER(c, t)
#define KRAKEN_PHASE_A_REPORT()
#define KRAKEN_PHASE_ROUND_DELAY()
#endif
#define KRAKEN_PHASE_DISPATCH(c, t) PhaseDispatch(c, t);
#define KRAKEN_PHASE_SWITCH_OUT(c, t) PhaseSwitchOut(c, t, false);
#define KRAKEN_PHASE_EXIT(c, t) PhaseSwitchOut(c, t, true);
// In-cycle: c runs its residue thread (PhaseCycleDispatch), which must be driven to a stop.
inline bool PhaseRunsResidue(const Cpu& c) { return c.residue_cur != nullptr && c.residue_cur == c.current; }
// An armed CPU, or one running its residue thread, switches its thread out even if the
// queue would not (ThreadPreemptCheck, ThreadYieldAtReturn, beside KRAKEN_STOP_FORCED):
// a residue thread alone on its CPU (tickless) is still driven.
#define KRAKEN_PHASE_FORCED && c.ckpt_pending == 0 && !PhaseRunsResidue(c) KRAKEN_PHASE_RF_FORCED(c)
// While armed or running the residue thread, every interrupt's check relinks the
// retry, so that a check that switches nothing out (a drive under way, a leaf's
// trampoline, no save area) is followed by another even with no slice (ThreadPreemptCheck).
#define KRAKEN_PHASE_RETRY(c) \
  if ((c).ckpt_pending != 0 || PhaseRunsResidue(c)) ThreadRetrySoon(c); KRAKEN_PHASE_RF_EXPIRE(c)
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
// PhaseReport's last lines: the progress bound's (and PHASE_SPIN_TEST's).
void PhaseProgressReport();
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
#define KRAKEN_PHASE_ACCRUE(c)
#define KRAKEN_PHASE_PICK(c)
#endif
// PHASE_SPIN_TEST=1 (build.sh; a test build, with PHASE_SELFTEST=1): SccRtPark's entry spins one
// second once, on a CPU other than the flipper's (phase_x64.cc, PhaseSpinTest).
#if defined(KRAKEN_PHASE_HS) && KRAKEN_PHASE_HS && defined(KRAKEN_PHASE_SELFTEST) && KRAKEN_PHASE_SELFTEST && \
    defined(KRAKEN_PHASE_SPIN_TEST) && KRAKEN_PHASE_SPIN_TEST
void PhaseSpinTest();
#define KRAKEN_PHASE_SPIN() PhaseSpinTest();
#else
#define KRAKEN_PHASE_SPIN()
#endif

// SmpApJoin (in-cycle self-test): no CPU joins after the first flip (a joining CPU's
// acknowledgement is 0; rounds are refused before every AP has joined, CheckCaller).
#if defined(KRAKEN_PHASE_HS) && KRAKEN_PHASE_HS && defined(KRAKEN_DRIVE_POLICY) && KRAKEN_DRIVE_POLICY == 3 && \
    defined(KRAKEN_PHASE_SELFTEST) && KRAKEN_PHASE_SELFTEST
void PhaseAApJoin();
#define KRAKEN_PHASE_AP_JOIN() PhaseAApJoin();
#else
#define KRAKEN_PHASE_AP_JOIN()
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

// PHASE_SCALE=1 (build.sh; a test build, with PHASE_SELFTEST=1): the handshake's timings under
// load (phase_scale_x64.cc): the flip's length, the round's function per CPU, and each
// thread's delay from a generation's publish to its flip. Hooks only: no decision changes.
#if defined(KRAKEN_PHASE_SCALE) && KRAKEN_PHASE_SCALE
#if !(defined(KRAKEN_PHASE_SELFTEST) && KRAKEN_PHASE_SELFTEST)
#error "PHASE_SCALE needs PHASE_SELFTEST"
#endif
#include <stdint.h>
struct Cpu;
// PhaseFlip, before gen is stored; once gen is complete (wait_t0: the wait's start).
void PhaseScalePublish(uint64_t gen);
void PhaseScaleComplete(uint64_t gen, uint64_t wait_t0);
// The round's function on c (interrupts masked): its entry (returns the TSC) and its return.
uint64_t PhaseScaleFnIn(const Cpu& c);
void PhaseScaleFnOut(uint64_t t0);
// A thread's generation flipped from seen to gen: at its dispatch (0), its switch-out (1), the eager walk (2).
void PhaseScaleFlipped(uint64_t seen, uint64_t gen, uint32_t where);
// PhaseReport: the "phase scale:" lines.
void PhaseScaleReport();
// The round's function's timer: from its construction to the function's return (either path).
struct PhaseScaleFnTimer {
  uint64_t t0;
  explicit PhaseScaleFnTimer(const Cpu& c) : t0(PhaseScaleFnIn(c)) {}
  ~PhaseScaleFnTimer() { PhaseScaleFnOut(t0); }
};
#define KRAKEN_PHASE_SCALE_PUBLISH(gen) PhaseScalePublish(gen);
#define KRAKEN_PHASE_SCALE_COMPLETE(gen, t0) PhaseScaleComplete(gen, t0);
#define KRAKEN_PHASE_SCALE_ROUND_FN(c) const PhaseScaleFnTimer phase_scale_fn_(c);
#define KRAKEN_PHASE_SCALE_FLIPPED(seen, gen, where) PhaseScaleFlipped(seen, gen, where);
#define KRAKEN_PHASE_SCALE_REPORT() PhaseScaleReport();
#else
#define KRAKEN_PHASE_SCALE_PUBLISH(gen)
#define KRAKEN_PHASE_SCALE_COMPLETE(gen, t0)
#define KRAKEN_PHASE_SCALE_ROUND_FN(c)
#define KRAKEN_PHASE_SCALE_FLIPPED(seen, gen, where)
#define KRAKEN_PHASE_SCALE_REPORT()
#endif

// PHASE_RESIDUE_FIRST=1 (build.sh; a test build: PHASE_HS, PHASE_SELFTEST, DRIVE_POLICY=in-cycle):
// residue-first dispatch with a token bucket (phase_x64.cc, at its end;
// out-of-turn picks within a fairness bound). On a pending CPU with residue listed, the pick (PickNext) takes
// the list's head out of turn if the CPU holds at least B/8 tokens (rate f = 1/PHASE_RF_FRAC,
// burst B = PHASE_RF_BURST_US) and the resume will arm the drive; the run is cut at the tokens
// held (the hard stop: ThreadPreemptCheck's retry, KRAKEN_PHASE_RETRY, ends the drive, and the
// thread is switched out mid-block, still counted, back on the list's tail). Every dispatch of a
// listed thread unlinks it. A pending CPU with a listed thread, tokens and no residue thread
// running switches its thread out (KRAKEN_PHASE_FORCED). PHASE_RF_NEG (1-10): the mutants.
#if defined(KRAKEN_PHASE_RESIDUE_FIRST) && KRAKEN_PHASE_RESIDUE_FIRST
#if !(defined(KRAKEN_PHASE_HS) && KRAKEN_PHASE_HS && defined(KRAKEN_DRIVE_POLICY) && KRAKEN_DRIVE_POLICY == 3 && \
      defined(KRAKEN_PHASE_SELFTEST) && KRAKEN_PHASE_SELFTEST)
#error "PHASE_RESIDUE_FIRST needs PHASE_HS, PHASE_SELFTEST and DRIVE_POLICY=in-cycle"
#endif
#ifndef KRAKEN_PHASE_RF_NEG
#define KRAKEN_PHASE_RF_NEG 0
#endif
SccTcb* PhaseRfPick(Cpu& c);                             // PickNext: the out-of-turn pick, or null
void PhaseRfWalk(const Cpu& c);                          // PhaseResidueNote's start: the list is empty
void PhaseRfPush(Cpu& c, SccTcb* t);                     // t counted as residue: listed (the tail)
void PhaseRfRepush(Cpu& c, SccTcb* t);                   // c's residue thread t still mid-block: listed again
void PhaseRfDispatched(Cpu& c, const SccTcb* t);         // t dispatched as c's residue thread: unlisted
void PhaseRfOut(Cpu& c, SccTcb* t, bool exiting);        // PhaseResidueSwitchOut's start: the charge, the check
void PhaseRfResolved(Cpu& c, SccTcb* t, bool exiting);   // c's residue thread t resolved: its D
void PhaseRfExpire(Cpu& c);                              // each interrupt's check: the hard stop
bool PhaseRfExpired(const Cpu& c);                       // DriveStart: the hard stop fired on this run
bool PhaseRfWants(Cpu& c);                               // KRAKEN_PHASE_FORCED: a pick is due
void PhaseRfNoCharge(Cpu& c);                            // PHASE_RF_NEG=no_charge
void PhaseRfReport();                                    // PhaseReport: the "phase: rf:" line
bool ThreadRfDriveArms(const Cpu& c, const SccTcb* t);   // thread_x64.cc: DriveResumeMid's preconditions
void ThreadRfStop(Cpu& c);                               // thread_x64.cc: a live drive ends
#define KRAKEN_PHASE_RF_PICK(c) \
  if (SccTcb* rf_pick_ = PhaseRfPick(c)) return rf_pick_;
#define KRAKEN_PHASE_RF_WALK(c) PhaseRfWalk(c);
#define KRAKEN_PHASE_RF_PUSH(c, t) PhaseRfPush(c, t);
#define KRAKEN_PHASE_RF_REPUSH(c, t) PhaseRfRepush(c, t);
#define KRAKEN_PHASE_RF_DISPATCHED(c, t) PhaseRfDispatched(c, t);
#define KRAKEN_PHASE_RF_OUT(c, t, exiting) PhaseRfOut(c, t, exiting);
#define KRAKEN_PHASE_RF_RESOLVED(c, t, exiting) PhaseRfResolved(c, t, exiting);
#define KRAKEN_PHASE_RF_EXPIRE(c) PhaseRfExpire(c);
#define KRAKEN_PHASE_RF_DECLINE(c) || PhaseRfExpired(c)
#define KRAKEN_PHASE_RF_FORCED(c) && !PhaseRfWants(c)
#define KRAKEN_PHASE_RF_REPORT() PhaseRfReport();
#if KRAKEN_PHASE_RF_NEG == 2  // no_charge: the out-of-turn run is not charged
#define KRAKEN_PHASE_RF_NOCHARGE(c) PhaseRfNoCharge(c);
#else
#define KRAKEN_PHASE_RF_NOCHARGE(c)
#endif
#if KRAKEN_PHASE_RF_NEG >= 5 && KRAKEN_PHASE_RF_NEG <= 8  // no_drive, drive_refused_*: no drive at its resume
#define KRAKEN_PHASE_RF_NODRIVE(c, t) || static_cast<const void*>(t) == (c).rf_cur
#else
#define KRAKEN_PHASE_RF_NODRIVE(c, t)
#endif
#else
#define KRAKEN_PHASE_RF_PICK(c)
#define KRAKEN_PHASE_RF_WALK(c)
#define KRAKEN_PHASE_RF_PUSH(c, t)
#define KRAKEN_PHASE_RF_REPUSH(c, t)
#define KRAKEN_PHASE_RF_DISPATCHED(c, t)
#define KRAKEN_PHASE_RF_OUT(c, t, exiting)
#define KRAKEN_PHASE_RF_RESOLVED(c, t, exiting)
#define KRAKEN_PHASE_RF_EXPIRE(c)
#define KRAKEN_PHASE_RF_DECLINE(c)
#define KRAKEN_PHASE_RF_FORCED(c)
#define KRAKEN_PHASE_RF_REPORT()
#define KRAKEN_PHASE_RF_NOCHARGE(c)
#define KRAKEN_PHASE_RF_NODRIVE(c, t)
#endif

// The marker's calls (empty outside GC_MARKER_TEST=2): phase_x64.cc's hooks.
#include "mark_x64.h"

// The heal's mark mode (KRAKEN_HEAL_MARK; PHASE_COLOURS is refused with it): the dispatch's colour line
// sets t's mask for its generation (marker_heal_x64.cc).
#if defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK && defined(KRAKEN_PHASE_HS) && KRAKEN_PHASE_HS
void MarkHealDispatch(SccTcb* t, uint64_t gen);
#undef KRAKEN_PHASE_COLOUR_DISPATCH
#define KRAKEN_PHASE_COLOUR_DISPATCH(t, gen) MarkHealDispatch(t, gen);
#endif

// GC_DRIVER=1 (build.sh, -gcdrv; with PHASE_SELFTEST=1, a DEV image): the self-test flipper's thread
// runs the driver loop instead of its period (phase_x64.cc, at the end). A cycle runs only on a request:
// pressure, a refill (HeapCpuNewBlock, masked) that finds the heap budget's room below HEAP_MB/4, sets the
// request word (W-b: polled by the driver, no new wake path). After a requested cycle at most two
// held cycles follow while a dead list is built but not armed (armed at g + 2's snapshot). PHASE_FLIPS
// caps the cycles. GC_DRIVER_NEG=no_t1 (-gcdrvneg1): the pressure raise is compiled out, so no cycle runs.
// The driver line prints at the unit's exit and at an abort. Empty otherwise.
#if defined(KRAKEN_GC_DRIVER) && KRAKEN_GC_DRIVER
[[noreturn]] void GcDriverLoop();
void GcDriverPressure();
void GcDriverReport();
#define KRAKEN_GC_DRIVER_LOOP() GcDriverLoop();
#if defined(KRAKEN_GC_DRIVER_NEG) && KRAKEN_GC_DRIVER_NEG == 1
#define KRAKEN_GC_DRIVER_PRESSURE()
#else
#define KRAKEN_GC_DRIVER_PRESSURE() GcDriverPressure();
#endif
#define KRAKEN_GC_DRIVER_REPORT() GcDriverReport();
#else
#define KRAKEN_GC_DRIVER_LOOP()
#define KRAKEN_GC_DRIVER_PRESSURE()
#define KRAKEN_GC_DRIVER_REPORT()
#endif

// MARK_TW_TIME=1 (mark_x64.h): the run-time check, on the flipper before its first flip
// (marker_heal_x64.cc).
#if defined(KRAKEN_MARK_TW_TIME) && KRAKEN_MARK_TW_TIME
void MarkTwTimeCheck();
#define KRAKEN_MARK_TW_TIME_CHECK() MarkTwTimeCheck();
#else
#define KRAKEN_MARK_TW_TIME_CHECK()
#endif

#endif  // KRAKEN_EFI_PHASE_X64_H_
