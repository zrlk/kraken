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
 * What it does not provide, by design of this slice:
 * - "acked, not complete": a thread that keeps running is flipped only at
 *   its next dispatch (the checkpoint of a running thread waits for the
 *   drive measurements). No collector may treat a flip as complete.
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
// CpuRound. Acked, not complete: running threads flip at their next dispatch.
void PhaseFlip();
#define KRAKEN_PHASE_DISPATCH(c, t) PhaseDispatch(c, t);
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
#define KRAKEN_PHASE_START()
#define KRAKEN_PHASE_REPORT()
#endif

#endif  // KRAKEN_EFI_PHASE_X64_H_
