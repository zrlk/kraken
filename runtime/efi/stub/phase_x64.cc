/*
 * Kraken EFI stub, x86-64: the phase handshake's first slice (PHASE_HS=1, build.sh): the
 * generation word, the CPUs' and the threads' acknowledgements of it, and
 * the flip at dispatch (phase_x64.h says what it is and is not).
 *
 * The words and who writes them (no C++ ordering: ord_x64.h's routines):
 * - gPhaseGen, the target generation: raised by one (Xadd64) at each
 *   PhaseFlip; read by OrdLoad64. It only grows.
 * - Cpu::phase_ack: written only by its own CPU, interrupts masked (PhaseAckLocal,
 *   at a dispatch or in the round's handler), OrdStore64; read by OrdLoad64
 *   (PhaseFlip's check, the report). It only grows:
 *   each write is a later read of gPhaseGen on the same CPU.
 * - gPhaseRoundGen, the generation of the last flip whose round has ended:
 *   raised by PhaseFlip after its round, by compare-exchange (Cas64) to the
 *   larger value, so it only grows even with more than one flipper.
 * - SccTcb::ckpt (the thread's generation): changed only by one
 *   compare-exchange (Cas64) from the value read to the target, so that two
 *   flippers of one thread cannot both win: the dispatch on the thread's own
 *   CPU and, eager, that CPU's walk of its queue in the round's function.
 *   And the running thread's switch-out on an armed CPU.
 * - Cpu::ckpt_pending: written only by its own CPU, interrupts masked
 *   (armed in the round's function, cleared at the switch-out), plain.
 * - gPhasePending, the armed running threads not yet resolved: raised in the
 *   round's function (before the round ends), lowered at their switch-outs
 *   (Xadd64); PhaseFlip waits for 0 after its round.
 * - gPhaseCompleteGen, the last generation PhaseFlip found complete (no
 *   thread pending): a Cas64 max, read by OrdLoad64 at each switch-out.
 * - gPhaseResidue*, the residue counts: raised in the round's function
 *   (Xadd64, PhaseMax); read only by the report.
 */
#include "phase_x64.h"

#if defined(KRAKEN_PHASE_HS) && KRAKEN_PHASE_HS
#include <stdint.h>

#include "debug.h"         // PANIC, DisplayString, DisplayUint64
#include "ord_x64.h"       // OrdLoad64, OrdStore64, Cas64, Xadd64
#include "runtime_x64.h"   // SccTcb, kSavedPreempted
#include "thread_x64.h"    // CpuRound, SmpFn
#include "x64.h"           // Cpu, ThisCpuIndex, rdtsc

extern Cpu gCpus[kMaxCpus];       // stub_x64.cc
extern "C" uint32_t gCpuCount;    // stub_x64.cc
extern uint64_t gTicksPerSecond;  // stub_x64.cc

// The bound on PhaseFlip's wait for its running threads (seconds; a PANIC past it).
[[maybe_unused]] constexpr uint64_t kPhaseWaitS = 2;

static_assert(offsetof(SccTcb, ckpt) == 88, "the thread's generation: the platform-owned ckpt word");

namespace {
uint64_t gPhaseGen;            // the target generation (0: none flipped yet)
uint64_t gPhaseFlipped;        // threads flipped at their dispatch
uint64_t gPhaseDispatchAcks;   // CPU acknowledgements taken at a dispatch
uint64_t gPhaseLost;           // compare-exchanges lost to another flipper
uint64_t gPhaseRounds;         // flips whose round has ended
uint64_t gPhaseRoundGen;       // the generation of the last such flip
uint64_t gPhaseRoundAcks;      // CPU acknowledgements taken in a round
uint64_t gPhasePending;        // Armed running threads not yet resolved
uint64_t gPhaseCompleteGen;    // The last generation found complete
uint64_t gPhaseArmed;          // Running threads armed in a round
uint64_t gPhaseCkptStop;       // ... checkpointed at a drive's stop (kSavedPreempted at a safe point)
uint64_t gPhaseCkptCall;       // ... checkpointed at a yield or a park (kSavedAtYield, kSavedAtCall)
uint64_t gPhaseMid;            // ... switched out mid-block: not checkpointed, flips at its dispatch
uint64_t gPhaseExited;         // ... exited: resolved, never runs again
uint64_t gPhaseMaxWaitTicks;   // the longest wait of one PhaseFlip for its running threads (TSC ticks)
uint64_t gPhaseResidue;        // queued threads mid-block below the generation, summed over the rounds' CPUs
uint64_t gPhaseResidueCpus;    // CPUs (one per round) that found any
uint64_t gPhaseResidueMax;     // the most one CPU found in one round
#if defined(KRAKEN_PHASE_EAGER) && KRAKEN_PHASE_EAGER
uint64_t gPhaseEagerFlipped;   // queued threads checkpointed asleep by the walk
uint64_t gPhaseEagerAt;        // queued threads the walk found at the generation already
uint64_t gPhaseEagerMid;       // queued threads switched out mid-block: skipped
uint64_t gPhaseEagerOpen;      // queued threads with an open frontier: skipped
uint64_t gPhaseEagerWalked;    // queued threads walked
uint64_t gPhaseEagerMaxTicks;  // the longest walk of one CPU's queue (TSC ticks; its own CPU's word, max by CAS)
#endif

// The CPU's acknowledgement of generation gen, if it has not given it yet
// (interrupts masked, on c). Under BD5 (c) a CPU keeps no mask of its own
// and, colourless, owns no closure to heal: the acknowledgement is the word.
bool PhaseAckLocal(Cpu& c, uint64_t gen) {
  if (OrdLoad64(&c.phase_ack) >= gen) return false;
  OrdStore64(&c.phase_ack, gen);
  return true;
}

// The thread's stack frontier is open (a watchpoint still armed on it). No frontier exists
// in this build; PHASE_NEG=frontier_open reports the first one asked as open.
bool PhaseFrontierOpen(const SccTcb* t) {
  (void)t;
#if defined(KRAKEN_PHASE_NEG) && KRAKEN_PHASE_NEG == 3
  static uint64_t asked;
  return Xadd64(&asked, 1) == 0;
#else
  return false;
#endif
}
// Whether a queued thread is at a safe point (the dispatch's rule): a thread
// switched out in the middle of a block of unit code is not.
bool PhaseQueuedAtSafePoint(const SccTcb* t) {
  return !(t->kernel_code == 0 && t->saved == kSavedPreempted && (t->drive_flags & 1) == 0);
}

// c's own queue (an AVL tree: its height stays far below kWalkDepth for any
// thread count that fits memory), walked in the round's function, interrupts
// masked, so no other code touches the queue: f on each queued thread.
constexpr uint32_t kWalkDepth = 96;
template <typename F>
void PhaseQueueEach(Cpu& c, F f) {
  RqNode* stack[kWalkDepth];
  uint32_t n = 0;
  if (c.rq.root != nullptr) stack[n++] = c.rq.root;
  while (n != 0) {
    RqNode* q = stack[--n];
    f(reinterpret_cast<SccTcb*>(reinterpret_cast<uint8_t*>(q) - offsetof(SccTcb, rq)));  // the TCB of its queue words
    if (n + 2 > kWalkDepth) PANIC("phase: the run queue is deeper than the walk's stack");
    if (q->left != nullptr) stack[n++] = q->left;
#if !defined(KRAKEN_PHASE_NEG) || KRAKEN_PHASE_NEG != 7  // PHASE_NEG=eager_miss: the walk never goes right
    if (q->right != nullptr) stack[n++] = q->right;
#endif
  }
}

// The residue: c's queued unit threads below gen switched out in the middle
// of a block, counted in the round's function (none under `always`).
void PhaseResidueNote(Cpu& c, uint64_t gen) {
  uint64_t n = 0;
  PhaseQueueEach(c, [&](SccTcb* t) {
    if (OrdLoad64(&t->ckpt) < gen && !PhaseQueuedAtSafePoint(t)) ++n;
  });
  if (n == 0) return;
  Xadd64(&gPhaseResidue, n);
  Xadd64(&gPhaseResidueCpus, 1);
  for (uint64_t m = OrdLoad64(&gPhaseResidueMax); m < n;) {
    const uint64_t was = Cas64(&gPhaseResidueMax, m, n);
    if (was == m) break;
    m = was;
  }
}

#if defined(KRAKEN_PHASE_EAGER) && KRAKEN_PHASE_EAGER
// PHASE_QUEUED=eager: c's own queue (PhaseQueueEach), walked in the round's
// function after c acknowledged gen. Each queued thread below gen at a safe point and with a
// closed frontier is checkpointed asleep (colourless: the word alone); the
// same compare-exchange as the dispatch's decides. Then the walked count is
// checked against the queue's own count (RqCount), and a second pass checks
// that none was left behind.
void PhaseEagerWalk(Cpu& c, uint64_t gen) {
  const uint64_t t0 = rdtsc();
  uint64_t walked = 0, flipped = 0, at = 0, mid = 0, open = 0;
  PhaseQueueEach(c, [&](SccTcb* t) {
    ++walked;
    const uint64_t seen = OrdLoad64(&t->ckpt);
    if (seen >= gen) {
      ++at;
    } else if (!PhaseQueuedAtSafePoint(t)) {
      ++mid;
    } else if (PhaseFrontierOpen(t)) {
      ++open;
    } else {
#if !defined(KRAKEN_PHASE_NEG) || KRAKEN_PHASE_NEG != 6  // PHASE_NEG=eager_skip: the walk checkpoints nothing
      if (Cas64(&t->ckpt, seen, gen) == seen) {
        ++flipped;
      } else {
        Xadd64(&gPhaseLost, 1);
      }
#endif
    }
  });
  // The walk reached every queued thread: the queue's own count (sched_eevdf.cc, its own recursion) agrees.
  if (walked != RqCount(&c.rq)) PANIC("phase: the queue walk missed a queued thread");
  uint64_t behind = 0;
  PhaseQueueEach(c, [&](SccTcb* t) {
    if (OrdLoad64(&t->ckpt) < gen && PhaseQueuedAtSafePoint(t) && !PhaseFrontierOpen(t)) ++behind;
  });
  if (behind != 0) PANIC("phase: a queued thread at a safe point was not checkpointed asleep");
  Xadd64(&gPhaseEagerWalked, walked);
  Xadd64(&gPhaseEagerFlipped, flipped);
  Xadd64(&gPhaseEagerAt, at);
  Xadd64(&gPhaseEagerMid, mid);
  Xadd64(&gPhaseEagerOpen, open);
  const uint64_t d = rdtsc() - t0;
  for (uint64_t m = OrdLoad64(&gPhaseEagerMaxTicks); m < d;) {
    const uint64_t was = Cas64(&gPhaseEagerMaxTicks, m, d);
    if (was == m) break;
    m = was;
  }
}
#endif

void PhaseMax(uint64_t* word, uint64_t v) {
  for (uint64_t cur = OrdLoad64(word); cur < v;) {
    const uint64_t was = Cas64(word, cur, v);
    if (was == cur) break;
    cur = was;
  }
}

// In the round's function after the acknowledgement: c's running thread,
// a unit thread below gen, must pass a checkpoint before the flip is complete.
// The CPU is armed (its next switch-out of that thread resolves it), counted
// pending, and its retry is linked kRetryUs away, so that a thread with no
// slice (nothing else queued: tickless) is interrupted and switched out
// (KRAKEN_PHASE_FORCED). A thread inside a routine yields at its return.
void PhaseArmRunning(Cpu& c, uint64_t gen) {
  const SccTcb* t = c.current;
  if (t == nullptr || t->kernel_code != 0 || t->state != kThreadRunning || OrdLoad64(&t->ckpt) >= gen) return;
#if defined(KRAKEN_PHASE_NEG) && KRAKEN_PHASE_NEG == 8  // PHASE_NEG=skip_running: nothing is armed
  return;
#endif
  if (c.ckpt_pending == 0) {
    Xadd64(&gPhasePending, 1);
    Xadd64(&gPhaseArmed, 1);
  }
  c.ckpt_pending = gen;  // a later flip's arm of a CPU still armed takes the later generation
  c.resched = 1;
  ThreadRetrySoon(c);
}

// The round's function, on every CPU in the scheduler, in its handler (interrupts
// masked): the CPU acknowledges the target, arms its running thread and,
// eager, then checkpoints its own queued threads asleep. Takes no lock and never waits.
void PhaseRoundAck(void*) {
  Cpu& c = gCpus[ThisCpuIndex()];
  const uint64_t gen = OrdLoad64(&gPhaseGen);
#if !defined(KRAKEN_PHASE_NEG) || KRAKEN_PHASE_NEG != 5  // PHASE_NEG=no_ack: the round asks, no CPU answers
  if (PhaseAckLocal(c, gen)) Xadd64(&gPhaseRoundAcks, 1);
#endif
  PhaseArmRunning(c, OrdLoad64(&c.phase_ack));
  PhaseResidueNote(c, gen);
#if defined(KRAKEN_PHASE_EAGER) && KRAKEN_PHASE_EAGER
  PhaseEagerWalk(c, gen);
#else
  (void)c;
  (void)gen;
#endif
}
}  // namespace

void PhaseFlip() {
  // The flipper is kernel code (its CPU is never armed: PhaseArmRunning skips kernel_code).
  if (gCpus[ThisCpuIndex()].current->kernel_code == 0) PANIC("phase: PhaseFlip from a unit thread");
  const uint64_t gen = Xadd64(&gPhaseGen, 1) + 1;
  CpuRound(&PhaseRoundAck, nullptr);
  // Every CPU the round asked (this one and every CPU in the scheduler) is at gen or past it.
  const uint32_t self = ThisCpuIndex();
  for (uint32_t j = 0; j < gCpuCount; ++j) {
    if ((j == self || OrdLoad64(&gCpus[j].smp_joined) != 0) && OrdLoad64(&gCpus[j].phase_ack) < gen) {
      PANIC("phase: a CPU in the scheduler did not acknowledge the round's generation");
    }
  }
  // Monotonic (a compare-exchange max): with more than one flipper, a later round's
  // generation is never replaced by an earlier one's.
  PhaseMax(&gPhaseRoundGen, gen);
  // Every running thread the round armed is resolved at its switch-out. The
  // flipper waits with interrupts enabled. The flipper is kernel code and current
  // here, so this CPU was not armed, and no thread migrates: an armed thread runs on
  // another CPU, and the wait never holds up what it waits for, at -smp 1 too.
  const uint64_t t0 = rdtsc();
#if !defined(KRAKEN_PHASE_NEG) || KRAKEN_PHASE_NEG != 10  // PHASE_NEG=no_wait: complete at once
  const uint64_t bound = t0 + gTicksPerSecond * kPhaseWaitS;
  while (OrdLoad64(&gPhasePending) != 0) {
    if (rdtsc() > bound) PANIC("phase: a running thread was not resolved within the wait's bound");
    __asm__ volatile("pause");
  }
#endif
  PhaseMax(&gPhaseMaxWaitTicks, rdtsc() - t0);
  PhaseMax(&gPhaseCompleteGen, gen);
  Xadd64(&gPhaseRounds, 1);
}

void PhaseSwitchOut(Cpu& c, SccTcb* t, bool exiting) {
  const uint64_t gen = c.ckpt_pending;
  if (gen != 0) {
    c.ckpt_pending = 0;
    // PhaseFlip marks gen complete only once nothing is pending, and this thread still is.
    if (OrdLoad64(&gPhaseCompleteGen) >= gen) PANIC("phase: a flip completed while a running thread was pending");
    const uint64_t seen = OrdLoad64(&t->ckpt);
    if (exiting) {
      Xadd64(&gPhaseExited, 1);
    } else if (seen >= gen) {
      // flipped to gen meanwhile (cannot happen while it runs; counted as a stop)
      Xadd64(&gPhaseCkptStop, 1);
    } else if (!PhaseQueuedAtSafePoint(t)) {
      Xadd64(&gPhaseMid, 1);
    } else if (Cas64(&t->ckpt, seen, gen) == seen) {
      Xadd64(t->saved == kSavedPreempted ? &gPhaseCkptStop : &gPhaseCkptCall, 1);
    } else {
      Xadd64(&gPhaseLost, 1);
    }
#if !defined(KRAKEN_PHASE_NEG) || KRAKEN_PHASE_NEG != 9  // PHASE_NEG=no_resolve: the count never comes down
    Xadd64(&gPhasePending, ~uint64_t{0});
#endif
  }
  // A unit thread switched out (or exiting) below the last complete generation, and not
  // resolved just now, ran across that flip with no checkpoint (a mid-block one was
  // resolved: it flipped at its dispatch since; an armed one that exits is resolved here).
  if (gen == 0 && t->kernel_code == 0 && OrdLoad64(&t->ckpt) < OrdLoad64(&gPhaseCompleteGen)) {
    PANIC("phase: a running thread switched out behind a complete generation");
  }
}

void PhaseDispatch(Cpu& c, SccTcb* t) {
  const uint64_t gen = OrdLoad64(&gPhaseGen);
  const uint64_t seen = OrdLoad64(&t->ckpt);
#if !defined(KRAKEN_PHASE_NEG) || KRAKEN_PHASE_NEG != 1  // PHASE_NEG=no_lazy: no flip at all
  if (seen < gen) {
    if (PhaseFrontierOpen(t)) PANIC("phase: an unflipped thread dispatched while its frontier is open");
    if (!PhaseQueuedAtSafePoint(t)) {
      PANIC("phase: a thread switched out in the middle of a block on the lazy path");
    }
#if !defined(KRAKEN_PHASE_NEG) || KRAKEN_PHASE_NEG != 2  // PHASE_NEG=ack_skip: the thread passes its CPU
    if (PhaseAckLocal(c, gen)) Xadd64(&gPhaseDispatchAcks, 1);
#endif
    if (Cas64(&t->ckpt, seen, gen) == seen) {
      Xadd64(&gPhaseFlipped, 1);
    } else {
      Xadd64(&gPhaseLost, 1);
    }
  }
#else
  (void)gen;
  (void)seen;
#endif
  const uint64_t ack = OrdLoad64(&c.phase_ack), now = OrdLoad64(&t->ckpt);
  if (now < gen) PANIC("phase: a thread dispatched with a generation older than the target");
  if (now < ack) PANIC("phase: a thread dispatched with a generation older than its CPU's");
  if (now > ack) PANIC("phase: a thread dispatched with a generation newer than its CPU's");
}

void PhaseHandOver(const Cpu& c, const SccTcb* t) {
  (void)c;
  if (!PhaseQueuedAtSafePoint(t) && OrdLoad64(&t->ckpt) < OrdLoad64(&gPhaseGen)) {
    PANIC("phase: a thread switched out mid-block below the target handed to another CPU");
  }
}

#if defined(KRAKEN_PHASE_SELFTEST) && KRAKEN_PHASE_SELFTEST
SccTcb* KernelSpawnDetached(const void* entry, uint64_t arg);  // thread_x64.cc

namespace {
uint64_t gPhaseFlips;  // flips done by the flipping thread

// The flipping thread (a kernel thread on the boot CPU, not counted live):
// KRAKEN_PHASE_FLIPS flips (PhaseFlip), KRAKEN_PHASE_FLIP_US apart. Then it
// spins.
[[noreturn]] KRAKEN_SCC_ABI void PhaseFlipper(uint64_t) {
  const uint64_t gap = gTicksPerSecond / 1000000 * KRAKEN_PHASE_FLIP_US;
  for (uint64_t i = 0; i < KRAKEN_PHASE_FLIPS; ++i) {
    const uint64_t until = rdtsc() + gap;
    while (rdtsc() < until) __asm__ volatile("pause");
    PhaseFlip();
    OrdStore64(&gPhaseFlips, i + 1);
  }
  for (;;) __asm__ volatile("pause");
}

#if defined(KRAKEN_PHASE_EAGER) && KRAKEN_PHASE_EAGER
// Eager: a kernel thread that only spins, beside the flipper on the boot CPU,
// so that the flipping CPU's queue holds a thread at every flip.
[[noreturn]] KRAKEN_SCC_ABI void PhaseCompanion(uint64_t) {
  for (;;) __asm__ volatile("pause");
}
#endif
}  // namespace

void PhaseSelfTestStart() {
  KernelSpawnDetached(reinterpret_cast<const void*>(&PhaseFlipper), 0);
#if defined(KRAKEN_PHASE_EAGER) && KRAKEN_PHASE_EAGER
  KernelSpawnDetached(reinterpret_cast<const void*>(&PhaseCompanion), 0);
#endif
}

void PhaseReport() {
  const uint64_t gen = OrdLoad64(&gPhaseGen);
  uint64_t at = 0;
  for (uint32_t j = 0; j < gCpuCount; ++j) at += OrdLoad64(&gCpus[j].phase_ack) == gen ? 1 : 0;
  DisplayString("phase: flips ");
  DisplayUint64(OrdLoad64(&gPhaseFlips));
  DisplayString(" of ");
  DisplayUint64(KRAKEN_PHASE_FLIPS);
  DisplayString(", generation ");
  DisplayUint64(gen);
  DisplayString(", CPUs at it ");
  DisplayUint64(at);
  DisplayString(" of ");
  DisplayUint64(gCpuCount);
  DisplayString(" (complete: running threads resolved)\n");
  DisplayString("phase: threads flipped at dispatch ");
  DisplayUint64(OrdLoad64(&gPhaseFlipped));
  DisplayString(", CPU acknowledgements at dispatch ");
  DisplayUint64(OrdLoad64(&gPhaseDispatchAcks));
  DisplayString(", lost flips ");
  DisplayUint64(OrdLoad64(&gPhaseLost));
  DisplayString("\n");
  const uint64_t last = OrdLoad64(&gPhaseRoundGen);
  uint64_t past = 0;
  for (uint32_t j = 0; j < gCpuCount; ++j) past += OrdLoad64(&gCpus[j].phase_ack) >= last ? 1 : 0;
  DisplayString("phase: rounds ended ");
  DisplayUint64(OrdLoad64(&gPhaseRounds));
  DisplayString(", acknowledgements in a round ");
  DisplayUint64(OrdLoad64(&gPhaseRoundAcks));
  DisplayString(", CPUs at or past the last ended round's generation ");
  DisplayUint64(past);
  DisplayString(" of ");
  DisplayUint64(gCpuCount);
  DisplayString("\n");
  DisplayString("phase: running armed ");
  DisplayUint64(OrdLoad64(&gPhaseArmed));
  DisplayString(", checkpointed at a stop ");
  DisplayUint64(OrdLoad64(&gPhaseCkptStop));
  DisplayString(", at a yield or park ");
  DisplayUint64(OrdLoad64(&gPhaseCkptCall));
  DisplayString(", mid-block ");
  DisplayUint64(OrdLoad64(&gPhaseMid));
  DisplayString(", exited ");
  DisplayUint64(OrdLoad64(&gPhaseExited));
  DisplayString(", pending ");
  DisplayUint64(OrdLoad64(&gPhasePending));
  DisplayString(", complete generation ");
  DisplayUint64(OrdLoad64(&gPhaseCompleteGen));
  DisplayString(", longest wait ticks ");
  DisplayUint64(OrdLoad64(&gPhaseMaxWaitTicks));
  DisplayString("\n");
  DisplayString("phase: residue mid-block queued below the generation ");
  DisplayUint64(OrdLoad64(&gPhaseResidue));
  DisplayString(", CPUs in a round with any ");
  DisplayUint64(OrdLoad64(&gPhaseResidueCpus));
  DisplayString(", most on one CPU ");
  DisplayUint64(OrdLoad64(&gPhaseResidueMax));
  DisplayString("\n");
#if defined(KRAKEN_PHASE_EAGER) && KRAKEN_PHASE_EAGER
  DisplayString("phase: queued eager: walked ");
  DisplayUint64(OrdLoad64(&gPhaseEagerWalked));
  DisplayString(", checkpointed asleep ");
  DisplayUint64(OrdLoad64(&gPhaseEagerFlipped));
  DisplayString(", at the generation already ");
  DisplayUint64(OrdLoad64(&gPhaseEagerAt));
  DisplayString(", mid-block skipped ");
  DisplayUint64(OrdLoad64(&gPhaseEagerMid));
  DisplayString(", open frontier skipped ");
  DisplayUint64(OrdLoad64(&gPhaseEagerOpen));
  DisplayString(", longest walk ticks ");
  DisplayUint64(OrdLoad64(&gPhaseEagerMaxTicks));
  DisplayString("\n");
#else
  DisplayString("phase: queued lazy: flipped at their dispatch\n");
#endif
}
#endif  // KRAKEN_PHASE_SELFTEST
#endif  // KRAKEN_PHASE_HS
