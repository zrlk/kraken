/*
 * Kraken EFI stub, x86-64: the phase handshake's first slice (PHASE_HS=1, build.sh): the
 * generation word, the CPUs' and the threads' acknowledgements of it, and
 * the flip at dispatch (phase_x64.h says what it is and is not).
 *
 * The words and who writes them (no C++ ordering: ord_x64.h's routines):
 * - gPhaseGen, the target generation: raised by one (OrdStore64) at each
 *   PhaseFlip; read by OrdLoad64. It only grows. One writer: the one thread
 *   that flips (gPhaseFlipper, taken by Cas64 at its first flip; a PhaseFlip
 *   from any other thread PANICs). The round's arm (PhaseArmRunning, with the
 *   current gPhaseGen) and the cursor wait below are sound only under it.
 * - Cpu::phase_ack: written only by its own CPU, interrupts masked (PhaseAckLocal,
 *   at a dispatch (not in-cycle: fix (A), phase_x64.h), in the round's handler or late), OrdStore64; read by OrdLoad64
 *   (PhaseFlip's check, the report). It only grows:
 *   each write is a later read of gPhaseGen on the same CPU.
 * - gPhaseRoundGen, the generation of the last flip whose round has ended:
 *   raised by PhaseFlip after its round, by compare-exchange (Cas64) to the
 *   larger value, so it only grows (one flipper: kept as it was).
 * - SccTcb::ckpt (the thread's generation): changed only by one
 *   compare-exchange (Cas64) from the value read to the target, so that two
 *   flippers of one thread cannot both win: the dispatch on the thread's own
 *   CPU and, eager, that CPU's walk of its queue in the round's function.
 *   And the running thread's switch-out on an armed CPU.
 * - Cpu::ckpt_pending: written only by its own CPU, interrupts masked
 *   (armed in the round's function, cleared at the switch-out), OrdStore64;
 *   read by the flipper (OrdLoad64). PhaseFlip waits after its round for each
 *   CPU in turn (a cursor) until its ckpt_pending is 0 and, in-cycle, it has
 *   acknowledged: the arm is stored in the round's function, before the CPU's
 *   round_seen (ServeRound: fn, then OrdStore64(round_seen)), which the
 *   flipper loads before it scans (TSO: store->store, load->load); only a
 *   round arms, and no round runs until the flipper returns, so a CPU found
 *   resolved stays resolved. No word shared by the CPUs counts them.
 * - gPhaseCompleteGen, the last generation PhaseFlip found complete (no
 *   thread pending): a Cas64 max, read by OrdLoad64 at each switch-out.
 * - The residue counts (residue, residue_cpus, residue_max), the rounds ended and the eager
 *   walk's longest time: in PhaseStat (below), one block per CPU, raised on the CPU that
 *   names them (Xadd64, or a Cas64 max on that CPU's own block); read only by the report,
 *   summed (PSum) or max-reduced (PMax). So are the in-cycle and late-acknowledgement counts.
 * - Cpu::phase_defer_gen, residue_n, residue_cur (DRIVE_POLICY=in-cycle): written
 *   only by their own CPU, interrupts masked; phase_defer_gen is read by PhaseFlip.
 * - gPhaseCycleEnd: the self-test flipper's last generation of a cycle (OrdStore64).
 */
#include "phase_x64.h"

#if defined(KRAKEN_PHASE_HS) && KRAKEN_PHASE_HS
#include <stdint.h>

#include "debug.h"         // PANIC, DisplayString, DisplayUint64
#include "ord_x64.h"       // OrdLoad64, OrdStore64, Cas64, Xadd64
#include "runtime_x64.h"   // SccTcb, kSavedPreempted
#include "stat_x64.h"      // StatCpu, StatSum: the report's counts, per CPU
#include "thread_x64.h"    // CpuRound, SmpFn
#include "x64.h"           // Cpu, ThisCpuIndex, rdtsc

extern Cpu gCpus[kMaxCpus];       // stub_x64.cc
extern "C" uint32_t gCpuCount;    // stub_x64.cc
extern uint64_t gTicksPerSecond;  // stub_x64.cc

// The bound on PhaseFlip's wait: k slices of progress per queued thread (PhaseProgressOver, the file's end).
[[maybe_unused]] constexpr uint64_t kPhaseWaitK = 8;
// DRIVE_POLICY=in-cycle: a CPU acknowledges only once its mid-block residue and
// its armed running thread are resolved (late, at a switch-out).
#if defined(KRAKEN_DRIVE_POLICY) && KRAKEN_DRIVE_POLICY == 3
constexpr bool kPhaseInCycle = true;
#else
constexpr bool kPhaseInCycle = false;
#endif

static_assert(offsetof(SccTcb, ckpt) == 88, "the thread's generation: the platform-owned ckpt word");

namespace {
uint64_t gPhaseGen;            // the target generation (0: none flipped yet)
// The report's counts: one block per CPU (stat_x64.h), each bumped with Xadd64 on the block
// of the CPU that names it (a dispatch, a switch-out, the round's function, all with
// interrupts masked), read as a sum (PSum).
struct alignas(64) PhaseStat {
  uint64_t flipped;        // threads flipped at their dispatch
  uint64_t dispatch_acks;  // CPU acknowledgements taken at a dispatch
  uint64_t lost;           // compare-exchanges lost to another flipper
  uint64_t round_acks;     // CPU acknowledgements taken in a round
  uint64_t armed;          // Running threads armed in a round
  uint64_t ckpt_stop;      // ... checkpointed at a drive's stop (kSavedPreempted at a safe point)
  uint64_t ckpt_call;      // ... checkpointed at a yield or a park (kSavedAtYield, kSavedAtCall)
  uint64_t mid;            // ... switched out mid-block: not checkpointed, flips at its dispatch
  uint64_t exited;         // ... exited: resolved, never runs again
  uint64_t eager_walked;   // queued threads walked
  uint64_t eager_flipped;  // queued threads checkpointed asleep by the walk
  uint64_t eager_at;       // queued threads the walk found at the generation already
  uint64_t eager_mid;      // queued threads switched out mid-block: skipped
  uint64_t eager_open;     // queued threads with an open frontier: skipped
  uint64_t residue_done;   // residue threads resolved at their switch-out (in-cycle)
  uint64_t residue_under;  // resolutions that found the CPU's residue count at 0 (in-cycle; wanted 0)
  uint64_t late_acks;      // acknowledgements given at a switch-out, once nothing was left (in-cycle)
  uint64_t c3a_declined;   // armed running threads left undriven, one per CPU and generation (PHASE_C3A_TEST)
  uint64_t rounds;           // flips whose round has ended (PhaseFlip)
  uint64_t residue;          // queued threads mid-block below the generation (the round's function, a switch-out)
  uint64_t residue_cpus;     // rounds in which this CPU found any
  uint64_t residue_max;      // the most this CPU found in one round (a Cas64 max)
  uint64_t eager_max_ticks;  // the longest walk of this CPU's queue (TSC ticks; a Cas64 max; PHASE_EAGER)
  uint64_t spare[1];
};
static_assert(sizeof(PhaseStat) == 192, "three lines per CPU");
PhaseStat gPhaseStat[kMaxCpus];
PhaseStat& PSt() { return gPhaseStat[StatCpu()]; }
uint64_t PSum(uint64_t PhaseStat::*f) { return StatSum(gPhaseStat, f); }
uint64_t PMax(uint64_t PhaseStat::*f) { uint64_t m = 0; for (uint32_t i = 0; i < kStatCpus; ++i) { const uint64_t v = StatLoad(&(gPhaseStat[i].*f)); m = v > m ? v : m; } return m; }
uint64_t gPhaseRoundGen;       // the generation of the last such flip
uint64_t gPhaseFlipper;        // the one thread that flips (its TCB; 0 before the first flip)
uint64_t gPhaseCompleteGen;    // The last generation found complete
uint64_t gPhaseMaxWaitTicks;   // the longest wait of one PhaseFlip for its running threads (TSC ticks)
uint64_t gPhaseCycleEnd;       // in-cycle self-test: the last generation of the flipper's last cycle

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

// A thread switched out mid-block below the target may not change CPUs (R-C3): a PANIC.
void PhaseHandOverCheck(const SccTcb* t) {
  if (!PhaseQueuedAtSafePoint(t) && OrdLoad64(&t->ckpt) < OrdLoad64(&gPhaseGen)) {
    PANIC("phase: a thread switched out mid-block below the target handed to another CPU");
  }
}

// The residue: c's queued unit threads below gen switched out in the middle
// of a block, counted in the round's function (none under `always`); returns it.
uint64_t PhaseResidueNote(Cpu& c, uint64_t gen) {
  uint64_t n = 0; KRAKEN_PHASE_RF_WALK(c)
  PhaseQueueEach(c, [&](SccTcb* t) {
    if (OrdLoad64(&t->ckpt) < gen && !PhaseQueuedAtSafePoint(t)) {
#if defined(KRAKEN_PHASE_NEG) && KRAKEN_PHASE_NEG == 14  // PHASE_NEG=handoff_mid: hand a residue thread over
      PhaseHandOverCheck(t);
#endif
      ++n; KRAKEN_PHASE_RF_PUSH(c, t)
    }
  });
  if (n == 0) return 0;
  Xadd64(&PSt().residue, n);
  Xadd64(&PSt().residue_cpus, 1);
  for (uint64_t m = OrdLoad64(&PSt().residue_max); m < n;) {
    const uint64_t was = Cas64(&PSt().residue_max, m, n);
    if (was == m) break;
    m = was;
  }
  return n;
}

// In-cycle: c has put off acknowledging a generation it has not yet given.
bool PhaseCpuPending(const Cpu& c) { return OrdLoad64(&c.phase_defer_gen) > OrdLoad64(&c.phase_ack); }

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
        ++flipped; KRAKEN_PHASE_SCALE_FLIPPED(seen, gen, 2) KRAKEN_MARK_CHECKPOINT(c, t)
      } else {
        Xadd64(&PSt().lost, 1);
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
  Xadd64(&PSt().eager_walked, walked);
  Xadd64(&PSt().eager_flipped, flipped);
  Xadd64(&PSt().eager_at, at);
  Xadd64(&PSt().eager_mid, mid);
  Xadd64(&PSt().eager_open, open);
  const uint64_t d = rdtsc() - t0;
  for (uint64_t m = OrdLoad64(&PSt().eager_max_ticks); m < d;) {
    const uint64_t was = Cas64(&PSt().eager_max_ticks, m, d);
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
#if (defined(KRAKEN_PHASE_NEG) && KRAKEN_PHASE_NEG == 8) || (defined(KRAKEN_PHASE_COLOURS_NEG) && KRAKEN_PHASE_COLOURS_NEG == 4)  // skip_running: nothing is armed
  return;
#endif
  if (c.ckpt_pending == 0) Xadd64(&PSt().armed, 1);
  OrdStore64(&c.ckpt_pending, gen); PhaseProgressStart(c, 0);  // a later flip's arm of a CPU still armed takes the later generation
  c.resched = 1;
  ThreadRetrySoon(c);
}

// The round's function, on every CPU in the scheduler, in its handler (interrupts
// masked): the CPU acknowledges the target, arms its running thread and,
// eager, then checkpoints its own queued threads asleep. Takes no lock and never waits.
// In-cycle (R-C2 (a)): the round arms the drive (R-C4) and the running thread,
// counts the residue once (only while the CPU is not already pending, so a
// count is never replaced), and acknowledges only if nothing is left;
// otherwise the CPU is pending and acknowledges late (PhaseLateAck).
void PhaseRoundInCycle(Cpu& c, uint64_t gen) { KRAKEN_PHASE_A_ROUND(c, gen)
#if !defined(KRAKEN_PHASE_NEG) || KRAKEN_PHASE_NEG != 11  // PHASE_NEG=arm_skip: the drive is never armed
  c.drive_cycle_armed = 1;
#endif
  if (c.residue_n == 0) c.residue_n = PhaseResidueNote(c, gen);
  PhaseArmRunning(c, gen);
#if defined(KRAKEN_PHASE_NEG) && KRAKEN_PHASE_NEG == 12  // PHASE_NEG=residue_ack_early: acknowledge regardless
  const bool now = true;
#else
  const bool now = c.residue_n == 0 && c.ckpt_pending == 0;
#endif
  if (now) {
#if !defined(KRAKEN_PHASE_NEG) || KRAKEN_PHASE_NEG != 16  // PHASE_NEG=round_ack_skip: neither acknowledged nor put off
    if (PhaseAckLocal(c, gen)) Xadd64(&PSt().round_acks, 1); KRAKEN_PHASE_A_ACKED(c)
#endif
  } else {
    PhaseMax(&c.phase_defer_gen, gen); KRAKEN_PHASE_A_PUTOFF(c, gen) PhaseProgressStart(c, RqCount(&c.rq));
  }
}

void PhaseRoundAck(void*) {
  Cpu& c = gCpus[ThisCpuIndex()]; KRAKEN_PHASE_SCALE_ROUND_FN(c)
  const uint64_t gen = OrdLoad64(&gPhaseGen);
  if (kPhaseInCycle) {
    PhaseRoundInCycle(c, gen);
    return;
  }
  // PHASE_NEG=no_ack: the round asks, no CPU answers; ack_skip: nor at a dispatch
#if !defined(KRAKEN_PHASE_NEG) || (KRAKEN_PHASE_NEG != 5 && KRAKEN_PHASE_NEG != 2)
  if (PhaseAckLocal(c, gen)) Xadd64(&PSt().round_acks, 1);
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

// In-cycle: CPU j (in the scheduler) has not yet acknowledged gen (it is pending).
bool PhaseCpuBehind(uint32_t j, uint64_t gen) {
#if defined(KRAKEN_PHASE_NEG) && KRAKEN_PHASE_NEG == 13  // PHASE_NEG=residue_skip: the residue is not waited for
  (void)j;
  (void)gen;
  return false;
#else
  return kPhaseInCycle && OrdLoad64(&gCpus[j].phase_ack) < gen;
#endif
}

// Before the residue bound's PANIC: each CPU behind gen, its counts and its current thread.
void PhaseBehindDump(uint64_t gen) {
  for (uint32_t j = 0; j < gCpuCount; ++j) {
    const Cpu& o = gCpus[j];
    if (OrdLoad64(&o.phase_ack) >= gen) continue;
    const SccTcb* cur = o.current;
    DisplayString("phase: behind: CPU ");
    DisplayUint64(j);
    DisplayString(" ack ");
    DisplayUint64(OrdLoad64(&o.phase_ack));
    DisplayString(" put off ");
    DisplayUint64(OrdLoad64(&o.phase_defer_gen));
    DisplayString(" residue ");
    DisplayUint64(o.residue_n);
    DisplayString(" armed ");
    DisplayUint64(o.ckpt_pending);
    DisplayString(" runs residue ");
    DisplayUint64(o.residue_cur != nullptr && o.residue_cur == cur ? 1 : 0);
    DisplayString(" current unit ");
    DisplayUint64(cur != nullptr && cur->kernel_code == 0 ? 1 : 0);
    DisplayString(" drive armed ");
    DisplayUint64(o.drive_cycle_armed);
    DisplayString(" rip ");
    DisplayUint64(cur != nullptr ? cur->rip : 0);
    DisplayString(" drive active ");
    DisplayUint64(o.drive_active);
    DisplayString(" starts ");
    DisplayUint64(o.drive_starts);
    DisplayString(" stops ");
    DisplayUint64(o.drive_stops);
    DisplayString(" redrives ");
    DisplayUint64(o.drive_redrives);
    DisplayString(" mid starts ");
    DisplayUint64(o.drive_mid_starts);
    DisplayString(" none ");
    DisplayUint64(o.drive_none);
    DisplayString(" refused ");
    DisplayUint64(o.drive_refused);
    DisplayString(" retry queued ");
    DisplayUint64(o.retry_entry.queued);
    DisplayString(" switch retries ");
    DisplayUint64(o.rq_switch_retry);
    DisplayString(" resched ");
    DisplayUint64(o.rq_switch_resched);
    DisplayString(" slice preempts ");
    DisplayUint64(o.preempt_slice);
    DisplayString(" save free ");
    DisplayUint64(o.save_free != nullptr ? 1 : 0);
    DisplayString(" off cycle ");
    DisplayUint64(o.drive_off_cycle);
    DisplayString("\n");
  }
}

void PhaseFlip() {
  // The flipper is kernel code (its CPU is never armed: PhaseArmRunning skips kernel_code).
  if (gCpus[ThisCpuIndex()].current->kernel_code == 0) PANIC("phase: PhaseFlip from a unit thread");
  // One flipper: the first thread to flip owns gPhaseGen; any other thread's flip PANICs.
  const uint64_t me = reinterpret_cast<uint64_t>(gCpus[ThisCpuIndex()].current);
  const uint64_t owner = Cas64(&gPhaseFlipper, 0, me);
  if (owner != 0 && owner != me) PANIC("phase: a second thread flips (gPhaseGen has one writer)");
  const uint64_t gen = OrdLoad64(&gPhaseGen) + 1; KRAKEN_PHASE_COLOUR_FLIP(gen) KRAKEN_PHASE_SCALE_PUBLISH(gen) KRAKEN_MARK_FLIP(gen)  // PHASE_COLOURS: the phase word first
  OrdStore64(&gPhaseGen, gen); KRAKEN_PHASE_ROUND_DELAY()
  CpuRound(&PhaseRoundAck, nullptr);
  // Every CPU the round asked (this one and every CPU in the scheduler) is at gen or past it
  // (in-cycle: or has put it off; it acknowledges once its residue is driven to a stop).
#if !defined(KRAKEN_PHASE_NEG) || KRAKEN_PHASE_NEG != 2  // PHASE_NEG=ack_skip: no CPU acknowledges at all
  const uint32_t self = ThisCpuIndex();
  for (uint32_t j = 0; j < gCpuCount; ++j) {
    if ((j == self || OrdLoad64(&gCpus[j].smp_joined) != 0) && OrdLoad64(&gCpus[j].phase_ack) < gen &&
        !(kPhaseInCycle && OrdLoad64(&gCpus[j].phase_defer_gen) >= gen)) {
      PANIC("phase: a CPU in the scheduler did not acknowledge the round's generation");
    }
  }
#endif
  // Monotonic (a compare-exchange max); with the one flipper above, a plain store would
  // do: kept as it was.
  PhaseMax(&gPhaseRoundGen, gen);
  // Every running thread the round armed is resolved at its switch-out, and
  // (in-cycle) every CPU acknowledges once its residue is driven to a stop. The
  // flipper waits with interrupts enabled. It is kernel code and current here, so
  // this CPU was not armed, and no thread migrates: an armed thread runs on another
  // CPU. Residue may sit on this CPU; it drains because the flipper, a kernel-code
  // thread, is preempted at its slice end (ThreadPreemptCheck retries only a unit
  // thread inside the kernel image), and the slice's pick then runs a residue thread
  // queued here. So the wait never holds up what it waits for, at -smp 1 too.
  const uint64_t t0 = rdtsc();
#if !defined(KRAKEN_PHASE_NEG) || KRAKEN_PHASE_NEG != 10  // PHASE_NEG=no_wait: complete at once
  // No clock bound: CPU j's own progress bounds its wait (PhaseProgressOver, the file's end).
  // A cursor: CPU j's line is re-read only while j is pending; one bound for the whole wait.
  const uint32_t flipper_cpu = ThisCpuIndex();
  for (uint32_t j = 0; j < gCpuCount; ++j) {
    if (j != flipper_cpu && OrdLoad64(&gCpus[j].smp_joined) == 0) continue;
    while (OrdLoad64(&gCpus[j].ckpt_pending) != 0 || PhaseCpuBehind(j, gen)) {
      if (PhaseProgressOver(j, gen)) {
        PhaseProgressLine(j, gen);  // j's progress words; each check below re-reads what it reports
        if (OrdLoad64(&gCpus[j].ckpt_pending) != 0) PANIC("phase: a running thread was not resolved within the wait's bound");
        if (PhaseCpuBehind(j, gen)) {
          PhaseBehindDump(gen);
          PANIC("phase: a CPU's residue was not driven to a stop within the wait's bound");
        }
      }
      __asm__ volatile("pause");
    }
  }
#endif
  PhaseMax(&gPhaseMaxWaitTicks, rdtsc() - t0);
  PhaseMax(&gPhaseCompleteGen, gen); KRAKEN_PHASE_SCALE_COMPLETE(gen, t0) KRAKEN_MARK_FLIP_DONE(gen) KRAKEN_RECLAIM_MARK_END(gen)
  Xadd64(&PSt().rounds, 1);
}

// In-cycle, at t's switch-out on c: the residue thread c ran is resolved once it
// is at a safe point (or exits); any unit thread left mid-block below the
// generation c put off (an armed one, or one a drive could not stop) joins the residue.
void PhaseResidueSwitchOut(Cpu& c, SccTcb* t, bool exiting) { KRAKEN_PHASE_RF_OUT(c, t, exiting)
  const bool mid = !exiting && t->kernel_code == 0 && !PhaseQueuedAtSafePoint(t) &&
                   OrdLoad64(&t->ckpt) < OrdLoad64(&c.phase_defer_gen);
  if (c.residue_cur == t) {
    c.residue_cur = nullptr;
    if (mid) { KRAKEN_PHASE_RF_REPUSH(c, t) return; }  // still mid-block: still counted
    KRAKEN_PHASE_RF_RESOLVED(c, t, exiting) if (c.residue_n == 0) {
      Xadd64(&PSt().residue_under, 1);
    } else {
      --c.residue_n; PhaseProgressReset(c);
      Xadd64(&PSt().residue_done, 1);
    }
  } else if (mid && PhaseCpuPending(c)) {
#if defined(KRAKEN_PHASE_NEG) && KRAKEN_PHASE_NEG == 18  // PHASE_NEG=c3a_skip: an armed one left mid-block is not added
    return;
#endif
    ++c.residue_n; KRAKEN_PHASE_RF_PUSH(c, t)
    Xadd64(&PSt().residue, 1);
  }
}

// In-cycle: once nothing is left on c (no residue, nothing armed), c gives the
// acknowledgement it put off, at the current target: the generation put off (PhaseFlip waits on PhaseCpuBehind).
void PhaseLateAck(Cpu& c) {
  if (c.residue_n != 0 || c.ckpt_pending != 0 || !PhaseCpuPending(c)) return; KRAKEN_PHASE_A_LATE(c)
#if !defined(KRAKEN_PHASE_NEG) || KRAKEN_PHASE_NEG != 15  // PHASE_NEG=late_ack_skip: the late one never comes
  if (PhaseAckLocal(c, OrdLoad64(&gPhaseGen))) Xadd64(&PSt().late_acks, 1); KRAKEN_PHASE_A_ACKED(c) PhaseProgressReset(c);
#endif
}

void PhaseSwitchOut(Cpu& c, SccTcb* t, bool exiting) {
  const uint64_t gen = c.ckpt_pending;
  if (gen != 0) {
    // PhaseFlip marks gen complete only once nothing is pending, and this thread still is.
    if (OrdLoad64(&gPhaseCompleteGen) >= gen) PANIC("phase: a flip completed while a running thread was pending");
    const uint64_t seen = OrdLoad64(&t->ckpt);
    if (exiting) {
      Xadd64(&PSt().exited, 1);
    } else if (seen >= gen) {
      // flipped to gen meanwhile (cannot happen while it runs; counted as a stop)
      Xadd64(&PSt().ckpt_stop, 1);
    } else if (!PhaseQueuedAtSafePoint(t)) {
      Xadd64(&PSt().mid, 1);
    } else if (kPhaseInCycle) {
      // at a safe point; its CPU has not acknowledged, so it is not flipped here: it flips at
      // its next dispatch to what its CPU has acknowledged by then (PhaseLateAck below may give
      // gPhaseGen at once), so it never runs at a generation other than its CPU's
      Xadd64(t->saved == kSavedPreempted ? &PSt().ckpt_stop : &PSt().ckpt_call, 1);
    } else if (Cas64(&t->ckpt, seen, gen) == seen) {
      Xadd64(t->saved == kSavedPreempted ? &PSt().ckpt_stop : &PSt().ckpt_call, 1); KRAKEN_PHASE_SCALE_FLIPPED(seen, gen, 1) KRAKEN_MARK_CHECKPOINT(c, t)
    } else {
      Xadd64(&PSt().lost, 1);
    }
    // Cleared last, as the shared count was lowered last: the flipper may mark gen complete
    // as soon as it sees 0, so the test above must come first.
#if !defined(KRAKEN_PHASE_NEG) || KRAKEN_PHASE_NEG != 9  // PHASE_NEG=no_resolve: the arm is never cleared
    OrdStore64(&c.ckpt_pending, 0); PhaseProgressReset(c);
#endif
  }
  if (kPhaseInCycle) PhaseResidueSwitchOut(c, t, exiting);
  // A unit thread switched out (or exiting) below the last complete generation, and not
  // resolved just now, ran across that flip with no checkpoint (a mid-block one was
  // resolved: it flipped at its dispatch since; an armed one that exits is resolved here).
  if (gen == 0 && t->kernel_code == 0 && OrdLoad64(&t->ckpt) < OrdLoad64(&gPhaseCompleteGen)) {
    PANIC("phase: a running thread switched out behind a complete generation");
  }
  if (kPhaseInCycle) PhaseLateAck(c); KRAKEN_PHASE_A_SWITCHED(c, t, exiting)
}

void PhaseCycleDispatch(Cpu& c, const SccTcb* t, bool pending);

void PhaseDispatch(Cpu& c, SccTcb* t) { PhaseProgressDispatch(c, t);
  // In-cycle the target is the CPU's own acknowledgement (fix (A), phase_x64.h; a dispatch never acknowledges): a
  // residue thread (at it, mid-block) runs on to be driven to its stop, a thread
  // at a safe point runs unflipped, and a new one flips to it.
  const bool pending = kPhaseInCycle && PhaseCpuPending(c);
#if defined(KRAKEN_PHASE_NEG) && KRAKEN_PHASE_NEG == 17  // PHASE_NEG=pending_target: a pending CPU targets gPhaseGen
  const uint64_t gen = (pending || !KRAKEN_PHASE_A) ? OrdLoad64(&gPhaseGen) : OrdLoad64(&c.phase_ack);
#else
  const uint64_t gen = (pending || KRAKEN_PHASE_A) ? OrdLoad64(&c.phase_ack) : OrdLoad64(&gPhaseGen);
#endif
  const uint64_t seen = OrdLoad64(&t->ckpt); KRAKEN_PHASE_A_DISPATCH(c, t, pending, gen, seen)
#if !defined(KRAKEN_PHASE_NEG) || KRAKEN_PHASE_NEG != 1  // PHASE_NEG=no_lazy: no flip at all
  if (seen < gen) {
    if (PhaseFrontierOpen(t)) PANIC("phase: an unflipped thread dispatched while its frontier is open");
    if (!PhaseQueuedAtSafePoint(t)) {
      PANIC("phase: a thread switched out in the middle of a block on the lazy path");
    }
#if !defined(KRAKEN_PHASE_NEG) || KRAKEN_PHASE_NEG != 2  // PHASE_NEG=ack_skip: the thread passes its CPU
    if (PhaseAckLocal(c, gen)) Xadd64(&PSt().dispatch_acks, 1); KRAKEN_PHASE_A_ACKED(c)
#endif
    if (Cas64(&t->ckpt, seen, gen) == seen) {
      Xadd64(&PSt().flipped, 1); KRAKEN_PHASE_SCALE_FLIPPED(seen, gen, 0) KRAKEN_MARK_CHECKPOINT(c, t)
    } else {
      Xadd64(&PSt().lost, 1);
    }
  }
#else
  (void)gen;
  (void)seen;
#endif
  KRAKEN_MARK_SCAN_WAIT(t, pending, seen, gen) const uint64_t ack = OrdLoad64(&c.phase_ack), now = OrdLoad64(&t->ckpt);
  if (now < gen) PANIC("phase: a thread dispatched with a generation older than the target");
  if (now < ack) PANIC("phase: a thread dispatched with a generation older than its CPU's");
  if (now > ack) PANIC("phase: a thread dispatched with a generation newer than its CPU's");
  KRAKEN_PHASE_COLOUR_DISPATCH(t, now) if (kPhaseInCycle) PhaseCycleDispatch(c, t, pending);
}

// In-cycle, after t's dispatch on c: t is c's residue thread if c is pending and
// t mid-block; and once the self-test's cycle has ended and nothing is left on c,
// c's drive is disarmed (R-C1), so that new residue can arise for the next flip.
void PhaseCycleDispatch(Cpu& c, const SccTcb* t, bool pending) {
  if (pending && t->kernel_code == 0 && !PhaseQueuedAtSafePoint(t)) { c.residue_cur = t; KRAKEN_PHASE_RF_DISPATCHED(c, t) }  // retry: KRAKEN_PHASE_RESUME_MID
  const uint64_t end = OrdLoad64(&gPhaseCycleEnd);
  if (!pending && c.residue_n == 0 && c.ckpt_pending == 0 && end != 0 && end >= OrdLoad64(&c.phase_ack)) {
    c.drive_cycle_armed = 0;
  }
}

void PhaseHandOver(const Cpu& c, const SccTcb* t) {
  (void)c; KRAKEN_PHASE_A_HAND_OVER(c, t)
  PhaseHandOverCheck(t);
}

#if defined(KRAKEN_PHASE_C3A_TEST) && KRAKEN_PHASE_C3A_TEST
namespace {
uint64_t gPhaseC3aGen[kMaxCpus];  // per CPU: the armed generation whose drive was declined
}  // namespace

// PHASE_C3A_TEST (DriveStart, interrupts masked, on c): once per armed generation on
// each CPU, the drive declines the armed running thread, which is then switched out
// mid-block on its pending CPU: the arm's hand-over to the residue (PhaseResidueSwitchOut).
bool PhaseC3aDecline(Cpu& c) {
  const uint64_t gen = c.ckpt_pending;
  const uint64_t i = static_cast<uint64_t>(&c - &gCpus[0]);
  if (gen == 0 || gPhaseC3aGen[i] == gen) return false;
  gPhaseC3aGen[i] = gen;
  Xadd64(&PSt().c3a_declined, 1);
  return true;
}
#endif

#if defined(KRAKEN_PHASE_SELFTEST) && KRAKEN_PHASE_SELFTEST
SccTcb* KernelSpawnDetached(const void* entry, uint64_t arg);  // thread_x64.cc

namespace {
uint64_t gPhaseFlips;  // flips done by the flipping thread

// The flipping thread (a kernel thread on the boot CPU, not counted live):
// KRAKEN_PHASE_FLIPS flips (PhaseFlip), KRAKEN_PHASE_FLIP_US apart. Then it
// spins.
[[noreturn]] KRAKEN_SCC_ABI void PhaseFlipper(uint64_t) {
  const uint64_t gap = gTicksPerSecond / 1000000 * KRAKEN_PHASE_FLIP_US; KRAKEN_PHASE_COLOUR_WAIT_OPEN() KRAKEN_MARK_TW_TIME_CHECK() KRAKEN_GC_DRIVER_LOOP()
  for (uint64_t i = 0; i < KRAKEN_PHASE_FLIPS; ++i) {
    const uint64_t until = rdtsc() + gap;
    while (rdtsc() < until) __asm__ volatile("pause");
    PhaseFlip();
    OrdStore64(&gPhaseFlips, i + 1);
    // in-cycle: a cycle ends every 4 flips (R-C1); the CPUs disarm at their next dispatch
    if (kPhaseInCycle && (i + 1) % 4 == 0) OrdStore64(&gPhaseCycleEnd, OrdLoad64(&gPhaseCompleteGen));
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
  KernelSpawnDetached(reinterpret_cast<const void*>(&PhaseFlipper), 0); KRAKEN_PHASE_COLOUR_START()
#if defined(KRAKEN_PHASE_NEG) && KRAKEN_PHASE_NEG == 19  // PHASE_NEG=two_flippers: a second flipping thread
  KernelSpawnDetached(reinterpret_cast<const void*>(&PhaseFlipper), 0);
#endif
#if defined(KRAKEN_PHASE_EAGER) && KRAKEN_PHASE_EAGER
  KernelSpawnDetached(reinterpret_cast<const void*>(&PhaseCompanion), 0);
#endif
}

void PhaseReport() {
  const uint64_t gen = OrdLoad64(&gPhaseGen); KRAKEN_PHASE_COLOUR_REPORT() KRAKEN_PHASE_SCALE_REPORT() KRAKEN_MARK_REPORT() KRAKEN_RECLAIM_REPORT() KRAKEN_ALLOC_REPORT() KRAKEN_ALLOC_PLACE_REPORT() KRAKEN_MARK_CLAMP_REPORT()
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
  DisplayUint64(PSum(&PhaseStat::flipped));
  DisplayString(", CPU acknowledgements at dispatch ");
  DisplayUint64(PSum(&PhaseStat::dispatch_acks));
  DisplayString(", lost flips ");
  DisplayUint64(PSum(&PhaseStat::lost));
  DisplayString("\n");
  const uint64_t last = OrdLoad64(&gPhaseRoundGen);
  uint64_t past = 0;
  for (uint32_t j = 0; j < gCpuCount; ++j) past += OrdLoad64(&gCpus[j].phase_ack) >= last ? 1 : 0;
  DisplayString("phase: rounds ended ");
  DisplayUint64(PSum(&PhaseStat::rounds));
  DisplayString(", acknowledgements in a round ");
  DisplayUint64(PSum(&PhaseStat::round_acks));
  DisplayString(", CPUs at or past the last ended round's generation ");
  DisplayUint64(past);
  DisplayString(" of ");
  DisplayUint64(gCpuCount);
  DisplayString("\n");
  DisplayString("phase: running armed ");
  DisplayUint64(PSum(&PhaseStat::armed));
  DisplayString(", checkpointed at a stop ");
  DisplayUint64(PSum(&PhaseStat::ckpt_stop));
  DisplayString(", at a yield or park ");
  DisplayUint64(PSum(&PhaseStat::ckpt_call));
  DisplayString(", mid-block ");
  DisplayUint64(PSum(&PhaseStat::mid));
  DisplayString(", exited ");
  DisplayUint64(PSum(&PhaseStat::exited));
  DisplayString(", pending ");
  uint64_t armed_now = 0;  // the CPUs still armed (0 once every flip is complete)
  for (uint32_t j = 0; j < gCpuCount; ++j) armed_now += OrdLoad64(&gCpus[j].ckpt_pending) != 0 ? 1 : 0;
  DisplayUint64(armed_now);
  DisplayString(", complete generation ");
  DisplayUint64(OrdLoad64(&gPhaseCompleteGen));
  DisplayString(", longest wait ticks ");
  DisplayUint64(OrdLoad64(&gPhaseMaxWaitTicks));
  DisplayString("\n");
  DisplayString("phase: residue mid-block queued below the generation ");
  DisplayUint64(PSum(&PhaseStat::residue));
  DisplayString(", CPUs in a round with any ");
  DisplayUint64(PSum(&PhaseStat::residue_cpus));
  DisplayString(", most on one CPU ");
  DisplayUint64(PMax(&PhaseStat::residue_max));
  DisplayString(", resolved ");
  DisplayUint64(PSum(&PhaseStat::residue_done));
  DisplayString(", late acknowledgements ");
  DisplayUint64(PSum(&PhaseStat::late_acks));
  DisplayString(", count underflows ");
  DisplayUint64(PSum(&PhaseStat::residue_under));
  DisplayString("\n");
#if defined(KRAKEN_PHASE_EAGER) && KRAKEN_PHASE_EAGER
  DisplayString("phase: queued eager: walked ");
  DisplayUint64(PSum(&PhaseStat::eager_walked));
  DisplayString(", checkpointed asleep ");
  DisplayUint64(PSum(&PhaseStat::eager_flipped));
  DisplayString(", at the generation already ");
  DisplayUint64(PSum(&PhaseStat::eager_at));
  DisplayString(", mid-block skipped ");
  DisplayUint64(PSum(&PhaseStat::eager_mid));
  DisplayString(", open frontier skipped ");
  DisplayUint64(PSum(&PhaseStat::eager_open));
  DisplayString(", longest walk ticks ");
  DisplayUint64(PMax(&PhaseStat::eager_max_ticks));
  DisplayString("\n");
#else
  DisplayString("phase: queued lazy: flipped at their dispatch\n");
#endif
  KRAKEN_PHASE_A_REPORT() KRAKEN_PHASE_RF_REPORT()
#if defined(KRAKEN_PHASE_C3A_TEST) && KRAKEN_PHASE_C3A_TEST
  DisplayString("phase: armed running threads left undriven (test) ");
  DisplayUint64(PSum(&PhaseStat::c3a_declined));
  DisplayString("\n");
#endif
  PhaseProgressReport(); }
#endif  // KRAKEN_PHASE_SELFTEST

#if defined(KRAKEN_DRIVE_POLICY) && KRAKEN_DRIVE_POLICY == 3 && defined(KRAKEN_PHASE_SELFTEST) && KRAKEN_PHASE_SELFTEST
// The in-cycle self-test's view of fix (A) (phase_x64.h). Its counts, one block per CPU (as
// PhaseStat), read by the report and by the line before the lazy path's PANIC:
// - the windows: dispatches on a CPU not pending whose acknowledgement is below gPhaseGen (its
//   round has not landed), of a unit thread below gPhaseGen, mid-block or at a safe point (the
//   old dispatch would have flipped such a thread to gPhaseGen, a mid-block one at the lazy
//   path's PANIC, a safe-point one acknowledging gPhaseGen ahead of the round);
// - the two-step shape: a round entered on a CPU already acknowledged at or past its
//   generation (a dispatch outran the round); the CPU's last such generation is kept;
// - at the lazy path's PANIC (a mid-block unit thread below the target): V1 on a CPU not
//   pending, otherwise pending (the two-step path's end when the same CPU's round was outrun
//   at the generation it now targets).
// The checks (PHASE_NEG none or dispatch_ack_trip): the round's entry (no acknowledgement at or
// past its generation, no residue on a CPU not pending), each acknowledgement (no queued unit
// thread mid-block below it), each switch-out (the thread not left mid-block below its CPU's
// acknowledgement), each hand-over (not newer than the CPU's acknowledgement), the AP join
// (no flip yet). The late acknowledgement's invariant (gPhaseGen == phase_defer_gen: the
// flip for g waits while the CPU is below g, PhaseCpuBehind, and the CPU's put-off
// generation is the last round's) is checked except under no_wait, residue_skip and
// two_flippers, whose flippers do not wait (or are refused first).
namespace {
#if !defined(KRAKEN_PHASE_NEG) || KRAKEN_PHASE_NEG == 0 || KRAKEN_PHASE_NEG == 21
constexpr bool kPhaseACheck = true;
#else
constexpr bool kPhaseACheck = false;
#endif
struct alignas(64) PhaseAStat {
  uint64_t win_mid;    // windows: mid-block
  uint64_t win_safe;   // windows: at a safe point
  uint64_t outrun;     // rounds entered at or past their generation (the two-step shape)
  uint64_t v1;         // lazy path's PANIC on a CPU not pending (the V1 shape)
  uint64_t pend;       // lazy path's PANIC on a pending CPU
  uint64_t outrun_gen; // this CPU's last outrun generation (0: none)
  uint64_t mid_gen;    // gPhaseGen at this CPU's last mid-block window (0: none)
  uint64_t safe_gen;   // gPhaseGen at this CPU's last safe-point window (0: none)
  uint64_t outrun_pend; // outrun rounds then left pending by their residue count (the two-step's pending path)
};
static_assert(sizeof(PhaseAStat) == 128, "two lines per CPU");
PhaseAStat gPhaseAStat[kMaxCpus];
PhaseAStat& PASt() { return gPhaseAStat[StatCpu()]; }
uint64_t PASum(uint64_t PhaseAStat::*f) { return StatSum(gPhaseAStat, f); }

void PhaseAShapes(const char* what) {
  DisplayString(what);
  DisplayString("windows mid-block ");
  DisplayUint64(PASum(&PhaseAStat::win_mid));
  DisplayString(", at a safe point ");
  DisplayUint64(PASum(&PhaseAStat::win_safe));
  DisplayString(", rounds outrun ");
  DisplayUint64(PASum(&PhaseAStat::outrun));
  DisplayString(", lazy-path V1 ");
  DisplayUint64(PASum(&PhaseAStat::v1));
  DisplayString(", lazy-path pending ");
  DisplayUint64(PASum(&PhaseAStat::pend));
  DisplayString(", outrun then pending ");
  DisplayUint64(PASum(&PhaseAStat::outrun_pend));
  DisplayString("\n");
}
}  // namespace

void PhaseARound(Cpu& c, uint64_t gen) {
  if (OrdLoad64(&c.phase_ack) >= gen) {
    Xadd64(&PASt().outrun, 1);
    OrdStore64(&PASt().outrun_gen, gen);
    if (kPhaseACheck) PANIC("phase: a round found its CPU acknowledged at or past its generation (a dispatch outran it)");
  }
  if (kPhaseACheck && c.residue_n != 0 && !PhaseCpuPending(c)) PANIC("phase: a round found residue on a CPU not pending");
}

void PhaseAPutOff(const Cpu& c, uint64_t gen) {
  if (c.residue_n != 0 && OrdLoad64(&PASt().outrun_gen) == gen) Xadd64(&PASt().outrun_pend, 1);
}

void PhaseAAcked(Cpu& c) {
  if (!kPhaseACheck) return;
  const uint64_t ack = OrdLoad64(&c.phase_ack);
  uint64_t below = 0;
  PhaseQueueEach(c, [&](SccTcb* t) {
    if (t->kernel_code == 0 && !PhaseQueuedAtSafePoint(t) && OrdLoad64(&t->ckpt) < ack) ++below;
  });
  if (below != 0) PANIC("phase: a CPU acknowledged a generation with a queued thread mid-block below it");
}

void PhaseALate(const Cpu& c) {
#if !defined(KRAKEN_PHASE_NEG) || (KRAKEN_PHASE_NEG != 10 && KRAKEN_PHASE_NEG != 13 && KRAKEN_PHASE_NEG != 19)
  if (OrdLoad64(&gPhaseGen) != OrdLoad64(&c.phase_defer_gen)) {
    PANIC("phase: a late acknowledgement found the target other than the generation its CPU put off");
  }
#else
  (void)c;
#endif
}

void PhaseASwitched(const Cpu& c, const SccTcb* t, bool exiting) {
  if (kPhaseACheck && !exiting && t->kernel_code == 0 && !PhaseQueuedAtSafePoint(t) &&
      OrdLoad64(&t->ckpt) < OrdLoad64(&c.phase_ack)) {
    PANIC("phase: a thread switched out mid-block below its CPU's acknowledgement");
  }
}

void PhaseADispatch(Cpu& c, const SccTcb* t, bool pending, uint64_t target, uint64_t seen) {
  if (t->kernel_code != 0) return;
  const bool mid = !PhaseQueuedAtSafePoint(t);
  const uint64_t gp = OrdLoad64(&gPhaseGen);
  if (!pending && OrdLoad64(&c.phase_ack) < gp && seen < gp) {
    Xadd64(mid ? &PASt().win_mid : &PASt().win_safe, 1);
    OrdStore64(mid ? &PASt().mid_gen : &PASt().safe_gen, gp);
  }
  if (mid && seen < target) {  // the lazy path's PANIC follows
    Xadd64(pending ? &PASt().pend : &PASt().v1, 1);
    PhaseAShapes("phase: shapes at the lazy path: ");
    DisplayString(pending ? "phase: lazy path pending on CPU " : "phase: lazy path V1 on CPU ");
    DisplayUint64(ThisCpuIndex());
    DisplayString(" target ");
    DisplayUint64(target);
    DisplayString(" seen ");
    DisplayUint64(seen);
    DisplayString(" gen ");
    DisplayUint64(gp);
    DisplayString(" outrun at ");
    DisplayUint64(OrdLoad64(&PASt().outrun_gen));
    DisplayString("\n");
    // This CPU's own windows (the shapes line sums all CPUs): V1 is a mid-block window at this
    // dispatch; the two-step (outrun at == target) follows a safe-point window at the target.
    DisplayString("phase: lazy path windows on this CPU: mid-block ");
    DisplayUint64(OrdLoad64(&PASt().win_mid));
    DisplayString(" (last at ");
    DisplayUint64(OrdLoad64(&PASt().mid_gen));
    DisplayString("), at a safe point ");
    DisplayUint64(OrdLoad64(&PASt().win_safe));
    DisplayString(" (last at ");
    DisplayUint64(OrdLoad64(&PASt().safe_gen));
    DisplayString(")\n");
  }
}

void PhaseAHandOver(const Cpu& c, const SccTcb* t) {
  if (kPhaseACheck && OrdLoad64(&t->ckpt) > OrdLoad64(&c.phase_ack)) {
    PANIC("phase: a thread handed to a CPU with a generation newer than the CPU's");
  }
}

void PhaseAApJoin() {
  if (OrdLoad64(&gPhaseGen) != 0) PANIC("phase: a CPU joined after the first flip");
}

#if defined(KRAKEN_PHASE_ROUND_DELAY_US) && KRAKEN_PHASE_ROUND_DELAY_US
void PhaseRoundDelay() {
  const uint64_t until = rdtsc() + gTicksPerSecond / 1000000 * KRAKEN_PHASE_ROUND_DELAY_US;
  while (rdtsc() < until) __asm__ volatile("pause");
}
#endif

void PhaseAReport() { PhaseAShapes("phase: shapes: "); }
#endif  // in-cycle self-test
#endif  // KRAKEN_PHASE_HS

#if defined(KRAKEN_PHASE_HS) && KRAKEN_PHASE_HS
// PhaseFlip's wait is bounded by progress, not by seconds (kPhaseWaitK above). Each CPU
// keeps a progress clock P (Cpu::wd_p: written only by its own CPU, interrupts masked, OrdStore64;
// read by the flipper, OrdLoad64). While the CPU is armed or pending, each dispatch and each
// preemption check that could switch (ThreadPreemptCheck past both refusals: KRAKEN_PHASE_ACCRUE)
// adds the time since the last such event, at most one slice; time in a routine or in the kernel
// image adds nothing. The round's arm (base 0) and put-off (base = the queued count) start it: P = 0,
// the joins snapshot J0, the dispatch stamp and c's tick (thread_x64.cc, PhaseTickLink: a check
// each slice while c is armed or pending). A resolved residue thread, the arm's clear and the late
// acknowledgement reset it. The wait PANICs (the :424 or :427 line, as each re-read selects) once
// P passes k * (base + joins since + 1) slices + E-2's lag bound (50 slices) on a pending CPU, or,
// on an armed one, after more than 2 dispatches since the arm or with P past k + 50 slices.
// Writes: P first, then the snapshots; the wait reads the snapshots first, then P (TSO), so a P
// it reads is never older than the snapshots it judges it by.
namespace {
uint64_t gPhaseWdMaxPm;  // the largest P the wait saw, per mille of its budget (the flipper's)
// PhaseProgressDispatch's checked dispatches per CPU (its own row, interrupts masked): a unit
// thread of weight kRqW0, a kernel thread (kernel_code, weight kRqW0), a driver.
uint64_t gPhaseWdClass[kMaxCpus][3];
uint64_t PhaseSliceTicksHere() { return gTicksPerSecond / (1000000 / KRAKEN_SLICE_US); }
uint64_t PhaseArmedBudget(uint64_t s) { return kPhaseWaitK * s + 50 * s; }
uint64_t PhasePendingBudget(const Cpu& o, uint64_t s) {
  const uint64_t dj = OrdLoad64(&o.rq.joins) - OrdLoad64(&o.wd_j0);
  return kPhaseWaitK * (OrdLoad64(&o.wd_q0) + dj + 1) * s + 50 * s;
}
}  // namespace

void PhaseProgressReset(Cpu& c) {
  OrdStore64(&c.wd_p, 0);
  c.wd_last = rdtsc();
  OrdStore64(&c.wd_j0, c.rq.joins);
  OrdStore64(&c.wd_disp0, c.wd_disp);
}

void PhaseProgressStart(Cpu& c, uint64_t q0) {
  PhaseProgressReset(c);
  OrdStore64(&c.wd_q0, q0);
  PhaseTickLink(c);
}

void PhaseProgressAccrue(Cpu& c) {
  if (c.ckpt_pending == 0 && !PhaseCpuPending(c)) return;
  const uint64_t now = rdtsc(), s = PhaseSliceTicksHere();
  uint64_t d = now - c.wd_last;
  if (d > s) d = s;  // one event adds at most one slice: a late timer or a host stall adds no more
  c.wd_last = now;
  OrdStore64(&c.wd_p, c.wd_p + d);
}

// The budget counts slices per queued thread, so it holds only while no thread is lighter than
// kRqW0 (a lighter residue thread waits longer than k * Q slices): every dispatched thread has
// weight kRqW0 or a driver's (kPhaseDriverWeight = thread_x64.cc kDriverWeight, whose 100 us
// requests add only the time they ran: the accrual is capped). With arbitrary weights the budget
// must become weight-based (sum of w / w_residue).
void PhaseProgressDispatch(Cpu& c, const SccTcb* t) {
  const uint64_t w = t->rq.weight;
  if (!(w >= kRqW0 && (w == kRqW0 || w == kPhaseDriverWeight))) PANIC("phase: a thread dispatched with a weight the progress bound does not cover");
  OrdStore64(&c.wd_disp, c.wd_disp + 1);
  uint64_t* n = gPhaseWdClass[ThisCpuIndex()];
  ++n[w == kPhaseDriverWeight ? 2 : (t->kernel_code != 0 ? 1 : 0)];
  PhaseProgressAccrue(c);
}

bool PhaseProgressOver(uint32_t j, uint64_t gen) {
  const Cpu& o = gCpus[j];
  const uint64_t s = PhaseSliceTicksHere();
  const bool armed = OrdLoad64(&o.ckpt_pending) != 0, behind = PhaseCpuBehind(j, gen);
  const uint64_t budget = behind ? PhasePendingBudget(o, s) : PhaseArmedBudget(s);
  const uint64_t disp0 = OrdLoad64(&o.wd_disp0), disp = OrdLoad64(&o.wd_disp);
  const uint64_t p = OrdLoad64(&o.wd_p);
  PhaseMax(&gPhaseWdMaxPm, p * 1000 / budget);
  // Re-read last: no round arms or puts off during the wait, so a CPU still armed (or behind)
  // now was so at the first read too, and the words above are its own (the flipper may have
  // been preempted between the reads: a CPU resolved meanwhile is never judged by stale words).
  if (armed && OrdLoad64(&o.ckpt_pending) != 0 && (disp - disp0 > 2 || p > PhaseArmedBudget(s))) return true;
  return behind && PhaseCpuBehind(j, gen) && p > budget;
}

void PhaseProgressLine(uint32_t j, uint64_t gen) {
  const Cpu& o = gCpus[j];
  const uint64_t s = PhaseSliceTicksHere();
  const uint64_t pending = PhasePendingBudget(o, s), dj = OrdLoad64(&o.rq.joins) - OrdLoad64(&o.wd_j0);
  const uint64_t dd = OrdLoad64(&o.wd_disp) - OrdLoad64(&o.wd_disp0);
  DisplayString("phase: progress: CPU ");
  DisplayUint64(j);
  DisplayString(" progress ");
  DisplayUint64(OrdLoad64(&o.wd_p));
  DisplayString(" pending budget ");
  DisplayUint64(pending);
  DisplayString(" armed budget ");
  DisplayUint64(PhaseArmedBudget(s));
  DisplayString(" queued at the start ");
  DisplayUint64(OrdLoad64(&o.wd_q0));
  DisplayString(" joins since ");
  DisplayUint64(dj);
  DisplayString(" dispatches since ");
  DisplayUint64(dd);
  DisplayString(" armed ");
  DisplayUint64(OrdLoad64(&o.ckpt_pending));
  DisplayString(" behind ");
  DisplayUint64(PhaseCpuBehind(j, gen) ? 1 : 0);
  DisplayString(" slice ticks ");
  DisplayUint64(s);
  DisplayString("\n");
}

#if defined(KRAKEN_PHASE_NEG) && KRAKEN_PHASE_NEG == 22
// PHASE_NEG=residue_starve (PickNext, interrupts masked, on c): a pick that is a counted residue
// thread of pending c leaves the queue for good (it never runs again) while another is queued
// (the row keeps other threads runnable on c); the next is picked.
SccTcb* PhaseStarvePick(Cpu& c) {
  for (;;) {
    RqNode* n = RqPickNext(&c.rq, rdtsc());
    if (n == nullptr) return nullptr;
    SccTcb* t = reinterpret_cast<SccTcb*>(reinterpret_cast<uint8_t*>(n) - offsetof(SccTcb, rq));
    if (!PhaseCpuPending(c) || t->kernel_code != 0 || PhaseQueuedAtSafePoint(t) ||
        OrdLoad64(&t->ckpt) >= OrdLoad64(&c.phase_defer_gen) || c.rq.root == nullptr) {
      return t;
    }
    RqLeaveCurr(&c.rq);
  }
}
#endif

#if defined(KRAKEN_PHASE_SELFTEST) && KRAKEN_PHASE_SELFTEST
#if defined(KRAKEN_PHASE_SPIN_TEST) && KRAKEN_PHASE_SPIN_TEST
namespace {
uint64_t gPhaseSpinOnce, gPhaseSpinCpu, gPhaseSpinTicks, gPhaseSpinArmed, gPhaseSpinPm;
}  // namespace

// PHASE_SPIN_TEST (SccRtPark's entry, interrupts on, in the routine): once, on a CPU other than
// the flipper's (the boot CPU's before the first flip), the routine spins one second. Flips in it
// arm the CPU; time in a routine is no progress, so P stays below the armed budget (no PANIC).
void PhaseSpinTest() {
  const uint32_t i = ThisCpuIndex();
  const SccTcb* f = reinterpret_cast<const SccTcb*>(OrdLoad64(&gPhaseFlipper));
  if ((f != nullptr ? f->cpu_home : 0) == i || OrdLoad64(&gPhaseSpinOnce) != 0 || Cas64(&gPhaseSpinOnce, 0, 1) != 0) return;
  const Cpu& c = gCpus[i];
  const uint64_t t0 = rdtsc(), end = t0 + gTicksPerSecond;
  uint64_t armed = 0, p = 0;
  while (rdtsc() < end) {
    if (OrdLoad64(&c.ckpt_pending) != 0) {
      armed = 1;
      const uint64_t q = OrdLoad64(&c.wd_p);
      p = q > p ? q : p;
    }
    __asm__ volatile("pause");
  }
  OrdStore64(&gPhaseSpinCpu, i);
  OrdStore64(&gPhaseSpinArmed, armed);
  OrdStore64(&gPhaseSpinPm, p * 1000 / PhaseArmedBudget(PhaseSliceTicksHere()));
  OrdStore64(&gPhaseSpinTicks, rdtsc() - t0);
}
#endif

void PhaseProgressReport() {
  DisplayString("phase: progress bound k ");
  DisplayUint64(kPhaseWaitK);
  DisplayString(", slice ticks ");
  DisplayUint64(PhaseSliceTicksHere());
  DisplayString(", largest progress per mille of its budget ");
  DisplayUint64(OrdLoad64(&gPhaseWdMaxPm));
  uint64_t n[3] = {0, 0, 0};
  for (uint32_t j = 0; j < kMaxCpus; ++j) {
    for (uint32_t i = 0; i < 3; ++i) n[i] += gPhaseWdClass[j][i];
  }
  DisplayString(", checked dispatches: unit ");
  DisplayUint64(n[0]);
  DisplayString(", kernel ");
  DisplayUint64(n[1]);
  DisplayString(", driver ");
  DisplayUint64(n[2]);
  DisplayString("\n");
#if defined(KRAKEN_PHASE_SPIN_TEST) && KRAKEN_PHASE_SPIN_TEST
  const SccTcb* f = reinterpret_cast<const SccTcb*>(OrdLoad64(&gPhaseFlipper));
  DisplayString("phase: spin test CPU ");
  DisplayUint64(OrdLoad64(&gPhaseSpinCpu));
  DisplayString(", flipper's CPU ");
  DisplayUint64(f != nullptr ? f->cpu_home : 0);
  DisplayString(", spun ticks ");
  DisplayUint64(OrdLoad64(&gPhaseSpinTicks));
  DisplayString(" of ticks per second ");
  DisplayUint64(gTicksPerSecond);
  DisplayString(", armed during it ");
  DisplayUint64(OrdLoad64(&gPhaseSpinArmed));
  DisplayString(", largest progress per mille of the armed budget ");
  DisplayUint64(OrdLoad64(&gPhaseSpinPm));
  DisplayString("\n");
#endif
}
#endif  // KRAKEN_PHASE_SELFTEST
#endif  // KRAKEN_PHASE_HS

#if defined(KRAKEN_PHASE_HS) && KRAKEN_PHASE_HS
#if defined(KRAKEN_PHASE_RESIDUE_FIRST) && KRAKEN_PHASE_RESIDUE_FIRST
// Residue-first dispatch with a token bucket (phase_x64.h, PHASE_RESIDUE_FIRST). All on
// c, interrupts masked. The list: c's counted residue threads waiting for an out-of-turn pick,
// doubly linked through the TCB's kernel_spare2 (free here: only DOMAINS uses it, and PHASE_HS
// refuses DOMAINS): [0] next, [1] prev, [2] the ticks the thread has run as c's residue thread
// since it was last resolved (its D so far), [3] 1 while listed. Filled where the residue is
// counted (the round's walk, PhaseResidueNote; a mid-block switch-out, PhaseResidueSwitchOut's
// second branch) and where c's residue thread is switched out still mid-block (back on the
// tail); every dispatch of a listed thread as c's residue thread unlinks it (n1), so the list
// is a subset of the count (rf_n <= residue_n) and never holds a running thread.
// Tokens: rate f = 1/PHASE_RF_FRAC, burst B = PHASE_RF_BURST_US; a pick needs B/8; the run is
// cut at the tokens held (PhaseRfExpire at each interrupt's check, every kRetryUs while it
// runs: KRAKEN_PHASE_RETRY); its ticks are taken at the switch-out (tokens may go negative).
// The check (independent of the tokens): S = out-of-turn ticks, X = FRAC*S - now (u64 ticks
// times FRAC, signed; no wrap in a boot), M = the least X at a switch-in (taken before the
// run). X - M at a switch-out is FRAC times the most any window ending there exceeded f*t.
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
#error "PHASE_RESIDUE_FIRST uses kernel_spare2 [0, 4), which DOMAINS owns"
#endif
#ifndef KRAKEN_PHASE_RF_FRAC
#define KRAKEN_PHASE_RF_FRAC 8
#endif
#ifndef KRAKEN_PHASE_RF_BURST_US
#define KRAKEN_PHASE_RF_BURST_US KRAKEN_PHASE_FLIP_US
#endif
static_assert(offsetof(SccTcb, kernel_spare2) == 464, "the list's words: kernel_spare2 [0, 4)");
namespace {
// The gross bound in the check: a window's out-of-turn ticks past f*t + B + this PANIC. A
// test-image constant (the thread self-test's quantum tolerance under TCG); the fine bound is
// the row's: the worst window excess over B at most the largest single run's overrun.
constexpr uint64_t kRfEpsUs = 50000;
struct alignas(64) PhaseRfStat {
  uint64_t picks;          // out-of-turn picks
  uint64_t refused;        // picks declined: the resume would not arm the drive
  uint64_t budget_hits;    // hard stops (the tokens spent before the thread's stop)
  uint64_t wake_cuts;      // out-of-turn runs during which a wake preemption was taken
  uint64_t forced;         // preemption checks that switched for a due pick (KRAKEN_PHASE_FORCED)
  uint64_t ticks;          // out-of-turn ticks
  uint64_t debt;           // the most tokens owed after a run (a max)
  uint64_t excess;         // the most a window exceeded f*t, times FRAC (a max)
  uint64_t overrun;        // the most a run went past its hard stop (a max)
  uint64_t pp_runs;        // the most out-of-turn picks in one pending period (a max)
  uint64_t r_max;          // the longest list (a max)
  uint64_t d_max;          // the longest D of a resolved residue thread (a max)
  uint64_t d_sum;          // the D of resolved residue threads, summed
  uint64_t d_n;            // and their number
  uint64_t listed;         // threads listed (counted as residue)
  uint64_t relisted;       // residue threads switched out still mid-block and listed again
};
static_assert(sizeof(PhaseRfStat) % 64 == 0, "whole lines per CPU");
PhaseRfStat gPhaseRfStat[kMaxCpus];
PhaseRfStat& RSt() { return gPhaseRfStat[StatCpu()]; }
uint64_t RSum(uint64_t PhaseRfStat::*f) { return StatSum(gPhaseRfStat, f); }
uint64_t RMax(uint64_t PhaseRfStat::*f) { uint64_t m = 0; for (uint32_t i = 0; i < kStatCpus; ++i) { const uint64_t v = StatLoad(&(gPhaseRfStat[i].*f)); m = v > m ? v : m; } return m; }
uint64_t& RfNext(SccTcb* t) { return t->kernel_spare2[0]; }
uint64_t& RfPrev(SccTcb* t) { return t->kernel_spare2[1]; }
uint64_t& RfAcc(SccTcb* t) { return t->kernel_spare2[2]; }
uint64_t RfListed(const SccTcb* t) { return t->kernel_spare2[3]; }
void RfSetListed(SccTcb* t, uint64_t v) { t->kernel_spare2[3] = v; }
uint64_t RfUs() { return gTicksPerSecond / 1000000; }
int64_t RfBurst() { return static_cast<int64_t>(RfUs() * KRAKEN_PHASE_RF_BURST_US); }
int64_t RfMin() { return RfBurst() / 8; }
uint64_t RfEps() { return RfUs() * kRfEpsUs; }
// The tokens at now: refilled at f since the last refill, capped at B (the first read: B).
int64_t RfTokens(Cpu& c, uint64_t now) {
  if (c.rf_last == 0) {
    c.rf_tokens = RfBurst();
  } else if (now > c.rf_last) {
    const int64_t t = c.rf_tokens + static_cast<int64_t>((now - c.rf_last) / KRAKEN_PHASE_RF_FRAC);
    c.rf_tokens = t < RfBurst() ? t : RfBurst();
  }
  c.rf_last = now;
  return c.rf_tokens;
}
void RfUnlink(Cpu& c, SccTcb* t) {
  SccTcb* const next = reinterpret_cast<SccTcb*>(RfNext(t));
  SccTcb* const prev = reinterpret_cast<SccTcb*>(RfPrev(t));
  if (prev != nullptr) {
    RfNext(prev) = reinterpret_cast<uint64_t>(next);
  } else {
    if (c.rf_head != t) PANIC("phase: rf: the list's head is not the unlinked thread");
    c.rf_head = next;
  }
  if (next != nullptr) {
    RfPrev(next) = reinterpret_cast<uint64_t>(prev);
  } else {
    if (c.rf_tail != t) PANIC("phase: rf: the list's tail is not the unlinked thread");
    c.rf_tail = prev;
  }
  RfNext(t) = RfPrev(t) = 0;
  RfSetListed(t, 0);
  if (c.rf_n == 0) PANIC("phase: rf: the list's length underflows");
  --c.rf_n;
}
void RfAppend(Cpu& c, SccTcb* t) {
  if (RfListed(t) != 0) PANIC("phase: rf: a thread listed twice");
  SccTcb* const tail = static_cast<SccTcb*>(c.rf_tail);
  RfPrev(t) = reinterpret_cast<uint64_t>(tail);
  RfNext(t) = 0;
  if (tail != nullptr) {
    RfNext(tail) = reinterpret_cast<uint64_t>(t);
  } else {
    c.rf_head = t;
  }
  c.rf_tail = t;
  RfSetListed(t, 1);
  ++c.rf_n;
  c.rf_refused_row = 0;
  PhaseMax(&RSt().r_max, c.rf_n);
#if KRAKEN_PHASE_RF_NEG != 10  // PHASE_RF_NEG=no_force: no retry linked for the forced switch
  if (c.rf_n == 1) ThreadRetrySoon(c);
#endif
}
}  // namespace

void PhaseRfWalk(const Cpu& c) {
  if (c.rf_head != nullptr || c.rf_n != 0) PANIC("phase: rf: the list is not empty at a round's count");
}

void PhaseRfPush(Cpu& c, SccTcb* t) {
  RfAppend(c, t);
  Xadd64(&RSt().listed, 1);
}

void PhaseRfRepush(Cpu& c, SccTcb* t) {
  RfAppend(c, t);
  Xadd64(&RSt().relisted, 1);
}

void PhaseRfDispatched(Cpu& c, const SccTcb* t) {
  SccTcb* const u = const_cast<SccTcb*>(t);
  c.rf_rstart = rdtsc();
  if (RfListed(u) == 0) return;
#if KRAKEN_PHASE_RF_NEG == 3  // double_push: an out-of-turn pick stays listed
  if (t == c.rf_cur) return;
#endif
#if KRAKEN_PHASE_RF_NEG == 4  // stale_list: an EEVDF dispatch stays listed
  if (t != c.rf_cur) return;
#endif
  RfUnlink(c, u);
}

SccTcb* PhaseRfPick(Cpu& c) {
  if (c.rf_head == nullptr || c.rq.curr != nullptr || !PhaseCpuPending(c)) return nullptr;
  const uint64_t now = rdtsc();
  const int64_t tokens = RfTokens(c, now);
#if KRAKEN_PHASE_RF_NEG != 1  // PHASE_RF_NEG=no_budget: picks with no tokens
  if (tokens < RfMin()) return nullptr;
#endif
  SccTcb* const t = static_cast<SccTcb*>(c.rf_head);
  const uint64_t gen = OrdLoad64(&c.phase_defer_gen);
  if (c.rf_n > c.residue_n) PANIC("phase: rf: more threads listed than counted as residue");
  if ((t->rq.meta & kRqOnTree) == 0 || (t->rq.meta & kRqDelayed) != 0 || t->state != kThreadRunnable) {
    PANIC("phase: rf: a listed thread is not queued");
  }
  if (t->kernel_code != 0 || PhaseQueuedAtSafePoint(t) || OrdLoad64(&t->ckpt) >= gen) {
    PANIC("phase: rf: a listed thread is not residue");
  }
#if KRAKEN_PHASE_RF_NEG == 7  // drive_refused_admit: the resume never arms, so (a) refuses
  if (true) {
#elif KRAKEN_PHASE_RF_NEG == 6 || KRAKEN_PHASE_RF_NEG == 8  // (a) skipped
  if (false) {
#else
  if (!ThreadRfDriveArms(c, t)) {  // admission: only a resume that arms the drive
#endif
    Xadd64(&RSt().refused, 1);
    ++c.rf_refused_row;
    if (c.rf_n > 1) {  // the next one gets its turn: the head goes to the tail
      RfUnlink(c, t);
      const uint64_t row = c.rf_refused_row;
      RfAppend(c, t);
      c.rf_refused_row = row;
    }
    return nullptr;
  }
  c.rf_refused_row = 0;
  RqTakeNode(&c.rq, &t->rq, now);
  c.rf_cur = t;
  c.rf_start = now;
  c.rf_stop_at = now + static_cast<uint64_t>(tokens > 0 ? tokens : 0);
  c.rf_expired = 0;
  c.rf_wake0 = c.preempt_wake;
  const int64_t x = static_cast<int64_t>(KRAKEN_PHASE_RF_FRAC * c.rf_s) - static_cast<int64_t>(now);
  if (c.rf_m_set == 0 || x < c.rf_m) {  // a window may start at this switch-in (n2)
    c.rf_m = x;
    c.rf_m_set = 1;
  }
  if (c.rf_pp_gen != gen) {
    c.rf_pp_gen = gen;
    c.rf_pp_n = 0;
  }
  PhaseMax(&RSt().pp_runs, ++c.rf_pp_n);
  Xadd64(&RSt().picks, 1);
  return t;
}

void PhaseRfExpire(Cpu& c) {
#if KRAKEN_PHASE_RF_NEG == 1 || KRAKEN_PHASE_RF_NEG == 6 || KRAKEN_PHASE_RF_NEG == 7  // no hard stop (b)
  return;
#endif
  if (c.rf_cur == nullptr || c.rf_cur != c.current || c.rf_expired != 0) return;
  if (rdtsc() < c.rf_stop_at) return;
  c.rf_expired = 1;
  Xadd64(&RSt().budget_hits, 1);
  ThreadRfStop(c);  // a live drive ends; DriveStart declines (PhaseRfExpired): preempted mid-block
}

bool PhaseRfExpired(const Cpu& c) { return c.rf_expired != 0 && c.rf_cur != nullptr && c.rf_cur == c.current; }

bool PhaseRfWants(Cpu& c) {
#if KRAKEN_PHASE_RF_NEG == 10  // no_force
  return false;
#endif
  if (c.rf_head == nullptr || c.residue_cur != nullptr || c.rf_refused_row >= c.rf_n || !PhaseCpuPending(c)) {
    return false;
  }
  if (RfTokens(c, rdtsc()) < RfMin()) {
    ThreadRetrySoon(c);  // look again: the tokens refill
    return false;
  }
  Xadd64(&RSt().forced, 1);
  return true;
}

void PhaseRfNoCharge(Cpu& c) {
  if (c.rf_cur != nullptr && c.rf_cur == c.current) c.rq.now = rdtsc();
}

void PhaseRfOut(Cpu& c, SccTcb* t, bool exiting) {
  if (exiting && RfListed(t) != 0) PANIC("phase: rf: an exiting thread is still listed");
  const uint64_t now = rdtsc();
  if (t == c.residue_cur) RfAcc(t) += now - c.rf_rstart;
  if (t != c.rf_cur) return;
#if KRAKEN_PHASE_RF_NEG == 2  // no_charge: the switch-out's RqCharge sees no service either
  c.rq.now = now;
#endif
  const uint64_t dt = now - c.rf_start;
  Xadd64(&RSt().ticks, dt);
  if (now > c.rf_stop_at) PhaseMax(&RSt().overrun, now - c.rf_stop_at);
  if (c.rf_expired == 0 && c.preempt_wake != c.rf_wake0) Xadd64(&RSt().wake_cuts, 1);
  RfTokens(c, now);
  c.rf_tokens -= static_cast<int64_t>(dt);
#if KRAKEN_PHASE_RF_NEG == 9  // debt_forgiven: an overrun is not repaid
  if (c.rf_tokens < 0) c.rf_tokens = 0;
#endif
  if (c.rf_tokens < 0) PhaseMax(&RSt().debt, static_cast<uint64_t>(-c.rf_tokens));
  c.rf_s += dt;
  const int64_t x = static_cast<int64_t>(KRAKEN_PHASE_RF_FRAC * c.rf_s) - static_cast<int64_t>(now);
  if (x > c.rf_m) {
    const uint64_t e = static_cast<uint64_t>(x - c.rf_m);
    PhaseMax(&RSt().excess, e);
    if (e > KRAKEN_PHASE_RF_FRAC * (static_cast<uint64_t>(RfBurst()) + RfEps())) {
      PANIC("phase: rf: out-of-turn ticks in a window past f*t + B + eps");
    }
  }
  c.rf_cur = nullptr;
  c.rf_expired = 0;
}

void PhaseRfResolved(Cpu& c, SccTcb* t, bool exiting) {
  (void)c;
  (void)exiting;
  if (RfListed(t) != 0) PANIC("phase: rf: a resolved thread is still listed");
  const uint64_t d = RfAcc(t);
  RfAcc(t) = 0;
  PhaseMax(&RSt().d_max, d);
  Xadd64(&RSt().d_sum, d);
  Xadd64(&RSt().d_n, 1);
}

void PhaseRfReport() {
  const uint64_t b = static_cast<uint64_t>(RfBurst());
  const uint64_t ex = RMax(&PhaseRfStat::excess) / KRAKEN_PHASE_RF_FRAC;
  const uint64_t dn = RSum(&PhaseRfStat::d_n);
  const uint64_t v[] = {RSum(&PhaseRfStat::picks), RSum(&PhaseRfStat::refused), RSum(&PhaseRfStat::budget_hits),
                        RSum(&PhaseRfStat::wake_cuts), RSum(&PhaseRfStat::forced), RSum(&PhaseRfStat::ticks),
                        b, KRAKEN_PHASE_RF_FRAC, RMax(&PhaseRfStat::debt), ex > b ? ex - b : 0,
                        RMax(&PhaseRfStat::overrun), RfEps(), RMax(&PhaseRfStat::pp_runs), RMax(&PhaseRfStat::r_max),
                        RMax(&PhaseRfStat::d_max), dn != 0 ? RSum(&PhaseRfStat::d_sum) / dn : 0,
                        RSum(&PhaseRfStat::listed), RSum(&PhaseRfStat::relisted)};
  const char* const name[] = {"phase: rf: picks ", ", refused ", ", budget hits ", ", wake cuts ", ", forced ",
                              ", out-of-turn ticks ", ", burst ", ", rate 1/", ", most debt ",
                              ", window excess over the burst ", ", most overrun ", ", bound eps ",
                              ", most runs in a pending period ", ", longest list ", ", D max ", ", D mean ",
                              ", listed ", ", relisted "};
  static_assert(sizeof(v) / sizeof(v[0]) == sizeof(name) / sizeof(name[0]), "a name per value");
  for (uint32_t i = 0; i < sizeof(v) / sizeof(v[0]); ++i) {
    DisplayString(name[i]);
    DisplayUint64(v[i]);
  }
  DisplayString("\n");
}
#endif  // PHASE_RESIDUE_FIRST
#if defined(KRAKEN_GC_MARKER_TEST) && KRAKEN_GC_MARKER_TEST == 2
// The marker's allocation colour (marker_colour_x64.cc): gPhaseGen, one load.
uint64_t PhaseGenLoad() { return OrdLoad64(&gPhaseGen); }
#endif
#if defined(KRAKEN_PHASE_COLOURS) && KRAKEN_PHASE_COLOURS && defined(KRAKEN_GC_VERIFY) && KRAKEN_GC_VERIFY
uint64_t PhaseGenNow() { return OrdLoad64(&gPhaseGen); }  // colours_x64.cc's c4 (B2r-6b P2b)
#endif
#endif  // KRAKEN_PHASE_HS

#if defined(KRAKEN_GC_DRIVER) && KRAKEN_GC_DRIVER
#if !(defined(KRAKEN_PHASE_HS) && KRAKEN_PHASE_HS && defined(KRAKEN_PHASE_SELFTEST) && KRAKEN_PHASE_SELFTEST)
#error "GC_DRIVER needs PHASE_HS and PHASE_SELFTEST"
#endif
/* GC_DRIVER=1 (phase_x64.h): the driver loop on the flipper's thread (kernel code, the boot CPU, not
   counted live), the pressure raise and the driver line. The request word is set by the raise (any CPU,
   masked) and cleared only by the driver, so every store of 1 the raise makes is taken by exactly one cycle:
   taken == pressure requests - coalesced - pending, and cycles (started) == taken + held. The driver counts
   ahead of the work it counts (started, then taken or held, then the clear), so a unit end that stops it
   between two of those stores leaves each identity exact or one over, never under (the end's stop round
   freezes every CPU before the report, smp_x64.cc). */
uint64_t HeapBudgetSum();  // heap_budget_x64.h: every CPU's charge word, plain loads; a refill-time cost (every CPU's word on each masked refill)
#if defined(KRAKEN_GC_RECLAIM_TEST) && KRAKEN_GC_RECLAIM_TEST
uint64_t ReclaimUnarmedLists();  // reclaim_x64.cc, at the end
#else
static uint64_t ReclaimUnarmedLists() { return 0; }
#endif
namespace {
constexpr uint64_t kDrvBudget = uint64_t{KRAKEN_HEAP_MB} << 20;
constexpr uint64_t kDrvPressureSum = kDrvBudget - kDrvBudget / 4;  // room below HEAP_MB/4
constexpr uint64_t kDrvHeldMax = 2;  // a list made at g arms at g + 2's snapshot
uint64_t gDrvReq;  // 1: a cycle is requested (the raise stores it, the driver takes it)
uint64_t gDrvPressure, gDrvCoalesced, gDrvTaken, gDrvHeld, gDrvStarted;
}  // namespace

void GcDriverPressure() {
  if (HeapBudgetSum() < kDrvPressureSum) return;
  Xadd64(&gDrvPressure, 1);
  if (OrdLoad64(&gDrvReq) != 0 || Xchg64(&gDrvReq, 1) != 0) Xadd64(&gDrvCoalesced, 1);
}

[[noreturn]] void GcDriverLoop() {
  uint64_t n = 0, tail = 0;
  for (;;) {
    bool held = false;
    if (n >= KRAKEN_PHASE_FLIPS) {  // the cap: no more cycles, the request left pending
      __asm__ volatile("pause");
      continue;
    }
    if (OrdLoad64(&gDrvReq) != 0) {  // only the driver clears it: still 1 at the clear below
      tail = kDrvHeldMax;
    } else if (tail != 0 && ReclaimUnarmedLists() != 0) {
      --tail;
      held = true;
    } else {
      __asm__ volatile("pause");
      continue;
    }
    // Counted ahead and before the flip: an end between these stores leaves cycles - (taken + held)
    // and taken + coalesced + pending - pressure requests at 0 or 1, and the phase line's flips are
    // cycles or one fewer.
    OrdStore64(&gDrvStarted, ++n);
    Xadd64(held ? &gDrvHeld : &gDrvTaken, 1);
    if (!held) Xchg64(&gDrvReq, 0);
    PhaseFlip();
    OrdStore64(&gPhaseFlips, n);
  }
}

void GcDriverReport() {
  const uint64_t v[] = {OrdLoad64(&gDrvPressure), OrdLoad64(&gDrvCoalesced), OrdLoad64(&gDrvReq), OrdLoad64(&gDrvTaken),
                        OrdLoad64(&gDrvHeld), OrdLoad64(&gDrvStarted), uint64_t{KRAKEN_PHASE_FLIPS}};
  const char* const name[] = {"driver: pressure requests ", ", refusal requests 0, coalesced ", ", pending ", ", taken ", ", held ",
                              ", cycles ", " (cap "};
  static_assert(sizeof(v) / sizeof(v[0]) == sizeof(name) / sizeof(name[0]), "a name per value");
  for (uint32_t i = 0; i < sizeof(v) / sizeof(v[0]); ++i) {
    DisplayString(name[i]);
    DisplayUint64(v[i]);
  }
  DisplayString(")\n");
}
#endif
