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
 *   at a dispatch or in the round's handler), OrdStore64; read by OrdLoad64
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

// The bound on PhaseFlip's wait for its running threads (seconds; a PANIC past it).
[[maybe_unused]] constexpr uint64_t kPhaseWaitS = 2;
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
  uint64_t n = 0;
  PhaseQueueEach(c, [&](SccTcb* t) {
    if (OrdLoad64(&t->ckpt) < gen && !PhaseQueuedAtSafePoint(t)) {
#if defined(KRAKEN_PHASE_NEG) && KRAKEN_PHASE_NEG == 14  // PHASE_NEG=handoff_mid: hand a residue thread over
      PhaseHandOverCheck(t);
#endif
      ++n;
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
        ++flipped;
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
#if defined(KRAKEN_PHASE_NEG) && KRAKEN_PHASE_NEG == 8  // PHASE_NEG=skip_running: nothing is armed
  return;
#endif
  if (c.ckpt_pending == 0) Xadd64(&PSt().armed, 1);
  OrdStore64(&c.ckpt_pending, gen);  // a later flip's arm of a CPU still armed takes the later generation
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
void PhaseRoundInCycle(Cpu& c, uint64_t gen) {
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
    if (PhaseAckLocal(c, gen)) Xadd64(&PSt().round_acks, 1);
#endif
  } else {
    PhaseMax(&c.phase_defer_gen, gen);
  }
}

void PhaseRoundAck(void*) {
  Cpu& c = gCpus[ThisCpuIndex()];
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
  const uint64_t gen = OrdLoad64(&gPhaseGen) + 1; KRAKEN_PHASE_COLOUR_FLIP(gen)  // PHASE_COLOURS: the phase word first
  OrdStore64(&gPhaseGen, gen);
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
  const uint64_t bound = t0 + gTicksPerSecond * kPhaseWaitS;
  // A cursor: CPU j's line is re-read only while j is pending; one bound for the whole wait.
  const uint32_t flipper_cpu = ThisCpuIndex();
  for (uint32_t j = 0; j < gCpuCount; ++j) {
    if (j != flipper_cpu && OrdLoad64(&gCpus[j].smp_joined) == 0) continue;
    while (OrdLoad64(&gCpus[j].ckpt_pending) != 0 || PhaseCpuBehind(j, gen)) {
      if (rdtsc() > bound) {
        // one clock read for both checks; each re-reads what it reports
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
  PhaseMax(&gPhaseCompleteGen, gen);
  Xadd64(&PSt().rounds, 1);
}

// In-cycle, at t's switch-out on c: the residue thread c ran is resolved once it
// is at a safe point (or exits); any unit thread left mid-block below the
// generation c put off (an armed one, or one a drive could not stop) joins the residue.
void PhaseResidueSwitchOut(Cpu& c, SccTcb* t, bool exiting) {
  const bool mid = !exiting && t->kernel_code == 0 && !PhaseQueuedAtSafePoint(t) &&
                   OrdLoad64(&t->ckpt) < OrdLoad64(&c.phase_defer_gen);
  if (c.residue_cur == t) {
    c.residue_cur = nullptr;
    if (mid) return;  // still mid-block: still counted
    if (c.residue_n == 0) {
      Xadd64(&PSt().residue_under, 1);
    } else {
      --c.residue_n;
      Xadd64(&PSt().residue_done, 1);
    }
  } else if (mid && PhaseCpuPending(c)) {
#if defined(KRAKEN_PHASE_NEG) && KRAKEN_PHASE_NEG == 18  // PHASE_NEG=c3a_skip: an armed one left mid-block is not added
    return;
#endif
    ++c.residue_n;
    Xadd64(&PSt().residue, 1);
  }
}

// In-cycle: once nothing is left on c (no residue, nothing armed), c gives the
// acknowledgement it put off, at the current target (a later flip's included).
void PhaseLateAck(Cpu& c) {
  if (c.residue_n != 0 || c.ckpt_pending != 0 || !PhaseCpuPending(c)) return;
#if !defined(KRAKEN_PHASE_NEG) || KRAKEN_PHASE_NEG != 15  // PHASE_NEG=late_ack_skip: the late one never comes
  if (PhaseAckLocal(c, OrdLoad64(&gPhaseGen))) Xadd64(&PSt().late_acks, 1);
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
      Xadd64(t->saved == kSavedPreempted ? &PSt().ckpt_stop : &PSt().ckpt_call, 1);
    } else {
      Xadd64(&PSt().lost, 1);
    }
    // Cleared last, as the shared count was lowered last: the flipper may mark gen complete
    // as soon as it sees 0, so the test above must come first.
#if !defined(KRAKEN_PHASE_NEG) || KRAKEN_PHASE_NEG != 9  // PHASE_NEG=no_resolve: the arm is never cleared
    OrdStore64(&c.ckpt_pending, 0);
#endif
  }
  if (kPhaseInCycle) PhaseResidueSwitchOut(c, t, exiting);
  // A unit thread switched out (or exiting) below the last complete generation, and not
  // resolved just now, ran across that flip with no checkpoint (a mid-block one was
  // resolved: it flipped at its dispatch since; an armed one that exits is resolved here).
  if (gen == 0 && t->kernel_code == 0 && OrdLoad64(&t->ckpt) < OrdLoad64(&gPhaseCompleteGen)) {
    PANIC("phase: a running thread switched out behind a complete generation");
  }
  if (kPhaseInCycle) PhaseLateAck(c);
}

void PhaseCycleDispatch(Cpu& c, const SccTcb* t, bool pending);

void PhaseDispatch(Cpu& c, SccTcb* t) {
  // In-cycle, on a pending CPU the target is the CPU's own acknowledgement: a
  // residue thread (at it, mid-block) runs on to be driven to its stop, a thread
  // at a safe point runs unflipped, and a new one flips to it.
  const bool pending = kPhaseInCycle && PhaseCpuPending(c);
#if defined(KRAKEN_PHASE_NEG) && KRAKEN_PHASE_NEG == 17  // PHASE_NEG=pending_target: a pending CPU targets gPhaseGen
  const uint64_t gen = OrdLoad64(&gPhaseGen);
#else
  const uint64_t gen = pending ? OrdLoad64(&c.phase_ack) : OrdLoad64(&gPhaseGen);
#endif
  const uint64_t seen = OrdLoad64(&t->ckpt);
#if !defined(KRAKEN_PHASE_NEG) || KRAKEN_PHASE_NEG != 1  // PHASE_NEG=no_lazy: no flip at all
  if (seen < gen) {
    if (PhaseFrontierOpen(t)) PANIC("phase: an unflipped thread dispatched while its frontier is open");
    if (!PhaseQueuedAtSafePoint(t)) {
      PANIC("phase: a thread switched out in the middle of a block on the lazy path");
    }
#if !defined(KRAKEN_PHASE_NEG) || KRAKEN_PHASE_NEG != 2  // PHASE_NEG=ack_skip: the thread passes its CPU
    if (PhaseAckLocal(c, gen)) Xadd64(&PSt().dispatch_acks, 1);
#endif
    if (Cas64(&t->ckpt, seen, gen) == seen) {
      Xadd64(&PSt().flipped, 1);
    } else {
      Xadd64(&PSt().lost, 1);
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
  KRAKEN_PHASE_COLOUR_DISPATCH(t, now) if (kPhaseInCycle) PhaseCycleDispatch(c, t, pending);
}

// In-cycle, after t's dispatch on c: t is c's residue thread if c is pending and
// t mid-block; and once the self-test's cycle has ended and nothing is left on c,
// c's drive is disarmed (R-C1), so that new residue can arise for the next flip.
void PhaseCycleDispatch(Cpu& c, const SccTcb* t, bool pending) {
  if (pending && t->kernel_code == 0 && !PhaseQueuedAtSafePoint(t)) c.residue_cur = t;  // retry: KRAKEN_PHASE_RESUME_MID
  const uint64_t end = OrdLoad64(&gPhaseCycleEnd);
  if (!pending && c.residue_n == 0 && c.ckpt_pending == 0 && end != 0 && end >= OrdLoad64(&c.phase_ack)) {
    c.drive_cycle_armed = 0;
  }
}

void PhaseHandOver(const Cpu& c, const SccTcb* t) {
  (void)c;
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
  const uint64_t gap = gTicksPerSecond / 1000000 * KRAKEN_PHASE_FLIP_US; KRAKEN_PHASE_COLOUR_WAIT_OPEN()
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
  const uint64_t gen = OrdLoad64(&gPhaseGen); KRAKEN_PHASE_COLOUR_REPORT()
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
#if defined(KRAKEN_PHASE_C3A_TEST) && KRAKEN_PHASE_C3A_TEST
  DisplayString("phase: armed running threads left undriven (test) ");
  DisplayUint64(PSum(&PhaseStat::c3a_declined));
  DisplayString("\n");
#endif
}
#endif  // KRAKEN_PHASE_SELFTEST
#endif  // KRAKEN_PHASE_HS
