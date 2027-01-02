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
 *   CPU in turn (a cursor) until its ckpt_pending is 0: the arm is stored in the round's function, before the CPU's
 *   round_seen (ServeRound: fn, then OrdStore64(round_seen)), which the
 *   flipper loads before it scans (TSO: store->store, load->load); only a
 *   round arms, and no round runs until the flipper returns, so a CPU found
 *   resolved stays resolved. No word shared by the CPUs counts them.
 * - gPhaseCompleteGen, the last generation PhaseFlip found complete (no
 *   thread pending): a Cas64 max, read by OrdLoad64 at each switch-out.
 * - The residue counts (residue, residue_cpus, residue_max), the rounds ended and the eager
 *   walk's longest time: in PhaseStat (below), one block per CPU, raised on the CPU that
 *   names them (Xadd64, or a Cas64 max on that CPU's own block); read only by the report,
 *   summed (PSum) or max-reduced (PMax).
 * - Cpu::phase_defer_gen, residue_n, residue_cur: no longer written (0, null); read by the
 *   dispatch's pending test and the progress bound.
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
  uint64_t residue_done;   // always 0 (the field keeps the report layout)
  uint64_t residue_under;  // always 0 (the field keeps the report layout)
  uint64_t late_acks;      // always 0 (the field keeps the report layout)
  uint64_t c3a_declined;   // always 0 (its test knob moved out; the field keeps the report layout)
  uint64_t rounds;           // flips whose round has ended (PhaseFlip)
  uint64_t residue;          // queued threads mid-block below the generation (the round's function, a switch-out)
  uint64_t residue_cpus;     // rounds in which this CPU found any
  uint64_t residue_max;      // the most this CPU found in one round (a Cas64 max)
  uint64_t eager_max_ticks;  // always 0 (eager queued flips moved out; the field keeps the report layout)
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
  return false;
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
    if (q->right != nullptr) stack[n++] = q->right;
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

// The flip of t's ckpt word from seen to gen, the compare-exchange every flip
// site decides by, and on a win t's checkpoint walk (KRAKEN_MARK_CHECKPOINT,
// with the marker) at once: no site can win the flip and skip the walk, so the
// reclaim gate needs no word for a lost stop claim (reclaim_x64.cc, GateNow: a
// claim the stopped walk loses goes to a winner here, which walks). Its three
// callers run with interrupts masked, on c: PhaseEagerWalk in the round's
// function, PhaseSwitchOut and PhaseDispatch, the scheduler's hooks. where:
// 's site (0 dispatch, 1 switch-out, 2 eager walk).
bool PhaseCkptFlip(Cpu& c, SccTcb* t, uint64_t seen, uint64_t gen, int where) {
  (void)c, (void)where;
  if (Cas64(&t->ckpt, seen, gen) != seen) return false;
  KRAKEN_MARK_CHECKPOINT(c, t)
  return true;
}

// c has put off acknowledging a generation it has not yet given.
bool PhaseCpuPending(const Cpu& c) { return OrdLoad64(&c.phase_defer_gen) > OrdLoad64(&c.phase_ack); }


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
#if defined(KRAKEN_PHASE_COLOURS_NEG) && KRAKEN_PHASE_COLOURS_NEG == 4  // skip_running: nothing is armed
  return;
#endif
  if (c.ckpt_pending == 0) Xadd64(&PSt().armed, 1);
  OrdStore64(&c.ckpt_pending, gen); PhaseProgressStart(c, 0);  // a later flip's arm of a CPU still armed takes the later generation
  c.resched = 1;
  ThreadRetrySoon(c);
}

// The round's function, on every CPU in the scheduler, in its handler (interrupts
// masked): the CPU acknowledges the target and arms its running thread. Takes no
// lock and never waits.
void PhaseRoundAck(void*) {
  Cpu& c = gCpus[ThisCpuIndex()];
  const uint64_t gen = OrdLoad64(&gPhaseGen);
  // PHASE_NEG=no_ack: the round asks, no CPU answers; ack_skip: nor at a dispatch
  if (PhaseAckLocal(c, gen)) Xadd64(&PSt().round_acks, 1);
  PhaseArmRunning(c, OrdLoad64(&c.phase_ack));
  PhaseResidueNote(c, gen);
  (void)c;
  (void)gen;
}
}  // namespace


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
  const uint64_t gen = OrdLoad64(&gPhaseGen) + 1; KRAKEN_PHASE_COLOUR_FLIP(gen) KRAKEN_MARK_FLIP(gen)  // PHASE_COLOURS: the phase word first
  OrdStore64(&gPhaseGen, gen);
  CpuRound(&PhaseRoundAck, nullptr);
  // Every CPU the round asked (this one and every CPU in the scheduler) is at gen or past it.
  const uint32_t self = ThisCpuIndex();
  for (uint32_t j = 0; j < gCpuCount; ++j) {
    if ((j == self || OrdLoad64(&gCpus[j].smp_joined) != 0) && OrdLoad64(&gCpus[j].phase_ack) < gen) {
      PANIC("phase: a CPU in the scheduler did not acknowledge the round's generation");
    }
  }
  // Monotonic (a compare-exchange max); with the one flipper above, a plain store would
  // do: kept as it was.
  PhaseMax(&gPhaseRoundGen, gen);
  // Every running thread the round armed is resolved at its switch-out. The
  // flipper waits with interrupts enabled. It is kernel code and current here, so
  // this CPU was not armed, and no thread migrates: an armed thread runs on another
  // CPU. Residue may sit on this CPU; it drains because the flipper, a kernel-code
  // thread, is preempted at its slice end (ThreadPreemptCheck retries only a unit
  // thread inside the kernel image), and the slice's pick then runs a residue thread
  // queued here. So the wait never holds up what it waits for, at -smp 1 too.
  const uint64_t t0 = rdtsc();
  // No clock bound: CPU j's own progress bounds its wait (PhaseProgressOver, the file's end).
  // A cursor: CPU j's line is re-read only while j is pending; one bound for the whole wait.
  const uint32_t flipper_cpu = ThisCpuIndex(); KRAKEN_PHASE_FLIPPER_SEEN(flipper_cpu)
  for (uint32_t j = 0; j < gCpuCount; ++j) {
    if (j != flipper_cpu && OrdLoad64(&gCpus[j].smp_joined) == 0) continue;
    while (OrdLoad64(&gCpus[j].ckpt_pending) != 0) {
      if (PhaseProgressOver(j)) {
        PhaseProgressLine(j);  // j's progress words; the check below re-reads what it reports
        if (OrdLoad64(&gCpus[j].ckpt_pending) != 0) PANIC("phase: a running thread was not resolved within the wait's bound");
      }
      __asm__ volatile("pause");
    }
  }
  PhaseMax(&gPhaseMaxWaitTicks, rdtsc() - t0);
  PhaseMax(&gPhaseCompleteGen, gen); KRAKEN_MARK_FLIP_DONE(gen) KRAKEN_RECLAIM_MARK_END(gen)
  Xadd64(&PSt().rounds, 1);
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
    } else if (PhaseCkptFlip(c, t, seen, gen, 1)) {
      Xadd64(t->saved == kSavedPreempted ? &PSt().ckpt_stop : &PSt().ckpt_call, 1);
    } else {
      Xadd64(&PSt().lost, 1);
    }
    // Cleared last, as the shared count was lowered last: the flipper may mark gen complete
    // as soon as it sees 0, so the test above must come first.
    OrdStore64(&c.ckpt_pending, 0); PhaseProgressReset(c);
  }
  // A unit thread switched out (or exiting) below the last complete generation, and not
  // resolved just now, ran across that flip with no checkpoint (a mid-block one was
  // resolved: it flipped at its dispatch since; an armed one that exits is resolved here).
  if (gen == 0 && t->kernel_code == 0 && OrdLoad64(&t->ckpt) < OrdLoad64(&gPhaseCompleteGen)) {
    PANIC("phase: a running thread switched out behind a complete generation");
  }
}

void PhaseDispatch(Cpu& c, SccTcb* t) { PhaseProgressDispatch(c, t);
  const uint64_t gen = OrdLoad64(&gPhaseGen);
  const uint64_t seen = OrdLoad64(&t->ckpt);
  if (seen < gen) {
    if (PhaseFrontierOpen(t)) PANIC("phase: an unflipped thread dispatched while its frontier is open");
    if (!PhaseQueuedAtSafePoint(t)) {
      PANIC("phase: a thread switched out in the middle of a block on the lazy path");
    }
    if (PhaseAckLocal(c, gen)) Xadd64(&PSt().dispatch_acks, 1);
    if (PhaseCkptFlip(c, t, seen, gen, 0)) {
      Xadd64(&PSt().flipped, 1);
    } else {
      Xadd64(&PSt().lost, 1);
    }
  }
  KRAKEN_MARK_SCAN_WAIT(t, false, seen, gen) const uint64_t ack = OrdLoad64(&c.phase_ack), now = OrdLoad64(&t->ckpt);
  if (now < gen) PANIC("phase: a thread dispatched with a generation older than the target");
  if (now < ack) PANIC("phase: a thread dispatched with a generation older than its CPU's");
  if (now > ack) PANIC("phase: a thread dispatched with a generation newer than its CPU's");
  KRAKEN_PHASE_COLOUR_DISPATCH(t, now)
}

void PhaseHandOver(const Cpu& c, const SccTcb* t) {
  (void)c;
  PhaseHandOverCheck(t);
}


#if KRAKEN_PHASE_REPORTS
namespace {
uint64_t gPhaseFlips;  // flips done by the image's flipper: the self-test's, or the collection driver
}  // namespace

#if defined(KRAKEN_PHASE_SELFTEST) && KRAKEN_PHASE_SELFTEST
SccTcb* KernelSpawnDetached(const void* entry, uint64_t arg);  // thread_x64.cc

namespace {
// The flipping thread (a kernel thread on the boot CPU, not counted live):
// KRAKEN_PHASE_FLIPS flips (PhaseFlip), KRAKEN_PHASE_FLIP_US apart. Then it
// spins.
#if defined(KRAKEN_STACKB_HOLD) && KRAKEN_STACKB_HOLD
}  // namespace
void StackbFlipGate();    // dom_pub_selftest_x64.cc (STACKB_HOLD): parks the flipper between flips for X-drain's hold
void StackbFlipsEnded();  // dom_pub_selftest_x64.cc (STACKB_HOLD): no flip follows
namespace {
#endif
[[noreturn]] KRAKEN_SCC_ABI void PhaseFlipper(uint64_t) {
  const uint64_t gap = gTicksPerSecond / 1000000 * KRAKEN_PHASE_FLIP_US; KRAKEN_PHASE_COLOUR_WAIT_OPEN() KRAKEN_MARK_TW_TIME_CHECK()
  for (uint64_t i = 0; i < KRAKEN_PHASE_FLIPS; ++i) {
    const uint64_t until = rdtsc() + gap;
    while (rdtsc() < until) __asm__ volatile("pause");
#if defined(KRAKEN_STACKB_HOLD) && KRAKEN_STACKB_HOLD
    StackbFlipGate();
#endif
    PhaseFlip();
    OrdStore64(&gPhaseFlips, i + 1);
  }
#if defined(KRAKEN_STACKB_HOLD) && KRAKEN_STACKB_HOLD
  StackbFlipsEnded();
#endif
  for (;;) __asm__ volatile("pause");
}

}  // namespace

void PhaseSelfTestStart() {
  if (!kPhaseFlipperAp) KernelSpawnDetached(reinterpret_cast<const void*>(&PhaseFlipper), 0); KRAKEN_PHASE_COLOUR_START()
}
#else
void PhaseFlipsDone(uint64_t n) { OrdStore64(&gPhaseFlips, n); }  // the collection driver, after each PhaseFlip
#endif

void PhaseFlipsLine() {
  const uint64_t gen = OrdLoad64(&gPhaseGen);
  uint64_t at = 0;
  for (uint32_t j = 0; j < gCpuCount; ++j) at += OrdLoad64(&gCpus[j].phase_ack) == gen ? 1 : 0;
  DisplayString("phase: flips ");
  DisplayUint64(OrdLoad64(&gPhaseFlips));
  DisplayString(" of ");
  DisplayUint64(KRAKEN_PHASE_FLIPS_OF());
  DisplayString(", generation ");
  DisplayUint64(gen);
  DisplayString(", CPUs at it ");
  DisplayUint64(at);
  DisplayString(" of ");
  DisplayUint64(gCpuCount);
  DisplayString(" (complete: running threads resolved)\n");
}

void PhaseReport() {
  KRAKEN_PHASE_COLOUR_REPORT() KRAKEN_MARK_REPORT() KRAKEN_RECLAIM_REPORT() KRAKEN_ALLOC_REPORT() KRAKEN_ALLOC_PLACE_REPORT() KRAKEN_MARK_CLAMP_REPORT() KRAKEN_PHASE_FLIPPER_REPORT()
  PhaseFlipsLine();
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
  DisplayString("phase: queued lazy: flipped at their dispatch\n");
 
  PhaseProgressReport(); }
#endif  // KRAKEN_PHASE_REPORTS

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
// PhaseProgressDispatch's checked dispatches per CPU (its own line, interrupts masked): a unit
// thread of weight kRqW0, a kernel thread (kernel_code, weight kRqW0), a driver; one line each, no sharing.
struct alignas(64) WdClass { uint64_t n[3]; }; WdClass gPhaseWdClass[kMaxCpus]; static_assert(sizeof(WdClass) == 64, "one line per CPU");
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
  uint64_t* n = gPhaseWdClass[ThisCpuIndex()].n;
  ++n[w == kPhaseDriverWeight ? 2 : (t->kernel_code != 0 ? 1 : 0)];
  PhaseProgressAccrue(c);
}

bool PhaseProgressOver(uint32_t j) {
  const Cpu& o = gCpus[j];
  const uint64_t s = PhaseSliceTicksHere();
  const bool armed = OrdLoad64(&o.ckpt_pending) != 0;
  const uint64_t budget = PhaseArmedBudget(s);
  const uint64_t disp0 = OrdLoad64(&o.wd_disp0), disp = OrdLoad64(&o.wd_disp);
  const uint64_t p = OrdLoad64(&o.wd_p);
  PhaseMax(&gPhaseWdMaxPm, p * 1000 / budget);
  // Re-read last: no round arms during the wait, so a CPU still armed
  // now was so at the first read too, and the words above are its own (the flipper may have
  // been preempted between the reads: a CPU resolved meanwhile is never judged by stale words).
  if (armed && OrdLoad64(&o.ckpt_pending) != 0 && (disp - disp0 > 2 || p > PhaseArmedBudget(s))) return true;
  return false;
}

void PhaseProgressLine(uint32_t j) {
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
  DisplayUint64(0);  // behind: never (no CPU puts off its acknowledgement)
  DisplayString(" slice ticks ");
  DisplayUint64(s);
  DisplayString("\n");
}


#if KRAKEN_PHASE_REPORTS

void PhaseProgressReport() {
  DisplayString("phase: progress bound k ");
  DisplayUint64(kPhaseWaitK);
  DisplayString(", slice ticks ");
  DisplayUint64(PhaseSliceTicksHere());
  DisplayString(", largest progress per mille of its budget ");
  DisplayUint64(OrdLoad64(&gPhaseWdMaxPm));
  uint64_t n[3] = {0, 0, 0};
  for (uint32_t j = 0; j < kMaxCpus; ++j) {
    for (uint32_t i = 0; i < 3; ++i) n[i] += gPhaseWdClass[j].n[i];
  }
  DisplayString(", checked dispatches: unit ");
  DisplayUint64(n[0]);
  DisplayString(", kernel ");
  DisplayUint64(n[1]);
  DisplayString(", driver ");
  DisplayUint64(n[2]);
  DisplayString("\n");
}
#endif  // KRAKEN_PHASE_REPORTS
#endif  // KRAKEN_PHASE_HS

#if defined(KRAKEN_PHASE_HS) && KRAKEN_PHASE_HS
#if defined(KRAKEN_GC_MARKER_TEST) && KRAKEN_GC_MARKER_TEST == 2
// The marker's allocation colour (marker_colour_x64.cc): gPhaseGen, one load.
uint64_t PhaseGenLoad() { return OrdLoad64(&gPhaseGen); }
#endif
#if (defined(KRAKEN_PHASE_COLOURS) && KRAKEN_PHASE_COLOURS && defined(KRAKEN_GC_VERIFY) && KRAKEN_GC_VERIFY) || \
    (defined(KRAKEN_TID_TEST) && KRAKEN_TID_TEST)
uint64_t PhaseGenNow() { return OrdLoad64(&gPhaseGen); }  // colours_x64.cc's c4 (B2r-6b P2b); TID_TEST's line
#endif
#endif  // KRAKEN_PHASE_HS

#if defined(KRAKEN_PHASE_FLIPPER_CPU) && KRAKEN_PHASE_FLIPPER_CPU
// PHASE_FLIPPER_CPU=N (phase_x64.h; a test build): the flipper on CPU N.
namespace {
uint64_t gPhaseFlipCpus;  // bit j: some flip was made on CPU j (bit 63: on CPU 63 or above)
}  // namespace

void PhaseFlipperSpawnHere() { KernelSpawnDetached(reinterpret_cast<const void*>(&PhaseFlipper), 0); }

void PhaseFlipperSeen(uint32_t cpu) {
  OrdStore64(&gPhaseFlipCpus, OrdLoad64(&gPhaseFlipCpus) | uint64_t{1} << (cpu < 63 ? cpu : 63));
}

void PhaseFlipperReport() {
  DisplayString("phase: flipper on CPU ");
  DisplayUint64(KRAKEN_PHASE_FLIPPER_CPU);
  DisplayString(", flips made on CPUs mask ");
  DisplayUint64(OrdLoad64(&gPhaseFlipCpus));
  DisplayString(", the unit's end on CPU ");
  DisplayUint64(ThisCpuIndex());
  DisplayString("\n");
}
#endif
