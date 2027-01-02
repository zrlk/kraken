/*
 * Kraken EFI stub, x86-64: the CPUs in the scheduler: the APs' join, the two inter-processor interrupts, a call on
 * one CPU (CpuCall) and a round on every CPU (CpuRound, test images only).
 *
 * Vectors. kVecWake (0x30) and kVecCall (0x31) are in priority class 3:
 * above the timer's (32, class 2), below every device vector (0x40-0xEF,
 * irq_x64.h); 0x20-0x2F stay free for the masked 8259s. Their handlers run
 * in InterruptStub before the device registry, interrupts masked, on IST 1;
 * InterruptStub sends the EOI after them.
 *
 * The send (SendIpi). One pending word per CPU and vector: the sender sets
 * it with an exchange and sends only if it was clear, so a burst of sends
 * to a CPU that has not yet taken the interrupt costs one IPI. The handler
 * clears it (an exchange: a full barrier) before it reads anything the
 * senders published. Every sender publishes first (a call pushed on the
 * mailbox, a round's generation stored), then exchanges the pending word.
 * So either the exchange finds the word clear and an IPI follows, or the
 * handler that will clear it has not cleared it yet and will see what was
 * published: no published work waits for an IPI that never comes. The ICR
 * write follows `mfence; lfence`, as the line wake's does (line_x64.cc).
 * The IPI is gApic's (x64.h): the xAPIC or the x2APIC ICR, as the
 * firmware left the local APIC.
 *
 * A round runs fn once on each CPU: the initiator, like the handler, runs
 * it only if its round_seen is behind the round, with interrupts masked.
 *
 * The waits (CpuCall's, CpuRound's, the join) are plain waits. A test
 * build (DEBUG_ASSERT=1) bounds them by kSmpBoundMs (SMP_BOUND_MS,
 * build.sh): a target keeps interrupts masked only briefly, so a call not
 * answered within the bound is a broken invariant and PANICs, naming the
 * CPU. The self-test runs the bounded wait with the PANIC turned into a
 * reported failure. The ordering instructions (the pending word's
 * exchanges, the mailbox's push and take, the publication stores, the
 * round's lock, the ICR writes with their fences) are routines
 * (ord_x64.asm, smp_ord_x64.asm). Callers wait with interrupts enabled (two CPUs
 * calling each other each answer the other from their interrupt) and hold
 * no spin lock (a target spinning on it, masked, would never answer).
 * Both are checked by a PANIC. The lock check counts the spin locks a
 * thread takes with interrupts enabled (Cpu::lock_depth, which the counted
 * lock routines of smp_ord_x64.asm change): the deferred-release lock (thread_x64.cc), LineUnbind's
 * bind lock (line_x64.cc), devmem's Hold (its pool, device, IOMMU and kill
 * locks, devmem_x64.cc) and the give mutex (domain_x64.cc). The page
 * allocator's, the stack pool's, the slot table's and the serial port's
 * locks are taken with interrupts masked, which the masked check covers. The count is per CPU, which is right only
 * while a thread stays on its CPU; and the wait is a TSC deadline, which a
 * caller preempted while it waits can overrun. The only caller so far is
 * the self-test, on the BSP before the first thread. fn runs on its target
 * in the handler, interrupts masked: it must not take a lock, allocate or
 * wait.
 */
#include "debug.h"
#include "irq_x64.h"     // kIrqFirstDeviceVector
#include "ord_x64.h"     // SpinTry64, OrdLoad64, IrqSaveCli, IrqRestore
#include "ord_cpu_x64.h"  // IrqEnable (UNIT_STOP_TEST)
#include "smp_ord_x64.h"  // Xchg64, Cas64, OrdStore64, Xadd64, the counted lock
#include "stub.h"         // halt_forever (TrapStopClaim)
#include "thread_x64.h"  // the declarations
#include "x64.h"
#include "zero_x64.h"  // ZeroersStartHere

#ifndef KRAKEN_SMP_SELFTEST
#define KRAKEN_SMP_SELFTEST 0
#endif
#ifndef KRAKEN_SMP_NEG
#define KRAKEN_SMP_NEG 0
#endif
#ifndef KRAKEN_SMP_BOUND_MS
#define KRAKEN_SMP_BOUND_MS 1000
#endif
#ifndef KRAKEN_UNIT_STOP_TEST
#define KRAKEN_UNIT_STOP_TEST 0
#endif
#ifndef KRAKEN_UNIT_STOP_NEG
#define KRAKEN_UNIT_STOP_NEG 0
#endif

extern Cpu gCpus[kMaxCpus];                // stub_x64.cc
extern "C" uint32_t gCpuCount;             // stub_x64.cc: the CPUs started
extern uint64_t gTicksPerSecond;           // stub_x64.cc
extern "C" const uint64_t gIsrStackBytes;  // stub_x64.cc

// A call: struct SmpCall (smp_ord_x64.h), on its caller's stack until it
// is answered; only the call routines (smp_ord_x64.asm) touch its words.
namespace {

constexpr uint32_t kVecWake = 0x30;
constexpr uint32_t kVecCall = 0x31;
constexpr uint32_t kTimerVec = 32;  // stub_x64.cc, kTimerVector
static_assert(kVecWake > kTimerVec + 15 && kVecCall == kVecWake + 1 && kVecCall < kIrqFirstDeviceVector,
              "the IPI vectors: class 3, below the device vectors");
static_assert(kVecWake != 0x3d && kVecWake != 0x3e && kVecCall != 0x3d && kVecCall != 0x3e,
              "the IPI vectors: not the debug-trap self-test's int gates");
constexpr uint64_t kSmpBoundMs = KRAKEN_SMP_BOUND_MS;
// The bounds on the waits (a call's, a round's, the join) with their
// PANICs are a test build's (DEBUG_ASSERT=1) and the self-test's; a
// production build waits plainly.
#if defined(KRAKEN_DEBUG_ASSERT) && KRAKEN_DEBUG_ASSERT
constexpr bool kSmpBounded = true;
#else
constexpr bool kSmpBounded = false;
#endif

Cpu& ThisCpu() { return gCpus[ThisCpuIndex()]; }
uint64_t BoundTicks() { return gTicksPerSecond / 1000 * kSmpBoundMs; }

struct IrqOff {
  IrqOff() : rflags(IrqSaveCli()) {}
  ~IrqOff() { IrqRestore(rflags); }
  uint64_t rflags;
};
#if KRAKEN_SMP_ROUNDS  // the round: test images only (thread_x64.h)
// One at a time (gRoundLock, a spin lock taken with interrupts enabled,
// never in a handler; its word is the holder's CPU index + 1,
// OwnerAcquireCounted32); gRoundGen counts the rounds started, a CPU's
// round_seen the last it ran; fn, arg: gRoundCall (RoundPublish, RoundTake).
uint32_t gRoundLock = 0;
uint64_t gRoundGen = 0, gRoundCall[2] = {0, 0};
#if defined(KRAKEN_STACKB_HOLD) && KRAKEN_STACKB_HOLD
}  // namespace
uint64_t SmpRoundGenForTest() { return OrdLoad64(&gRoundGen); }  // STACKB_HOLD: X-drain's hold ends on a new round
namespace {
#endif
#define KRAKEN_SMP_SERVE_ROUND(c) ServeRound(c);
#else
#define KRAKEN_SMP_SERVE_ROUND(c)
#endif
// The join: the BSP sets gSmpGo once its timer is set up; each AP then sets
// up its own, joins, and counts itself in gSmpJoined. gSmpReady: every AP
// has joined (calls and rounds are refused before).
uint64_t gSmpGo = 0;
uint64_t gSmpJoined = 0;
uint64_t gSmpReady = 0;

// The unit-end stop (UnitStopClaim): 0 while the unit runs, then the ending
// CPU's index + 1, set once by a locked compare-exchange. gStopRoundRan:
// the winner's own flag, its round ran.
alignas(64) uint64_t gUnitStop = 0;
uint64_t gStopRoundRan = 0;
// A trap after another CPU's claim (TrapStopClaim), per CPU: 1, then its
// vector, error, rip, cr2 and rsp; written by that CPU with its ack
// (StopTrapRecordAndAck), read by the ending CPU after its round
// (StopTrapRecordLoad). Outside Cpu, so that no Cpu field moves.
uint64_t gTrapRec[kMaxCpus][6];
#if KRAKEN_UNIT_STOP_TEST
// UNIT_STOP_TEST: each test thread's spin count (its own word), the round test's
// steps (UNIT_STOP_TEST=2), and the rounds published after the claim (the
// stamp; only UNIT_STOP_NEG=no_stop_test can make one).
uint64_t gStopCount[kMaxCpus];
uint64_t gStopX = 0, gStopReady = 0, gStopRoundsAfterClaim = 0, gStopTrapReady = 0;
#endif

// A call's or a round's wait on CPU who, which acked the unit's stop: it
// halted with interrupts masked and never answers. This CPU acks too, in
// the middle of its routine (the one such ack: nothing after the stop
// reads the routine's state). If it holds the round lock it releases it
// first, so that a caller spinning for it gets it, sees the stop and acks.
// The tag load reads a word only this CPU sets to this value (its index
// + 1), so it is a read of this CPU's own store, not an ordering claim
// about another CPU's.
// Masked before the release: with the count back to 0 an interrupt's
// point a would ack this CPU as a thread's.
[[noreturn]] void StopSkip() {
  IrqDisable();
#if KRAKEN_SMP_ROUNDS && KRAKEN_UNIT_STOP_NEG != 4  // UNIT_STOP_NEG=no_release: the lock stays held
  if (OrdLoad32(&gRoundLock) == ThisCpuIndex() + 1) SpinReleaseCounted32(&gRoundLock);
#endif
  StopAckAndHalt(kStopAckSkip);
}
#if KRAKEN_UNIT_STOP_TEST == 2
void StopTestRoundHook(uint32_t self);
#endif

// Waits until *word >= want (with out: the call whose done word is word, its
// results then copied to out), interrupts as the caller has them, at most the
// bound. Expired: with panic, PANICs naming who; else says so, returns false.
bool SmpWait(const uint64_t* word, uint64_t want, uint32_t who, const char* what, bool panic, uint64_t* out = nullptr) {
  const bool bounded = kSmpBounded || !panic;
  const uint64_t until = rdtsc() + BoundTicks();
  // The answer, then who's ack, in one routine per turn.
  for (uint64_t r; (r = out != nullptr ? CallWaitLoad(word, &gCpus[who].stop_acked, out) : SmpWaitLoad(word, want, &gCpus[who].stop_acked)) != 0;) {
#if KRAKEN_UNIT_STOP_NEG != 3  // UNIT_STOP_NEG=no_skip: the wait goes on
    if (r == 1) StopSkip();
#endif
    if (bounded && rdtsc() > until) {
      DisplayString("smp: no answer within the bound from CPU ");
      DisplayUint64(who);
      DisplayString(" (");
      DisplayString(what);
      DisplayString(")\n");
      if (panic) PANIC("smp: a bounded wait expired");
      return false;
    }
    cpu_relax();
  }
  return true;
}

void CheckCaller(const char* what) {
  if (OrdLoad64(&gSmpReady) == 0) PANIC("smp: a call or round before every CPU joined");
  if ((readrflags() & kRflagsIf) == 0) {
    DisplayString(what);
    DisplayString("\n");
    PANIC("smp: cpu_call with interrupts masked");
  }
  if (ThisCpu().lock_depth != 0) PANIC("smp: cpu_call or round holding a spin lock");
}

// The mailbox, in the handler: taken whole, run oldest first, each call's
// fn on this stack's in and out (the routines copy them from and to the
// call; a result fn does not write is unspecified). CallAnswerNext reads
// next before it sets done: the caller's frame may be gone after. A call
// whose caller gave up (CallBounded with panic false: the self-test only)
// stays here with its frame gone, and its answer's stores (and the take's
// next) then write a dead frame: the self-test sends no call after it gives
// up, and that rule is the only cover.
void ServeCalls(Cpu& c) {
  uint64_t in[3], out[3] = {0, 0, 0}, fn;
  for (SmpCall* e = CallTakeFifo(&c.call_head, in, &fn); e != nullptr; e = CallAnswerNext(e, in, &fn, out)) {
    reinterpret_cast<SmpCallFn>(fn)(in, out);
  }
}
#if KRAKEN_SMP_ROUNDS
void ServeRound(Cpu& c) {
  uint64_t call[2];  // fn, arg: read after the generation (RoundTake)
  const uint64_t gen = RoundTake(&gRoundGen, gRoundCall, &c.round_seen, call);
  if (gen == 0) return;
  reinterpret_cast<SmpFn>(call[0])(reinterpret_cast<void*>(call[1]));
  OrdStore64(&c.round_seen, gen);
}
#endif
bool CallBounded(uint32_t j, SmpCallFn fn, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t out[3], bool panic) {
  if (j == ThisCpuIndex()) {
    const uint64_t in[3] = {a0, a1, a2};
    IrqOff off;
    fn(in, out);
    return true;
  }
  CheckCaller("smp: cpu_call");
  if (j >= gCpuCount || OrdLoad64(&gCpus[j].smp_joined) == 0) {
    PANIC("smp: cpu_call to a CPU not in the scheduler");
  }
  // The request's words, then its push (a locked compare-exchange, which
  // the handler's exchange takes), in one routine; the answer's words are
  // read after its done word, in another (SmpWait, CallWaitLoad).
  SmpCall req;
  CallPublish(&gCpus[j].call_head, &req, reinterpret_cast<uint64_t>(fn), a0, a1, a2);
  // Not preempted until the answer: the request is on this stack.
  PreemptHoldEnter();
  SendIpi(j, 1);
  const bool ok = SmpWait(&req.done, 1, j, "call", panic, out);
  PreemptHoldExit();
  return ok;
}
#if KRAKEN_SMP_ROUNDS
// The round; *ticks: its time, start to the last answer.
bool RoundBounded(SmpFn fn, void* arg, bool panic, uint64_t* ticks) {
  CheckCaller("smp: round");
  // Counted: not preempted while it is held. No round is published after
  // the unit's end is claimed: the ending CPU may still be serving the
  // round before, and must read a whole (fn, arg). The stop word is read
  // after the acquire's locked compare-exchange (same routine); a claim
  // is a locked operation before it or after it, and one after it finds
  // this round's IPIs or this CPU's ack to come.
  if (OwnerAcquireCounted32Load(&gRoundLock, &gUnitStop) != 0) {
#if KRAKEN_UNIT_STOP_NEG == 5  // UNIT_STOP_NEG=no_stop_test: published anyway, and stamped
    Xadd64(&gStopRoundsAfterClaim, 1);
#else
    IrqDisable();  // as in StopSkip
    SpinReleaseCounted32(&gRoundLock);
    StopAckAndHalt(kStopAckRound);
#endif
  }
  const uint32_t self = ThisCpuIndex();
#if KRAKEN_UNIT_STOP_TEST == 2
  StopTestRoundHook(self);
#endif
  const uint64_t t0 = rdtsc();
  // fn and arg, then the generation, stored in order in one routine (the
  // lock's holder is the one writer); a CPU that reads the generation
  // reads them after it (RoundTake).
  const uint64_t gen = RoundPublish(&gRoundGen, gRoundCall, fn, arg);
  for (uint32_t j = 0; j < gCpuCount; ++j) {
    if (j != self && OrdLoad64(&gCpus[j].smp_joined) != 0) SendIpi(j, 1);
  }
  {
    // A call IPI taken since the gen store may have run this round here
    // already (ServeRound); masked, the test and the run are one step.
    IrqOff off;
    if (gCpus[self].round_seen < gen) {
      fn(arg);
      OrdStore64(&gCpus[self].round_seen, gen);
    }
  }
  bool ok = true;
  for (uint32_t j = 0; j < gCpuCount && ok; ++j) {
    if (j != self && OrdLoad64(&gCpus[j].smp_joined) != 0) ok = SmpWait(&gCpus[j].round_seen, gen, j, "round", panic);
  }
  if (ticks != nullptr) *ticks = rdtsc() - t0;
  SpinReleaseCounted32(&gRoundLock);
  return ok;
}
#endif  // KRAKEN_SMP_ROUNDS
#if KRAKEN_SMP_SELFTEST
/* SMP_SELFTEST=1 (build.sh): on the BSP after the join, before the first
   thread, interrupts enabled for its length; lines "smp selftest: ...",
   the last "smp selftest: done, failures N". It stops at the first wait
   that expires (a call it gave up on stays in its target's mailbox). */
uint32_t gFailures = 0;
bool gStopped = false;

void Check(bool ok, const char* what) {
  DisplayString("smp selftest: ");
  DisplayString(what);
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
  if (!ok) ++gFailures;
}

// out: the CPU it ran on, whether interrupts were masked, whether it ran on
// the CPU's interrupt stack.
void ProbeFn(const uint64_t*, uint64_t out[3]) {
  uint64_t rsp;
  __asm__ volatile("movq %%rsp, %0" : "=r"(rsp));
  Cpu& c = ThisCpu();
  out[0] = c.index;
  out[1] = (readrflags() & kRflagsIf) == 0;
  out[2] = rsp <= c.isr_stack_top && rsp > c.isr_stack_top - gIsrStackBytes;
}

uint64_t gRoundRuns[kMaxCpus];
void CountFn(void*) { Xadd64(&gRoundRuns[ThisCpuIndex()], 1); }  // this CPU's, in its handler

// An AP's fn sends a wake to AP in[0] (a send only: no wait in a handler).
void WakeOtherFn(const uint64_t in[3], uint64_t*) { SendIpi(static_cast<uint32_t>(in[0]), 0); }

#if KRAKEN_SMP_NEG == 2
// The negative control: a call from a handler (interrupts masked) must PANIC.
void NopFn(const uint64_t*, uint64_t*) {}
void MaskedCallFn(const uint64_t*, uint64_t*) {
  uint64_t out[3];
  CpuCall(0, &NopFn, 0, 0, 0, out);
}
#endif

void SelfTest() {
  const uint32_t n = gCpuCount;
  const uint64_t saved_if = IrqSaveCli();
  IrqRestore(kRflagsIf);  // interrupts enabled for the test
#if KRAKEN_SMP_NEG == 2
  DisplayString("smp selftest: negative control: a call from an AP's handler\n");
  uint64_t neg_out[3];
  CpuCall(1, &MaskedCallFn, 0, 0, 0, neg_out);
#elif KRAKEN_SMP_NEG == 3
  // The negative control: a round with a counted spin lock held must PANIC.
  DisplayString("smp selftest: negative control: a round holding a spin lock\n");
  PreemptHoldEnter();
  CpuRound(&CountFn, nullptr);
#endif
  // 1. A call to each AP, and to this CPU.
  bool ok = true;
  for (uint32_t j = 1; j < n && !gStopped; ++j) {
    uint64_t p[3] = {~uint64_t{0}, 0, 0};  // ProbeFn's cpu, masked, on_ist
    if (!CallBounded(j, &ProbeFn, 0, 0, 0, p, false)) {
      gStopped = true;
      ok = false;
      break;
    }
    ok = ok && p[0] == j && p[1] && p[2];
  }
  Check(ok && n > 1, "a call to each AP ran there, interrupts masked, on its interrupt stack");
  if (!gStopped) {
    uint64_t p[3] = {~uint64_t{0}, 0, 0};
    CallBounded(0, &ProbeFn, 0, 0, 0, p, false);
    Check(p[0] == 0 && p[1], "a call to this CPU ran at once, interrupts masked");
  }
  // 2. Rounds.
  uint64_t max_ticks = 0;
  if (!gStopped) {
    constexpr uint64_t kRounds = 1000;
    const uint64_t gen0 = OrdLoad64(&gRoundGen);
    for (uint64_t r = 0; r < kRounds && !gStopped; ++r) {
      uint64_t t = 0;
      if (!RoundBounded(&CountFn, nullptr, false, &t)) gStopped = true;
      if (t > max_ticks) max_ticks = t;
    }
    ok = !gStopped && OrdLoad64(&gRoundGen) == gen0 + kRounds;
    for (uint32_t j = 0; j < n && ok; ++j) ok = OrdLoad64(&gRoundRuns[j]) == kRounds && OrdLoad64(&gCpus[j].round_seen) == gen0 + kRounds;
    Check(ok, "1000 rounds: every CPU ran each round once");
    DisplayString("smp selftest: round latency max ");
    DisplayUint64(max_ticks / (gTicksPerSecond / 1000000 == 0 ? 1 : gTicksPerSecond / 1000000));
    DisplayString(" us (hex), bound ");
    DisplayUint64(kSmpBoundMs);
    DisplayString(" ms (hex)\n");
  }
  // 3. Wakes: to this CPU twice, masked (the second finds it pending); to
  // each AP; from one AP to another.
  if (!gStopped) {
    Cpu& c = ThisCpu();
    const uint64_t taken = c.ipi_taken[0], supp = c.ipi_suppressed[0];
    bool first, second;
    {
      IrqOff off;
      first = SendIpi(0, 0);
      second = SendIpi(0, 0);
    }
    bool got = SmpWait(&c.ipi_taken[0], taken + 1, 0, "wake to self", false);
    for (int k = 0; k < 1000; ++k) cpu_relax();
    Check(first && !second && got && c.ipi_taken[0] == taken + 1 && c.ipi_suppressed[0] == supp + 1,
          "a wake to this CPU while pending was suppressed, and taken once");
    {
      IrqOff off;  // this CPU's words
      if (c.wake_head == nullptr && OrdLoad64(reinterpret_cast<const uint64_t*>(&c.wake_remote)) == 0) c.resched = 0;
    }
    if (!got) gStopped = true;
  }
  if (!gStopped) {
    ok = n > 1;
    for (uint32_t j = 1; j < n && ok; ++j) {
      const uint64_t before = OrdLoad64(&gCpus[j].ipi_taken[0]);
      SendIpi(j, 0);
      ok = SmpWait(&gCpus[j].ipi_taken[0], before + 1, j, "wake", false);
    }
    if (!ok) gStopped = true;
    Check(ok, "a wake to each AP was taken there");
  }
  if (!gStopped) {
    ok = n > 2;
    if (ok) {
      const uint64_t before = OrdLoad64(&gCpus[2].ipi_taken[0]);
      uint64_t out[3];
      ok = CallBounded(1, &WakeOtherFn, 2, 0, 0, out, false) &&
           SmpWait(&gCpus[2].ipi_taken[0], before + 1, 2, "wake from an AP", false);
      if (!ok) gStopped = true;
    }
    Check(ok, "an AP's wake to another AP was taken there");
  }
  if (gStopped && gFailures == 0) gFailures = 1;
  DisplayString("smp selftest: done, failures ");
  DisplayUint64(gFailures);
  DisplayString("\n");
  IrqRestore(saved_if);
}
#endif  // KRAKEN_SMP_SELFTEST

}  // namespace

bool CallerOk() {
  return OrdLoad64(&gSmpReady) != 0 && (readrflags() & kRflagsIf) != 0 && ThisCpu().lock_depth == 0;
}
bool SendIpi(uint32_t j, uint32_t which) {
  if (j >= gCpuCount || which > 1) PANIC("smp: SendIpi to no CPU or on no vector");
  Cpu& self = ThisCpu();
  // The pending word's exchange comes after the sender published its work
  // (the caller's stores and locked pushes are before this call).
  if (SpinTry64(&gCpus[j].ipi_pending[which]) == 0) {
    ++self.ipi_suppressed[which];  // a statistic: this CPU's
    return false;
  }
  ++self.ipi_sent[which];
#if KRAKEN_SMP_NEG == 1
  return true;  // the negative control: no interrupt is sent
#endif
  const uint32_t vec = which == 0 ? kVecWake : kVecCall;
  // The fences and the ICR write are one routine, called directly in the
  // mode gX2apic names (gApic.ipi's two forms, without its table load and
  // indirect call): X2apicIpiSend (ord_x64.asm), or XapicIpiSend
  // (smp_ord_x64.asm; IF masked, the ICR's busy wait, plain: no bound, and
  // both ICR words, the destination in ICR high 31:24). An xAPIC-mode
  // lapic_id is 8 bits (WakeupAPs skips an id above 254).
  const uint32_t dest = j == self.index ? 0 : gCpus[j].lapic_id;
  const uint32_t low = j == self.index ? vec | 1u << 14 | 1u << 18  // shorthand Self
                                       : vec | 1u << 14;            // fixed, physical
  if (gX2apic) {
    X2apicIpiSend(self.lapic, dest, low);
  } else {
    if (dest > 0xFF) PANIC("smp: an xAPIC IPI destination above 255");
    XapicIpiSend(self.lapic, dest << 24, low);
  }
  return true;
}

bool SmpVector(uint64_t vector) {
  if (vector != kVecWake && vector != kVecCall) return false;
  Cpu& c = ThisCpu();
  const uint32_t which = static_cast<uint32_t>(vector - kVecWake);
  // Cleared before anything published is read (the file's comment); the
  // unit's stop word read after the clear, in the same routine.
  const StopAndKick sk = IpiPendingClearThenLoad(&c.ipi_pending[which], &gUnitStop, &c.kill_kick);
  const uint64_t stop = sk.stop;
  ++c.ipi_taken[which];  // a statistic: this CPU's, interrupts masked
  if (which == 0) {
    // The next scheduling point drains the wake list.
    c.resched = 1;  // this CPU's, interrupts masked
  } else {
    ServeCalls(c);
    KRAKEN_SMP_SERVE_ROUND(c)
    // The unit's end: this CPU acks at its first point (thread_x64.h);
    // what was pushed before is served above. A claim after the clear
    // comes with another call IPI.
    if (stop != 0) {
#if KRAKEN_UNIT_STOP_NEG == 6  // UNIT_STOP_NEG=ack_in_routine: at once, whatever runs
      StopAckAndHalt(kStopAckVector);
#endif
      c.stop_pending |= kStopUnit;  // this CPU's, interrupts masked
      c.resched = 1;
    }
    KRAKEN_KILL_KICK_TAKE(c, sk.kick)
  }
  return true;  // InterruptStub sends the EOI
}

void CpuCall(uint32_t j, SmpCallFn fn, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t out[3]) {
  CallBounded(j, fn, a0, a1, a2, out, true);
}
#if KRAKEN_SMP_ROUNDS
// Callers from thread context: a thread holding gRoundLock, or with a call
// on its stack, must stay on its CPU and not be preempted until its wait
// ends, once threads run on more than one CPU.
void CpuRound(SmpFn fn, void* arg) { RoundBounded(fn, arg, true, nullptr); }
#endif
[[noreturn]] void SmpApJoin(Cpu* self) {
  // Unbounded: the BSP's setup before it may take long (firmware, the
  // console); this CPU has nothing else to do.
  while (OrdLoad64(&gSmpGo) == 0) cpu_relax();
  SmpApTimer(self->lapic);
  ThreadsApInit();  // no flip yet
  ZeroersStartHere();  // this CPU's zeroer (zero_x64.h)
  KRAKEN_MARK_WORKERS_START()  // this CPU's mark worker (debug.h)
  OrdStore64(&self->tlb_seen, 0); Xchg64(&self->smp_joined, 1); TlbGateNow();  // rule L FIX-1b (TlbAllFlushedSince)
  Xadd64(&gSmpJoined, 1);
  ThreadsApIdle();
}

void SmpBspBarrier() {
  gCpus[0].smp_joined = 1;  // no rule L sequence: nothing retires before gSmpGo (TlbAllFlushedSince)
  OrdStore64(&gSmpGo, 1);
  // gCpuCount counts the CPUs started (WakeupAPs waited for each), so each
  // joins within microseconds of the go.
  const uint64_t until = rdtsc() + BoundTicks();
  while (OrdLoad64(&gSmpJoined) < gCpuCount - 1) {
    if (kSmpBounded && rdtsc() > until) {
      for (uint32_t j = 1; j < gCpuCount; ++j) {
        if (OrdLoad64(&gCpus[j].smp_joined) == 0) {
          DisplayString("smp: CPU ");
          DisplayUint64(j);
          DisplayString(" did not join\n");
          break;
        }
      }
      PANIC("smp: an AP did not join the scheduler");
    }
    cpu_relax();
  }
  OrdStore64(&gSmpReady, 1);
  DisplayString("smp: ");
  DisplayUint64(gCpuCount);
  DisplayString(" CPUs in the scheduler, vectors 30/31\n");
#if KRAKEN_SMP_SELFTEST
  SelfTest();
#endif
}

#if KRAKEN_UNIT_STOP_TEST
/* UNIT_STOP_TEST (build.sh): the unit-end stop's test, on 4 CPUs, the unit's
   exit on the boot CPU. Its threads are test threads (TestThreadOn,
   kernel code) that enable interrupts. Lines "unit stop: ...", the last
   "unit stop test N: ...: ok" or "...: FAILED".
   1: on each AP a thread spins, counting in its own word, and spends most
   of each turn inside a counted section (PreemptHoldEnter), flagged in its
   own word. Expect every AP acked at point a, outside the section, and
   its count frozen after the acks (UNIT_STOP_NEG=no_round: no ack, counts move;
   ack_in_routine: acked in the vector, inside the section).
   2: rounds in flight. CPU 1's thread X takes the round lock and, before
   it publishes, waits until CPU 3 (spinning, as in 1) acked; CPU 2's thread
   Y calls a round meanwhile and spins for the lock. Expect X acked from
   its wait (the skip, releasing the lock), Y acked at its acquire without
   publishing, CPU 3 at point a, and no round published after the claim
   (UNIT_STOP_NEG=no_serve, no_skip, no_release: a CPU never acks, the bounded
   wait PANICs; no_stop_test: Y publishes, the stamp counts it).
   3: a trap ends the unit. CPU 1 and 3 spin as in 1; the boot CPU's exit
   waits, interrupts masked, for the claim of CPU 2's thread, which then
   executes ud2 (#UD, vector 6). Expect the trap's frame last, the boot CPU
   acked at its lost claim and CPU 1 and 3 at point a (UNIT_STOP_NEG=
   trap_no_round: no round, their counts move).
   4: a trap during another CPU's end. CPU 1 and 3 spin as in 1; CPU 2's
   thread masks interrupts, says so, and waits for the claim, then executes
   ud2; the boot CPU's exit claims once it said so. Expect CPU 2 acked from
   its trap, which prints nothing, and the exit's frame the only terminal
   one, with the boot CPU's line for CPU 2's trap record (vector 6)
   (UNIT_STOP_NEG=trap_no_claim: the trap takes no claim and never acks,
   the bounded wait PANICs; trap_no_record: CPU 2 acks without its record,
   no line, the test line FAILED).
   5: the boot CPU is a trap's loser. As 3, CPU 2's trap ends the unit;
   the boot CPU, masked before its exit's claim, then executes ud2 itself.
   Expect the boot CPU acked from its trap (8), CPU 2's line for its record
   (vector 6), and CPU 2's trap frame last. */
namespace {
uint64_t gStopInside[kMaxCpus];
uint64_t StopTestTicks(uint64_t ms) { return gTicksPerSecond / 1000 * ms; }

void StopSpinJob() {
  IrqEnable();
  const uint32_t me = ThisCpuIndex();
  for (uint64_t n = 1;; ++n) {
    PreemptHoldEnter();
    OrdStore64(&gStopInside[me], 1);
    for (int k = 0; k < 4000; ++k) cpu_relax();
    OrdStore64(&gStopInside[me], 0);
    PreemptHoldExit();
    for (int k = 0; k < 400; ++k) cpu_relax();
    OrdStore64(&gStopCount[me], n);
  }
}

void StopEmptyFn(void*) {}

void StopRoundXJob() {
  IrqEnable();
  CpuRound(&StopEmptyFn, nullptr);  // waits in StopTestRoundHook, then acks
  DisplayString("unit stop: CPU 1's round returned: BAD\n");
}

void StopRoundYJob() {
  IrqEnable();
  while (OrdLoad64(&gStopX) == 0) cpu_relax();
  OrdStore64(&gStopReady, 1);
  CpuRound(&StopEmptyFn, nullptr);  // spins for the lock X holds
  DisplayString("unit stop: CPU 2's round returned: BAD\n");
}

// Waits up to ms for *w to be nonzero; whether it is.
bool StopWaitWord(const uint64_t* w, uint64_t ms) {
  const uint64_t t0 = rdtsc();
  while (OrdLoad64(w) == 0) {
    if (rdtsc() - t0 > StopTestTicks(ms)) return false;
    cpu_relax();
  }
  return true;
}

// CPU 2's thread under 3, 4 and 5: the trap.
void StopTrapJob() {
#if KRAKEN_UNIT_STOP_TEST != 4
  IrqEnable();
  OrdStore64(&gStopTrapReady, 1);
  if (!StopWaitWord(&gStopReady, 20000)) DisplayString("unit stop: CPU 2 did not see the test ready\n");
#else
  // Interrupts masked (TestThreadOn): the stop's call IPI waits until the trap.
  OrdStore64(&gStopTrapReady, 1);
  while (OrdLoad64(&gUnitStop) == 0) cpu_relax();
#endif
  KRAKEN_UNIT_TRAP_LATE_JUMP() __builtin_trap();  // ud2
}
}  // namespace

void StopTestJobsStart() {
  if (gCpuCount != 4) PANIC("unit stop test: needs 4 CPUs");
#if KRAKEN_UNIT_STOP_TEST == 1
  for (uint32_t j = 1; j < gCpuCount; ++j) TestThreadOn(j, &StopSpinJob);
#elif KRAKEN_UNIT_STOP_TEST >= 3
  TestThreadOn(1, &StopSpinJob);
  TestThreadOn(2, &StopTrapJob);
  TestThreadOn(3, &StopSpinJob);
#else
  TestThreadOn(1, &StopRoundXJob);
  TestThreadOn(2, &StopRoundYJob);
  TestThreadOn(3, &StopSpinJob);
#endif
}

namespace {
// RoundBounded, the lock held, before it publishes: X (CPU 1) says it holds
// the lock and waits for CPU 3's ack (or 20 s: the unit's exit comes first).
void StopTestRoundHook(uint32_t self) {
  if (self != 1 || OrdLoad64(&gUnitStop) != 0) return;
  OrdStore64(&gStopX, 1);
  if (!StopWaitWord(&gCpus[3].stop_acked, 20000)) DisplayString("unit stop: CPU 3 did not ack before CPU 1's round\n");
}

// The ending CPU, interrupts masked, before its claim: the test's threads
// are where the test wants them (or 2 s).
void StopTestBeforeClaim() {
  if (OrdLoad64(&gUnitStop) != 0) return;
  bool ready = true;
  for (uint32_t j = KRAKEN_UNIT_STOP_TEST == 2 ? 3 : 1; j < gCpuCount; ++j) {
    if (KRAKEN_UNIT_STOP_TEST >= 3 && j == 2) continue;  // the trap's CPU counts nothing
    ready = StopWaitWord(&gStopCount[j], 2000) && ready;
  }
#if KRAKEN_UNIT_STOP_TEST >= 3
  ready = StopWaitWord(&gStopTrapReady, 2000) && ready;
#endif
#if KRAKEN_UNIT_STOP_TEST == 3 || KRAKEN_UNIT_STOP_TEST == 5
  // CPU 2's trap ends the unit: this end, masked, waits for its claim.
  OrdStore64(&gStopReady, 1);
  ready = StopWaitWord(&gUnitStop, 20000) && ready;
#endif
#if KRAKEN_UNIT_STOP_TEST == 5
  if (!ready) DisplayString("unit stop: the test's threads did not start\n");
  __builtin_trap();  // ud2: this CPU's trap after CPU 2's claim
#endif
#if KRAKEN_UNIT_STOP_TEST == 2
  ready = StopWaitWord(&gStopReady, 2000) && ready;
  // Y into its spin: its acquire counts the lock before its first try.
  ready = StopWaitWord(reinterpret_cast<const uint64_t*>(&gCpus[2].lock_depth), 2000) && ready;
#endif
  if (!ready) DisplayString("unit stop: the test's threads did not start\n");
}

// The ending CPU, after the round (or, with no_round, in its place).
void StopTestReport() {
  const uint32_t self = ThisCpuIndex();
  uint64_t before[kMaxCpus], acked = 0, joined = 0;
  for (uint32_t j = 0; j < gCpuCount; ++j) before[j] = OrdLoad64(&gStopCount[j]);
  for (uint64_t t0 = rdtsc(); rdtsc() - t0 < StopTestTicks(50);) cpu_relax();
  bool ok = true;
  for (uint32_t j = 0; j < gCpuCount; ++j) {
    if (j == self || OrdLoad64(&gCpus[j].smp_joined) == 0) continue;
    ++joined;
    const uint64_t point = OrdLoad64(&gCpus[j].stop_acked);
    const uint64_t inside = OrdLoad64(&gStopInside[j]);
    const bool frozen = OrdLoad64(&gStopCount[j]) == before[j];
    uint64_t want = kStopAckThread;
#if KRAKEN_UNIT_STOP_TEST == 2
    want = j == 1 ? kStopAckSkip : j == 2 ? kStopAckRound : kStopAckThread;
#elif KRAKEN_UNIT_STOP_TEST == 3
    want = j == 0 ? kStopAckLost : kStopAckThread;
#elif KRAKEN_UNIT_STOP_TEST == 4
    want = j == 2 ? kStopAckTrap : kStopAckThread;
#elif KRAKEN_UNIT_STOP_TEST == 5
    want = j == 0 ? kStopAckTrap : kStopAckThread;
#endif
    // A trap's loser: its record, vector 6 (ud2).
    uint64_t rec5[5];
    const bool rec = want != kStopAckTrap || (StopTrapRecordLoad(&gCpus[j].stop_acked, gTrapRec[j], rec5) == 1 && rec5[0] == 6);
    const bool good = point == want && inside == 0 && frozen && rec;
    if (point != 0) ++acked;
    DisplayString("unit stop: CPU ");
    DisplayUint64(j);
    DisplayString(" acked at ");
    DisplayUint64(point);
    DisplayString(" (want ");
    DisplayUint64(want);
    DisplayString("), inside a section ");
    DisplayUint64(inside);
    DisplayString(frozen ? ", count frozen" : ", count MOVED");
    if (!rec) DisplayString(", trap record MISSING");
    DisplayString(good ? ": ok\n" : ": BAD\n");
    ok = ok && good;
  }
  const uint64_t stamp = OrdLoad64(&gStopRoundsAfterClaim);
  ok = ok && stamp == 0 && acked == joined;
  DisplayString("unit stop test ");
  DisplayUint64(KRAKEN_UNIT_STOP_TEST);
  DisplayString(": ");
  DisplayUint64(acked);
  DisplayString(" of ");
  DisplayUint64(joined);
  DisplayString(" CPUs acked, rounds published after the claim ");
  DisplayUint64(stamp);
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
}
}  // namespace
#endif  // KRAKEN_UNIT_STOP_TEST

/* The unit-end stop (thread_x64.h). Every end path calls UnitStopClaim
   first, interrupts masked: the first CPU to claim ends the unit; a CPU
   that finds another's claim acks and halts (two concurrent ends give one
   end frame). Then, with the handed-out functions' interrupts off,
   UnitStopRound (the winner only, once): a call IPI to every other CPU in
   the scheduler, which acks at its first point, then a wait for each ack,
   serving this CPU's calls and rounds meanwhile (a CPU in a call to this
   one, or holding a round, finishes it first). A production build waits
   plainly: a CPU keeps interrupts masked or holds a counted lock only
   briefly. A test build (DEBUG_ASSERT=1, or UNIT_STOP_TEST) bounds each wait
   and PANICs, naming the CPU. Afterwards the end's reports read final
   per-CPU state: each CPU's last stores come before its ack. */
void UnitStopClaim() {
#if KRAKEN_UNIT_STOP_TEST
  StopTestBeforeClaim();
#endif
  const uint64_t me = ThisCpuIndex() + 1;
  const uint64_t seen = Cas64(&gUnitStop, 0, me);
  if (seen != 0 && seen != me) StopAckAndHalt(kStopAckLost);
}

// TrapStub's claim (thread_x64.h, KRAKEN_TRAP_STOP_CLAIM): no test hook.
// GS is this CPU's record at any trap through the stub's IDT, as
// TrapStub's IST test assumes already; a CPU not yet in the scheduler
// halts as before (false). A CPU that lost records the trap in its own
// record (gTrapRec[idx], outside Cpu) and acks here, before any output, in one routine
// (StopTrapRecordAndAck: the record's stores, then the ack's); the ending
// CPU reads the ack and then the record in one routine (StopTrapLines).
bool TrapStopClaim(uint64_t vector, uint64_t error, uint64_t rip, uint64_t cr2, uint64_t rsp) {
#if KRAKEN_UNIT_STOP_NEG == 7  // UNIT_STOP_NEG=trap_no_claim: no claim, no ack, no round
  (void)vector, (void)error, (void)rip, (void)cr2, (void)rsp;
  return false;
#else
  const uint32_t idx = ThisCpuIndex();
  if (OrdLoad64(&gSmpReady) == 0 || idx >= gCpuCount || OrdLoad64(&gCpus[idx].smp_joined) == 0) return false;
  const uint64_t me = idx + 1;
  const uint64_t seen = Cas64(&gUnitStop, 0, me);
  if (seen != 0 && seen != me) {
    StopDomClearSelf();  // as StopAckAndHalt
#if KRAKEN_UNIT_STOP_NEG == 9  // UNIT_STOP_NEG=trap_no_record: the ack without the record
    (void)vector, (void)error, (void)rip, (void)cr2, (void)rsp;
    OrdStore64(&gCpus[idx].stop_acked, kStopAckTrap);
#else
    StopTrapRecordAndAck(&gCpus[idx].stop_acked, gTrapRec[idx], vector, error, rip, cr2, rsp);
#endif
    halt_forever();
  }
  return true;
#endif
}

namespace {
// After the round: one line per CPU that acked from a trap with its record.
void StopTrapLines(uint32_t self) {
  for (uint32_t j = 0; j < gCpuCount; ++j) {
    uint64_t rec[5];
    if (j == self || StopTrapRecordLoad(&gCpus[j].stop_acked, gTrapRec[j], rec) == 0) continue;
    DisplayString("unit stop: CPU ");
    DisplayUint64(j);
    DisplayString(" trapped after the claim: vector ");
    DisplayUint64(rec[0]);
    DisplayString(" error ");
    DisplayUint64(rec[1]);
    DisplayString(" rip ");
    DisplayUint64(rec[2]);
    DisplayString(" cr2 ");
    DisplayUint64(rec[3]);
    DisplayString(" rsp ");
    DisplayUint64(rec[4]);
    DisplayString("\n");
  }
}
}  // namespace

void UnitStopRound() {
  if (gStopRoundRan != 0) return;  // the winner's own word: abort into fault, any path into HaltUnit
  gStopRoundRan = 1;
  StopDomClearSelf();  // a K5 wait on another CPU serves no thread here
#if KRAKEN_UNIT_STOP_NEG != 1 && KRAKEN_UNIT_STOP_NEG != 8  // UNIT_STOP_NEG=no_round, trap_no_round: the other CPUs run on
  Cpu& c = ThisCpu();
  for (uint32_t j = 0; j < gCpuCount; ++j) {
    if (j != c.index && OrdLoad64(&gCpus[j].smp_joined) != 0) SendIpi(j, 1);
  }
  const bool bounded = kSmpBounded || KRAKEN_UNIT_STOP_TEST != 0;
  for (uint32_t j = 0; j < gCpuCount; ++j) {
    if (j == c.index || OrdLoad64(&gCpus[j].smp_joined) == 0) continue;
    const uint64_t until = rdtsc() + BoundTicks();
    while (OrdLoad64(&gCpus[j].stop_acked) == 0) {
#if KRAKEN_UNIT_STOP_NEG != 2  // UNIT_STOP_NEG=no_serve
      ServeCalls(c);
      KRAKEN_SMP_SERVE_ROUND(c)
#endif
      if (bounded && rdtsc() > until) {
        DisplayString("unit stop: no ack within the bound from CPU ");
        DisplayUint64(j);
        DisplayString("\n");
        PANIC("smp: a CPU did not ack the unit's stop");
      }
      cpu_relax();
    }
  }
  StopTrapLines(c.index);
#endif
#if KRAKEN_UNIT_STOP_TEST
  StopTestReport();
#endif
}

// SmpApsReleased (x64.h).
bool SmpApsReleased() { return OrdLoad64(&gSmpGo) != 0; }

// Rule L (ord_x64.asm, "Rule L"): the retire generation, a line of its own;
// only TlbRetire (LOCK XADD) changes it.
extern "C" {
alignas(64) uint64_t gTlbGen = 1;
}

/* TlbAllFlushedSince (thread_x64.h). The joined set: a new AP sets its
   tlb_seen to 0 (below every tag), then joins with a locked exchange, then
   runs the gate (TlbGateNow) before anything else (SmpApJoin). A check
   that sees it joined sees 0 or a later gate's value,
   and one that missed the join came before it in the locked order, so the
   AP's generation load, after its join, returns at least the tag, and its
   CR3 reload follows. The boot CPU joins with a plain store before gSmpGo,
   before any retire; its first dispatch's gate (runtime.asm) records the
   generation. A CPU that is not joined runs no thread. */
bool TlbAllFlushedSince(uint64_t g) {
  for (uint32_t j = 0; j < gCpuCount; ++j) {
    if (OrdLoad64(&gCpus[j].smp_joined) == 0) continue;
    const uint64_t seen = OrdLoad64(&gCpus[j].tlb_seen);
    if ((seen >> 63) == 0 && seen < g) return false;
  }
  return true;
}

#ifndef KRAKEN_TLB_NEG_flushed_max
#define KRAKEN_TLB_NEG_flushed_max 0
#endif
/* The flushed-through word (x64.h, TlbFlushedRaise): F holds for every tag at or below it, at every later time,
   where F(T) is TlbAllFlushedSince(T)'s answer: every joined CPU is idle or has flushed for T or later. Only
   AtomicMax raises it; a line of its own, since every raiser writes it. */
struct alignas(64) FlushedLine {
  uint64_t through;
  uint64_t pad[7];
};
FlushedLine gTlbFlushed = {0, {}};
static_assert(sizeof(FlushedLine) == 64, "a line of its own");

/* TlbFlushedRaise (x64.h). g0 is loaded first, so no tag retired after it is claimed (every such tag is above
   g0). Then the walk of TlbAllFlushedSince: each non-idle joined CPU's seen bounds m from above, and the word is
   raised to m. Why F(m) holds after the walk, and stays true: a non-idle CPU read with seen >= m gated (reloaded
   CR3) after the generation reached seen, so after every retire up to m, and its seen only grows outside the
   idle bit; an idle one (bit 63) runs no thread and, at its idle exit, clears the bit, then compares gTlbGen
   (>= g0 >= m) with its seen and reloads CR3 if they differ (IdleStiHltCli), before running anything; one read
   between that exchange and the compare shows its old seen with bit 63 clear, which only lowers m; a CPU not
   joined at the walk joins with a locked exchange and gates before running anything (SmpApJoin). Any context,
   interrupts either way; takes no lock. TLB_NEG=flushed_max (build.sh, a test build): the walk's minimum is
   dropped, so the word reaches g0 while a CPU that runs a thread has not flushed (the TLB_SELFTEST=2 probe's "T3"
   blocked take must then reuse, and its line FAIL). */
uint64_t TlbFlushedRaise() {
  const uint64_t g0 = OrdLoad64(&gTlbGen);
  uint64_t m = g0;
  for (uint32_t j = 0; j < gCpuCount && !KRAKEN_TLB_NEG_flushed_max; ++j) {
    if (OrdLoad64(&gCpus[j].smp_joined) == 0) continue;
    const uint64_t seen = OrdLoad64(&gCpus[j].tlb_seen);
    if ((seen >> 63) == 0 && seen < m) m = seen;
  }
  for (uint64_t w = OrdLoad64(&gTlbFlushed.through); w < m;) {
    const uint64_t was = Cas64(&gTlbFlushed.through, w, m);
    if (was == w) return m;
    w = was;
  }
  return OrdLoad64(&gTlbFlushed.through);
}

// TlbFlushedThrough (x64.h).
uint64_t TlbFlushedThrough() { return OrdLoad64(&gTlbFlushed.through); }

/* TlbLaggards (x64.h). The same walk as TlbAllFlushedSince. A CPU that
   idles or gates after its load gets a wake it does not need: harmless (with
   no wake work its interrupt end only gates and checks for a switch). */
uint32_t TlbLaggards(uint64_t g) {
  uint32_t sent = 0;
  for (uint32_t j = 0; j < gCpuCount; ++j) {
    if (OrdLoad64(&gCpus[j].smp_joined) == 0) continue;
    const uint64_t seen = OrdLoad64(&gCpus[j].tlb_seen);
    if ((seen >> 63) == 0 && seen < g && SendIpi(j, 0)) ++sent;
  }
  return sent;
}
