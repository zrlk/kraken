/*
 * Kraken EFI stub, x86-64: the CPUs in the scheduler (THREADS_SMP=1,
 * build.sh): the APs' join, the two inter-processor interrupts, a call on
 * one CPU (CpuCall) and a round on every CPU (CpuRound).
 *
 * Vectors. kVecWake (0x30) and kVecCall (0x31) are in priority class 3:
 * above the timer's (32, class 2), below every device vector (0x40-0xFE,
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
 * xAPIC only (MMIO ICR, delivery status polled): a CPU the firmware left
 * in x2APIC mode (IA32_APIC_BASE bit 10) stops the boot.
 *
 * A round runs fn once on each CPU: the initiator, like the handler, runs
 * it only if its round_seen is behind the round, with interrupts masked.
 *
 * The waits (CpuCall's, CpuRound's) are bounded by kSmpBoundMs
 * (SMP_BOUND_MS, build.sh): a target keeps interrupts masked only briefly,
 * so a call not answered within the bound is a broken invariant and PANICs,
 * naming the CPU. The self-test runs the same wait with the PANIC turned
 * into a reported failure. Callers wait with interrupts enabled (two CPUs
 * calling each other each answer the other from their interrupt) and hold
 * no spin lock (a target spinning on it, masked, would never answer).
 * Both are checked by a PANIC. The lock check counts the spin locks a
 * thread takes with interrupts enabled; each calls KRAKEN_SMP_LOCK_DEPTH
 * (thread_x64.h): the deferred-release lock (thread_x64.cc), LineUnbind's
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
#include "thread_x64.h"  // the declarations (THREADS_SMP)
#include "x64.h"

#ifndef KRAKEN_SMP_SELFTEST
#define KRAKEN_SMP_SELFTEST 0
#endif
#ifndef KRAKEN_SMP_NEG
#define KRAKEN_SMP_NEG 0
#endif
#ifndef KRAKEN_SMP_BOUND_MS
#define KRAKEN_SMP_BOUND_MS 1000
#endif

extern Cpu gCpus[kMaxCpus];                // stub_x64.cc
extern "C" uint32_t gCpuCount;             // stub_x64.cc: the CPUs started
extern uint64_t gTicksPerSecond;           // stub_x64.cc
extern "C" const uint64_t gIsrStackBytes;  // stub_x64.cc

// A call: on its caller's stack until done is set; pushed on the target's
// mailbox (Cpu::call_head, a lock-free stack) and run in its handler.
struct SmpCall {
  SmpFn fn;
  void* arg;
  SmpCall* next;
  uint64_t done;
};

namespace {

constexpr uint32_t kVecWake = 0x30;
constexpr uint32_t kVecCall = 0x31;
constexpr uint32_t kTimerVec = 32;  // stub_x64.cc, kTimerVector
static_assert(kVecWake > kTimerVec + 15 && kVecCall == kVecWake + 1 && kVecCall < kIrqFirstDeviceVector,
              "the IPI vectors: class 3, below the device vectors");
static_assert(kVecWake != 0x3d && kVecWake != 0x3e && kVecCall != 0x3d && kVecCall != 0x3e,
              "the IPI vectors: not the debug-trap self-test's int gates");
constexpr uint64_t kSmpBoundMs = KRAKEN_SMP_BOUND_MS;
constexpr uint64_t kApicExtd = uint64_t{1} << 10;  // IA32_APIC_BASE: x2APIC mode

Cpu& ThisCpu() { return gCpus[ThisCpuIndex()]; }
uint64_t BoundTicks() { return gTicksPerSecond / 1000 * kSmpBoundMs; }

struct IrqOff {
  IrqOff() { __asm__ volatile("pushfq; popq %0; cli" : "=r"(rflags)::"memory"); }
  ~IrqOff() {
    if (rflags & kRflagsIf) __asm__ volatile("sti" ::: "memory");
  }
  uint64_t rflags;
};

// The round: one at a time (gRoundLock, a spin lock taken with interrupts
// enabled, never in a handler); gRoundGen counts the rounds started, and a
// CPU's round_seen is the last it ran. fn and arg are stored before the
// generation (release), and read after it (acquire).
uint64_t gRoundLock = 0;
uint64_t gRoundGen = 0;
SmpFn gRoundFn = nullptr;
void* gRoundArg = nullptr;

// The join: the BSP sets gSmpGo once its timer is set up; each AP then sets
// up its own, joins, and counts itself in gSmpJoined. gSmpReady: every AP
// has joined (calls and rounds are refused before).
uint64_t gSmpGo = 0;
uint64_t gSmpJoined = 0;
uint64_t gSmpReady = 0;

void CheckXapic() {
  if ((rdmsr(kApicBaseMsr) & kApicExtd) != 0) PANIC("smp: the local APIC is in x2APIC mode (xAPIC only)");
}

// Waits until *word >= want, interrupts as the caller has them, at most
// the bound. Expired: with panic, names the CPU who and PANICs; without,
// says so and returns false (the self-test's reported failure).
bool SmpWait(const uint64_t* word, uint64_t want, uint32_t who, const char* what, bool panic) {
  const uint64_t until = rdtsc() + BoundTicks();
  while (__atomic_load_n(word, __ATOMIC_ACQUIRE) < want) {
    if (rdtsc() > until) {
      DisplayString("smp: no answer within the bound from CPU ");
      DisplayUint64(who);
      DisplayString(" (");
      DisplayString(what);
      DisplayString(")\n");
      if (panic) PANIC("smp: a bounded wait expired");
      return false;
    }
    __asm__ volatile("pause");
  }
  return true;
}

void CheckCaller(const char* what) {
  if (__atomic_load_n(&gSmpReady, __ATOMIC_ACQUIRE) == 0) PANIC("smp: a call or round before every CPU joined");
  if ((readrflags() & kRflagsIf) == 0) {
    DisplayString(what);
    DisplayString("\n");
    PANIC("smp: cpu_call with interrupts masked");
  }
  if (ThisCpu().lock_depth != 0) PANIC("smp: cpu_call or round holding a spin lock");
}

// The mailbox, in the handler: taken whole, run oldest first. next is read
// before done is set: the caller's frame may be gone after. A call whose
// caller gave up (CallBounded with panic false: the self-test only) stays
// here with its frame gone; the self-test sends no call after it gives up.
void ServeCalls(Cpu& c) {
  SmpCall* r = __atomic_exchange_n(&c.call_head, nullptr, __ATOMIC_ACQ_REL);
  SmpCall* fifo = nullptr;
  while (r != nullptr) {
    SmpCall* next = r->next;
    r->next = fifo;
    fifo = r;
    r = next;
  }
  while (fifo != nullptr) {
    SmpCall* next = fifo->next;
    fifo->fn(fifo->arg);
    __atomic_store_n(&fifo->done, 1, __ATOMIC_RELEASE);
    fifo = next;
  }
}

void ServeRound(Cpu& c) {
  uint64_t gen = __atomic_load_n(&gRoundGen, __ATOMIC_ACQUIRE);
  if (c.round_seen >= gen) return;
  gRoundFn(gRoundArg);
  __atomic_store_n(&c.round_seen, gen, __ATOMIC_RELEASE);
}

bool CallBounded(uint32_t j, SmpFn fn, void* arg, bool panic) {
  if (j == ThisCpuIndex()) {
    IrqOff off;
    fn(arg);
    return true;
  }
  CheckCaller("smp: cpu_call");
  if (j >= gCpuCount || __atomic_load_n(&gCpus[j].smp_joined, __ATOMIC_ACQUIRE) == 0) {
    PANIC("smp: cpu_call to a CPU not in the scheduler");
  }
  SmpCall req{fn, arg, nullptr, 0};
  Cpu& t = gCpus[j];
  SmpCall* head = __atomic_load_n(&t.call_head, __ATOMIC_RELAXED);
  do {
    req.next = head;
  } while (!__atomic_compare_exchange_n(&t.call_head, &head, &req, true, __ATOMIC_RELEASE, __ATOMIC_RELAXED));
  SendIpi(j, 1);
  return SmpWait(&req.done, 1, j, "call", panic);
}

// The round; *ticks: its time, start to the last answer.
bool RoundBounded(SmpFn fn, void* arg, bool panic, uint64_t* ticks) {
  CheckCaller("smp: round");
  while (__atomic_exchange_n(&gRoundLock, 1, __ATOMIC_ACQUIRE) != 0) {
    while (__atomic_load_n(&gRoundLock, __ATOMIC_RELAXED) != 0) __asm__ volatile("pause");
  }
  const uint32_t self = ThisCpuIndex();
  const uint64_t t0 = rdtsc();
  gRoundFn = fn;
  gRoundArg = arg;
  const uint64_t gen = gRoundGen + 1;
  __atomic_store_n(&gRoundGen, gen, __ATOMIC_RELEASE);
  for (uint32_t j = 0; j < gCpuCount; ++j) {
    if (j != self && gCpus[j].smp_joined != 0) SendIpi(j, 1);
  }
  {
    // A call IPI taken since the gen store may have run this round here
    // already (ServeRound); masked, the test and the run are one step.
    IrqOff off;
    if (gCpus[self].round_seen < gen) {
      fn(arg);
      __atomic_store_n(&gCpus[self].round_seen, gen, __ATOMIC_RELEASE);
    }
  }
  bool ok = true;
  for (uint32_t j = 0; j < gCpuCount && ok; ++j) {
    if (j != self && gCpus[j].smp_joined != 0) ok = SmpWait(&gCpus[j].round_seen, gen, j, "round", panic);
  }
  if (ticks != nullptr) *ticks = rdtsc() - t0;
  __atomic_store_n(&gRoundLock, 0, __ATOMIC_RELEASE);
  return ok;
}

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

struct Probe {
  uint64_t cpu, masked, on_ist;
};

void ProbeFn(void* arg) {
  auto* p = static_cast<Probe*>(arg);
  uint64_t rsp;
  __asm__ volatile("movq %%rsp, %0" : "=r"(rsp));
  Cpu& c = ThisCpu();
  p->cpu = c.index;
  p->masked = (readrflags() & kRflagsIf) == 0;
  p->on_ist = rsp <= c.isr_stack_top && rsp > c.isr_stack_top - gIsrStackBytes;
}

uint64_t gRoundRuns[kMaxCpus];
void CountFn(void*) { __atomic_fetch_add(&gRoundRuns[ThisCpuIndex()], 1, __ATOMIC_RELAXED); }

// An AP's fn sends a wake to another AP (a send only: no wait in a handler).
void WakeOtherFn(void* arg) { SendIpi(static_cast<uint32_t>(reinterpret_cast<uint64_t>(arg)), 0); }

#if KRAKEN_SMP_NEG == 2
// The negative control: a call from a handler (interrupts masked) must PANIC.
void MaskedCallFn(void*) { CpuCall(0, &CountFn, nullptr); }
#endif

void SelfTest() {
  const uint32_t n = gCpuCount;
  uint64_t rflags = readrflags();
  __asm__ volatile("sti" ::: "memory");
#if KRAKEN_SMP_NEG == 2
  DisplayString("smp selftest: negative control: a call from an AP's handler\n");
  CpuCall(1, &MaskedCallFn, nullptr);
#elif KRAKEN_SMP_NEG == 3
  // The negative control: a round with a counted spin lock held must PANIC.
  DisplayString("smp selftest: negative control: a round holding a spin lock\n");
  KRAKEN_SMP_LOCK_DEPTH(1)
  CpuRound(&CountFn, nullptr);
#endif
  // 1. A call to each AP, and to this CPU.
  bool ok = true;
  for (uint32_t j = 1; j < n && !gStopped; ++j) {
    Probe p{~uint64_t{0}, 0, 0};
    if (!CallBounded(j, &ProbeFn, &p, false)) {
      gStopped = true;
      ok = false;
      break;
    }
    ok = ok && p.cpu == j && p.masked && p.on_ist;
  }
  Check(ok && n > 1, "a call to each AP ran there, interrupts masked, on its interrupt stack");
  if (!gStopped) {
    Probe p{~uint64_t{0}, 0, 0};
    CallBounded(0, &ProbeFn, &p, false);
    Check(p.cpu == 0 && p.masked, "a call to this CPU ran at once, interrupts masked");
  }
  // 2. Rounds.
  uint64_t max_ticks = 0;
  if (!gStopped) {
    constexpr uint64_t kRounds = 1000;
    const uint64_t gen0 = gRoundGen;
    for (uint64_t r = 0; r < kRounds && !gStopped; ++r) {
      uint64_t t = 0;
      if (!RoundBounded(&CountFn, nullptr, false, &t)) gStopped = true;
      if (t > max_ticks) max_ticks = t;
    }
    ok = !gStopped && gRoundGen == gen0 + kRounds;
    for (uint32_t j = 0; j < n && ok; ++j) ok = gRoundRuns[j] == kRounds && gCpus[j].round_seen == gRoundGen;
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
    for (int k = 0; k < 1000; ++k) __asm__ volatile("pause");
    Check(first && !second && got && c.ipi_taken[0] == taken + 1 && c.ipi_suppressed[0] == supp + 1,
          "a wake to this CPU while pending was suppressed, and taken once");
    if (__atomic_load_n(&c.wake_head, __ATOMIC_ACQUIRE) == nullptr) __atomic_store_n(&c.resched, 0, __ATOMIC_RELAXED);
    if (!got) gStopped = true;
  }
  if (!gStopped) {
    ok = n > 1;
    for (uint32_t j = 1; j < n && ok; ++j) {
      const uint64_t before = __atomic_load_n(&gCpus[j].ipi_taken[0], __ATOMIC_ACQUIRE);
      SendIpi(j, 0);
      ok = SmpWait(&gCpus[j].ipi_taken[0], before + 1, j, "wake", false);
    }
    if (!ok) gStopped = true;
    Check(ok, "a wake to each AP was taken there");
  }
  if (!gStopped) {
    ok = n > 2;
    if (ok) {
      const uint64_t before = __atomic_load_n(&gCpus[2].ipi_taken[0], __ATOMIC_ACQUIRE);
      ok = CallBounded(1, &WakeOtherFn, reinterpret_cast<void*>(uint64_t{2}), false) &&
           SmpWait(&gCpus[2].ipi_taken[0], before + 1, 2, "wake from an AP", false);
      if (!ok) gStopped = true;
    }
    Check(ok, "an AP's wake to another AP was taken there");
  }
  if (gStopped && gFailures == 0) gFailures = 1;
  DisplayString("smp selftest: done, failures ");
  DisplayUint64(gFailures);
  DisplayString("\n");
  if ((rflags & kRflagsIf) == 0) __asm__ volatile("cli" ::: "memory");
}
#endif  // KRAKEN_SMP_SELFTEST

}  // namespace

bool SendIpi(uint32_t j, uint32_t which) {
  if (j >= gCpuCount || which > 1) PANIC("smp: SendIpi to no CPU or on no vector");
  Cpu& self = ThisCpu();
  if (__atomic_exchange_n(&gCpus[j].ipi_pending[which], 1, __ATOMIC_ACQ_REL) != 0) {
    __atomic_fetch_add(&self.ipi_suppressed[which], 1, __ATOMIC_RELAXED);
    return false;
  }
  __asm__ volatile("mfence; lfence" ::: "memory");
  IrqOff off;  // ICR1 and ICR0 written together on this CPU
  __atomic_fetch_add(&self.ipi_sent[which], 1, __ATOMIC_RELAXED);
#if KRAKEN_SMP_NEG == 1
  return true;  // the negative control: no interrupt is sent
#endif
  const uint32_t vec = which == 0 ? kVecWake : kVecCall;
  const uint64_t until = rdtsc() + BoundTicks();
  while ((ApicRead(self.lapic, kLapicInterruptCommand0) & (1u << 12)) != 0) {
    if (rdtsc() > until) PANIC("smp: the ICR stayed busy");
    __asm__ volatile("pause");
  }
  if (j == self.index) {
    ApicWrite(self.lapic, kLapicInterruptCommand0, vec | 1u << 14 | 1u << 18);  // shorthand Self
  } else {
    ApicWrite(self.lapic, kLapicInterruptCommand1, gCpus[j].lapic_id << 24);
    ApicWrite(self.lapic, kLapicInterruptCommand0, vec | 1u << 14);  // fixed, physical
  }
  return true;
}

bool SmpVector(uint64_t vector) {
  if (vector != kVecWake && vector != kVecCall) return false;
  Cpu& c = ThisCpu();
  const uint32_t which = static_cast<uint32_t>(vector - kVecWake);
  // Cleared before anything published is read (the file's comment).
  __atomic_exchange_n(&c.ipi_pending[which], 0, __ATOMIC_SEQ_CST);
  __atomic_fetch_add(&c.ipi_taken[which], 1, __ATOMIC_RELAXED);
  if (which == 0) {
    // The next scheduling point drains the wake list.
    __atomic_store_n(&c.resched, 1, __ATOMIC_RELAXED);
  } else {
    ServeCalls(c);
    ServeRound(c);
  }
  return true;  // InterruptStub sends the EOI
}

void CpuCall(uint32_t j, SmpFn fn, void* arg) { CallBounded(j, fn, arg, true); }

// Callers from thread context: a thread holding gRoundLock, or with a call
// on its stack, must stay on its CPU and not be preempted until its wait
// ends, once threads run on more than one CPU.
void CpuRound(SmpFn fn, void* arg) { RoundBounded(fn, arg, true, nullptr); }

// A spin lock taken with interrupts enabled counts itself here while held
// (KRAKEN_SMP_LOCK_DEPTH; those taken masked are covered by the masked
// check).
void SmpLockDepth(int64_t delta) { ThisCpu().lock_depth += delta; }

[[noreturn]] void SmpApJoin(Cpu* self) {
  CheckXapic();
  // Unbounded: the BSP's setup before it may take long (firmware, the
  // console); this CPU has nothing else to do.
  while (__atomic_load_n(&gSmpGo, __ATOMIC_ACQUIRE) == 0) __asm__ volatile("pause");
  SmpApTimer(self->lapic);
  ThreadsApInit();
  __atomic_store_n(&self->smp_joined, 1, __ATOMIC_RELEASE);
  __atomic_fetch_add(&gSmpJoined, 1, __ATOMIC_ACQ_REL);
  ThreadsApIdle();
}

void SmpBspBarrier() {
  CheckXapic();
  gCpus[0].smp_joined = 1;
  __atomic_store_n(&gSmpGo, 1, __ATOMIC_RELEASE);
  // gCpuCount counts the CPUs started (WakeupAPs waited for each), so each
  // joins within microseconds of the go.
  const uint64_t until = rdtsc() + BoundTicks();
  while (__atomic_load_n(&gSmpJoined, __ATOMIC_ACQUIRE) < gCpuCount - 1) {
    if (rdtsc() > until) {
      for (uint32_t j = 1; j < gCpuCount; ++j) {
        if (__atomic_load_n(&gCpus[j].smp_joined, __ATOMIC_ACQUIRE) == 0) {
          DisplayString("smp: CPU ");
          DisplayUint64(j);
          DisplayString(" did not join\n");
          break;
        }
      }
      PANIC("smp: an AP did not join the scheduler");
    }
    __asm__ volatile("pause");
  }
  __atomic_store_n(&gSmpReady, 1, __ATOMIC_RELEASE);
  DisplayString("smp: ");
  DisplayUint64(gCpuCount);
  DisplayString(" CPUs in the scheduler, vectors 30/31\n");
#if KRAKEN_SMP_SELFTEST
  SelfTest();
#endif
}
