/*
 * Kraken EFI stub, x86-64: the thread self-tests (THREAD_SELFTEST=2, 3, 4,
 * 5) and the compute thread (THREAD_COMPUTE=1), build.sh.
 *
 * THREAD_SELFTEST=2, in place of the raw unit: its main thread spawns two threads
 * through the routines' slot entries, as a unit would, and they park inside
 * scc_rt_park and resume in the other order. Each of the three threads
 * holds a sentinel in r12 across its park (ThreadTestParkR12) and its own
 * MXCSR (a rounding mode of its own), and checks both after it resumes. One
 * line per check ("threads: selftest2: ..."), then exit status 0 when all
 * pass (else the failures), for qemu_smoke.py --thread-test 2.
 * THREAD_NEG=skip_r12 (KRAKEN_THREAD_NEG=1) is its negative control: the
 * switch does not restore r12, and the r12 checks must fail.
 *
 * THREAD_SELFTEST=3 (with PARK_TEST_TICKS, whose timer interrupt unparks
 * the main thread), in place of the raw unit: main spawns a compute thread
 * that never parks; it loops on a stack take and release (two routine
 * calls, so two routine returns each time) with a sentinel in r12 and an
 * MXCSR of its own. Main parks kWakes times; each wake comes from the
 * handler's unpark, through the wake list, and reaches main while the
 * compute thread is runnable by the compute thread's yield at a routine's
 * return or by its preemption at the interrupt's end. Then main stops the compute thread and waits for its
 * exit. Lines "threads: selftest3: ...", exit status 0 when all pass.
 *
 * THREAD_SELFTEST=4, in place of the raw unit: the stacks (stack_x64.h).
 * A thread spawned on a tier-2 reservation with its top 32 KiB committed
 * checks the limit (stack_limit = the committed low end + kRawStackMargin; the
 * margin's lowest byte is there, the page below is not; a frame ending
 * exactly at stack_limit passes the prologue check and runs, one 16 bytes
 * deeper fails it), the commit (scc_rt_grow commits at least twice the committed
 * bytes, moves nothing, lowers the limit, and the deeper frame then runs)
 * and that the page below the new committed pages is still not there (no
 * fault commits it). Then main spawns 1000 threads one after another,
 * every 10th on a reservation that it grows by a commit, each of which
 * exits at once; every stack must come back: the pool's live ranges and
 * cursor as at the start, no reservation held and none of its pages left,
 * and every reservation's addresses reused (one made). Lines "threads:
 * selftest4: ...", exit status 0 when all pass. THREAD_NEG=no_commit
 * (KRAKEN_THREAD_NEG=2) is its negative control: grow lowers the limit
 * without committing, so the first thread's store below its old committed
 * pages must end the unit with a trap line (TrapStub), not hang.
 *
 * THREAD_SELFTEST=5, in place of the raw unit: preemption (thread_x64.h).
 * (1) A spinner that never calls a routine, a thread that parks, and main,
 * which wakes the parker 20 times and spins until each wake is taken: all
 * progress (without preemption the spinner keeps the CPU from its spawn
 * on). (2) 2, 4 and 8 CPU-bound threads for 200 ms each beside main: each
 * one's loop count within [1/2, 3/2] of their mean. (3) A thread holds a
 * pattern in ymm0-15, sentinels in rbx, rbp and r8-r15 and its own MXCSR
 * while another changes them all, until that one has run 1000 rounds (so
 * the holder was preempted); both check theirs. (4) Preemptions at slices'
 * ends counted; every save area back in the pool. Lines
 * "threads: selftest5: ...", exit status 0 when all pass.
 * THREAD_NEG=no_preempt (KRAKEN_THREAD_NEG=3) is its negative control: the
 * check never preempts, so the spinner keeps the CPU and no pass line comes.
 *
 * THREAD_SELFTEST=6: the EEVDF run queue (thread_x64.h,
 * "Scheduling"). Main parks while the measured threads run, woken by a
 * deadline-queue entry (thread_x64.h) or by them. (a) Shares: three
 * CPU-bound threads of weights 1, 2 and 4 times kRqW0 for 2 s; each one's
 * loop count within 5 % of its share (1/7, 2/7, 4/7). (b) No burst after a
 * sleep: a thread that sleeps 500 ms beside a CPU-bound one of equal
 * weight, woken by the timer interrupt, gets at most 60 % of the next
 * 100 ms (zero lag at its join; a thread that kept its lag would take it
 * all). (c) A driver's wake-to-run: a thread marked a driver
 * (ThreadMarkDriver) beside 8 CPU-bound threads, woken 200 times from the
 * timer interrupt, 1 ms apart; every wake served, the latencies printed,
 * the median within the lag bound r/f + q (100 us at a half share, plus a
 * 1 ms quantum), and at least half of them preempting at the interrupt's
 * end (its deadline is the earliest). (c2) The same wakes for a thread of
 * ordinary weight with a 50 us request beside one CPU-bound thread: at
 * least 3/4 preempt (its deadline is the earliest unless the running
 * thread has under 50 us of its request left), so a wake preempts by
 * EEVDF's deadline rule, not only for a driver's weight. (d) Every delayed leave either woken in place or removed
 * at a pick, none left at the end, and at least one. (e) Every lag at a
 * leave within Theorem 1's max(r_max, q), q the longest quantum measured
 * (RqQueue::max_quantum: a late timer lengthens it; over 50 ms fails), and
 * E-2's clamp (50 slices) never fired. THREAD_NEG=no_charge
 * (KRAKEN_THREAD_NEG=5, KRAKEN_RQ_MUTANT=7: the running thread is never
 * charged) is the negative control of the charging (a) and (e) rely on: a
 * worker's virtual time stands still, it keeps the earliest deadline and
 * is never preempted, main is never picked again and the boot is stuck in
 * (a) (qemu_smoke.py reports it stuck, no check line). Lines
 * "threads: selftest6: ..."; exit status 0 when all pass.
 * THREAD_NEG=lag_kept (KRAKEN_THREAD_NEG=4; KRAKEN_RQ_MUTANT=2, a join
 * that keeps the thread's old virtual time) is its negative control: (b)
 * must fail.
 *
 * THREAD_SELFTEST=8: the dispatch bench (build.sh;
 * DISPATCH_BENCH=0 is today's switch, 1 Resume's xchg publish, thread_x64.h).
 * M-a: main and one thread on one CPU, each unparks the other and parks,
 * kRounds8 round trips; one clock read per round trip, half of it per
 * switch, every value in a log2 histogram, the true max, and one in 64 in
 * an array sorted for p50/p99/p99.9. M-c: 100 blocks of 100 000
 * {xchg own line; load another line}, and the same with a plain store (the
 * floor), per 1000 ops (p50, p99, then the max twice: 100 blocks have no
 * separate p99.9). Clock: core cycles from fixed counter 1 (rdpmc)
 * when CPUID.0AH has it, else TSC ticks shown as ns (with the APERF/MPERF
 * ratio when CPUID.06H has it). Best case: an uncontended line. The
 * screen ends with one row per result ("bench: ..."), each with chk = the
 * row's sum mod 97, and "bench: done table N" (sum mod 9973). Lines
 * "threads: selftest8: ...", exit status 0 when all pass (report only:
 * no timing bound). Trusted test code, not certified.
 *
 * THREAD_COMPUTE=1, beside a raw unit: a kernel-made compute thread
 * (KernelSpawn) that loops on the same take and release forever, so that a
 * driver unit's interrupts must reach its thread through the wake list
 * and the yield.
 */
#include "thread_selftest_x64.h"

#include "debug.h"
#include "x64.h"

#if !defined(KRAKEN_THREAD_SELFTEST) || !defined(KRAKEN_THREAD_COMPUTE)
#error "build with runtime/efi/build.sh THREAD_SELFTEST=2 or 3, or THREAD_COMPUTE=1"
#endif
#include "thread_x64.h"  // ThreadYields, KernelSpawn
#if KRAKEN_THREAD_SELFTEST == 4
#include "stack_x64.h"   // StackGetCounts, StackSelfTestTier2, StackPageMapped
#include "windows_x64.h" // kColourMask
#endif

/* Calls take(16 KiB) then release(base, 16 KiB) (slot entries) with r12 =
   sentinel, and returns r12 as it is after both. */
extern "C" KRAKEN_SCC_ABI uint64_t ThreadTestYieldR12(uint64_t sentinel, const void* take,
                                                      const void* release);
__asm__(".text\n.globl ThreadTestYieldR12\nThreadTestYieldR12:\n"
        "  pushq %r12\n  pushq %r13\n  pushq %r14\n"
        "  movq %rdi, %r12\n  movq %rsi, %r13\n  movq %rdx, %r14\n"
        "  movl $0x4000, %edi\n  callq *%r13\n"
        "  movq %rax, %rdi\n  movl $0x4000, %esi\n  callq *%r14\n"
        "  movq %r12, %rax\n  popq %r14\n  popq %r13\n  popq %r12\n  ret\n");

/* Calls park (a slot entry) with r12 = sentinel and returns r12 as it is
   after park returns; the caller's r12 is kept (System V). */
extern "C" KRAKEN_SCC_ABI uint64_t ThreadTestParkR12(uint64_t sentinel, const void* park);
__asm__(".text\n.globl ThreadTestParkR12\nThreadTestParkR12:\n"
        "  pushq %r12\n  movq %rdi, %r12\n  callq *%rsi\n  movq %r12, %rax\n  popq %r12\n"
        "  ret\n");

namespace {

// scc's object header fields (runtime_x64.cc): n at bit 8, len at bit 36.
[[maybe_unused]] constexpr unsigned kHeaderNShift = 8, kHeaderLenShift = 36;

using ParkFn = KRAKEN_SCC_ABI void (*)();
using UnparkFn = KRAKEN_SCC_ABI void (*)(uint64_t);
using ReserveFn = KRAKEN_SCC_ABI uint64_t (*)();
using AllocTcbFn = KRAKEN_SCC_ABI uint64_t (*)(uint64_t, uint64_t);
using InitFn = KRAKEN_SCC_ABI uint64_t (*)(uint64_t);
using SpawnFn = KRAKEN_SCC_ABI int64_t (*)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                           uint64_t);
using ExitThreadFn = KRAKEN_SCC_ABI void (*)();
using ExitFn = KRAKEN_SCC_ABI void (*)(uint64_t);

const void* Routine(uint64_t n) { return gKabi.routine[n]; }

[[maybe_unused]] constexpr uint64_t kSentinel[3] = {0x5e17a1a0a0a0a0a0ULL, 0x5e17a1b1b1b1b1b1ULL,
                                   0x5e17a1c3c3c3c3c3ULL};
// Each thread's MXCSR: all exceptions masked, rounding mode 1, 2 (children)
// and 3 (main).
[[maybe_unused]] constexpr uint32_t kMxcsr[3] = {0x3F80, 0x5F80, 0x7F80};

uint64_t gMain = 0;          // main's ThreadId
[[maybe_unused]] uint64_t gTcb[2] = {0, 0};   // the children's
[[maybe_unused]] uint64_t gOrder[2] = {9, 9}; // which child resumed first, second
[[maybe_unused]] uint64_t gResumed = 0;
[[maybe_unused]] bool gR12Ok[3] = {false, false, false};
[[maybe_unused]] bool gMxcsrOk[3] = {false, false, false};

void SetMxcsr(uint32_t v) { __asm__ volatile("ldmxcsr %0" ::"m"(v)); }
uint32_t GetMxcsr() {
  uint32_t v;
  __asm__ volatile("stmxcsr %0" : "=m"(v));
  return v;
}

/* A child: i = 0 (first spawned) or 1. Child 1 wakes main before it parks;
   once resumed, child 1 wakes child 0 and child 0 wakes main. */
[[maybe_unused]] [[noreturn]] KRAKEN_SCC_ABI void Child(uint64_t i) {
  auto unpark = reinterpret_cast<UnparkFn>(const_cast<void*>(Routine(kSccRtUnpark)));
  SetMxcsr(kMxcsr[i]);
  if (i == 1) unpark(gMain);
  uint64_t r12 = ThreadTestParkR12(kSentinel[i], Routine(kSccRtPark));
  gR12Ok[i] = r12 == kSentinel[i];
  gMxcsrOk[i] = GetMxcsr() == kMxcsr[i];
  gOrder[gResumed++ & 1] = i;
  unpark(i == 1 ? gTcb[0] : gMain);
  SccTcb* self;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(self));
  __atomic_store_n(&self->exited, 1, __ATOMIC_RELEASE);
  reinterpret_cast<ExitThreadFn>(const_cast<void*>(Routine(kSccRtExitThread)))();
  for (;;) {
  }
}

[[maybe_unused]] uint64_t gFailures = 0;
[[maybe_unused]] void Check(bool ok, const char* what) {
  DisplayString(KRAKEN_THREAD_SELFTEST == 8   ? "threads: selftest8: "
                : KRAKEN_THREAD_SELFTEST == 6 ? "threads: selftest6: "
                : KRAKEN_THREAD_SELFTEST == 5 ? "threads: selftest5: "
                : KRAKEN_THREAD_SELFTEST == 4 ? "threads: selftest4: "
                : KRAKEN_THREAD_SELFTEST == 3 ? "threads: selftest3: "
                                              : "threads: selftest2: ");
  DisplayString(what);
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
  if (!ok) ++gFailures;
}

}  // namespace

#if KRAKEN_THREAD_SELFTEST == 2
KRAKEN_SCC_ABI void ThreadSelfTestMain(SccTcb* me, const SccStartBlock*) {
  gMain = reinterpret_cast<uint64_t>(me);
  auto reserve = reinterpret_cast<ReserveFn>(const_cast<void*>(Routine(kSccRtThreadReserve)));
  auto alloc_tcb = reinterpret_cast<AllocTcbFn>(const_cast<void*>(Routine(kSccRtAllocTcb)));
  auto init = reinterpret_cast<InitFn>(const_cast<void*>(Routine(kSccRtThreadInit)));
  auto spawn = reinterpret_cast<SpawnFn>(const_cast<void*>(Routine(kSccRtSpawn)));
  auto unpark = reinterpret_cast<UnparkFn>(const_cast<void*>(Routine(kSccRtUnpark)));
  auto exit_process = reinterpret_cast<ExitFn>(const_cast<void*>(Routine(kSccRtExitProcess)));
  SetMxcsr(kMxcsr[2]);
  // A TCB object as scc's spawn of a function taking one scalar word lays
  // it out: Tcb.size / 8 + 1 scalar words, no trace word (pinned, kind 3).
  constexpr uint64_t kHeader = 3 | (kSccTcbFieldBytes / 8 + 1) << kHeaderNShift;
  bool spawned = true;
  for (uint64_t i = 0; i < 2; ++i) {
    spawned = spawned && reserve() == i + 1;
    gTcb[i] = alloc_tcb(kHeader, 1);
    uint64_t top = init(gTcb[i]);
    int64_t index = spawn(gTcb[i], top, reinterpret_cast<uint64_t>(&Child), i, 0, 0);
    spawned = spawned && index > 0 && reinterpret_cast<uint64_t*>(gTcb[i])[-1] ==
                                          (kHeader | uint64_t{1} << kHeaderLenShift);
  }
  Check(spawned, "two threads spawned through alloc_tcb, thread_init and spawn");
  // Child 0 parks, child 1 wakes main and parks; main wakes child 1 only
  // and parks: child 1 resumes, wakes child 0 and exits; child 0 resumes,
  // wakes main and exits.
  bool main_r12 = ThreadTestParkR12(kSentinel[2], Routine(kSccRtPark)) == kSentinel[2];
  unpark(gTcb[1]);
  main_r12 = ThreadTestParkR12(kSentinel[2], Routine(kSccRtPark)) == kSentinel[2] && main_r12;
  gR12Ok[2] = main_r12;
  gMxcsrOk[2] = GetMxcsr() == kMxcsr[2];
  Check(gResumed == 2 && gOrder[0] == 1 && gOrder[1] == 0,
        "two threads blocked in park resumed in the other order");
  Check(gR12Ok[0] && gR12Ok[1] && gR12Ok[2], "r12 kept across the switches, each thread");
  Check(gMxcsrOk[0] && gMxcsrOk[1] && gMxcsrOk[2], "MXCSR kept across the switches, each thread");
  SetMxcsr(0x1F80);
  DisplayString(gFailures == 0 ? "threads: selftest2 ok\n" : "threads: selftest2 FAILED\n");
  exit_process(gFailures);
}
#endif

namespace {
// THREAD_SELFTEST=3 and THREAD_COMPUTE=1.
[[maybe_unused]] constexpr uint64_t kWakes = 20;
constexpr uint64_t kComputeSentinel = 0x5e17a1d4d4d4d4d4ULL;
constexpr uint32_t kComputeMxcsr = 0x5F80;
uint64_t gStop = 0;            // main tells the compute thread to stop (atomic)
uint64_t gComputeLoops = 0;
bool gComputeR12Ok = true, gComputeMxcsrOk = true;
uint64_t gComputeDone = 0;     // the compute thread's last act before its exit (atomic)

[[noreturn]] KRAKEN_SCC_ABI void Compute(uint64_t forever) {
  SetMxcsr(kComputeMxcsr);
  while (forever != 0 || __atomic_load_n(&gStop, __ATOMIC_ACQUIRE) == 0) {
    uint64_t r12 = ThreadTestYieldR12(kComputeSentinel, Routine(kSccRtStackTake),
                                      Routine(kSccRtStackRelease));
    gComputeR12Ok = gComputeR12Ok && r12 == kComputeSentinel;
    gComputeMxcsrOk = gComputeMxcsrOk && GetMxcsr() == kComputeMxcsr;
    ++gComputeLoops;
  }
  __atomic_store_n(&gComputeDone, 1, __ATOMIC_RELEASE);
  reinterpret_cast<UnparkFn>(const_cast<void*>(Routine(kSccRtUnpark)))(gMain);
  SccTcb* self;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(self));
  __atomic_store_n(&self->exited, 1, __ATOMIC_RELEASE);
  reinterpret_cast<ExitThreadFn>(const_cast<void*>(Routine(kSccRtExitThread)))();
  for (;;) {
  }
}
}  // namespace

#if KRAKEN_THREAD_SELFTEST == 3
KRAKEN_SCC_ABI void ThreadSelfTest3Main(SccTcb* me, const SccStartBlock*) {
  gMain = reinterpret_cast<uint64_t>(me);
  auto reserve = reinterpret_cast<ReserveFn>(const_cast<void*>(Routine(kSccRtThreadReserve)));
  auto alloc_tcb = reinterpret_cast<AllocTcbFn>(const_cast<void*>(Routine(kSccRtAllocTcb)));
  auto init = reinterpret_cast<InitFn>(const_cast<void*>(Routine(kSccRtThreadInit)));
  auto spawn = reinterpret_cast<SpawnFn>(const_cast<void*>(Routine(kSccRtSpawn)));
  auto exit_process = reinterpret_cast<ExitFn>(const_cast<void*>(Routine(kSccRtExitProcess)));
  constexpr uint64_t kHeader = 3 | (kSccTcbFieldBytes / 8 + 1) << kHeaderNShift;
  SetMxcsr(kMxcsr[2]);
  bool spawned = reserve() == 1;
  uint64_t tcb = alloc_tcb(kHeader, 1);
  uint64_t top = init(tcb);
  spawned = spawned && spawn(tcb, top, reinterpret_cast<uint64_t>(&Compute), 0, 0, 0) > 0;
  Check(spawned, "a compute thread spawned");
  // kWakes parks, each ended by the timer handler's unpark while the
  // compute thread is runnable (it never parks): the wake reaches main only
  // through the compute thread's yield at a routine's return.
  bool r12_ok = true;
  uint64_t loops_at_first = 0;
  for (uint64_t i = 0; i < kWakes; ++i) {
    r12_ok = ThreadTestParkR12(kSentinel[2], Routine(kSccRtPark)) == kSentinel[2] && r12_ok;
    if (i == 0) loops_at_first = __atomic_load_n(&gComputeLoops, __ATOMIC_RELAXED);
  }
  uint64_t loops = __atomic_load_n(&gComputeLoops, __ATOMIC_RELAXED);
  uint64_t yields = ThreadYields();
  bool mxcsr_ok = GetMxcsr() == kMxcsr[2];
  __atomic_store_n(&gStop, 1, __ATOMIC_RELEASE);
  while (__atomic_load_n(&gComputeDone, __ATOMIC_ACQUIRE) == 0) {
    ThreadTestParkR12(kSentinel[2], Routine(kSccRtPark));
  }
  Check(loops > loops_at_first, "the compute thread ran between main's wakes");
  // A wake that comes while main runs leaves a permit, and the next park
  // returns at once: most wakes, not all, need a yield or a preemption (the
  // compute thread's code is the kernel's, so the handler's wake preempts
  // it at the interrupt's end, thread_x64.h, "Preemption").
  uint64_t wake_preemptions = readgsqword(offsetof(Cpu, preempt_wake));
  Check(yields + wake_preemptions >= kWakes / 2,
        "the handler's wakes reached main through yields at a routine's return or preemptions");
  Check(readgsqword(offsetof(Cpu, wake_pushes)) >= kWakes / 2, "the handler's unparks went through the wake list");
  Check(r12_ok && gComputeR12Ok, "r12 kept across the yields, both threads");
  Check(mxcsr_ok && gComputeMxcsrOk, "MXCSR kept across the yields, both threads");
  DisplayString("threads: selftest3: compute loops ");
  DisplayUint64(loops);
  DisplayString(", yields ");
  DisplayUint64(yields);
  DisplayString("\n");
  SetMxcsr(0x1F80);
  DisplayString(gFailures == 0 ? "threads: selftest3 ok\n" : "threads: selftest3 FAILED\n");
  exit_process(gFailures);
}
#endif

#if KRAKEN_THREAD_SELFTEST == 4
/* The prologue check of a frame whose stack pointer would be `at` (scc's
   `lea -size(%rsp), %rax; cmp %fs:8, %rax; jb`): below stack_limit it
   returns 0 and touches nothing; else it stores to `at`, the frame's
   lowest word, as the frame's code may, and returns 1. */
extern "C" KRAKEN_SCC_ABI uint64_t ThreadTestFrameAt(uint64_t at);
__asm__(".text\n.globl ThreadTestFrameAt\nThreadTestFrameAt:\n"
        "  movq %rdi, %rax\n  cmpq %fs:8, %rax\n  jb 1f\n"
        "  movq $0x5a5a5a5a, (%rax)\n  movl $1, %eax\n  ret\n"
        "1:\n  xorl %eax, %eax\n  ret\n");

namespace {
using GrowFn = KRAKEN_SCC_ABI uint64_t (*)(uint64_t, uint64_t);
constexpr uint64_t kCycles = 1000;
constexpr uint64_t kPage4 = 4096;
// The first thread's results (limit, commit).
bool gT2Spawned = false, gC1Limit = false, gC1Frame = false, gC5 = false, gC1After = false;
uint64_t gT2Committed[2] = {0, 0};  // committed bytes before and after the commit
uint64_t gCycleCommits = 0;         // the cycles' tier-2 commits that grew

SccTcb* Self() {
  SccTcb* self;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(self));
  return self;
}

[[noreturn]] void ExitWaking() {
  reinterpret_cast<UnparkFn>(const_cast<void*>(Routine(kSccRtUnpark)))(gMain);
  __atomic_store_n(&Self()->exited, 1, __ATOMIC_RELEASE);
  reinterpret_cast<ExitThreadFn>(const_cast<void*>(Routine(kSccRtExitThread)))();
  for (;;) {
  }
}

/* A commit as scc_rt_morestack asks for it: fp a word of this thread's
   stack, need = fp - at, for a frame that would end at `at`. Returns
   whether grow moved nothing (delta 0) and kept the range. */
bool GrowFor(uint64_t at) {
  SccTcb* self = Self();
  uint64_t base = self->stack_base, top = self->stack_top;
  volatile uint64_t word = 0;
  uint64_t fp = reinterpret_cast<uint64_t>(&word) & ~uint64_t{7};
  auto grow = reinterpret_cast<GrowFn>(const_cast<void*>(Routine(kSccRtGrow)));
  uint64_t delta = grow(fp, fp - at);
  return delta == 0 && self->stack_base == base && self->stack_top == top;
}

/* The first thread, on a reservation with 32 KiB committed (limit, commit). */
[[noreturn]] KRAKEN_SCC_ABI void Tier2Probe(uint64_t) {
  SccTcb* self = Self();
  SccThreadStack* ts = ThreadStackOf(self);
  uint64_t top = self->stack_top, lo = ts->committed_lo, limit = self->stack_limit;
  gT2Spawned = ts->reserve_lo != 0 && top == ts->reserve_hi && top - lo == 2 * kSccStackBytes;
  gT2Committed[0] = top - lo;
  // The limit: the margin's lowest byte there, the page below not.
  gC1Limit = limit == lo + kRawStackMargin && StackPageMapped(lo) && !StackPageMapped(lo - kPage4);
  *reinterpret_cast<volatile uint64_t*>(lo) = 1;  // the margin's lowest word: no fault
  // A frame ending exactly at the limit runs; 16 bytes deeper fails the check.
  gC1Frame = ThreadTestFrameAt(limit) == 1 && ThreadTestFrameAt(limit - 16) == 0;
  // The commit: grow for that frame commits, moves nothing, and lowers the limit.
  bool kept = GrowFor(limit - 16);
  uint64_t lo2 = ts->committed_lo;
  gT2Committed[1] = top - lo2;
  gC5 = kept && top - lo2 >= 2 * (top - lo) && self->stack_limit == lo2 + kRawStackMargin &&
        self->stack_limit <= limit - 16;
  // The deeper frame now runs, and so does one ending at the new limit, on
  // the newly committed pages (THREAD_NEG=no_commit: that store traps); the
  // page below them is still not there, and 16 bytes deeper fails again.
  gC1After = ThreadTestFrameAt(limit - 16) == 1 && ThreadTestFrameAt(lo2 + kRawStackMargin) == 1 &&
             StackPageMapped(lo2) && !StackPageMapped(lo2 - kPage4) &&
             ThreadTestFrameAt(lo2 + kRawStackMargin - 16) == 0;
  ExitWaking();
}

/* A cycle's thread: exits at once; on a reservation (i % 10 == 0), first
   grows it by a commit to 128 KiB. */
[[noreturn]] KRAKEN_SCC_ABI void Cycle(uint64_t tier2) {
  if (tier2 != 0) {
    SccTcb* self = Self();
    if (GrowFor(self->stack_top - 8 * kSccStackBytes + kRawStackMargin + 64)) ++gCycleCommits;
  }
  ExitWaking();
}
}  // namespace

KRAKEN_SCC_ABI void ThreadSelfTest4Main(SccTcb* me, const SccStartBlock*) {
  gMain = reinterpret_cast<uint64_t>(me);
  auto reserve = reinterpret_cast<ReserveFn>(const_cast<void*>(Routine(kSccRtThreadReserve)));
  auto alloc_tcb = reinterpret_cast<AllocTcbFn>(const_cast<void*>(Routine(kSccRtAllocTcb)));
  auto init = reinterpret_cast<InitFn>(const_cast<void*>(Routine(kSccRtThreadInit)));
  auto spawn = reinterpret_cast<SpawnFn>(const_cast<void*>(Routine(kSccRtSpawn)));
  auto park = reinterpret_cast<ParkFn>(const_cast<void*>(Routine(kSccRtPark)));
  auto exit_process = reinterpret_cast<ExitFn>(const_cast<void*>(Routine(kSccRtExitProcess)));
  constexpr uint64_t kHeader = 3 | (kSccTcbFieldBytes / 8 + 1) << kHeaderNShift;
  StackCounts start = StackGetCounts();
  // One thread: made, initialised, put on a reservation (or not), spawned;
  // main parks until it has woken main (just before its exit).
  auto run = [&](const void* entry, bool tier2, uint64_t arg) {
    reserve();
    uint64_t tcb = alloc_tcb(kHeader, 1);
    uint64_t top = init(tcb);
    if (tier2) top = StackSelfTestTier2(reinterpret_cast<SccTcb*>(tcb & ~kColourMask));
    bool ok = spawn(tcb, top, reinterpret_cast<uint64_t>(entry), arg, 0, 0) > 0;
    park();
    return ok;
  };
  bool spawned = run(reinterpret_cast<const void*>(&Tier2Probe), true, 0);
  Check(spawned && gT2Spawned, "a tier-2 thread spawned on its reservation, its top 32 KiB committed");
  Check(gC1Limit, "C-1: stack_limit = committed low + 256; that byte is there, the page below is not");
  Check(gC1Frame, "C-1: a frame ending exactly at stack_limit runs; 16 bytes deeper fails the check");
  Check(gC5, "C-5: grow commits at least twice the committed bytes, moves nothing, lowers the limit");
  Check(gC1After, "C-1: then frames down to the new limit run; below the new committed pages nothing is there");
  bool all = true;
  uint64_t tier2s = 0;
  for (uint64_t i = 0; i < kCycles; ++i) {
    bool t2 = i % 10 == 0;
    tier2s += t2 ? 1 : 0;
    all = run(reinterpret_cast<const void*>(&Cycle), t2, t2 ? 1 : 0) && all;
  }
  StackCounts end = StackGetCounts();
  Check(all && gCycleCommits == tier2s, "1000 threads spawned and exited, every 10th on a reservation it grew");
  Check(end.live_ranges == start.live_ranges && end.pool_cursor <= start.pool_cursor + kSccStackBytes &&
            end.reservations_live == 0 && end.reservation_pages == 0 && end.reservations_made == 1,
        "every stack returned: pool ranges and cursor as at the start, no reservation or page left");
  DisplayString("threads: selftest4: pool live ");
  DisplayUint64(start.live_ranges);
  DisplayString(" -> ");
  DisplayUint64(end.live_ranges);
  DisplayString(", free ");
  DisplayUint64(start.free_ranges);
  DisplayString(" -> ");
  DisplayUint64(end.free_ranges);
  DisplayString(", cursor ");
  DisplayUint64(start.pool_cursor);
  DisplayString(" -> ");
  DisplayUint64(end.pool_cursor);
  DisplayString(", reservations made ");
  DisplayUint64(end.reservations_made);
  DisplayString(", live ");
  DisplayUint64(end.reservations_live);
  DisplayString(", their pages ");
  DisplayUint64(end.reservation_pages);
  DisplayString(", commits ");
  DisplayUint64(end.commits);
  DisplayString(" (");
  DisplayUint64(end.commit_pages);
  DisplayString(" pages), committed ");
  DisplayUint64(gT2Committed[0]);
  DisplayString(" -> ");
  DisplayUint64(gT2Committed[1]);
  DisplayString("\n");
  DisplayString("threads: stack pool lock taken on a thread stack with interrupts on: ");
  DisplayUint64(end.lock_thread_stack_if);
  DisplayString(" (masked by the lock)\n");
  DisplayString(gFailures == 0 ? "threads: selftest4 ok\n" : "threads: selftest4 FAILED\n");
  exit_process(gFailures);
}
#endif

#if KRAKEN_THREAD_COMPUTE
void StartComputeThread() {
  KernelSpawn(reinterpret_cast<const void*>(&Compute), 1);
}
#endif

#if KRAKEN_THREAD_SELFTEST == 5
/* THREAD_SELFTEST=5's registers helpers (System V; AVX, which the boot
   enables in XCR0 with x87 and SSE). ThreadTestYmmHold(pattern, counter,
   n): loads ymm0-15 from the 512 bytes at pattern and sentinels into
   rbx, rbp, r12-r15 and r8-r11, then reads *counter and spins (no routine
   call) until *counter has grown by n since, then returns a mask of what changed: bit j for ymm j, bit 16 + k
   for the k-th of rbx, rbp, r12-r15, r8-r11. ThreadTestYmmDirty(stop,
   counter): until *stop != 0, sets every ymm register and those general
   registers to all ones, adds 1 to *counter, and zeroes them all again. */
extern "C" KRAKEN_SCC_ABI uint64_t ThreadTestYmmHold(const uint8_t* pattern, const uint64_t* counter,
                                                     uint64_t n);
extern "C" KRAKEN_SCC_ABI void ThreadTestYmmDirty(const uint64_t* stop, uint64_t* counter);
__asm__(".text\n.globl ThreadTestYmmHold\nThreadTestYmmHold:\n"
        "  pushq %rbx\n  pushq %rbp\n  pushq %r12\n  pushq %r13\n  pushq %r14\n  pushq %r15\n"
        "  vmovdqu 0(%rdi), %ymm0\n  vmovdqu 32(%rdi), %ymm1\n  vmovdqu 64(%rdi), %ymm2\n  vmovdqu 96(%rdi), %ymm3\n"
        "  vmovdqu 128(%rdi), %ymm4\n  vmovdqu 160(%rdi), %ymm5\n  vmovdqu 192(%rdi), %ymm6\n  vmovdqu 224(%rdi), %ymm7\n"
        "  vmovdqu 256(%rdi), %ymm8\n  vmovdqu 288(%rdi), %ymm9\n  vmovdqu 320(%rdi), %ymm10\n  vmovdqu 352(%rdi), %ymm11\n"
        "  vmovdqu 384(%rdi), %ymm12\n  vmovdqu 416(%rdi), %ymm13\n  vmovdqu 448(%rdi), %ymm14\n  vmovdqu 480(%rdi), %ymm15\n"
        "  movabsq $0x5e17a1e0e0e0e0e0, %rbx\n"
        "  leaq 1(%rbx), %rbp\n  leaq 2(%rbx), %r12\n  leaq 3(%rbx), %r13\n  leaq 4(%rbx), %r14\n  leaq 5(%rbx), %r15\n  leaq 6(%rbx), %r8\n  leaq 7(%rbx), %r9\n  leaq 8(%rbx), %r10\n  leaq 9(%rbx), %r11\n"
        "  addq (%rsi), %rdx\n"
        "1:\n  pause\n  cmpq %rdx, (%rsi)\n  jb 1b\n"
        "  xorl %eax, %eax\n  movabsq $0x5e17a1e0e0e0e0e0, %rcx\n"
        "  cmpq %rcx, %rbx\n  je 2f\n  orl $0x10000, %eax\n2:\n  incq %rcx\n"
        "  cmpq %rcx, %rbp\n  je 2f\n  orl $0x20000, %eax\n2:\n  incq %rcx\n"
        "  cmpq %rcx, %r12\n  je 2f\n  orl $0x40000, %eax\n2:\n  incq %rcx\n"
        "  cmpq %rcx, %r13\n  je 2f\n  orl $0x80000, %eax\n2:\n  incq %rcx\n"
        "  cmpq %rcx, %r14\n  je 2f\n  orl $0x100000, %eax\n2:\n  incq %rcx\n"
        "  cmpq %rcx, %r15\n  je 2f\n  orl $0x200000, %eax\n2:\n  incq %rcx\n"
        "  cmpq %rcx, %r8\n  je 2f\n  orl $0x400000, %eax\n2:\n  incq %rcx\n"
        "  cmpq %rcx, %r9\n  je 2f\n  orl $0x800000, %eax\n2:\n  incq %rcx\n"
        "  cmpq %rcx, %r10\n  je 2f\n  orl $0x1000000, %eax\n2:\n  incq %rcx\n"
        "  cmpq %rcx, %r11\n  je 2f\n  orl $0x2000000, %eax\n2:\n  incq %rcx\n"
        "  vpcmpeqb 0(%rdi), %ymm0, %ymm0\n  vpmovmskb %ymm0, %ecx\n  cmpl $-1, %ecx\n  je 3f\n  orl $0x1, %eax\n3:\n"
        "  vpcmpeqb 32(%rdi), %ymm1, %ymm1\n  vpmovmskb %ymm1, %ecx\n  cmpl $-1, %ecx\n  je 3f\n  orl $0x2, %eax\n3:\n"
        "  vpcmpeqb 64(%rdi), %ymm2, %ymm2\n  vpmovmskb %ymm2, %ecx\n  cmpl $-1, %ecx\n  je 3f\n  orl $0x4, %eax\n3:\n"
        "  vpcmpeqb 96(%rdi), %ymm3, %ymm3\n  vpmovmskb %ymm3, %ecx\n  cmpl $-1, %ecx\n  je 3f\n  orl $0x8, %eax\n3:\n"
        "  vpcmpeqb 128(%rdi), %ymm4, %ymm4\n  vpmovmskb %ymm4, %ecx\n  cmpl $-1, %ecx\n  je 3f\n  orl $0x10, %eax\n3:\n"
        "  vpcmpeqb 160(%rdi), %ymm5, %ymm5\n  vpmovmskb %ymm5, %ecx\n  cmpl $-1, %ecx\n  je 3f\n  orl $0x20, %eax\n3:\n"
        "  vpcmpeqb 192(%rdi), %ymm6, %ymm6\n  vpmovmskb %ymm6, %ecx\n  cmpl $-1, %ecx\n  je 3f\n  orl $0x40, %eax\n3:\n"
        "  vpcmpeqb 224(%rdi), %ymm7, %ymm7\n  vpmovmskb %ymm7, %ecx\n  cmpl $-1, %ecx\n  je 3f\n  orl $0x80, %eax\n3:\n"
        "  vpcmpeqb 256(%rdi), %ymm8, %ymm8\n  vpmovmskb %ymm8, %ecx\n  cmpl $-1, %ecx\n  je 3f\n  orl $0x100, %eax\n3:\n"
        "  vpcmpeqb 288(%rdi), %ymm9, %ymm9\n  vpmovmskb %ymm9, %ecx\n  cmpl $-1, %ecx\n  je 3f\n  orl $0x200, %eax\n3:\n"
        "  vpcmpeqb 320(%rdi), %ymm10, %ymm10\n  vpmovmskb %ymm10, %ecx\n  cmpl $-1, %ecx\n  je 3f\n  orl $0x400, %eax\n3:\n"
        "  vpcmpeqb 352(%rdi), %ymm11, %ymm11\n  vpmovmskb %ymm11, %ecx\n  cmpl $-1, %ecx\n  je 3f\n  orl $0x800, %eax\n3:\n"
        "  vpcmpeqb 384(%rdi), %ymm12, %ymm12\n  vpmovmskb %ymm12, %ecx\n  cmpl $-1, %ecx\n  je 3f\n  orl $0x1000, %eax\n3:\n"
        "  vpcmpeqb 416(%rdi), %ymm13, %ymm13\n  vpmovmskb %ymm13, %ecx\n  cmpl $-1, %ecx\n  je 3f\n  orl $0x2000, %eax\n3:\n"
        "  vpcmpeqb 448(%rdi), %ymm14, %ymm14\n  vpmovmskb %ymm14, %ecx\n  cmpl $-1, %ecx\n  je 3f\n  orl $0x4000, %eax\n3:\n"
        "  vpcmpeqb 480(%rdi), %ymm15, %ymm15\n  vpmovmskb %ymm15, %ecx\n  cmpl $-1, %ecx\n  je 3f\n  orl $0x8000, %eax\n3:\n"
        "  vzeroupper\n  popq %r15\n  popq %r14\n  popq %r13\n  popq %r12\n  popq %rbp\n  popq %rbx\n  ret\n");
__asm__(".text\n.globl ThreadTestYmmDirty\nThreadTestYmmDirty:\n"
        "  pushq %rbx\n  pushq %rbp\n  pushq %r12\n  pushq %r13\n  pushq %r14\n  pushq %r15\n"
        "1:\n"
        "  vpcmpeqd %ymm0, %ymm0, %ymm0\n  vpcmpeqd %ymm1, %ymm1, %ymm1\n  vpcmpeqd %ymm2, %ymm2, %ymm2\n  vpcmpeqd %ymm3, %ymm3, %ymm3\n"
        "  vpcmpeqd %ymm4, %ymm4, %ymm4\n  vpcmpeqd %ymm5, %ymm5, %ymm5\n  vpcmpeqd %ymm6, %ymm6, %ymm6\n  vpcmpeqd %ymm7, %ymm7, %ymm7\n"
        "  vpcmpeqd %ymm8, %ymm8, %ymm8\n  vpcmpeqd %ymm9, %ymm9, %ymm9\n  vpcmpeqd %ymm10, %ymm10, %ymm10\n  vpcmpeqd %ymm11, %ymm11, %ymm11\n"
        "  vpcmpeqd %ymm12, %ymm12, %ymm12\n  vpcmpeqd %ymm13, %ymm13, %ymm13\n  vpcmpeqd %ymm14, %ymm14, %ymm14\n  vpcmpeqd %ymm15, %ymm15, %ymm15\n"
        "  movq $-1, %rbx\n  movq $-1, %rbp\n  movq $-1, %r12\n  movq $-1, %r13\n  movq $-1, %r14\n  movq $-1, %r15\n  movq $-1, %r8\n  movq $-1, %r9\n  movq $-1, %r10\n  movq $-1, %r11\n"
        "  incq (%rsi)\n  pause\n"
        "  vpxor %ymm0, %ymm0, %ymm0\n  vpxor %ymm1, %ymm1, %ymm1\n  vpxor %ymm2, %ymm2, %ymm2\n  vpxor %ymm3, %ymm3, %ymm3\n"
        "  vpxor %ymm4, %ymm4, %ymm4\n  vpxor %ymm5, %ymm5, %ymm5\n  vpxor %ymm6, %ymm6, %ymm6\n  vpxor %ymm7, %ymm7, %ymm7\n"
        "  vpxor %ymm8, %ymm8, %ymm8\n  vpxor %ymm9, %ymm9, %ymm9\n  vpxor %ymm10, %ymm10, %ymm10\n  vpxor %ymm11, %ymm11, %ymm11\n"
        "  vpxor %ymm12, %ymm12, %ymm12\n  vpxor %ymm13, %ymm13, %ymm13\n  vpxor %ymm14, %ymm14, %ymm14\n  vpxor %ymm15, %ymm15, %ymm15\n"
        "  xorl %ebx, %ebx\n  xorl %ebp, %ebp\n  xorl %r12d, %r12d\n  xorl %r13d, %r13d\n  xorl %r14d, %r14d\n  xorl %r15d, %r15d\n  xorl %r8d, %r8d\n  xorl %r9d, %r9d\n  xorl %r10d, %r10d\n  xorl %r11d, %r11d\n"
        "  cmpq $0, (%rdi)\n  je 1b\n"
        "  vzeroupper\n  popq %r15\n  popq %r14\n  popq %r13\n  popq %r12\n  popq %rbp\n  popq %rbx\n  ret\n");

extern uint64_t gTicksPerSecond;      // stub_x64.cc
extern "C" uint32_t gTimerMode;       // stub_x64.cc: the slices' timer

namespace {
constexpr uint64_t kSpinnerWakes = 20;
uint64_t gStop5 = 0;                  // the current phase's stop (atomic)
uint64_t gGo5 = 0;                    // the share phase's start (atomic)
uint64_t gDone5 = 0;                  // threads of the phase that are done (atomic)
uint64_t gSpinLoops = 0, gParkRuns = 0;
uint64_t gShare[8] = {};
uint64_t gDirtyRounds = 0;
uint64_t gHoldMask = ~uint64_t{0};
bool gHoldMxcsrOk = false, gDirtyMxcsrOk = false;
alignas(32) uint8_t gPattern[512];

uint64_t Now() { return rdtsc(); }
uint64_t Ms(uint64_t ms) { return gTicksPerSecond / 1000 * ms; }

[[noreturn]] void Exit5() {
  __atomic_add_fetch(&gDone5, 1, __ATOMIC_RELEASE);
  SccTcb* self;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(self));
  __atomic_store_n(&self->exited, 1, __ATOMIC_RELEASE);
  reinterpret_cast<ExitThreadFn>(const_cast<void*>(Routine(kSccRtExitThread)))();
  for (;;) {
  }
}

// Spins without a routine call until the phase stops.
[[noreturn]] KRAKEN_SCC_ABI void Spinner(uint64_t) {
  while (__atomic_load_n(&gStop5, __ATOMIC_ACQUIRE) == 0) {
    __atomic_store_n(&gSpinLoops, gSpinLoops + 1, __ATOMIC_RELAXED);
  }
  Exit5();
}

// Parks; each wake counts once, until the phase stops.
[[noreturn]] KRAKEN_SCC_ABI void Parker(uint64_t) {
  auto park = reinterpret_cast<ParkFn>(const_cast<void*>(Routine(kSccRtPark)));
  while (__atomic_load_n(&gStop5, __ATOMIC_ACQUIRE) == 0) {
    park();
    __atomic_add_fetch(&gParkRuns, 1, __ATOMIC_RELEASE);
  }
  Exit5();
}

// A CPU-bound thread of the share phase: counts loops from go to stop.
[[noreturn]] KRAKEN_SCC_ABI void Worker(uint64_t i) {
  while (__atomic_load_n(&gGo5, __ATOMIC_ACQUIRE) == 0) {
  }
  while (__atomic_load_n(&gStop5, __ATOMIC_ACQUIRE) == 0) {
    __atomic_store_n(&gShare[i], gShare[i] + 1, __ATOMIC_RELAXED);
  }
  Exit5();
}

// Holds its registers until the dirtier has run 1000 rounds after they
// were loaded (so it was preempted while it held them), and its own MXCSR.
[[noreturn]] KRAKEN_SCC_ABI void Holder(uint64_t) {
  SetMxcsr(kMxcsr[0]);
  gHoldMask = ThreadTestYmmHold(gPattern, &gDirtyRounds, 1000);
  gHoldMxcsrOk = GetMxcsr() == kMxcsr[0];
  SetMxcsr(0x1F80);
  __atomic_store_n(&gStop5, 1, __ATOMIC_RELEASE);
  Exit5();
}

[[noreturn]] KRAKEN_SCC_ABI void Dirtier(uint64_t) {
  SetMxcsr(kMxcsr[1]);
  ThreadTestYmmDirty(&gStop5, &gDirtyRounds);
  gDirtyMxcsrOk = GetMxcsr() == kMxcsr[1];
  SetMxcsr(0x1F80);
  Exit5();
}

// Spins (no routine call) until *p >= want or ms milliseconds pass.
bool SpinUntil(const uint64_t* p, uint64_t want, uint64_t ms) {
  uint64_t end = Now() + Ms(ms);
  while (__atomic_load_n(p, __ATOMIC_ACQUIRE) < want) {
    if (Now() >= end) return false;
  }
  return true;
}

void DisplayCounts(const char* what, const uint64_t* v, uint64_t n) {
  DisplayString("threads: selftest5: ");
  DisplayString(what);
  for (uint64_t i = 0; i < n; ++i) {
    DisplayString(i == 0 ? " " : ", ");
    DisplayUint64(v[i]);
  }
  DisplayString("\n");
}
}  // namespace

KRAKEN_SCC_ABI void ThreadSelfTest5Main(SccTcb* me, const SccStartBlock*) {
  gMain = reinterpret_cast<uint64_t>(me);
  auto reserve = reinterpret_cast<ReserveFn>(const_cast<void*>(Routine(kSccRtThreadReserve)));
  auto alloc_tcb = reinterpret_cast<AllocTcbFn>(const_cast<void*>(Routine(kSccRtAllocTcb)));
  auto init = reinterpret_cast<InitFn>(const_cast<void*>(Routine(kSccRtThreadInit)));
  auto spawn = reinterpret_cast<SpawnFn>(const_cast<void*>(Routine(kSccRtSpawn)));
  auto unpark = reinterpret_cast<UnparkFn>(const_cast<void*>(Routine(kSccRtUnpark)));
  auto exit_process = reinterpret_cast<ExitFn>(const_cast<void*>(Routine(kSccRtExitProcess)));
  constexpr uint64_t kHeader = 3 | (kSccTcbFieldBytes / 8 + 1) << kHeaderNShift;
  uint64_t spawns = 0;
  struct Spawned {
    bool first;      // spawned
    uint64_t second;  // its ThreadId
  };
  auto start = [&](KRAKEN_SCC_ABI void (*f)(uint64_t), uint64_t arg) {
    bool ok = reserve() == ++spawns;
    uint64_t tcb = alloc_tcb(kHeader, 1);
    uint64_t top = init(tcb);
    ok = spawn(tcb, top, reinterpret_cast<uint64_t>(f), arg, 0, 0) > 0 && ok;
    return Spawned{ok, tcb};
  };
  DisplayString("threads: selftest5: timer ");
  DisplayString(gTimerMode == 1 ? "TSC-deadline" : gTimerMode == 2 ? "LAPIC one-shot" : "tick");
  DisplayString("\n");

  // 1. A spinner that never calls a routine, a thread that parks, and main,
  // which wakes it kSpinnerWakes times and spins until each wake is taken:
  // without preemption the spinner would keep the CPU from its spawn on.
  gStop5 = gDone5 = 0;
  auto s = start(&Spinner, 0);
  auto p = start(&Parker, 0);
  bool woken = true;
  for (uint64_t i = 0; i < kSpinnerWakes && woken; ++i) {
    unpark(p.second);
    woken = SpinUntil(&gParkRuns, i + 1, 500);
  }
  uint64_t spun = __atomic_load_n(&gSpinLoops, __ATOMIC_ACQUIRE);
  __atomic_store_n(&gStop5, 1, __ATOMIC_RELEASE);
  unpark(p.second);
  bool done = SpinUntil(&gDone5, 2, 2000);
  uint64_t c1[2] = {spun, gParkRuns};
  DisplayCounts("spinner loops, parker runs", c1, 2);
  Check(s.first && p.first && woken && spun > 0 && done,
        "a spinner and a parked thread both progress beside main");

  // 2. n CPU-bound threads, n = 2, 4, 8, for 200 ms beside main: each one's
  // loop count within [1/2, 3/2] of their mean.
  bool shares = true;
  for (uint64_t n = 2; n <= 8; n *= 2) {
    gStop5 = gDone5 = gGo5 = 0;
    for (uint64_t i = 0; i < 8; ++i) gShare[i] = 0;
    for (uint64_t i = 0; i < n; ++i) shares = start(&Worker, i).first && shares;
    __atomic_store_n(&gGo5, 1, __ATOMIC_RELEASE);
    uint64_t end = Now() + Ms(200);
    while (Now() < end) {
    }
    __atomic_store_n(&gStop5, 1, __ATOMIC_RELEASE);
    uint64_t snap[8], sum = 0;
    for (uint64_t i = 0; i < n; ++i) sum += snap[i] = __atomic_load_n(&gShare[i], __ATOMIC_RELAXED);
    shares = SpinUntil(&gDone5, n, 2000) && shares;
    uint64_t mean = sum / n;
    for (uint64_t i = 0; i < n; ++i) shares = shares && 2 * snap[i] >= mean && 2 * snap[i] <= 3 * mean;
    shares = shares && mean > 0;
    DisplayCounts(n == 2 ? "shares of 2" : n == 4 ? "shares of 4" : "shares of 8", snap, n);
  }
  Check(shares, "2, 4 and 8 CPU-bound threads: each within [1/2, 3/2] of the mean");

  // 3. Registers across preemption: the holder keeps ymm0-15, rbx, rbp and
  // r8-r15 and its MXCSR while the dirtier changes them all, 1000 rounds.
  for (uint64_t i = 0; i < sizeof gPattern; ++i) gPattern[i] = static_cast<uint8_t>(i * 7 + 3);
  gStop5 = gDone5 = 0;
  bool regs = start(&Holder, 0).first;
  regs = start(&Dirtier, 0).first && regs;
  regs = SpinUntil(&gDone5, 2, 10000) && regs;
  DisplayString("threads: selftest5: changed-register mask ");
  DisplayUint64(gHoldMask);
  DisplayString(", dirtier rounds ");
  DisplayUint64(gDirtyRounds);
  DisplayString("\n");
  Check(regs && gHoldMask == 0 && gHoldMxcsrOk && gDirtyMxcsrOk,
        "ymm0-15, rbx, rbp, r8-r15 and MXCSR kept across preemptions");

  // 4. The counts: preemptions at slices' ends (wakes preempt only when the
  // woken thread's deadline is the earliest: selftest 6 requires
  // those); every save area back (all the others have exited; main runs).
  uint64_t slice = readgsqword(offsetof(Cpu, preempt_slice));
  uint64_t wake = readgsqword(offsetof(Cpu, preempt_wake));
  uint64_t c4[4] = {slice, wake, readgsqword(offsetof(Cpu, save_areas)), ThreadSaveAreasHeld()};
  DisplayCounts("preemptions at a slice's end, for a wake; save areas, held", c4, 4);
  Check(slice > 0 && ThreadSaveAreasHeld() == 0,
        "preemptions at slices' ends counted, every save area back in the pool");
  DisplayString(gFailures == 0 ? "threads: selftest5 ok\n" : "threads: selftest5 FAILED\n");
  exit_process(gFailures);
}
#endif

#if KRAKEN_THREAD_SELFTEST == 6
#include "windows_x64.h"  // kColourMask

extern uint64_t gTicksPerSecond;  // stub_x64.cc
// runtime_x64.cc: unpark's lock-free push, handler-safe (the timer's fires).
extern "C" KRAKEN_SCC_ABI void ThreadUnparkTcb(SccTcb* t);

namespace {

constexpr uint64_t kWorkers = 8, kDriverWakes = 200;

uint64_t Ms(uint64_t ms) { return gTicksPerSecond / 1000 * ms; }
uint64_t Us(uint64_t us) { return gTicksPerSecond / 1000000 * us; }

volatile uint64_t gCount6[kWorkers];
volatile uint64_t gGo6 = 0, gStop6 = 0, gDone6 = 0;
SccTcb* gMain6 = nullptr;
volatile uint64_t gMainWake6 = 0;  // set (with an unpark) when main may go on

SccTcb* TcbOf(uint64_t id) { return reinterpret_cast<SccTcb*>(id & ~kColourMask); }

void Park() { reinterpret_cast<ParkFn>(const_cast<void*>(Routine(kSccRtPark)))(); }

[[noreturn]] void Exit6() {
  __atomic_fetch_add(&gDone6, 1, __ATOMIC_RELEASE);
  reinterpret_cast<ExitThreadFn>(const_cast<void*>(Routine(kSccRtExitThread)))();
  for (;;) {
  }
}

// Main's wake, from a thread or from the timer interrupt.
void WakeMain() {
  __atomic_store_n(&gMainWake6, 1, __ATOMIC_RELEASE);
  ThreadUnparkTcb(gMain6);
}
void WakeMainFire(TimerEntry*) { WakeMain(); }

// Main parks until WakeMain (a stale permit only makes it look again).
void MainWait() {
  while (__atomic_load_n(&gMainWake6, __ATOMIC_ACQUIRE) == 0) Park();
  gMainWake6 = 0;
}

// Main parks for ms milliseconds: a deadline-queue entry wakes it.
void MainSleep(uint64_t ms) {
  TimerEntry e{};
  e.fire = &WakeMainFire;
  TimerInsert(&e, rdtsc() + Ms(ms));
  MainWait();
}

// A CPU-bound thread: counts loops from go to stop.
[[noreturn]] KRAKEN_SCC_ABI void Worker6(uint64_t i) {
  while (__atomic_load_n(&gGo6, __ATOMIC_ACQUIRE) == 0) {
  }
  while (__atomic_load_n(&gStop6, __ATOMIC_ACQUIRE) == 0) {
    __atomic_store_n(&gCount6[i], gCount6[i] + 1, __ATOMIC_RELAXED);
  }
  Exit6();
}

// (b)'s sleeper: parks 500 ms (the timer interrupt wakes it), then counts
// its own loops and worker 0's for 100 ms.
SccTcb* gSleeper = nullptr;
volatile uint64_t gSleepLoops = 0, gSleepOther = 0;
void SleeperFire(TimerEntry*) { ThreadUnparkTcb(gSleeper); }
[[noreturn]] KRAKEN_SCC_ABI void Sleeper6(uint64_t) {
  TimerEntry e{};
  e.fire = &SleeperFire;
  TimerInsert(&e, rdtsc() + Ms(500));
  Park();
  uint64_t other0 = gCount6[0], end = rdtsc() + Ms(100), loops = 0;
  while (rdtsc() < end) __atomic_store_n(&gSleepLoops, ++loops, __ATOMIC_RELAXED);
  gSleepOther = gCount6[0] - other0;
  WakeMain();
  Exit6();
}

// (c)'s driver and its waker: an entry that fires every 1 ms, unparks the
// driver and stamps the time; the driver records each wake's latency.
SccTcb* gDriver = nullptr;
volatile uint64_t gFireTsc = 0, gFires = 0;
uint64_t gLatency[kDriverWakes];
void DriverFire(TimerEntry* e) {
  uint64_t now = rdtsc();
  gFireTsc = now;
  gFires = gFires + 1;
  ThreadUnparkTcb(gDriver);
  // The next 1 ms on; after a late timer, 1 ms from now (an entry queued
  // already expired would fire again in this interrupt, thread_x64.h).
  uint64_t next = e->deadline + Ms(1);
  if (gFires < kDriverWakes) TimerInsert(e, next > now ? next : now + Ms(1));
}
// kind 0: a driver (marked through ThreadMarkDriver, as rebind marks one);
// kind 1: an ordinary-weight thread with a short request, not marked.
[[noreturn]] KRAKEN_SCC_ABI void Driver6(uint64_t kind) {
  if (kind == 0) ThreadMarkDriver();
  TimerEntry e{};
  e.fire = &DriverFire;
  TimerInsert(&e, rdtsc() + Ms(5));
  for (uint64_t i = 0; i < kDriverWakes; ++i) {
    // Each fire leaves one permit; a park that finds it returns at once.
    while (gFires <= i) Park();
    gLatency[i] = rdtsc() - gFireTsc;
  }
  WakeMain();
  Exit6();
}

uint64_t gSpawns6 = 0;
// Spawns f(arg) through the routines, as a unit does, with the given weight
// and request.
SccTcb* Start6(KRAKEN_SCC_ABI void (*f)(uint64_t), uint64_t arg, uint64_t weight,
               uint64_t request_us = 1000) {
  constexpr uint64_t kHeader = 3 | (kSccTcbFieldBytes / 8 + 1) << kHeaderNShift;
  bool ok = reinterpret_cast<ReserveFn>(const_cast<void*>(Routine(kSccRtThreadReserve)))() == ++gSpawns6;
  uint64_t tcb = reinterpret_cast<AllocTcbFn>(const_cast<void*>(Routine(kSccRtAllocTcb)))(kHeader, 1);
  uint64_t top = reinterpret_cast<InitFn>(const_cast<void*>(Routine(kSccRtThreadInit)))(tcb);
  ThreadSetSched(TcbOf(tcb), weight, request_us);
  ok = reinterpret_cast<SpawnFn>(const_cast<void*>(Routine(kSccRtSpawn)))(
           tcb, top, reinterpret_cast<uint64_t>(f), arg, 0, 0) > 0 && ok;
  return ok ? TcbOf(tcb) : nullptr;
}

void Reset6() {
  gGo6 = 0;
  gStop6 = 0;
  gDone6 = 0;
  for (uint64_t i = 0; i < kWorkers; ++i) gCount6[i] = 0;
}

// Stops the workers and waits (spinning) for n threads to have exited.
bool StopAll(uint64_t n) {
  __atomic_store_n(&gStop6, 1, __ATOMIC_RELEASE);
  uint64_t end = rdtsc() + Ms(5000);
  while (__atomic_load_n(&gDone6, __ATOMIC_ACQUIRE) < n) {
    if (rdtsc() > end) return false;
  }
  return true;
}

void Show6(const char* what, const uint64_t* v, uint64_t n) {
  DisplayString("threads: selftest6: ");
  DisplayString(what);
  for (uint64_t i = 0; i < n; ++i) {
    DisplayString(i == 0 ? " " : ", ");
    DisplayUint64(v[i]);
  }
  DisplayString("\n");
}

void SortSmall(uint64_t* v, uint64_t n) {
  for (uint64_t i = 1; i < n; ++i) {
    for (uint64_t j = i; j > 0 && v[j - 1] > v[j]; --j) {
      uint64_t t = v[j];
      v[j] = v[j - 1];
      v[j - 1] = t;
    }
  }
}

}  // namespace

KRAKEN_SCC_ABI void ThreadSelfTest6Main(SccTcb* me, const SccStartBlock*) {
  gMain6 = me;
  auto exit_process = reinterpret_cast<ExitFn>(const_cast<void*>(Routine(kSccRtExitProcess)));
  uint64_t t_phase[4];

  // (a) Shares 1:2:4 over 2 s, main parked.
  t_phase[0] = rdtsc();
  Reset6();
  bool ok = true;
  for (uint64_t i = 0; i < 3; ++i) ok = Start6(&Worker6, i, kRqW0 << i) != nullptr && ok;
  __atomic_store_n(&gGo6, 1, __ATOMIC_RELEASE);
  MainSleep(2000);
  uint64_t snap[3], sum = 0;
  for (uint64_t i = 0; i < 3; ++i) sum += snap[i] = gCount6[i];
  ok = StopAll(3) && ok && sum > 0;
  Show6("loops at weights 1, 2, 4", snap, 3);
  for (uint64_t i = 0; i < 3 && ok; ++i) {
    // |snap / sum - 2^i / 7| <= 5 % of 2^i / 7, without dividing.
    uint64_t share7 = 7 * snap[i] * 100, want = (sum << i) * 100, tol = (sum << i) * 5;
    ok = share7 + tol >= want && share7 <= want + tol;
  }
  Check(ok, "weights 1, 2, 4: each share within 5 % of 1/7, 2/7, 4/7");

  // (b) No burst after a sleep.
  t_phase[1] = rdtsc();
  Reset6();
  ok = Start6(&Worker6, 0, kRqW0) != nullptr;
  __atomic_store_n(&gGo6, 1, __ATOMIC_RELEASE);
  gSleeper = Start6(&Sleeper6, 0, kRqW0);
  ok = gSleeper != nullptr && ok;
  MainWait();
  uint64_t b[2] = {gSleepLoops, gSleepOther};
  ok = StopAll(2) && ok && b[0] + b[1] > 0;
  Show6("after 500 ms asleep, 100 ms: the sleeper's loops, the other's", b, 2);
  Check(ok && b[0] * 100 <= (b[0] + b[1]) * 60, "a thread back from a 500 ms sleep gets at most 60 % of 100 ms");

  // (c) A driver's wake-to-run beside 8 CPU-bound threads.
  t_phase[2] = rdtsc();
  Reset6();
  ok = true;
  for (uint64_t i = 0; i < kWorkers; ++i) ok = Start6(&Worker6, i, kRqW0) != nullptr && ok;
  __atomic_store_n(&gGo6, 1, __ATOMIC_RELEASE);
  uint64_t wake_preempt0 = readgsqword(offsetof(Cpu, preempt_wake));
  gDriver = Start6(&Driver6, 0, kRqW0);
  ok = gDriver != nullptr && ok;
  MainWait();
  uint64_t wake_preempts = readgsqword(offsetof(Cpu, preempt_wake)) - wake_preempt0;
  ok = StopAll(kWorkers + 1) && ok && gFires == kDriverWakes;
  SortSmall(gLatency, kDriverWakes);
  uint64_t c[4] = {gLatency[0], gLatency[kDriverWakes / 2], gLatency[kDriverWakes * 999 / 1000],
                   gLatency[kDriverWakes - 1]};
  Show6("driver wake-to-run ticks: min, median, 99.9 %, max", c, 4);
  uint64_t f[2] = {Us(100) * 2 + Ms(1), gTicksPerSecond};
  Show6("E-4 bound (r/f + q) ticks, ticks per second", f, 2);
  Check(ok && c[1] <= f[0], "a driver beside 8 CPU-bound threads: 200 wakes served, the median within r/f + q");
  Show6("preemptions for the driver's wakes", &wake_preempts, 1);
  Check(wake_preempts >= kDriverWakes / 2, "the driver's wakes preempt a CPU-bound thread at the interrupt's end");

  // (c2) The same wakes for an ordinary-weight thread with a 50 us request
  // beside one CPU-bound thread (1 ms requests): at its join its deadline
  // (V + 50 us) is the earliest whenever the running thread has more than
  // 50 us of its request left, so most wakes must preempt: EEVDF's
  // earliest-deadline rule, with no driver weight.
  Reset6();
  gFires = 0;
  ok = Start6(&Worker6, 0, kRqW0) != nullptr;
  __atomic_store_n(&gGo6, 1, __ATOMIC_RELEASE);
  wake_preempt0 = readgsqword(offsetof(Cpu, preempt_wake));
  gDriver = Start6(&Driver6, 1, kRqW0, 50);
  ok = gDriver != nullptr && ok;
  MainWait();
  wake_preempts = readgsqword(offsetof(Cpu, preempt_wake)) - wake_preempt0;
  ok = StopAll(2) && ok && gFires == kDriverWakes;
  Show6("preemptions for a 50 us-request thread's wakes (of 200)", &wake_preempts, 1);
  Check(ok && wake_preempts >= kDriverWakes * 3 / 4,
        "an ordinary thread with a 50 us request: at least 3/4 of its 200 wakes preempt (earliest deadline)");

  // (d), (e) The queue's counts; every other thread has exited.
  t_phase[3] = rdtsc();
  RqQueue q = ThreadRunQueue();
  uint64_t qe[6] = {q.max_quantum_end - t_phase[0], t_phase[1] - t_phase[0], t_phase[2] - t_phase[0],
                    t_phase[3] - t_phase[0], q.max_quantum_weight, 0};
  Show6("longest quantum's end; phases b, c, end (ticks from a's start); its weight", qe, 5);
  uint64_t d[6] = {q.joins, q.delayed, q.delayed_woken, q.delayed_removed, q.clamps, RqCount(&q)};
  Show6("queue: joins, delayed, delayed woken, delayed removed, clamps, queued", d, 6);
  uint64_t cl[3] = {static_cast<uint64_t>(q.clamp_lag < 0 ? -q.clamp_lag : q.clamp_lag), q.clamp_lag < 0 ? 1u : 0u,
                    q.clamp_weight};
  Show6("last clamp: |lag| ticks, negative, weight", cl, 3);
  uint64_t dg[4] = {q.max_lag, readgsqword(offsetof(Cpu, rq_switch_resched)),
                    readgsqword(offsetof(Cpu, rq_switch_retry)), readgsqword(offsetof(Cpu, preempt_no_area))};
  Show6("largest |lag| at a leave (ticks); switches deferred: resched, retry, no area", dg, 4);
  // Theorem 1: |lag| < max(r_max, q); r_max is 1 ms (an ordinary thread's
  // request), q the longest quantum measured, plus 10 % and 100 us for the
  // last charge's overshoot and rounding.
  uint64_t q_ticks = q.max_quantum > Ms(1) ? q.max_quantum : Ms(1);
  uint64_t th1[2] = {q.max_quantum, q_ticks + q_ticks / 10 + Us(100)};
  Show6("longest quantum (ticks), Theorem 1's bound with it (ticks)", th1, 2);
  Check(q.delayed > 0 && q.delayed == q.delayed_woken + q.delayed_removed && q.root == nullptr,
        "every delayed leave woken in place or removed at a pick, none left");
  // Not vacuous: a measured quantum over 50 ms (a stuck timer) fails too.
  Check(q.clamps == 0 && q.max_lag < th1[1] && q.max_quantum <= Ms(50),
        "every lag at a leave within Theorem 1's max(r_max, q), q measured and at most 50 ms; E-2's clamp never fired");
  DisplayString(gFailures == 0 ? "threads: selftest6 ok\n" : "threads: selftest6 FAILED\n");
  exit_process(gFailures);
}
#endif

#if KRAKEN_THREAD_SELFTEST == 8
#include "windows_x64.h"  // kColourMask

extern uint64_t gTicksPerSecond;  // stub_x64.cc

namespace {

constexpr uint64_t kRounds8 = 1000000, kSampleEvery8 = 64, kBlocks8 = 100, kBlockOps8 = 100000;
#if !KRAKEN_DISPATCH_BENCH
constexpr const char* kBuild8 = "B0";
#elif KRAKEN_DISPATCH_NEG
constexpr const char* kBuild8 = "B1n";
#else
constexpr const char* kBuild8 = "B1";
#endif

bool gFixed8 = false;              // fixed counter 1 programmed: values are core cycles
uint64_t gFixedMask8 = ~uint64_t{0};
bool gAperf8 = false;
uint64_t gMain8 = 0, gPong8 = 0;
volatile uint64_t gStop8 = 0, gDone8 = 0;
uint64_t gHist8[64];
uint64_t gSample8[kRounds8 / kSampleEvery8 + 1];
uint64_t gBlock8[kBlocks8];
struct alignas(64) Line8 {
  uint64_t v;
};
Line8 gOwn8, gSt8;

uint64_t Rdpmc(uint32_t c) {
  uint32_t lo, hi;
  __asm__ volatile("rdpmc" : "=a"(lo), "=d"(hi) : "c"(c));
  return (static_cast<uint64_t>(hi) << 32) | lo;
}
uint64_t Clock8() { return gFixed8 ? Rdpmc(0x40000001u) & gFixedMask8 : rdtsc(); }
uint64_t Delta8(uint64_t a, uint64_t b) { return (b - a) & gFixedMask8; }

void SetupClock8() {
  unsigned a, b, c, d;
  __cpuid(0, a, b, c, d);
  unsigned max_leaf = a;
  if (max_leaf >= 6) {
    __cpuid(6, a, b, c, d);
    gAperf8 = (c & 1) != 0;
  }
  if (max_leaf >= 0xA) {
    __cpuid(0xA, a, b, c, d);
    unsigned version = a & 0xFF, nfixed = d & 0x1F, width = (d >> 5) & 0xFF;
    if (version >= 2 && nfixed >= 2 && width >= 32 && width < 64) {
      wrmsr(0x38D, (rdmsr(0x38D) & ~uint64_t{0xF0}) | 0x30);  // IA32_FIXED_CTR_CTRL: ctr 1, OS+USR
      wrmsr(0x38F, rdmsr(0x38F) | uint64_t{1} << 33);          // IA32_PERF_GLOBAL_CTRL: ctr 1
      gFixedMask8 = (uint64_t{1} << width) - 1;
      gFixed8 = true;
    }
  }
}

unsigned Log2(uint64_t v) { return v == 0 ? 0 : 63 - static_cast<unsigned>(__builtin_clzll(v)); }

void ShellSort(uint64_t* v, uint64_t n) {
  for (uint64_t gap = n / 2; gap > 0; gap /= 2) {
    for (uint64_t i = gap; i < n; ++i) {
      uint64_t t = v[i], j = i;
      for (; j >= gap && v[j - gap] > t; j -= gap) v[j] = v[j - gap];
      v[j] = t;
    }
  }
}

void Dec8(uint64_t v) {
  char b[24];
  int n = 0;
  do {
    b[n++] = static_cast<char>('0' + v % 10);
    v /= 10;
  } while (v != 0);
  char out[24];
  for (int i = 0; i < n; ++i) out[i] = b[n - 1 - i];
  DisplayChars(out, static_cast<uint64_t>(n));
}

// Raw clock units to the shown unit: core cycles as they are, TSC ticks to
// ns, or TSC ticks as they are when the TSC's rate is unknown (QEMU's TCG).
uint64_t Shown8(uint64_t v) {
  if (gFixed8) return v;
  uint64_t per_us = gTicksPerSecond / 1000000;
  return per_us == 0 ? v : v * 1000 / per_us;
}
const char* Unit8() { return gFixed8 ? "cyc" : gTicksPerSecond / 1000000 == 0 ? "tsc" : "ns"; }

void Park8() { reinterpret_cast<ParkFn>(const_cast<void*>(Routine(kSccRtPark)))(); }
void Unpark8(uint64_t id) { reinterpret_cast<UnparkFn>(const_cast<void*>(Routine(kSccRtUnpark)))(id); }

[[noreturn]] KRAKEN_SCC_ABI void Pong8(uint64_t) {
  for (;;) {
    Park8();
    if (__atomic_load_n(&gStop8, __ATOMIC_ACQUIRE) != 0) break;
    Unpark8(gMain8);
  }
  __atomic_store_n(&gDone8, 1, __ATOMIC_RELEASE);
  Unpark8(gMain8);
  SccTcb* self;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(self));
  __atomic_store_n(&self->exited, 1, __ATOMIC_RELEASE);
  reinterpret_cast<ExitThreadFn>(const_cast<void*>(Routine(kSccRtExitThread)))();
  for (;;) {
  }
}

// One M-c row: kBlocks8 blocks of kBlockOps8 ops (unrolled by 10), each
// block's clock delta per 1000 ops into gBlock8.
template <bool kXchg>
void McRow() {
  for (uint64_t b = 0; b < kBlocks8; ++b) {
    uint64_t t0 = Clock8();
    for (uint64_t i = 0; i < kBlockOps8 / 10; ++i) {
      for (int k = 0; k < 10; ++k) {
        uint64_t v = i, r;
        if (kXchg) {
          __asm__ volatile("xchgq %0, %1\n\tmovq %2, %3" : "+r"(v), "+m"(gOwn8.v), "+m"(gSt8.v), "=r"(r)::"memory");
        } else {
          __asm__ volatile("movq %0, %1\n\tmovq %2, %3" : "+r"(v), "=m"(gOwn8.v), "+m"(gSt8.v), "=r"(r)::"memory");
        }
      }
    }
    gBlock8[b] = Delta8(t0, Clock8()) * 1000 / kBlockOps8;
  }
}

uint64_t gTable8 = 0;
// "bench: <build> <row> p50 p99 p999 max cyc|ns core/tsc*1000 chk NN"
void Row8(const char* row, const uint64_t v[4], uint64_t ratio) {
  DisplayString("bench: ");
  DisplayString(kBuild8);
  DisplayString(" ");
  DisplayString(row);
  uint64_t sum = 0;
  for (int i = 0; i < 4; ++i) {
    DisplayString(" ");
    Dec8(v[i]);
    sum += v[i];
  }
  DisplayString(" ");
  DisplayString(Unit8());
  DisplayString(" ");
  Dec8(ratio);
  DisplayString(" chk ");
  uint64_t chk = sum % 97;
  Dec8(chk / 10);
  Dec8(chk % 10);
  DisplayString("\n");
  gTable8 += sum;
}

}  // namespace

KRAKEN_SCC_ABI void ThreadSelfTest8Main(SccTcb* me, const SccStartBlock*) {
  gMain8 = reinterpret_cast<uint64_t>(me);
  auto exit_process = reinterpret_cast<ExitFn>(const_cast<void*>(Routine(kSccRtExitProcess)));
  SetupClock8();

  // Spawn the pong thread as a unit would.
  constexpr uint64_t kHeader = 3 | (kSccTcbFieldBytes / 8 + 1) << kHeaderNShift;
  bool ok = reinterpret_cast<ReserveFn>(const_cast<void*>(Routine(kSccRtThreadReserve)))() == 1;
  uint64_t tcb = reinterpret_cast<AllocTcbFn>(const_cast<void*>(Routine(kSccRtAllocTcb)))(kHeader, 1);
  uint64_t top = reinterpret_cast<InitFn>(const_cast<void*>(Routine(kSccRtThreadInit)))(tcb);
  ok = reinterpret_cast<SpawnFn>(const_cast<void*>(Routine(kSccRtSpawn)))(
           tcb, top, reinterpret_cast<uint64_t>(&Pong8), 0, 0, 0) > 0 && ok;
  gPong8 = tcb;

  // M-a. A first round trip outside the count (the pong's first run).
  Unpark8(gPong8);
  Park8();
  uint64_t aperf0 = gAperf8 ? rdmsr(0xE8) : 0, mperf0 = gAperf8 ? rdmsr(0xE7) : 0;
  uint64_t tsc0 = rdtsc(), prev = Clock8(), start = prev, max = 0, n_s = 0;
  for (uint64_t i = 0; i < kRounds8; ++i) {
    Unpark8(gPong8);
    Park8();
    uint64_t now = Clock8();
    uint64_t sw = Delta8(prev, now) / 2;  // a round trip is two switches
    prev = now;
    ++gHist8[Log2(sw)];
    if (sw > max) max = sw;
    if (i % kSampleEvery8 == 0) gSample8[n_s++] = sw;
  }
  uint64_t total = Delta8(start, prev), tsc_total = rdtsc() - tsc0;
  uint64_t aperf = gAperf8 ? rdmsr(0xE8) - aperf0 : 0, mperf = gAperf8 ? rdmsr(0xE7) - mperf0 : 0;
  __atomic_store_n(&gStop8, 1, __ATOMIC_RELEASE);
  Unpark8(gPong8);
  while (__atomic_load_n(&gDone8, __ATOMIC_ACQUIRE) == 0) Park8();

  uint64_t counted = 0;
  for (uint64_t b = 0; b < 64; ++b) counted += gHist8[b];
  Check(ok && counted == kRounds8,
        "M-a: 1000000 round trips between two threads on one CPU, every switch in the histogram");
  ShellSort(gSample8, n_s);
  uint64_t a[4] = {gSample8[n_s / 2], gSample8[n_s * 99 / 100], gSample8[n_s * 999 / 1000], max};
  uint64_t cum = 0, hb = 0;
  for (; hb < 64; ++hb) {
    cum += gHist8[hb];
    if (cum * 2 >= kRounds8) break;
  }
  unsigned sb = Log2(a[0]);
  Check(sb + 1 >= hb && sb <= hb + 1, "M-a: the sampled p50 within one bucket of the histogram's");
  uint64_t ratio = gFixed8 ? (tsc_total == 0 ? 0 : total * 1000 / tsc_total)
                           : (mperf == 0 ? 0 : aperf * 1000 / mperf);

  // M-c.
  uint64_t c1[4], c0[4];
  McRow<true>();
  ShellSort(gBlock8, kBlocks8);
  c1[0] = gBlock8[kBlocks8 / 2]; c1[1] = gBlock8[kBlocks8 * 99 / 100]; c1[2] = gBlock8[kBlocks8 - 1]; c1[3] = gBlock8[kBlocks8 - 1];
  McRow<false>();
  ShellSort(gBlock8, kBlocks8);
  c0[0] = gBlock8[kBlocks8 / 2]; c0[1] = gBlock8[kBlocks8 * 99 / 100]; c0[2] = gBlock8[kBlocks8 - 1]; c0[3] = gBlock8[kBlocks8 - 1];
  Check(c1[3] > 0 && c0[3] > 0, "M-c: 10000000 xchg+load and 10000000 store+load, 100 blocks each");
#if KRAKEN_DISPATCH_BENCH
  uint64_t lines = 0;
  for (uint64_t i = 0; i < 256; ++i) lines += gDispatchRunning[i].v == reinterpret_cast<uint64_t>(me) ? 1 : 0;
  Check(lines == 1, "B1: running[] holds main's TCB on exactly one line");
#endif

  // The screen: the result rows only.
  DisplayClear(DisplayRows(2) >= 16 ? 2 : 1);
  DisplayString("bench: dispatch ");
  DisplayString(kBuild8);
  DisplayString(gFixed8 ? ", core cycles (fixed ctr 1)"
                        : gTicksPerSecond / 1000000 == 0 ? ", no core clock, TSC rate unknown: TSC ticks"
                                                         : ", no core clock: ns from TSC");
  DisplayString(", best case, uncontended line\n");
  uint64_t as[4] = {Shown8(a[0]), Shown8(a[1]), Shown8(a[2]), Shown8(a[3])};
  Row8("M-a/switch", as, ratio);
  uint64_t c1s[4] = {Shown8(c1[0]), Shown8(c1[1]), Shown8(c1[2]), Shown8(c1[3])};
  Row8("M-c/xchg+ld/1000", c1s, ratio);
  uint64_t c0s[4] = {Shown8(c0[0]), Shown8(c0[1]), Shown8(c0[2]), Shown8(c0[3])};
  Row8("M-c/st+ld/1000", c0s, ratio);
  // The histogram (raw clock units, per switch): first nonzero bucket, then counts.
  uint64_t lo = 0, hi = 63;
  while (lo < 63 && gHist8[lo] == 0) ++lo;
  while (hi > lo && gHist8[hi] == 0) --hi;
  DisplayString("bench: hist log2 from ");
  Dec8(lo);
  DisplayString(":");
  for (uint64_t b = lo; b <= hi; ++b) {
    DisplayString(" ");
    Dec8(gHist8[b]);
  }
  DisplayString("\n");
  DisplayString("bench: done table ");
  Dec8(gTable8 % 9973);
  DisplayString(gFailures == 0 ? "\nthreads: selftest8 ok\n" : "\nthreads: selftest8 FAILED\n");
  exit_process(gFailures);
}
#endif
