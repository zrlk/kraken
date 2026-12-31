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
 * checks the margin (stack_limit = the committed low end + kRawStackMargin; the
 * margin's lowest byte is there, the page below is not; a frame ending
 * exactly at stack_limit passes the prologue check and runs, one 16 bytes
 * deeper fails it), grow (scc_rt_grow commits at least twice the committed
 * bytes, moves nothing, lowers the limit, and the deeper frame then runs)
 * and that the page below the new committed pages is still not there (no
 * fault commits it). Then main spawns 2000 threads one after another,
 * every 10th on a reservation that it grows by a commit, each of which
 * exits at once; every stack must come back: the pool's live ranges as at
 * the start and every range the cursor carved meanwhile on a free list (an
 * exiting thread preempted before its release lets main carve another, so
 * how far the cursor moved is printed, with the most ranges live at once,
 * but not bounded), no reservation held and none of its pages left, and
 * every reservation made back on the free list (how many are made is
 * printed, not bounded: the same overlap). Lines "threads:
 * selftest4: ...", exit status 0 when all pass. THREAD_NEG=no_commit
 * (KRAKEN_THREAD_NEG=2) is its negative control: grow lowers the limit
 * without committing, so the first thread's store below its old committed
 * pages must end the unit with a trap line (TrapStub), not hang.
 * THREAD_NEG=leak_stack (11), lose_range (12) and lose_res (13, stack_x64.h)
 * are the stack check's: one stack never released, one released range never
 * back on its free list, or one reservation never given back; the stack
 * check, and only it, must FAIL. Before the end sample main waits until every
 * thread's exit is counted past its stack's release (StackSelfTestRelease);
 * THREAD_NEG=no_end_wait (14) skips that wait and holds the last thread's
 * stack until the sample is taken, so the stack check, and only it, must FAIL.
 * THREAD_NEG=slow_exit (15) is the wait's positive control: the last thread
 * gives its stack back only after the wait has yielded 100 times, and every
 * check must pass. The kept-reservation check comes before the
 * stack check (stack_x64.h, Translations); THREAD_NEG=keep_no_zero (16),
 * keep_unmap (17) and keep_miscount (18) are its controls: held pages taken
 * without zeroing, a released reservation unmapped, a release counted one
 * page short; that check, and only it, must FAIL.
 *
 * THREAD_SELFTEST=5, in place of the raw unit: preemption (thread_x64.h).
 * (0) A kernel spawn (KernelSpawn) onto main's CPU while main is alone on it
 * with no slice armed (tickless), with interrupts masked from before the
 * spawn to after the read, so that no interrupt can arm one: the CPU's queue
 * then holds the new thread and its slice is armed (a CPU whose queue holds
 * another thread has a slice armed), and the new thread runs within 100 ms
 * while main spins without a routine call. THREAD_NEG=spawn_no_slice
 * (KRAKEN_THREAD_NEG=27: the spawn arms no slice) is its negative control:
 * (0), and only it, must fail.
 * (1) A spinner that never calls a routine, a thread that parks, and main,
 * which wakes the parker 20 times and spins until each wake is taken: all
 * progress (without preemption the spinner keeps the CPU from its spawn
 * on). (2) 2, 4 and 8 CPU-bound threads for 200 ms each beside main: each
 * one's charged service (the TSC ticks the run queue charged it, counted
 * apart from its virtual time, sched_eevdf.h) within 1/10 of their mean
 * for 2, within 1/4 for 4, and for 8 none under half of it (only the low
 * side: a host that deschedules a CPU charges the stolen time to whoever
 * is current, which inflates one worker, never shrinks one); the loop
 * counts are printed only. The workers stay on main's
 * CPU (spawn placement's test-only switch). THREAD_NEG=charge_4x
 * (KRAKEN_RQ_MUTANT=9) and charge_2x (10) charge worker 0 four and two
 * times: (2) must fail. (3) A thread holds a
 * pattern in ymm0-15, sentinels in rbx, rbp and r8-r15 and its own MXCSR
 * while another changes them all, until that one has run 1000 rounds (so
 * the holder was preempted); both check theirs. (4) Preemptions at slices'
 * ends counted; every save area back in the pool. Lines
 * "threads: selftest5: ...", exit status 0 when all pass.
 * THREAD_NEG=no_preempt (KRAKEN_THREAD_NEG=3) is its negative control: the
 * check never preempts, so (0) fails first (main's spin makes no routine
 * call), then the spinner keeps the CPU and no pass line comes.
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
 * the median within the latency bound r/f + q (100 us at a half share, plus a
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
 * THREAD_SELFTEST=7 (4 CPUs or more): spawn placement
 * (thread_x64.cc, SpawnTarget). Each round starts with every other CPU in
 * its idle wait and main the only thread on its CPU. (a) Burst: main
 * spawns one child per CPU back to back; each records its CPU at its first
 * statement, counts its run and spins until all have started: the first
 * stays on main's CPU (its queue was empty), the others each take an idle
 * CPU of their own, so all are on distinct CPUs. (b) Two spawners: main
 * and a second spawner (each beside a spinner, so neither queue is empty)
 * spawn two children each at once: no two children share a CPU other than
 * the spawners'. In both, every child runs exactly once, parks, is woken by
 * main (a wake to its home CPU) and exits, and every round ends within a
 * bound. kRounds rounds of each. (c) The hand-over order on the routines
 * themselves (OrderBatch): no item pushed while the test pending word was
 * set is left untaken once the taker is quiet. Then main exits as a thread, so the unit
 * ends (status 0) only when the live count reaches 0. SPAWN_NEG
 * (build.sh) arms its negative controls: idle_noclaim must put two
 * children on one CPU in (b) in some round; glive_plain must lose a count
 * (no end, or an end before the last line); home_skip must PANIC in the
 * hand-over drain; hand_as_wake must leave a child that never starts (a
 * round past its bound); take_order (its window widened) must strand items
 * in (c). Lines "threads: selftest7: ...".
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
#include "smp_ord_x64.h"  // PreemptHoldEnter: the switch_locked control; OrdStore64, Xadd64
#include "ord_x64.h"      // OrdLoad64: the end wait's controls

// The tests' words shared between threads (and CPUs) go through the
// ordering routines; W strips the volatile some of them carry, for the
// routine's argument.
static inline uint64_t* W(const volatile uint64_t* p) { return const_cast<uint64_t*>(p); }
extern uint64_t gTicksPerUsec;  // stub_x64.cc: the double release's wait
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
  OrdStore64(W(&self->exited), 1);
  reinterpret_cast<ExitThreadFn>(const_cast<void*>(Routine(kSccRtExitThread)))();
  for (;;) {
  }
}

[[maybe_unused]] uint64_t gFailures = 0;
[[maybe_unused]] void Check(bool ok, const char* what) {
  DisplayString(KRAKEN_THREAD_SELFTEST == 7   ? "threads: selftest7: "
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
#if defined(KRAKEN_SMP_NEG) && KRAKEN_SMP_NEG == 4
  // The negative control: a counted spin lock held across a yield at a
  // routine's return must PANIC (thread_x64.h, KRAKEN_SMP_SWITCH_CHECK).
  DisplayString("smp selftest: negative control: a switch holding a spin lock\n");
  PreemptHoldEnter();
#endif
  while (forever != 0 || OrdLoad64(W(&gStop)) == 0) {
    uint64_t r12 = ThreadTestYieldR12(kComputeSentinel, Routine(kSccRtStackTake),
                                      Routine(kSccRtStackRelease));
    gComputeR12Ok = gComputeR12Ok && r12 == kComputeSentinel;
    gComputeMxcsrOk = gComputeMxcsrOk && GetMxcsr() == kComputeMxcsr;
    ++gComputeLoops;
  }
  OrdStore64(W(&gComputeDone), 1);
  reinterpret_cast<UnparkFn>(const_cast<void*>(Routine(kSccRtUnpark)))(gMain);
  SccTcb* self;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(self));
  OrdStore64(W(&self->exited), 1);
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
    if (i == 0) loops_at_first = OrdLoad64(W(&gComputeLoops));
  }
  uint64_t loops = OrdLoad64(W(&gComputeLoops));
  uint64_t yields = ThreadYields();
  bool mxcsr_ok = GetMxcsr() == kMxcsr[2];
  OrdStore64(W(&gStop), 1);
  while (OrdLoad64(W(&gComputeDone)) == 0) {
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
constexpr uint64_t kCycles = 2000;  // past scc's maxThreads (1023): no cap on bare metal
constexpr uint64_t kPage4 = 4096;
// The first thread's results (margin, grow).
bool gT2Spawned = false, gC1Limit = false, gC1Frame = false, gC5 = false, gC1After = false;
uint64_t gT2Committed[2] = {0, 0};  // committed bytes before and after the commit
uint64_t gCycleCommits = 0;         // the cycles' tier-2 commits that grew

SccTcb* Self() {
  SccTcb* self;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(self));
  return self;
}

#if KRAKEN_THREAD_NEG == 14
uint64_t gEndSampled = 0;  // no_end_wait: main has taken its end sample
#elif KRAKEN_THREAD_NEG == 15
uint64_t gEndYields = 0;  // slow_exit: the end wait's yields so far
#endif

[[noreturn]] void ExitWaking(bool last = false) {
  reinterpret_cast<UnparkFn>(const_cast<void*>(Routine(kSccRtUnpark)))(gMain);
#if KRAKEN_THREAD_NEG == 14
  // no_end_wait: the last cycle's thread keeps its stack until main's end sample is taken.
  while (last && OrdLoad64(&gEndSampled) == 0) __asm__ volatile("pause");
#elif KRAKEN_THREAD_NEG == 15
  // slow_exit: the last cycle's thread gives its stack back only after main's end wait has
  // yielded 100 times, so the wait itself is what lets the check pass.
  while (last && OrdLoad64(&gEndYields) < 100) __asm__ volatile("pause");
#else
  (void)last;
#endif
  OrdStore64(W(&Self()->exited), 1);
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

/* The first thread, on a reservation with 32 KiB committed (margin, grow). */
[[noreturn]] KRAKEN_SCC_ABI void Tier2Probe(uint64_t) {
  SccTcb* self = Self();
  SccThreadStack* ts = ThreadStackOf(self);
  uint64_t top = self->stack_top, lo = ts->committed_lo, limit = self->stack_limit;
  gT2Spawned = ts->reserve_lo != 0 && top == ts->reserve_hi && top - lo == 2 * kSccStackBytes;
  gT2Committed[0] = top - lo;
  // The margin: the limit, the margin's lowest byte there, the page below not.
  gC1Limit = limit == lo + kRawStackMargin && StackPageMapped(lo) && !StackPageMapped(lo - kPage4);
  *reinterpret_cast<volatile uint64_t*>(lo) = 1;  // the margin's lowest word: no fault
  // A frame ending exactly at the limit runs; 16 bytes deeper fails the check.
  gC1Frame = ThreadTestFrameAt(limit) == 1 && ThreadTestFrameAt(limit - 16) == 0;
  // Grow: grow for that frame commits, moves nothing, and lowers the limit.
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

// The kept-reservation check's evidence (stack_x64.h, Translations). Words of a
// reservation's committed pages that a cycle's thread found not zero when its commit had just
// handed them out (Xadd64), and the last tier-2 cycle's reservation top and lowest committed
// address at its exit (OrdStore64), whose pages must still be mapped after it is released.
uint64_t gKeepDirty = 0, gKeptHi = 0, gKeptLo = 0;
constexpr uint64_t kKeepPattern = 0x5a5a5a5a5a5a5a5a;

/* A cycle's thread: exits at once; on a reservation (arg bit 0, i % 10 == 0),
   first grows it by a commit to 128 KiB. Bit 1: the last cycle's thread.
   The lowest word of what each commit hands it must read
   zero (a reused reservation's pages were the last owner's, and that owner
   left a pattern there), and it leaves the pattern for the next owner. */
[[noreturn]] KRAKEN_SCC_ABI void Cycle(uint64_t arg) {
  if ((arg & 1) != 0) {
    SccTcb* self = Self();
    SccThreadStack* ts = ThreadStackOf(self);
    uint64_t lo1 = ts->committed_lo;
    if (OrdLoad64(reinterpret_cast<const uint64_t*>(lo1)) != 0) Xadd64(&gKeepDirty, 1);
    if (GrowFor(self->stack_top - 8 * kSccStackBytes + kRawStackMargin + 64)) ++gCycleCommits;
    uint64_t lo2 = ts->committed_lo;
    if (OrdLoad64(reinterpret_cast<const uint64_t*>(lo2)) != 0) Xadd64(&gKeepDirty, 1);
    OrdStore64(reinterpret_cast<uint64_t*>(lo1), kKeepPattern);
    OrdStore64(reinterpret_cast<uint64_t*>(lo2), kKeepPattern);
    OrdStore64(&gKeptHi, ts->reserve_hi);
    OrdStore64(&gKeptLo, lo2);
  }
  ExitWaking((arg & 2) != 0);
}

/* The double release (stack_x64.cc, ClaimLive): two threads give back one class-0 range at once.
   Each counts itself ready and waits (at most 100 ms) for the other, notes its CPU, releases the
   range and counts an accepted release; exactly one may be accepted. */
uint64_t gRaceRange = 0, gRaceReady = 0, gRaceOk = 0, gRaceDone = 0;
uint64_t gRaceCpu[2] = {~uint64_t{0}, ~uint64_t{0}};
[[noreturn]] KRAKEN_SCC_ABI void RaceRelease(uint64_t i) {
  Xadd64(&gRaceReady, 1);
  const uint64_t until = rdtsc() + gTicksPerUsec * 100000;
  while (OrdLoad64(&gRaceReady) < 2 && rdtsc() < until) __asm__ volatile("pause");
  OrdStore64(&gRaceCpu[i], ThisCpuIndex());
  if (StackPoolRelease(OrdLoad64(&gRaceRange), kSccStackBytes)) Xadd64(&gRaceOk, 1);
  Xadd64(&gRaceDone, 1);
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
  // The most pool ranges live beyond the start's, sampled at each spawn (the
  // new thread's included; tier-2 threads hold none). Shown, not judged.
  uint64_t max_live = 0;
  uint64_t exits_due = 0;  // threads spawned, each to be counted once its exit gave its stack back
  // One thread: made, initialised, put on a reservation (or not), spawned;
  // main parks until it has woken main (just before its exit).
  auto run = [&](const void* entry, bool tier2, uint64_t arg) {
    reserve();
    uint64_t tcb = alloc_tcb(kHeader, 1);
    uint64_t top = init(tcb);
    if (tier2) top = StackSelfTestTier2(reinterpret_cast<SccTcb*>(tcb & ~kColourMask));
    bool ok = spawn(tcb, top, reinterpret_cast<uint64_t>(entry), arg, 0, 0) > 0;
    exits_due += ok ? 1 : 0;
    uint64_t live = StackGetCounts().live_ranges;
    if (live > start.live_ranges && live - start.live_ranges > max_live) max_live = live - start.live_ranges;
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
    all = run(reinterpret_cast<const void*>(&Cycle), t2, (t2 ? 1 : 0) | (i + 1 == kCycles ? 2 : 0)) && all;
  }
  // Every thread wakes main before its exit gives its stack back, and can be preempted in between,
  // so main waits until each exit is counted past its release (under the pool's lock) before the
  // end sample. Each step yields: main unparks itself and parks, which takes that permit and
  // returns through the scheduler, so on one CPU a queued exiting thread runs. Bounded in
  // yields; an exit still not counted then fails the stack check below. THREAD_NEG=no_end_wait
  // skips the wait.
  auto unpark = reinterpret_cast<UnparkFn>(const_cast<void*>(Routine(kSccRtUnpark)));
  uint64_t end_yields = 0;
#if KRAKEN_THREAD_NEG != 14
  constexpr uint64_t kEndWaitYields = 1000000;  // the wait's bound, in yields
  while (StackGetCounts().exits_released - start.exits_released < exits_due && end_yields < kEndWaitYields) {
    unpark(gMain);
    park();
    ++end_yields;
#if KRAKEN_THREAD_NEG == 15
    OrdStore64(&gEndYields, end_yields);
#endif
  }
#else
  (void)unpark;
#endif
  // Every exit is past its release now: the last tier-2 cycle's committed pages are still
  // mapped, the threads' commits reused held pages, and StackMapKeep's undo keeps what it mapped.
  uint64_t reused = StackGetCounts().reused_pages - start.reused_pages;
  bool kept_mapped = OrdLoad64(&gKeptHi) != 0;
  for (uint64_t va = OrdLoad64(&gKeptLo); va < OrdLoad64(&gKeptHi); va += kPage4) {
    kept_mapped = kept_mapped && StackPageMapped(va);
  }
  bool undo = StackSelfTestKeepUndo();
  StackCounts end = StackGetCounts();
#if KRAKEN_THREAD_NEG == 14
  OrdStore64(&gEndSampled, 1);
#endif
  Check(all && gCycleCommits == tier2s, "2000 threads spawned and exited, every 10th on a reservation it grew");
  // Held pages are exactly the free reservations' mapped pages (none is live, and no pool
  // commit failed), counted once each.
  uint64_t held_scan = StackSelfTestHeldScan();
  uint64_t dirty = OrdLoad64(&gKeepDirty);
  Check(dirty == 0 && reused > 0 && kept_mapped && undo && end.held_pages == held_scan KRAKEN_T2_CAP_CHECK(end),
        "kept reservations: released pages stay mapped and are counted held, reused pages read zero, "
        "a failed commit keeps what it mapped");
  // After the end sample, so a release accepted twice (STACK_NEG=no_cas) moves no count the stack
  // check below reads: one class-0 range main took, given back by two threads at once.
  const uint64_t race = StackPoolTake(kSccStackBytes);
  OrdStore64(&gRaceRange, race); KRAKEN_NO_CAS_HOLD(race)  // STACK_NEG=no_cas: its releases wait
  bool race_spawned = race != 0;
  for (uint64_t i = 0; i < 2 && race_spawned; ++i) {
    reserve();
    uint64_t tcb = alloc_tcb(kHeader, 1);
    uint64_t top = init(tcb);
    race_spawned = spawn(tcb, top, reinterpret_cast<uint64_t>(&RaceRelease), i, 0, 0) > 0;
  }
  for (uint64_t y = 0; race_spawned && OrdLoad64(&gRaceDone) < 2 && y < 1000000; ++y) {
    unpark(gMain);
    park();
  }
  Check(race_spawned && OrdLoad64(&gRaceDone) == 2 && OrdLoad64(&gRaceOk) == 1,
        "one class-0 range released by two threads at once is accepted once");
  DisplayString("threads: selftest4: the double release ran on CPUs ");
  DisplayUint64(OrdLoad64(&gRaceCpu[0]));
  DisplayString(" and ");
  DisplayUint64(OrdLoad64(&gRaceCpu[1]));
  DisplayString(", accepted ");
  DisplayUint64(OrdLoad64(&gRaceOk));
  DisplayString("\n");
  // No stack lost, however the exits overlapped: no pool range live beyond
  // the start's, and every range the cursor carved during the test is on a
  // free list (a thread preempted before its exit's release can make main
  // carve another, so the cursor alone bounds nothing). The same overlap
  // holds for reservations: an exiting tier-2 thread wakes main before its
  // reservation is given back, so main's next tier-2 spawn can find the free
  // list empty and take fresh addresses. How many are made is not bounded;
  // that none is lost is: none live, none of their pages left, and every one
  // made back on the free list.
  int64_t carved = static_cast<int64_t>(end.pool_cursor - start.pool_cursor) / static_cast<int64_t>(kSccStackBytes);
  int64_t freed = static_cast<int64_t>(end.free_ranges) - static_cast<int64_t>(start.free_ranges);
  Check(end.live_ranges == start.live_ranges && (end.pool_cursor - start.pool_cursor) % kSccStackBytes == 0 &&
            carved == freed && end.reservations_live == 0 && end.reservation_pages == 0 &&
            end.reservations_made >= 1 && end.reservations_free == end.reservations_made &&
            end.exits_released - start.exits_released == exits_due,
        "every stack returned: no pool range left live, each one carved on a free list, no reservation or page left");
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
  DisplayString(", most live beyond the start ");
  DisplayUint64(max_live);
  DisplayString(", reservations made ");
  DisplayUint64(end.reservations_made);
  DisplayString(", live ");
  DisplayUint64(end.reservations_live);
  DisplayString(", free ");
  DisplayUint64(end.reservations_free);
  DisplayString(", exits counted ");
  DisplayUint64(end.exits_released - start.exits_released);
  DisplayString(" of ");
  DisplayUint64(exits_due);
  DisplayString(" after ");
  DisplayUint64(end_yields);
  DisplayString(" yields");
  DisplayString(", their pages ");
  DisplayUint64(end.reservation_pages);
  DisplayString(", held ");
  DisplayUint64(end.held_pages);
  DisplayString(" (free reservations' mapped pages ");
  DisplayUint64(held_scan);
  DisplayString("), reused by the threads ");
  DisplayUint64(reused);
  DisplayString(", dirty ");
  DisplayUint64(dirty);
  DisplayString(", last released pages mapped ");
  DisplayString(kept_mapped ? "yes" : "NO");
  DisplayString(", undo ");
  DisplayString(undo ? "ok" : "BAD"); KRAKEN_T2_CAP_PRINT(end)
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
extern uint64_t gSpawnLocalTest;      // thread_x64.cc: spawns stay on this CPU
#include "sched_eevdf.h"              // gRqTestNode, gRqTestServed (test only)
#include "stat_x64.h"                  // StatAdd (RqTestServed)

namespace {
constexpr uint64_t kSpinnerWakes = 20;
uint64_t gStop5 = 0;                  // the current phase's stop (atomic)
uint64_t gGo5 = 0;                    // the share phase's start (atomic)
uint64_t gDone5 = 0;                  // threads of the phase that are done (atomic)
uint64_t gSpinLoops = 0, gParkRuns = 0;
uint64_t gSliceRan = 0;               // (0)'s kernel thread ran (atomic)
uint64_t gShare[8] = {};
[[maybe_unused]] constexpr uint64_t kWorkerRequestUs = 1000;  // an ordinary thread's request (kSliceUs)
uint64_t gDirtyRounds = 0;
uint64_t gHoldMask = ~uint64_t{0};
bool gHoldMxcsrOk = false, gDirtyMxcsrOk = false;
alignas(32) uint8_t gPattern[512];

uint64_t Now() { return rdtsc(); }
uint64_t Ms(uint64_t ms) { return gTicksPerSecond / 1000 * ms; }

[[noreturn]] void Exit5() {
  Xadd64(W(&gDone5), 1);
  SccTcb* self;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(self));
  OrdStore64(W(&self->exited), 1);
  reinterpret_cast<ExitThreadFn>(const_cast<void*>(Routine(kSccRtExitThread)))();
  for (;;) {
  }
}

// (0)'s kernel thread: marks that it ran, then parks for good (a kernel
// thread that is not counted live never exits).
[[noreturn]] KRAKEN_SCC_ABI void SliceSpawned(uint64_t) {
  OrdStore64(W(&gSliceRan), 1);
  auto park = reinterpret_cast<ParkFn>(const_cast<void*>(Routine(kSccRtPark)));
  for (;;) park();
}

// Spins without a routine call until the phase stops.
[[noreturn]] KRAKEN_SCC_ABI void Spinner(uint64_t) {
  while (OrdLoad64(W(&gStop5)) == 0) {
    OrdStore64(W(&gSpinLoops), gSpinLoops + 1);
  }
  Exit5();
}

// Parks; each wake counts once, until the phase stops.
[[noreturn]] KRAKEN_SCC_ABI void Parker(uint64_t) {
  auto park = reinterpret_cast<ParkFn>(const_cast<void*>(Routine(kSccRtPark)));
  while (OrdLoad64(W(&gStop5)) == 0) {
    park();
    Xadd64(W(&gParkRuns), 1);
  }
  Exit5();
}

// A CPU-bound thread of the share phase: counts loops from go to stop.
[[noreturn]] KRAKEN_SCC_ABI void Worker(uint64_t i) {
  SccTcb* self;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(self));
#if KRAKEN_THREAD_NEG == 19 || KRAKEN_THREAD_NEG == 20
  // THREAD_NEG=charge_4x / charge_2x: worker 0 is the one the run queue
  // charges four or two times (KRAKEN_RQ_MUTANT=9 / 10 key on this weight).
  if (i == 0) ThreadSetSched(self, kRqW0 + 1, kWorkerRequestUs);
#endif
  while (OrdLoad64(W(&gGo5)) == 0) {
  }
  // Its charged service from here on: the run queue adds each charge's TSC
  // ticks to gRqTestServed[i] once its node is listed (sched_eevdf.h, test
  // only), the real service, not the virtual time it moves.
  OrdStore64(reinterpret_cast<uint64_t*>(&gRqTestNode[i]), reinterpret_cast<uint64_t>(&self->rq));
  while (OrdLoad64(W(&gStop5)) == 0) {
    OrdStore64(W(&gShare[i]), gShare[i] + 1);
  }
  OrdStore64(reinterpret_cast<uint64_t*>(&gRqTestNode[i]), 0);
  Exit5();
}

// Holds its registers until the dirtier has run 1000 rounds after they
// were loaded (so it was preempted while it held them), and its own MXCSR.
[[noreturn]] KRAKEN_SCC_ABI void Holder(uint64_t) {
  SetMxcsr(kMxcsr[0]);
  gHoldMask = ThreadTestYmmHold(gPattern, &gDirtyRounds, 1000);
  gHoldMxcsrOk = GetMxcsr() == kMxcsr[0];
  SetMxcsr(0x1F80);
  OrdStore64(W(&gStop5), 1);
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
  while (OrdLoad64(W(p)) < want) {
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

  // 0. A kernel spawn onto main's CPU while main is alone on it with no slice
  // armed, masked from before the spawn to after the read. Main first spins
  // (interrupts on) until it is alone with no slice: a slice armed while
  // another thread was queued stops at its end once none is. The spawn's slot
  // refill and stack take run masked too, a latency this test accepts.
  constexpr uint64_t kSliceAt = offsetof(Cpu, slice_entry) + offsetof(TimerEntry, queued);
  constexpr uint64_t kQueueAt = offsetof(Cpu, rq) + offsetof(RqQueue, root);
  const uint64_t alone_by = Now() + Ms(100);
  uint64_t fl = IrqSaveCli();
  while ((readgsqword(kQueueAt) != 0 || readgsqword(kSliceAt) != 0) && Now() < alone_by) {
    IrqRestore(fl);
    __asm__ volatile("pause");
    fl = IrqSaveCli();
  }
  const bool alone = readgsqword(kQueueAt) == 0 && readgsqword(kSliceAt) == 0;
  KernelSpawn(reinterpret_cast<const void*>(&SliceSpawned), 0, false);
  const bool queued = readgsqword(kQueueAt) != 0, armed = readgsqword(kSliceAt) != 0;
  IrqRestore(fl);
  const bool ran = SpinUntil(&gSliceRan, 1, 100);
  uint64_t c0[4] = {alone, queued, armed, ran};
  DisplayCounts("kernel spawn: alone with no slice before it, queued after it, slice armed after it, ran", c0, 4);
  Check(alone && queued && armed && ran,
        "a kernel spawn onto a CPU with no slice arms one, and its thread runs while main spins");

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
  uint64_t spun = OrdLoad64(W(&gSpinLoops));
  OrdStore64(W(&gStop5), 1);
  unpark(p.second);
  bool done = SpinUntil(&gDone5, 2, 2000);
  uint64_t c1[2] = {spun, gParkRuns};
  DisplayCounts("spinner loops, parker runs", c1, 2);
  Check(s.first && p.first && woken && spun > 0 && done,
        "a spinner and a parked thread both progress beside main");

  // 2. n CPU-bound threads, n = 2, 4, 8, for 200 ms beside main: each one's
  // charged service near their mean (the bands below).
  bool shares = true;
  // The workers stay on main's CPU (spawn placement's test-only switch), so
  // that this one-CPU predicate is the one checked.
  OrdStore64(&gSpawnLocalTest, 1);
  for (uint64_t n = 2; n <= 8; n *= 2) {
    gStop5 = gDone5 = gGo5 = 0;
    for (uint64_t i = 0; i < 8; ++i) {
      gShare[i] = 0;
      OrdStore64(&gRqTestServed[i], 0);
    }
    for (uint64_t i = 0; i < n; ++i) shares = start(&Worker, i).first && shares;
    OrdStore64(W(&gGo5), 1);
    uint64_t end = Now() + Ms(200);
    while (Now() < end) {
    }
    OrdStore64(W(&gStop5), 1);
    uint64_t snap[8], sum = 0;
    for (uint64_t i = 0; i < n; ++i) sum += snap[i] = OrdLoad64(W(&gShare[i]));
    shares = SpinUntil(&gDone5, n, 2000) && shares;
    // The check: each worker's charged service (the TSC ticks the run queue
    // charged it, counted apart from the virtual times) within 1/10 of
    // their mean for 2 and 1/4 for 4; for 8 only that none is under half
    // the mean (an emulator's host can deschedule a CPU while a thread is
    // charged: that inflates the current one's charge, and with 8 the
    // phase is too short to even it out). The loop counts are printed, not
    // checked: work done per charged tick varies the same way.
    uint64_t served[8], served_sum = 0;
    for (uint64_t i = 0; i < n; ++i) served_sum += served[i] = OrdLoad64(&gRqTestServed[i]);
    const uint64_t served_mean = served_sum / n;
    for (uint64_t i = 0; i < n; ++i)
      shares = shares && (n == 2   ? 10 * served[i] >= 9 * served_mean && 10 * served[i] <= 11 * served_mean
                          : n == 4 ? 4 * served[i] >= 3 * served_mean && 4 * served[i] <= 5 * served_mean
                                   : 2 * served[i] >= served_mean);
    shares = shares && served_mean > 0;
    DisplayCounts(n == 2 ? "charged of 2" : n == 4 ? "charged of 4" : "charged of 8", served, n);
    uint64_t mean = sum / n;
    (void)mean;  // the loop counts: printed below, a diagnostic
    DisplayCounts(n == 2 ? "shares of 2" : n == 4 ? "shares of 4" : "shares of 8", snap, n);
  }
  OrdStore64(&gSpawnLocalTest, 0);
  Check(shares, "2, 4 and 8 CPU-bound threads: each one's charged service within 1/10 (2), 1/4 (4) of the mean, none under 1/2 (8)");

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
  // woken thread's deadline is the earliest; selftest 6 requires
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

/* The served-count hook (sched_eevdf.h, KRAKEN_RQ_TEST_SERVED): each charge's
   ticks added to the listed node's count, on the charging CPU with interrupts
   masked (RqCharge's callers). The share phase's workers and main all stay on
   main's CPU (gSpawnLocalTest), so only that CPU writes the counts: one ADD
   each (StatAdd), which no interrupt on it can split; main reads them with
   OrdLoad64. */
void RqTestServed(const RqNode* c, uint64_t dt) {
  for (unsigned i = 0; i < kRqTestNodes; ++i)
    if (OrdLoad64(reinterpret_cast<const uint64_t*>(&gRqTestNode[i])) == reinterpret_cast<uint64_t>(c))
      StatAdd(&gRqTestServed[i], dt);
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
  Xadd64(W(&gDone6), 1);
  reinterpret_cast<ExitThreadFn>(const_cast<void*>(Routine(kSccRtExitThread)))();
  for (;;) {
  }
}

// Main's wake, from a thread or from the timer interrupt.
void WakeMain() {
  OrdStore64(W(&gMainWake6), 1);
  ThreadUnparkTcb(gMain6);
}
void WakeMainFire(TimerEntry*) { WakeMain(); }

// Main parks until WakeMain (a stale permit only makes it look again).
void MainWait() {
  while (OrdLoad64(W(&gMainWake6)) == 0) Park();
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
  while (OrdLoad64(W(&gGo6)) == 0) {
  }
  while (OrdLoad64(W(&gStop6)) == 0) {
    OrdStore64(W(&gCount6[i]), gCount6[i] + 1);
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
  uint64_t other0 = gCount6[0], end = rdtsc() + Ms(100);
  // The same load and store per loop as Worker6, so the two counts compare.
  while (rdtsc() < end) OrdStore64(W(&gSleepLoops), OrdLoad64(W(&gSleepLoops)) + 1);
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
  OrdStore64(W(&gStop6), 1);
  uint64_t end = rdtsc() + Ms(5000);
  while (OrdLoad64(W(&gDone6)) < n) {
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
  OrdStore64(W(&gGo6), 1);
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
  OrdStore64(W(&gGo6), 1);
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
  OrdStore64(W(&gGo6), 1);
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
  OrdStore64(W(&gGo6), 1);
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

#if KRAKEN_THREAD_SELFTEST == 7
extern Cpu gCpus[kMaxCpus];     // stub_x64.cc
extern "C" uint32_t gCpuCount;  // stub_x64.cc: the CPUs started
extern uint64_t gTicksPerSecond;  // stub_x64.cc

namespace {
constexpr uint64_t kRounds = 50;
constexpr uint64_t kKids = 4;       // children per round
constexpr uint64_t kBoundMs = 1000;  // a round's bound (test only)
// A TCB object for a function taking one scalar word (as THREAD_SELFTEST=2).
constexpr uint64_t kHeader = 3 | (kSccTcbFieldBytes / 8 + 1) << kHeaderNShift;

// The round's words, shared between CPUs through the ordering routines.
uint64_t gKidCpu[kKids], gKidRuns[kKids], gKidTcb[kKids];
uint64_t gStarted = 0;     // children that ran their first statements
uint64_t gDone = 0;        // threads of the round about to exit
uint64_t gGo = 0;          // (b): both spawners spawn
uint64_t gReady = 0;       // (b): the second spawner beside its spinner
uint64_t gSpinStop = 0;    // (b): the spinners stop
uint64_t gSpawner2Cpu = 0;
uint64_t gAbort = 0;       // a bound passed: every wait gives up

uint64_t Ms(uint64_t ms) { return gTicksPerSecond / 1000 * ms; }

uint64_t gRound = 0;  // the round under way, for the abort's dump

/* At the first abort: the round and each CPU's placement and scheduler
   words (values only), and each child's TCB state, home and run count. */
void AbortDump() {
  DisplayString("threads: selftest7: abort in round ");
  DisplayUint64(OrdLoad64(&gRound));
  DisplayString("\n");
  for (uint32_t j = 0; j < gCpuCount; ++j) {
    Cpu& c = gCpus[j];
    DisplayString("threads: selftest7:   cpu ");
    DisplayUint64(j);
    DisplayString(" idle ");
    DisplayUint64(OrdLoad32(&c.idle));
    DisplayString(" hand ");
    DisplayUint64(OrdLoad64(reinterpret_cast<uint64_t*>(&c.hand_remote)));
    DisplayString(" wake_remote ");
    DisplayUint64(OrdLoad64(reinterpret_cast<uint64_t*>(&c.wake_remote)));
    DisplayString(" pending ");
    DisplayUint64(OrdLoad64(&c.ipi_pending[0]));
    DisplayString(" current ");
    DisplayUint64(OrdLoad64(reinterpret_cast<uint64_t*>(&c.current)));
    DisplayString(" queued ");
    DisplayUint64(OrdLoad64(reinterpret_cast<uint64_t*>(&c.rq.root)));
    DisplayString(" taken ");
    DisplayUint64(OrdLoad64(&c.ipi_taken[0]));
    DisplayString("\n");
  }
  for (uint64_t i = 0; i < 4; ++i) {
    const uint64_t t = OrdLoad64(&gKidTcb[i]) & ~uint64_t{0x0000700000000000};
    DisplayString("threads: selftest7:   kid ");
    DisplayUint64(i);
    DisplayString(" tcb ");
    DisplayUint64(t);
    if (t != 0) {
      const SccTcb* k = reinterpret_cast<const SccTcb*>(t);
      DisplayString(" state ");
      DisplayUint64(OrdLoad32(reinterpret_cast<const uint32_t*>(&k->state)));
      DisplayString(" home ");
      DisplayUint64(OrdLoad32(&k->cpu_home));
    }
    DisplayString(" runs ");
    DisplayUint64(OrdLoad64(&gKidRuns[i]));
    DisplayString(" cpu ");
    DisplayUint64(OrdLoad64(&gKidCpu[i]));
    DisplayString("\n");
  }
}

// Waits until *w >= v (an OrdLoad64 each try) or the round's bound passes
// (then the round is aborted); whether it got there.
bool WaitAtLeast(uint64_t* w, uint64_t v, uint64_t since) {
  while (OrdLoad64(w) < v) {
    if (OrdLoad64(&gAbort) != 0) return false;
    if (rdtsc() - since > Ms(kBoundMs)) {
      if (Xchg64(&gAbort, 1) == 0) AbortDump();
      return false;
    }
    cpu_relax();
  }
  return true;
}

// Whether every CPU but main's is in its idle wait, within the bound.
bool OthersIdle(uint64_t since) {
  for (uint32_t j = 0; j < gCpuCount; ++j) {
    if (j == ThisCpuIndex()) continue;
    while (OrdLoad32(&gCpus[j].idle) != 1) {
      if (rdtsc() - since > Ms(kBoundMs)) return false;
      cpu_relax();
    }
  }
  return true;
}

[[noreturn]] void ExitSelf() {
  Xadd64(&gDone, 1);
  SccTcb* self;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(self));
  OrdStore64(W(&self->exited), 1);
  reinterpret_cast<ExitThreadFn>(const_cast<void*>(Routine(kSccRtExitThread)))();
  for (;;) {
  }
}

// Spawns entry(arg) as a unit's spawn does, but for the reservation count
// (the rounds spawn more threads than a unit may make); its ThreadId, 0 if
// refused.
uint64_t SpawnOne(const void* entry, uint64_t arg) {
  uint64_t tcb = reinterpret_cast<AllocTcbFn>(const_cast<void*>(Routine(kSccRtAllocTcb)))(kHeader, 1);
  uint64_t top = reinterpret_cast<InitFn>(const_cast<void*>(Routine(kSccRtThreadInit)))(tcb);
  int64_t index = reinterpret_cast<SpawnFn>(const_cast<void*>(Routine(kSccRtSpawn)))(
      tcb, top, reinterpret_cast<uint64_t>(entry), arg, 0, 0);
  return index > 0 ? tcb : 0;
}

/* A child i: its CPU and its run counted at its first statements, then it
   spins until the round's children have all started, parks (main wakes
   it) and exits. */
[[noreturn]] KRAKEN_SCC_ABI void Kid(uint64_t i) {
  // Its own id first: main wakes the children by these words once all have
  // started, and a child can start before its spawner stores the id.
  SccTcb* me;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(me));
  OrdStore64(&gKidTcb[i], reinterpret_cast<uint64_t>(me));
  OrdStore64(&gKidCpu[i], ThisCpuIndex());
  Xadd64(&gKidRuns[i], 1);
  Xadd64(&gStarted, 1);
  WaitAtLeast(&gStarted, kKids, rdtsc());
  reinterpret_cast<ParkFn>(const_cast<void*>(Routine(kSccRtPark)))();
  ExitSelf();
}

// A spinner, so that its spawner's queue is not empty, until main stops it.
[[noreturn]] KRAKEN_SCC_ABI void Spinner(uint64_t) {
  while (OrdLoad64(&gSpinStop) == 0 && OrdLoad64(&gAbort) == 0) cpu_relax();
  ExitSelf();
}

void SpawnKid(uint64_t i) { SpawnOne(reinterpret_cast<const void*>(&Kid), i); }

/* (b)'s second spawner: a spinner beside it, then, at main's go, children 2
   and 3. */
[[noreturn]] KRAKEN_SCC_ABI void Spawner2(uint64_t) {
  OrdStore64(&gSpawner2Cpu, ThisCpuIndex());
  SpawnOne(reinterpret_cast<const void*>(&Spinner), 0);
  Xadd64(&gReady, 1);
  if (WaitAtLeast(&gGo, 1, rdtsc())) {
    SpawnKid(2);
    SpawnKid(3);
  }
  ExitSelf();
}

// Wakes every child, then waits for the round's threads (threads) to exit.
bool EndRound(uint64_t threads, uint64_t since) {
  auto unpark = reinterpret_cast<UnparkFn>(const_cast<void*>(Routine(kSccRtUnpark)));
  bool ok = WaitAtLeast(&gStarted, kKids, since);
  for (uint64_t i = 0; i < kKids; ++i) {
    if (uint64_t t = OrdLoad64(&gKidTcb[i]); t != 0) unpark(t);
  }
  OrdStore64(&gSpinStop, 1);
  return WaitAtLeast(&gDone, threads, since) && ok;
}

void ResetRound() {
  for (uint64_t i = 0; i < kKids; ++i) {
    OrdStore64(&gKidCpu[i], ~uint64_t{0});
    OrdStore64(&gKidRuns[i], 0);
    OrdStore64(&gKidTcb[i], 0);
  }
  OrdStore64(&gStarted, 0);
  OrdStore64(&gDone, 0);
  OrdStore64(&gGo, 0);
  OrdStore64(&gReady, 0);
  OrdStore64(&gSpinStop, 0);
  OrdStore64(&gSpawner2Cpu, ~uint64_t{0});
}

// Whether every child ran exactly once.
bool RanOnce() {
  bool ok = true;
  for (uint64_t i = 0; i < kKids; ++i) ok = ok && OrdLoad64(&gKidRuns[i]) == 1;
  return ok;
}

/* (c) The hand-over order, on the routines themselves (test words, not a
   CPU's): a taker on another CPU and main as the pusher, as a CPU's drain
   and a spawn are. The pusher pushes item i onto the test list
   (HandPushRemote), then exchanges the test pending word with 1 (as
   SendIpi does); if it was 0, it sets the taker's "IPI" flag. The taker,
   whenever the flag is set, clears it and takes (IpiPendingClearThenTake2:
   the pending clear, then the takes), and marks each item it took. With the
   clear before the take, an item whose pusher found pending set is taken
   by the take that follows that clear; so after each batch, once the
   taker is quiet, no item is left on the list with no flag: a stranded
   item is a failure, counted, and recovered by setting the flag. */
constexpr uint64_t kOrderItems = 64, kOrderBatches = 400;
alignas(64) SccTcb gOrderItem[kOrderItems];
SccTcb* gOrderHand = nullptr;
SccTcb* gOrderWake = nullptr;
uint64_t gOrderPending = 0, gOrderFlag = 0, gOrderStop = 0, gOrderTaken = 0, gOrderTakes = 0;
uint64_t gOrderQuiet = 0;  // the taker found the flag clear after its last take
uint64_t gOrderCpu = ~uint64_t{0};

[[noreturn]] KRAKEN_SCC_ABI void OrderTaker(uint64_t) {
  OrdStore64(&gOrderCpu, ThisCpuIndex());
  while (OrdLoad64(&gOrderStop) == 0) {
    if (OrdLoad64(&gOrderFlag) == 0) {
      OrdStore64(&gOrderQuiet, 1);
      cpu_relax();
      continue;
    }
    OrdStore64(&gOrderQuiet, 0);
    Xchg64(&gOrderFlag, 0);  // locked: the quiet word's 0 is visible before the flag reads 0
    SccTcb* hand;
    IpiPendingClearThenTake2(&gOrderPending, &gOrderWake, &gOrderHand, &hand);
    uint64_t n = 0;
    for (SccTcb* t = hand; t != nullptr; t = t->wake_next) ++n;
    Xadd64(&gOrderTaken, n);
    Xadd64(&gOrderTakes, 1);
  }
  ExitSelf();
}

// One batch: kOrderItems pushes, then a wait until all are taken or the
// taker is quiet with items left and no flag (stranded). Whether none was.
bool OrderBatch() {
  const uint64_t base = OrdLoad64(&gOrderTaken);
  for (uint64_t i = 0; i < kOrderItems; ++i) {
    HandPushRemote(&gOrderHand, &gOrderItem[i]);
    if (Xchg64(&gOrderPending, 1) == 0) OrdStore64(&gOrderFlag, 1);
    for (uint64_t k = 0; k < (i & 63); ++k) cpu_relax();  // vary the phase
  }
  const uint64_t since = rdtsc();
  while (OrdLoad64(&gOrderTaken) < base + kOrderItems) {
    // Stranded: the flag is clear, then the taker is quiet (it read the flag
    // clear after counting its last take), and items are still untaken. The
    // flag is read first: a quiet word read after a clear flag is not older
    // than the taker's exchange that cleared it.
    if (rdtsc() - since > Ms(10) && OrdLoad64(&gOrderFlag) == 0 && OrdLoad64(&gOrderQuiet) == 1 &&
        OrdLoad64(&gOrderTaken) < base + kOrderItems) {
      OrdStore64(&gOrderFlag, 1);  // recover the stranded items
      WaitAtLeast(&gOrderTaken, base + kOrderItems, rdtsc());
      return false;
    }
    cpu_relax();
  }
  return true;
}

// Whether no two children share a CPU, but for the CPUs a and b.
bool DistinctBut(uint64_t a, uint64_t b) {
  for (uint64_t i = 0; i < kKids; ++i) {
    for (uint64_t k = i + 1; k < kKids; ++k) {
      const uint64_t c = OrdLoad64(&gKidCpu[i]);
      if (c == OrdLoad64(&gKidCpu[k]) && c != a && c != b) return false;
    }
  }
  return true;
}
#if defined(KRAKEN_SPAWN_STORM) && KRAKEN_SPAWN_STORM
/* SPAWN_STORM=1 (with THREAD_SELFTEST=7; 2 CPUs or more): the storm mode in
 * place of the rounds. Spawner threads run on every CPU (one placed on each
 * CPU while the others are idle, kStormHot more on main's, so that most
 * spawns stay on one home; all start at one go)
 * and spawn continuously until kStormSpawns storm threads have been made,
 * with no quiet rounds; each storm thread spawns one more while fewer than
 * kStormLive are alive. Storm thread i records its run at its first
 * statements, wakes storm thread i - kStormWindow (most of these wakes go to
 * another CPU's home), spawns, parks, and exits once woken; main wakes the
 * last kStormWindow. The oracle is the rounds': every spawn accepted, every
 * storm thread ran exactly once, every one was woken exactly once (one wake
 * call each, counted before the unpark) and no park returned before its
 * wake, every one exited (none lost), and the unit ends only when the live
 * count reaches 0. A slot is
 * never reused, so the storm holds kStormSpawns slots' pages to the end (the
 * line "storm: TCB slots held"). SPAWN_NEG=drop_wake (thread_x64.cc,
 * ThreadUnparkRemote) drops one remote wake once armed, a quarter of the way
 * in (inside the runtime, after the wake call was counted): the exit check,
 * and only it, must FAIL.
 */
}  // namespace
#include "runtime_x64.h"  // SlotPages
namespace {
constexpr uint64_t kStormSpawns = 8192;   // storm threads in all (each holds its slot to the end)
constexpr uint64_t kStormWindow = 16;     // storm thread i wakes storm thread i - kStormWindow
constexpr uint64_t kStormLive = 64;       // storm threads alive at once, before a spawn (> kStormWindow)
constexpr uint64_t kStormHot = 4;         // spawners beside main, on main's CPU
constexpr uint64_t kStormStallMs = 5000;  // a wait that sees no progress this long aborts the storm (test only)

// The storm's words, shared between CPUs through the ordering routines.
uint64_t gStormTcb[kStormSpawns], gStormRuns[kStormSpawns], gStormWoken[kStormSpawns];
uint64_t gStormRefusedId[kStormSpawns];  // 1: its spawn was refused, so it never starts
uint64_t gStormNodesOn[kMaxCpus], gStormSpawnersOn[kMaxCpus];
uint64_t gStormNext = 0;      // the next storm thread's number
uint64_t gStormLive = 0;      // storm threads numbered and not yet exited
uint64_t gStormStarted = 0, gStormExited = 0, gStormSpawned = 0, gStormRefused = 0;
uint64_t gStormWakes = 0, gStormSpawnersDone = 0, gStormAbort = 0;
uint64_t gStormGo = 0;        // main: every spawner placed, the storm starts
uint64_t gStormUnwoken = 0;   // parks that returned before their storm thread's wake

// Waits until *w >= v; gives up (and aborts the storm) when *w has not
// changed for kStormStallMs. Whether it got there.
bool StormWait(uint64_t* w, uint64_t v) {
  uint64_t last = OrdLoad64(w), since = rdtsc();
  for (;;) {
    const uint64_t now = OrdLoad64(w);
    if (now >= v) return true;
    if (OrdLoad64(&gStormAbort) != 0) return false;
    if (now != last) {
      last = now;
      since = rdtsc();
    } else if (rdtsc() - since > Ms(kStormStallMs)) {
      Xchg64(&gStormAbort, 1);
      return false;
    }
    cpu_relax();
  }
}

// Takes the next storm thread's number while fewer than kStormLive are
// alive (a soft bound: takers race); whether it got one.
bool StormTake(uint64_t* id) {
  if (OrdLoad64(&gStormLive) >= kStormLive) return false;
  const uint64_t i = Xadd64(&gStormNext, 1);
  if (i >= kStormSpawns) return false;
  Xadd64(&gStormLive, 1);
  *id = i;
  return true;
}

[[noreturn]] KRAKEN_SCC_ABI void StormNode(uint64_t id);

void StormSpawn(uint64_t id) {
  if (SpawnOne(reinterpret_cast<const void*>(&StormNode), id) != 0) {
    Xadd64(&gStormSpawned, 1);
  } else {
    // Marked, so that its waker gives up on it at once ("every spawn
    // accepted" fails) instead of waiting out the stall bound.
    OrdStore64(&gStormRefusedId[id], 1);
    Xadd64(&gStormRefused, 1);
    Xadd64(&gStormLive, ~uint64_t{0});
  }
}

// Wakes storm thread i once its id is known (it may not have parked yet:
// its park then returns at once).
void StormWake(uint64_t i) {
  // Its id first appears at its first statement; wait for that (a spin:
  // when i shares this CPU, it runs once a slice's end preempts this kernel-
  // code test thread). A refused spawn never starts: no wake.
  const uint64_t since = rdtsc();
  while (OrdLoad64(&gStormTcb[i]) == 0) {
    if (OrdLoad64(&gStormAbort) != 0 || OrdLoad64(&gStormRefusedId[i]) != 0) return;
    if (rdtsc() - since > Ms(kStormStallMs)) {
      Xchg64(&gStormAbort, 1);
      return;
    }
    cpu_relax();
  }
  // Counted before the unpark (a locked add), so a park that returns
  // because of this wake finds the count already 1.
  Xadd64(&gStormWoken[i], 1);
  Xadd64(&gStormWakes, 1);
  reinterpret_cast<UnparkFn>(const_cast<void*>(Routine(kSccRtUnpark)))(OrdLoad64(&gStormTcb[i]));
}

[[noreturn]] KRAKEN_SCC_ABI void StormNode(uint64_t id) {
  SccTcb* me;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(me));
  OrdStore64(&gStormTcb[id], reinterpret_cast<uint64_t>(me));
  Xadd64(&gStormRuns[id], 1);
  Xadd64(&gStormNodesOn[ThisCpuIndex()], 1);
  Xadd64(&gStormStarted, 1);
#if defined(KRAKEN_SPAWN_NEG) && KRAKEN_SPAWN_NEG == 6
  if (id == kStormSpawns / 4) OrdStore64(&gSpawnNegDropArm, 1);  // the next remote wake is dropped
#endif
  if (id >= kStormWindow) StormWake(id - kStormWindow);
  uint64_t c;
  if (StormTake(&c)) StormSpawn(c);
  reinterpret_cast<ParkFn>(const_cast<void*>(Routine(kSccRtPark)))();
  if (OrdLoad64(&gStormWoken[id]) == 0) Xadd64(&gStormUnwoken, 1);
  Xadd64(&gStormLive, ~uint64_t{0});
  Xadd64(&gStormExited, 1);
  reinterpret_cast<ExitThreadFn>(const_cast<void*>(Routine(kSccRtExitThread)))();
  for (;;) {
  }
}

// A spawner: at main's go, spawns storm threads until all are numbered.
[[noreturn]] KRAKEN_SCC_ABI void StormSpawner(uint64_t) {
  Xadd64(&gStormSpawnersOn[ThisCpuIndex()], 1);
  // Until the go, a spawner only spins: the other CPUs stay idle, so main's
  // next spawner is placed on one of them.
  while (OrdLoad64(&gStormGo) == 0) cpu_relax();
  while (OrdLoad64(&gStormNext) < kStormSpawns && OrdLoad64(&gStormAbort) == 0) {
    uint64_t c;
    if (StormTake(&c)) {
      StormSpawn(c);
    } else {
      cpu_relax();
    }
  }
  Xadd64(&gStormSpawnersDone, 1);
  reinterpret_cast<ExitThreadFn>(const_cast<void*>(Routine(kSccRtExitThread)))();
  for (;;) {
  }
}

[[noreturn]] void StormMain() {
  const uint64_t n = gCpuCount, self = ThisCpuIndex();
  const bool idle = OthersIdle(rdtsc());
  const uint64_t t0 = rdtsc();
  // One spawner per CPU: the first stays on main's CPU (its queue was
  // empty), each next one takes an idle CPU (main's queue is not empty);
  // then kStormHot more, which stay on main's CPU (no CPU is idle). The
  // spawners spin until the go, so no storm thread takes an idle CPU first.
  for (uint64_t j = 0; j < n + kStormHot; ++j) SpawnOne(reinterpret_cast<const void*>(&StormSpawner), 0);
  const uint64_t spawners = n + kStormHot;
  uint64_t placed = 0;
  for (uint64_t j = 0; j < n; ++j) placed += OrdLoad64(&gStormSpawnersOn[j]);
  while (placed < spawners && rdtsc() - t0 < Ms(kStormStallMs)) {
    placed = 0;
    for (uint64_t j = 0; j < n; ++j) placed += OrdLoad64(&gStormSpawnersOn[j]);
    cpu_relax();
  }
  OrdStore64(&gStormGo, 1);
  bool ok = StormWait(&gStormStarted, kStormSpawns);
  for (uint64_t i = kStormSpawns - kStormWindow; i < kStormSpawns && OrdLoad64(&gStormAbort) == 0; ++i) StormWake(i);
  ok = StormWait(&gStormExited, kStormSpawns) && ok;
  ok = StormWait(&gStormSpawnersDone, spawners) && ok;
  const uint64_t t1 = rdtsc();
  bool once = true;
  bool woken_once = true;
  for (uint64_t i = 0; i < kStormSpawns; ++i) {
    once = once && OrdLoad64(&gStormRuns[i]) == 1;
    woken_once = woken_once && OrdLoad64(&gStormWoken[i]) == 1;
  }
  uint64_t cpus_spawning = 0, remote = 0;
  for (uint64_t j = 0; j < n; ++j) {
    cpus_spawning += OrdLoad64(&gStormSpawnersOn[j]) != 0;
    remote += OrdLoad64(&gCpus[j].spawns_remote);
    DisplayString("threads: selftest7: storm: cpu ");
    DisplayUint64(j);
    DisplayString(j == self ? " (main's) spawners " : " spawners ");
    DisplayUint64(OrdLoad64(&gStormSpawnersOn[j]));
    DisplayString(", storm threads ");
    DisplayUint64(OrdLoad64(&gStormNodesOn[j]));
    DisplayString("\n");
  }
  DisplayString("threads: selftest7: storm: spawned ");
  DisplayUint64(OrdLoad64(&gStormSpawned));
  DisplayString(" of ");
  DisplayUint64(kStormSpawns);
  DisplayString(", refused ");
  DisplayUint64(OrdLoad64(&gStormRefused));
  DisplayString(", started ");
  DisplayUint64(OrdLoad64(&gStormStarted));
  DisplayString(", wakes ");
  DisplayUint64(OrdLoad64(&gStormWakes));
  DisplayString(", parks returned unwoken ");
  DisplayUint64(OrdLoad64(&gStormUnwoken));
  DisplayString(", exited ");
  DisplayUint64(OrdLoad64(&gStormExited));
  DisplayString(", spawns handed to another CPU ");
  DisplayUint64(remote);
  DisplayString(", ms ");
  DisplayUint64((t1 - t0) / Ms(1));
  DisplayString("\n");
  DisplayString("threads: selftest7: storm: TCB slots held to the end ");
  DisplayUint64(OrdLoad64(&gStormSpawned));
  DisplayString(", pages per slot ");
  DisplayUint64(SlotPages());
  DisplayString(", KiB ");
  DisplayUint64(OrdLoad64(&gStormSpawned) * SlotPages() * 4);
  DisplayString("\n");
#if defined(KRAKEN_SPAWN_NEG) && KRAKEN_SPAWN_NEG == 6
  DisplayString("threads: selftest7: storm: drop_wake: remote wakes dropped ");
  DisplayUint64(OrdLoad64(&gSpawnNegDropped));
  DisplayString("\n");
#endif
  Check(n >= 2, "storm: 2 CPUs or more in the scheduler");
  Check(idle, "storm: started with the other CPUs in their idle wait");
  Check(cpus_spawning == n, "storm: spawner threads on every CPU");
  Check(OrdLoad64(&gStormSpawned) == kStormSpawns && OrdLoad64(&gStormRefused) == 0,
        "storm: every spawn accepted");
  Check(once, "storm: every storm thread ran exactly once");
  Check(woken_once && OrdLoad64(&gStormWakes) == kStormSpawns && OrdLoad64(&gStormUnwoken) == 0,
        "storm: every storm thread woken exactly once, no park returned before its wake");
  Check(ok && OrdLoad64(&gStormExited) == kStormSpawns, "storm: every storm thread exited, none lost");
  DisplayString(gFailures == 0 ? "threads: selftest7 ok\n" : "threads: selftest7 FAILED\n");
  if (gFailures != 0) reinterpret_cast<ExitFn>(const_cast<void*>(Routine(kSccRtExitProcess)))(gFailures);
  // The unit ends when the live count reaches 0: main is the last thread.
  reinterpret_cast<ExitThreadFn>(const_cast<void*>(Routine(kSccRtExitThread)))();
  for (;;) {
  }
}
#endif  // KRAKEN_SPAWN_STORM
#if defined(KRAKEN_SPAWN_LAT) && KRAKEN_SPAWN_LAT
/* SPAWN_LAT=1 (with THREAD_SELFTEST=7; 1 CPU or more): the spawn-latency row
 * in place of the rounds. Each timed spawn makes the three routine calls
 * SpawnOne makes, with an LfenceRdtsc before the first and after each:
 * alloc_tcb, thread_init and spawn, and "spawner" for all three (the
 * spawner's cost). The child's first statement takes the TSC again: spawn to
 * the child's first instruction, split by whether the child runs on its
 * spawner's CPU (start-local) or not (start-remote). start-remote compares two CPUs'
 * TSCs, which only the boot's one-time check bounds (stub_x64.cc, CheckTsc;
 * under TCG nothing is promised), so it is printed flagged. Every child
 * exits at once. Phases:
 *   a-local:  main alone spawns kLatOne children, one at a time, main
 *             yielding until each has exited; main's queue is empty, so
 *             each is placed on main's CPU, though an idle CPU may still
 *             claim it (the start split shows where each ran);
 *   a-remote: (2 CPUs or more) the same with a spinner on main's CPU, so
 *             each child is handed to an idle CPU;
 *   b-all:    one spawner per CPU (placed as the storm places its spawners,
 *             with up to kLatExtra more until every CPU has one), all
 *             starting at one go, each making the same number of timed
 *             spawns, with at most kLatLive of its children alive;
 *   c-again:  b-all again, after b-all's stacks came back to the pool.
 * The numbers are TSC ticks in log2 buckets with one bit below the top
 * (each bucket's upper bound is printed for a percentile, so a percentile
 * is at most 2x coarse; min and max are exact); one alignas(64) block per
 * CPU, so the harness adds no shared write inside the timed intervals.
 * They are printed, not judged. The oracle: every spawn accepted, every
 * child started once and exited (counted), every spawn and every child
 * timed once. SPAWN_LAT=slot_spin (KRAKEN_SPAWN_LAT=2) is its control:
 * AllocSlot (runtime_x64.cc) spins kSpawnLatSpinTicks inside gSlotLock, so
 * every timed alloc_tcb takes at least that (the hook is on the path), and
 * b-all's alloc_tcb shows the queueing on the lock. A slot is never reused, so
 * the row holds every spawn's slot pages to the end (the "slots" line).
 */
}  // namespace
#include "runtime_x64.h"  // SlotPages; SPAWN_LAT=slot_spin: SpawnLatSpins, kSpawnLatSpinTicks
namespace {
constexpr uint64_t kLatOne = 1000;          // a-local's and a-remote's spawns
constexpr uint64_t kLatPerCpu = 1000;       // b/c: timed spawns per spawner at most
constexpr uint64_t kLatPhaseSpawns = 32768; // b/c: timed spawns per phase at most
constexpr uint64_t kLatLive = 2;            // b/c: a spawner's children alive at once at most
constexpr uint64_t kLatStallMs = 5000;      // a wait that sees no progress this long aborts (test only)
enum : uint64_t { kCost, kAlloc, kInit, kSpawnCall, kStartLocal, kStartRemote, kLatIntervals };
constexpr uint64_t kLatBuckets = 128;
// The child's arg word: the spawn's TSC since gLatBase in bits 46:0 (2^47
// ticks is over 13 hours at 3 GHz), the spawner's CPU in bits 54:47 and the
// spawner's id in bits 63:55.
constexpr uint64_t kLatRelBits = 47;
constexpr uint64_t kLatRelMask = (uint64_t{1} << kLatRelBits) - 1;
constexpr uint64_t kLatIdShift = kLatRelBits + 8;
constexpr uint64_t kLatExtra = 64;          // b/c: spawners beyond one per CPU at most (see LatAll)
constexpr uint64_t kLatMaxSpawners = kMaxCpus + kLatExtra;
static_assert(kLatMaxSpawners <= uint64_t{1} << (64 - kLatIdShift));

// One CPU's numbers: written with locked adds by the threads that run on it.
struct alignas(64) LatBlock {
  uint64_t n[kLatIntervals][kLatBuckets];
  uint64_t max[kLatIntervals];
  uint64_t min_inv[kLatIntervals];  // ~min, so that the zero fill means "none"
  uint64_t started;                 // children that ran their first statement here
  uint64_t backward;                // starts whose child's TSC was below its spawner's
};
LatBlock gLat[kMaxCpus];
// One spawner's counts (spawner id: 0 for main in phase a, j for b/c's j-th).
struct alignas(64) LatSpawnerCounts {
  uint64_t spawned, refused;
};
LatSpawnerCounts gLatSp[kLatMaxSpawners];
struct alignas(64) LatKidsExited {
  uint64_t n;  // its children counted as exited (written by the children)
};
LatKidsExited gLatKidsExited[kLatMaxSpawners];
uint64_t gLatSpOn[kMaxCpus];  // b/c: spawners placed on each CPU
uint64_t gLatBase = 0;        // the TSC the arg words count from
uint64_t gLatPer = 0;         // b/c: timed spawns per spawner
uint64_t gLatGo = 0, gLatSpDone = 0, gLatAbort = 0;
uint64_t gLatSpinStop = 0, gLatSpinDone = 0;

uint64_t LatBucket(uint64_t v) {
  if (v < 2) return 0;
  const uint64_t m = 63 - static_cast<uint64_t>(__builtin_clzll(v));
  return 2 * m + ((v >> (m - 1)) & 1);
}

// The largest value bucket b holds.
uint64_t LatUpper(uint64_t b) {
  if (b + 1 >= kLatBuckets) return ~uint64_t{0};
  const uint64_t nb = b + 1 < 2 ? 2 : b + 1, m = nb / 2;
  return ((uint64_t{1} << m) | ((nb & 1) << (m - 1))) - 1;
}

void LatMax(uint64_t* p, uint64_t v) {
  uint64_t m = OrdLoad64(p);
  while (v > m) {
    const uint64_t o = Cas64(p, m, v);
    if (o == m) return;
    m = o;
  }
}

void LatRecord(uint64_t cpu, uint64_t i, uint64_t v) {
  LatBlock& b = gLat[cpu];
  Xadd64(&b.n[i][LatBucket(v)], 1);
  LatMax(&b.max[i], v);
  LatMax(&b.min_inv[i], ~v);
}

SccTcb* Self() {
  SccTcb* me;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(me));
  return me;
}

// Yields: unparks itself and parks, which takes that permit and returns
// through the scheduler (as THREAD_SELFTEST=4's end wait).
void LatYield() {
  reinterpret_cast<UnparkFn>(const_cast<void*>(Routine(kSccRtUnpark)))(reinterpret_cast<uint64_t>(Self()));
  reinterpret_cast<ParkFn>(const_cast<void*>(Routine(kSccRtPark)))();
}

// Waits until *w >= v, yielding (yield) or spinning; gives up (and aborts
// the row) when *w has not changed for kLatStallMs. Whether it got there.
bool LatWait(uint64_t* w, uint64_t v, bool yield) {
  uint64_t last = OrdLoad64(w), since = rdtsc();
  for (;;) {
    const uint64_t now = OrdLoad64(w);
    if (now >= v) return true;
    if (OrdLoad64(&gLatAbort) != 0) return false;
    if (now != last) {
      last = now;
      since = rdtsc();
    } else if (rdtsc() - since > Ms(kLatStallMs)) {
      Xchg64(&gLatAbort, 1);
      return false;
    }
    if (yield) {
      LatYield();
    } else {
      cpu_relax();
    }
  }
}

[[noreturn]] KRAKEN_SCC_ABI void LatKid(uint64_t arg) {
  const uint64_t t = LfenceRdtsc();
  const uint64_t cpu = ThisCpuIndex();
  const uint64_t rel = arg & kLatRelMask, from = (arg >> kLatRelBits) & 0xff, id = arg >> kLatIdShift;
  const uint64_t now = t - OrdLoad64(&gLatBase);
  if (now < rel) Xadd64(&gLat[cpu].backward, 1);
  LatRecord(cpu, cpu == from ? kStartLocal : kStartRemote, now >= rel ? now - rel : 0);
  Xadd64(&gLat[cpu].started, 1);
  // Last: its spawner may go on.
  Xadd64(&gLatKidsExited[id].n, 1);
  reinterpret_cast<ExitThreadFn>(const_cast<void*>(Routine(kSccRtExitThread)))();
  for (;;) {
  }
}

// One timed spawn by spawner id; whether it was accepted.
bool SpawnTimed(uint64_t id) {
  const uint64_t cpu = ThisCpuIndex();
  const uint64_t t0 = LfenceRdtsc();
  const uint64_t tcb = reinterpret_cast<AllocTcbFn>(const_cast<void*>(Routine(kSccRtAllocTcb)))(kHeader, 1);
  const uint64_t t1 = LfenceRdtsc();
  if (tcb == 0) {
    Xadd64(&gLatSp[id].refused, 1);
    return false;
  }
  const uint64_t top = reinterpret_cast<InitFn>(const_cast<void*>(Routine(kSccRtThreadInit)))(tcb);
  const uint64_t t2 = LfenceRdtsc();
  const uint64_t arg = ((t0 - OrdLoad64(&gLatBase)) & kLatRelMask) | cpu << kLatRelBits | id << kLatIdShift;
  const int64_t index = reinterpret_cast<SpawnFn>(const_cast<void*>(Routine(kSccRtSpawn)))(
      tcb, top, reinterpret_cast<uint64_t>(&LatKid), arg, 0, 0);
  const uint64_t t3 = LfenceRdtsc();
  if (index <= 0) {
    Xadd64(&gLatSp[id].refused, 1);
    return false;
  }
  LatRecord(cpu, kAlloc, t1 - t0);
  LatRecord(cpu, kInit, t2 - t1);
  LatRecord(cpu, kSpawnCall, t3 - t2);
  LatRecord(cpu, kCost, t3 - t0);
  Xadd64(&gLatSp[id].spawned, 1);
  return true;
}

// A spinner on main's CPU (a-remote), so that main's queue is not empty.
[[noreturn]] KRAKEN_SCC_ABI void LatSpinner(uint64_t) {
  while (OrdLoad64(&gLatSpinStop) == 0 && OrdLoad64(&gLatAbort) == 0) cpu_relax();
  Xadd64(&gLatSpinDone, 1);
  reinterpret_cast<ExitThreadFn>(const_cast<void*>(Routine(kSccRtExitThread)))();
  for (;;) {
  }
}

// b/c's spawner id: placed, then at main's go gLatPer timed spawns, with at
// most kLatLive of its children alive.
[[noreturn]] KRAKEN_SCC_ABI void LatSpawner(uint64_t id) {
  Xadd64(&gLatSpOn[ThisCpuIndex()], 1);
  while (OrdLoad64(&gLatGo) == 0 && OrdLoad64(&gLatAbort) == 0) cpu_relax();
  const uint64_t per = OrdLoad64(&gLatPer);
  for (uint64_t k = 0; k < per && OrdLoad64(&gLatAbort) == 0; ++k) {
    SpawnTimed(id);
    const uint64_t s = OrdLoad64(&gLatSp[id].spawned);
    if (s > kLatLive && !LatWait(&gLatKidsExited[id].n, s - kLatLive, true)) break;
  }
  LatWait(&gLatKidsExited[id].n, OrdLoad64(&gLatSp[id].spawned), true);
  Xadd64(&gLatSpDone, 1);
  reinterpret_cast<ExitThreadFn>(const_cast<void*>(Routine(kSccRtExitThread)))();
  for (;;) {
  }
}

const char* const kLatNames[kLatIntervals] = {"spawner", "alloc_tcb", "thread_init", "spawn", "start-local",
                                              "start-remote (cross-CPU TSC, flagged)"};

struct LatTotals {
  uint64_t spawned = 0, refused = 0, started = 0, exited = 0, l1 = 0, l2 = 0, backward = 0;
  uint64_t a_l1a_min = ~uint64_t{0};
};

void LatShow(const char* phase, uint64_t i, const uint64_t* h, uint64_t count, uint64_t mn, uint64_t mx) {
  DisplayString("threads: selftest7: lat: ");
  DisplayString(phase);
  DisplayString(" ");
  DisplayString(kLatNames[i]);
  DisplayString(" n ");
  DisplayUint64(count);
  if (count != 0) {
    constexpr uint64_t kNum[3] = {1, 99, 999}, kDen[3] = {2, 100, 1000};
    const char* const kQ[3] = {" p50 ", " p99 ", " p999 "};
    for (uint64_t q = 0; q < 3; ++q) {
      const uint64_t rank = (count * kNum[q] + kDen[q] - 1) / kDen[q];
      uint64_t seen = 0, b = 0;
      for (; b < kLatBuckets; ++b) {
        seen += h[b];
        if (seen >= rank) break;
      }
      const uint64_t u = LatUpper(b);
      DisplayString(kQ[q]);
      DisplayUint64(u < mx ? u : mx);
    }
    DisplayString(" min ");
    DisplayUint64(mn);
    DisplayString(" max ");
    DisplayUint64(mx);
  }
  DisplayString(" ticks\n");
}

// After a phase (no thread of it left): its numbers summed over the CPUs
// and printed, the counts added to tot; then the blocks are cleared.
void LatPhaseEnd(const char* phase, uint64_t spawners, LatTotals& tot, bool a_phase) {
  const uint64_t n = gCpuCount;
  for (uint64_t i = 0; i < kLatIntervals; ++i) {
    uint64_t h[kLatBuckets] = {};
    uint64_t count = 0, mx = 0, mn = ~uint64_t{0};
    for (uint64_t c = 0; c < n; ++c) {
      for (uint64_t b = 0; b < kLatBuckets; ++b) {
        const uint64_t v = OrdLoad64(&gLat[c].n[i][b]);
        h[b] += v;
        count += v;
      }
      const uint64_t cm = OrdLoad64(&gLat[c].max[i]), ci = ~OrdLoad64(&gLat[c].min_inv[i]);
      if (cm > mx) mx = cm;
      if (OrdLoad64(&gLat[c].min_inv[i]) != 0 && ci < mn) mn = ci;
    }
    LatShow(phase, i, h, count, mn, mx);
    if (i == kCost) tot.l1 += count;
    if (i == kStartLocal || i == kStartRemote) tot.l2 += count;
    if (i == kAlloc && a_phase && count != 0 && mn < tot.a_l1a_min) tot.a_l1a_min = mn;
  }
  uint64_t spawned = 0, refused = 0, exited = 0, started = 0, backward = 0;
  for (uint64_t s = 0; s < spawners; ++s) {
    spawned += OrdLoad64(&gLatSp[s].spawned);
    refused += OrdLoad64(&gLatSp[s].refused);
    exited += OrdLoad64(&gLatKidsExited[s].n);
  }
  for (uint64_t c = 0; c < n; ++c) {
    started += OrdLoad64(&gLat[c].started);
    backward += OrdLoad64(&gLat[c].backward);
  }
  DisplayString("threads: selftest7: lat: ");
  DisplayString(phase);
  DisplayString(" spawners ");
  DisplayUint64(spawners);
  DisplayString(", spawned ");
  DisplayUint64(spawned);
  DisplayString(", refused ");
  DisplayUint64(refused);
  DisplayString(", started ");
  DisplayUint64(started);
  DisplayString(", exited ");
  DisplayUint64(exited);
  DisplayString(", starts before their spawn ");
  DisplayUint64(backward);
  DisplayString("\n");
  tot.spawned += spawned;
  tot.refused += refused;
  tot.started += started;
  tot.exited += exited;
  tot.backward += backward;
  for (uint64_t c = 0; c < n; ++c) {
    uint64_t* w = reinterpret_cast<uint64_t*>(&gLat[c]);
    for (uint64_t k = 0; k < sizeof(LatBlock) / 8; ++k) OrdStore64(&w[k], 0);
  }
  for (uint64_t s = 0; s < kLatMaxSpawners; ++s) {
    OrdStore64(&gLatSp[s].spawned, 0);
    OrdStore64(&gLatSp[s].refused, 0);
    OrdStore64(&gLatKidsExited[s].n, 0);
  }
}

// Spawners placed so far, and on how many CPUs.
void LatPlaced(uint64_t* placed, uint64_t* cpus) {
  *placed = 0;
  *cpus = 0;
  for (uint64_t j = 0; j < gCpuCount; ++j) {
    const uint64_t k = OrdLoad64(&gLatSpOn[j]);
    *placed += k;
    *cpus += k != 0;
  }
}

// Every spawner's timed spawns so far.
uint64_t LatSpawnedSum(uint64_t spawners) {
  uint64_t t = 0;
  for (uint64_t s = 0; s < spawners; ++s) t += OrdLoad64(&gLatSp[s].spawned) + OrdLoad64(&gLatSp[s].refused);
  return t;
}

// b-all or c-again: one spawner per CPU, placed while the others are idle
// (as StormMain): the first stays on main's CPU, each next one takes an
// idle CPU. A CPU can still get two (an idle CPU claims late); then up to
// kLatExtra more are spawned, one at a time, until every CPU has one (as
// the storm's kStormHot extras). All start at one go. Main waits for every
// spawner's end; the stall bound is on their progress (spawns made or a
// spawner done), not on the ends alone, since one spawner's spawns can take
// longer than the bound at many CPUs. Whether every CPU got one; the
// spawners' count in *spawners.
bool LatAll(const char* phase, uint64_t per, LatTotals& tot, bool& idle, uint64_t* spawners) {
  const uint64_t n = gCpuCount;
  idle = OthersIdle(rdtsc()) && idle;
  for (uint64_t j = 0; j < n; ++j) OrdStore64(&gLatSpOn[j], 0);
  OrdStore64(&gLatGo, 0);
  OrdStore64(&gLatSpDone, 0);
  OrdStore64(&gLatPer, per);
  uint64_t made = 0, placed = 0, cpus = 0;
  for (; made < n; ++made) SpawnOne(reinterpret_cast<const void*>(&LatSpawner), made);
  for (;;) {
    const uint64_t t0 = rdtsc();
    for (;;) {
      LatPlaced(&placed, &cpus);
      if (placed >= made || rdtsc() - t0 > Ms(kLatStallMs)) break;
      cpu_relax();
    }
    if (cpus >= n || placed < made || made >= n + kLatExtra) break;
    SpawnOne(reinterpret_cast<const void*>(&LatSpawner), made);
    ++made;
  }
  *spawners = made;
  OrdStore64(&gLatGo, 1);
  uint64_t last_done = 0, last_sum = 0, since = rdtsc();
  for (;;) {
    const uint64_t done = OrdLoad64(&gLatSpDone);
    if (done >= made) break;
    const uint64_t sum = LatSpawnedSum(made);
    if (done != last_done || sum != last_sum) {
      last_done = done;
      last_sum = sum;
      since = rdtsc();
    } else if (rdtsc() - since > Ms(kLatStallMs)) {
      Xchg64(&gLatAbort, 1);
      // The spawners stop at the abort; let them end before the sums.
      const uint64_t t1 = rdtsc();
      while (OrdLoad64(&gLatSpDone) < made && rdtsc() - t1 < Ms(kLatStallMs)) LatYield();
      break;
    }
    LatYield();
  }
  LatPhaseEnd(phase, made, tot, false);
  return cpus == n;
}

[[noreturn]] void LatMain() {
  const uint64_t n = gCpuCount;
  bool idle = OthersIdle(rdtsc());
  OrdStore64(&gLatBase, rdtsc());
  const uint64_t t0 = rdtsc();
  LatTotals tot;
  uint64_t planned = 0;
  // a-local: main's queue is empty, so each child stays on main's CPU and
  // runs when main yields.
  for (uint64_t k = 0; k < kLatOne && OrdLoad64(&gLatAbort) == 0; ++k) {
    SpawnTimed(0);
    LatWait(&gLatKidsExited[0].n, OrdLoad64(&gLatSp[0].spawned), true);
  }
  planned += kLatOne;
  LatPhaseEnd("a-local", 1, tot, true);
  if (n >= 2) {
    // a-remote: a spinner keeps main's queue non-empty, so each child is
    // handed to an idle CPU; main spins until it has exited.
    SpawnOne(reinterpret_cast<const void*>(&LatSpinner), 0);
    for (uint64_t k = 0; k < kLatOne && OrdLoad64(&gLatAbort) == 0; ++k) {
      SpawnTimed(0);
      LatWait(&gLatKidsExited[0].n, OrdLoad64(&gLatSp[0].spawned), false);
    }
    OrdStore64(&gLatSpinStop, 1);
    LatWait(&gLatSpinDone, 1, true);
    planned += kLatOne;
    LatPhaseEnd("a-remote", 1, tot, true);
  }
  uint64_t per = kLatPhaseSpawns / n;
  if (per > kLatPerCpu) per = kLatPerCpu;
  if (per == 0) per = 1;
  uint64_t sb = 0, sc = 0;
  bool every = LatAll("b-all", per, tot, idle, &sb);
  every = LatAll("c-again", per, tot, idle, &sc) && every;
  planned += per * (sb + sc);
  const uint64_t t1 = rdtsc();
  DisplayString("threads: selftest7: lat: cpus ");
  DisplayUint64(n);
  DisplayString(", b/c spawns per spawner ");
  DisplayUint64(per);
  DisplayString(", spawners b ");
  DisplayUint64(sb);
  DisplayString(" c ");
  DisplayUint64(sc);
  DisplayString(", ticks per second ");
  DisplayUint64(gTicksPerSecond);
  DisplayString(", ms ");
  DisplayUint64((t1 - t0) / Ms(1));
  DisplayString("\n");
  DisplayString("threads: selftest7: lat: TCB slots held to the end ");
  DisplayUint64(tot.spawned);
  DisplayString(", pages per slot ");
  DisplayUint64(SlotPages());
  DisplayString(", KiB ");
  DisplayUint64(tot.spawned * SlotPages() * 4);
  DisplayString("\n");
#if KRAKEN_SPAWN_LAT == 2
  DisplayString("threads: selftest7: lat: slot_spin: spins ");
  DisplayUint64(SpawnLatSpins());
  DisplayString(", spin ticks ");
  DisplayUint64(kSpawnLatSpinTicks);
  DisplayString(", a-phase alloc_tcb min ");
  DisplayUint64(tot.a_l1a_min);
  DisplayString("\n");
#endif
  Check(idle, "lat: every phase started with the other CPUs in their idle wait");
  Check(every, "lat: b-all and c-again: a spawner on every CPU");
  Check(OrdLoad64(&gLatAbort) == 0 && tot.spawned == planned && tot.refused == 0, "lat: every spawn accepted");
  Check(tot.started == tot.spawned && tot.exited == tot.spawned, "lat: every child started once and exited, none lost");
  Check(tot.l1 == tot.spawned && tot.l2 == tot.spawned, "lat: every spawn and every child timed once");
#if KRAKEN_SPAWN_LAT == 2
  Check(SpawnLatSpins() >= tot.spawned && tot.a_l1a_min != ~uint64_t{0} &&
            tot.a_l1a_min >= kSpawnLatSpinTicks,
        "lat: slot_spin: the spin on every alloc_tcb, each a-phase alloc_tcb at least the spin");
#endif
  DisplayString(gFailures == 0 ? "threads: selftest7 ok\n" : "threads: selftest7 FAILED\n");
  if (gFailures != 0) reinterpret_cast<ExitFn>(const_cast<void*>(Routine(kSccRtExitProcess)))(gFailures);
  // The unit ends when the live count reaches 0: main is the last thread.
  reinterpret_cast<ExitThreadFn>(const_cast<void*>(Routine(kSccRtExitThread)))();
  for (;;) {
  }
}
#endif  // KRAKEN_SPAWN_LAT
#if defined(KRAKEN_SLOT_EXHAUST) && KRAKEN_SLOT_EXHAUST
/* SLOT_EXHAUST=1 (build.sh; THREAD_SELFTEST=7): the slot caches' exhaustion
 * phase in place of the rounds, for qemu_smoke.py --thread-test 7
 * --slot-exhaust. One taker per CPU (placed as LatAll places its spawners)
 * takes unit slots (AllocSlot, unit, called directly: no thread_reserve
 * count, no stack, never run) until its first refusal, all at one go. At
 * each refusal the taker records whether one more slot and its tables were
 * unit room (a refusal with room is early). Taker 0 is the holder: before
 * the go it takes one slot (its cache's refill, outside the phase's counts),
 * then takes no more until every other taker was refused, so those refusals
 * meet a cache that holds slots. Then: the holder held a slot and every
 * taker was refused, none early; the caches held no slot when a refusal read them
 * (the steal before a refusal; SLOT_NEG=no_steal must fail exactly this);
 * and every slot handed out to a cache in the phase was taken or is still
 * cached. */
}  // namespace
#include "page_alloc_x64.h"  // PagesAvailableForUnit
#include "x64_mmu.h"         // BumpPagesForUnit
namespace {
constexpr uint64_t kSlotxStallMs = 20000;
uint64_t gSlotxOn[kMaxCpus];
uint64_t gSlotxGo = 0, gSlotxHolding = 0, gSlotxDone = 0, gSlotxTaken = 0, gSlotxEarly = 0, gSlotxRefused = 0;

[[noreturn]] KRAKEN_SCC_ABI void SlotxTaker(uint64_t holder_if_0) {
  const bool holder = holder_if_0 == 0;
  if (holder && AllocSlot(kHeader | uint64_t{1} << kHeaderLenShift, true) != nullptr) OrdStore64(&gSlotxHolding, 1);
  Xadd64(&gSlotxOn[ThisCpuIndex()], 1);
  while (OrdLoad64(&gSlotxGo) == 0) cpu_relax();
  if (holder) {
    const uint64_t since = rdtsc();
    while (OrdLoad64(&gSlotxDone) + 1 < gCpuCount && rdtsc() - since < Ms(kSlotxStallMs)) cpu_relax();
  }
  uint64_t taken = 0;
  while (AllocSlot(kHeader | uint64_t{1} << kHeaderLenShift, true) != nullptr) ++taken;
  // The refusal: one more slot's pages and a chunk's tables (2 x 3, runtime_x64.cc) must not be unit room
  // (the pool's, and the bump's above its floor: BumpTablesForUnit, x64_mmu.h).
  if (PagesAvailableForUnit(SlotPages() + 6) && BumpPagesForUnit() >= 6) Xadd64(&gSlotxEarly, 1);
  Xadd64(&gSlotxRefused, 1);
  Xadd64(&gSlotxTaken, taken);
  Xadd64(&gSlotxDone, 1);
  reinterpret_cast<ExitThreadFn>(const_cast<void*>(Routine(kSccRtExitThread)))();
  for (;;) {
  }
}

[[noreturn]] void SlotxMain() {
  const uint64_t n = gCpuCount;
  for (uint64_t j = 0; j < n; ++j) OrdStore64(&gSlotxOn[j], 0);
  uint64_t made = 0;
  for (; made < n; ++made) SpawnOne(reinterpret_cast<const void*>(&SlotxTaker), made);
  uint64_t placed = 0, cpus = 0;
  const uint64_t t0 = rdtsc();
  for (;;) {
    placed = cpus = 0;
    for (uint64_t j = 0; j < n; ++j) {
      const uint64_t k = OrdLoad64(&gSlotxOn[j]);
      placed += k;
      cpus += k != 0;
    }
    if ((placed >= made && OrdLoad64(&gSlotxHolding) != 0) || rdtsc() - t0 > Ms(kSlotxStallMs)) break;
    cpu_relax();
  }
  uint64_t r0, s0, f0, c0, h0, handed0;
  SlotCacheCounts(&r0, &s0, &f0, &c0, &h0, &handed0);
  OrdStore64(&gSlotxGo, 1);
  uint64_t last = 0, since = rdtsc();
  while (OrdLoad64(&gSlotxDone) < made) {
    const uint64_t t = OrdLoad64(&gSlotxTaken) + OrdLoad64(&gSlotxDone);
    if (t != last) {
      last = t;
      since = rdtsc();
    } else if (rdtsc() - since > Ms(kSlotxStallMs)) {
      break;
    }
    cpu_relax();
  }
  uint64_t refills, steals, refusals, cached_at_refusal, cached_now, handed;
  SlotCacheCounts(&refills, &steals, &refusals, &cached_at_refusal, &cached_now, &handed);
  const uint64_t taken = OrdLoad64(&gSlotxTaken);
  DisplayString("threads: selftest7: slotx: takers ");
  DisplayUint64(made);
  DisplayString(" on cpus ");
  DisplayUint64(cpus);
  DisplayString(", slots taken ");
  DisplayUint64(taken);
  DisplayString(", refused ");
  DisplayUint64(OrdLoad64(&gSlotxRefused));
  DisplayString(" (early ");
  DisplayUint64(OrdLoad64(&gSlotxEarly));
  DisplayString("), refills ");
  DisplayUint64(refills - r0);
  DisplayString(", steals ");
  DisplayUint64(steals - s0);
  DisplayString(", refusals ");
  DisplayUint64(refusals - f0);
  DisplayString(", cached at a refusal ");
  DisplayUint64(cached_at_refusal);
  DisplayString(", cached now ");
  DisplayUint64(cached_now);
  DisplayString(", handed out ");
  DisplayUint64(handed - handed0);
  DisplayString("\n");
  Check(OrdLoad64(&gSlotxHolding) != 0 && OrdLoad64(&gSlotxDone) == made && OrdLoad64(&gSlotxRefused) == made &&
            OrdLoad64(&gSlotxEarly) == 0,
        "slotx: every taker refused, none with a slot's unit room left");
  Check(cached_at_refusal == 0, "slotx: no cache held a slot when a refusal read them");
  Check(handed - handed0 + h0 == taken + cached_now && taken != 0,
        "slotx: every slot handed out to a cache was taken or is still cached");
  DisplayString(gFailures == 0 ? "threads: selftest7 ok\n" : "threads: selftest7 FAILED\n");
  if (gFailures != 0) reinterpret_cast<ExitFn>(const_cast<void*>(Routine(kSccRtExitProcess)))(gFailures);
  reinterpret_cast<ExitThreadFn>(const_cast<void*>(Routine(kSccRtExitThread)))();
  for (;;) {
  }
}
#endif  // KRAKEN_SLOT_EXHAUST
}  // namespace

KRAKEN_SCC_ABI void ThreadSelfTest7Main(SccTcb*, const SccStartBlock*) {
  const uint64_t self = ThisCpuIndex();
#if defined(KRAKEN_SPAWN_STORM) && KRAKEN_SPAWN_STORM
  StormMain();
#endif
#if defined(KRAKEN_SPAWN_LAT) && KRAKEN_SPAWN_LAT
  LatMain();
#endif
#if defined(KRAKEN_SLOT_EXHAUST) && KRAKEN_SLOT_EXHAUST
  SlotxMain();
#endif
  uint64_t burst_ok = 0, pair_ok = 0, once_ok = 0, ends_ok = 0, idle_ok = 0;
  for (uint64_t r = 0; r < 2 * kRounds && OrdLoad64(&gAbort) == 0; ++r) {
    OrdStore64(&gRound, r);
    ResetRound();
    const uint64_t since = rdtsc();
    idle_ok += OthersIdle(since);
    bool end;
    if (r % 2 == 0) {
      // (a) Burst: main's queue is empty, so child 0 stays here.
      for (uint64_t i = 0; i < kKids; ++i) SpawnKid(i);
      end = EndRound(kKids, since);
      burst_ok += DistinctBut(~uint64_t{0}, ~uint64_t{0});
    } else {
      // (b) Two spawners, each beside a spinner.
      SpawnOne(reinterpret_cast<const void*>(&Spinner), 0);
      SpawnOne(reinterpret_cast<const void*>(&Spawner2), 0);
      end = WaitAtLeast(&gReady, 1, since);
      OrdStore64(&gGo, 1);
      SpawnKid(0);
      SpawnKid(1);
      // The children, two spinners and the second spawner.
      end = EndRound(kKids + 3, since) && end;
      pair_ok += DistinctBut(self, OrdLoad64(&gSpawner2Cpu));
    }
    ends_ok += end;
    once_ok += RanOnce();
  }
  // (c) The hand-over order: a spinner keeps main's queue non-empty, so the
  // taker is placed on another CPU.
  ResetRound();
  SpawnOne(reinterpret_cast<const void*>(&Spinner), 0);
  SpawnOne(reinterpret_cast<const void*>(&OrderTaker), 0);
  bool order_on2 = false;
  uint64_t stranded = 0;
  {
    const uint64_t since = rdtsc();
    while (OrdLoad64(&gOrderCpu) == ~uint64_t{0} && rdtsc() - since < Ms(kBoundMs)) cpu_relax();
    order_on2 = OrdLoad64(&gOrderCpu) != ~uint64_t{0} && OrdLoad64(&gOrderCpu) != self;
    for (uint64_t b = 0; b < kOrderBatches && order_on2; ++b) stranded += !OrderBatch();
    OrdStore64(&gOrderStop, 1);
    OrdStore64(&gSpinStop, 1);
    WaitAtLeast(&gDone, 2, rdtsc());
  }
  DisplayString("threads: selftest7: hand-over order: batches ");
  DisplayUint64(kOrderBatches);
  DisplayString(", takes ");
  DisplayUint64(OrdLoad64(&gOrderTakes));
  DisplayString(", stranded ");
  DisplayUint64(stranded);
  DisplayString("\n");
  Check(gCpuCount >= kKids, "4 CPUs or more in the scheduler");
  Check(idle_ok == 2 * kRounds, "every round started with the other CPUs in their idle wait");
  Check(ends_ok == 2 * kRounds, "every round's threads started, woke and exited within the bound");
  Check(once_ok == 2 * kRounds, "every child ran exactly once");
  Check(burst_ok == kRounds, "burst: one child per CPU, all on distinct CPUs");
  Check(pair_ok == kRounds, "two spawners: no two children on one CPU but the spawners'");
  Check(order_on2 && stranded == 0, "hand-over order: no pushed item left untaken with no wake, taker on another CPU");
  DisplayString(gFailures == 0 ? "threads: selftest7 ok\n" : "threads: selftest7 FAILED\n");
  if (gFailures != 0) reinterpret_cast<ExitFn>(const_cast<void*>(Routine(kSccRtExitProcess)))(gFailures);
  // The unit ends when the live count reaches 0: main is the last thread.
  reinterpret_cast<ExitThreadFn>(const_cast<void*>(Routine(kSccRtExitThread)))();
}
#endif  // KRAKEN_THREAD_SELFTEST == 7
