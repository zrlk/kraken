/*
 * Kraken EFI stub, x86-64: the thread self-tests (THREAD_SELFTEST=2 and 3)
 * and the compute thread (THREAD_COMPUTE=1), build.sh.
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
 * compute thread is runnable only by the compute thread's yield at a
 * routine's return. Then main stops the compute thread and waits for its
 * exit. Lines "threads: selftest3: ...", exit status 0 when all pass.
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
  DisplayString(KRAKEN_THREAD_SELFTEST == 3 ? "threads: selftest3: " : "threads: selftest2: ");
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
  // returns at once: most wakes, not all, need a yield.
  Check(yields >= kWakes / 2, "the handler's wakes reached main through yields at a routine's return");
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

#if KRAKEN_THREAD_COMPUTE
void StartComputeThread() {
  KernelSpawn(reinterpret_cast<const void*>(&Compute), 1);
}
#endif
