/*
 * Kraken EFI stub, x86-64: a raw unit's threads on one CPU (thread_x64.h).
 */
#include "thread_x64.h"

#include "debug.h"
#include "stack_x64.h"    // StackPoolTake, StackPoolRelease, ThreadStackOf
#include "stub.h"         // halt_forever
#include "windows_x64.h"  // kSlotWindowBase, kSlotStride, kTcbPrefix, kColourMask
#include "x64.h"

extern Cpu gCpus[256];                            // stub_x64.cc
extern "C" void RuntimeEnterThread();            // runtime.asm
[[noreturn]] KRAKEN_SCC_ABI void SccRtExitProcess(uint64_t status);  // runtime_x64.cc
extern "C" void ThreadResumeAtCall();            // runtime.asm
#if KRAKEN_THREAD_NEG == 1
extern "C" void ThreadResumeAtCallSkipR12();     // runtime.asm: the negative control
#endif

namespace {

/* scc's object header fields (Scc/Lower/Runtime.lean, allocF), as
   runtime_x64.cc's SccRtAlloc. */
constexpr unsigned kHeaderNShift = 3 + 2 + 3;
constexpr unsigned kHeaderNBits = 14;
constexpr unsigned kHeaderMShift = kHeaderNShift + kHeaderNBits;
constexpr unsigned kHeaderMBits = 14;
constexpr unsigned kHeaderLenShift = kHeaderMShift + kHeaderMBits;

/* This CPU's record (its run queue, wake list and counts). */
Cpu& ThisCpu() { return gCpus[static_cast<uint32_t>(readgsqword(offsetof(Cpu, lapic_id)))]; }

/* The run queue (FIFO), linked through SccTcb::run_next and run_prev. */
void Push(Cpu& c, SccTcb* t) {
  t->run_next = nullptr;
  t->run_prev = c.run_tail;
  if (c.run_tail != nullptr) {
    c.run_tail->run_next = t;
  } else {
    c.run_head = t;
  }
  c.run_tail = t;
}

SccTcb* PopFront(Cpu& c) {
  SccTcb* t = c.run_head;
  if (t == nullptr) return nullptr;
  c.run_head = t->run_next;
  if (c.run_head != nullptr) {
    c.run_head->run_prev = nullptr;
  } else {
    c.run_tail = nullptr;
  }
  t->run_next = t->run_prev = nullptr;
  return t;
}

// All with interrupts masked, on the BSP.
uint64_t gLive = 0;      // threads made runnable (main, spawns) and not exited
uint64_t gReserved = 0;  // scc_rt_thread_reserve's count (atomic)
uint64_t gSpawns = 0, gExits = 0, gBlocks = 0, gSwitches = 0, gIdleWaits = 0, gYields = 0;
uint64_t gWoken = 0;     // threads the wake list made runnable
uint64_t gKernelThreads = 0;  // KernelSpawn's

SccTcb* CurrentTcb() {
  SccTcb* self;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(self));  // SccTcb::self
  return self;
}

/* Interrupts masked for a scope, then put back as they were. */
struct IrqOff {
  IrqOff() { __asm__ volatile("pushfq; popq %0; cli" : "=r"(rflags)::"memory"); }
  ~IrqOff() {
    if (rflags & 0x200) __asm__ volatile("sti" ::: "memory");
  }
  uint64_t rflags;
};

/* The thread's MXCSR and x87 control word into its XSAVE area's legacy
   part (offsets 24 and 0), where ThreadResumeAtCall loads them from. */
void SaveControl(SccTcb* t) {
  __asm__ volatile("stmxcsr %0\n  fnstcw %1"
                   : "=m"(*reinterpret_cast<uint32_t*>(t->xsave + kXsaveMxcsrOffset)),
                     "=m"(*reinterpret_cast<uint16_t*>(t->xsave))
                   :
                   : "memory");
}

/* Drains this CPU's wake list (interrupts masked): takes it whole and
   clears the reschedule flag, then, oldest push first, each thread's
   wake_pending is cleared and, if it is still blocked and its permit set,
   it joins the run queue. A thread found not blocked, or with no permit, is
   dropped: an unpark that comes later pushes it again, since wake_pending
   is cleared before the permit is read and unpark sets the permit before
   it tries wake_pending. */
void DrainWakes(Cpu& c) {
  __atomic_store_n(&c.resched, 0, __ATOMIC_RELAXED);
  SccTcb* t = __atomic_exchange_n(&c.wake_head, nullptr, __ATOMIC_ACQ_REL);
  SccTcb* fifo = nullptr;  // reversed: oldest first
  while (t != nullptr) {
    SccTcb* next = t->wake_next;
    t->wake_next = fifo;
    fifo = t;
    t = next;
  }
  for (t = fifo; t != nullptr;) {
    SccTcb* next = t->wake_next;
    t->wake_next = nullptr;
    __atomic_exchange_n(&t->wake_pending, 0, __ATOMIC_SEQ_CST);
    if (t->state == kThreadBlocked && __atomic_load_n(&t->permit, __ATOMIC_SEQ_CST) != 0) {
      t->state = kThreadRunnable;
      ++gWoken;
      Push(c, t);
    }
    t = next;
  }
}

/* Runs t (interrupts masked; t is runnable, on no list, not the thread
   whose routine is running): its FS base, and either its routine's return
   (kSavedAtCall: it blocked in park, so it takes its permit, the rest of
   park's work) or its first instruction (kSavedFull). Never returns: the
   kernel stack's frames are dropped. */
[[noreturn]] void Resume(Cpu& c, SccTcb* t) {
  ++gSwitches;
  wrmsr(kFsBaseMSR, reinterpret_cast<uint64_t>(t));
  c.current = t;
  // Others still runnable: t yields to them at its next routine return
  // (round robin at routine returns until preemption comes).
  if (c.run_head != nullptr) __atomic_store_n(&c.resched, 1, __ATOMIC_RELAXED);
  t->state = kThreadRunning;
  SavedContext how = t->saved;
  t->saved = kSavedNone;
  if (how == kSavedAtCall || how == kSavedAtYield) {
    // A thread that blocked in park takes its permit now, the rest of
    // park's work; a yield at a routine's return takes nothing.
    if (how == kSavedAtCall) __atomic_exchange_n(&t->permit, 0, __ATOMIC_ACQUIRE);
#if KRAKEN_THREAD_NEG == 1
    ThreadResumeAtCallSkipR12();
#else
    ThreadResumeAtCall();
#endif
  } else if (how == kSavedFull) {
    t->rflags = 0x202;
    RuntimeEnterThread();
  }
  PANIC("Resume: a runnable thread with no saved context");
  halt_forever();
}

/* Runs another thread (interrupts masked; self is blocked or exited, on no
   list): the run queue's first, after the wake list is drained, or, with
   none, waits for an interrupt (the idle loop) and looks again. Returns
   only if self is the one to run (it blocked and was woken while no other
   thread ran: its kernel frames are intact). */
void Schedule(Cpu& c, SccTcb* self) {
  bool waited = false;
  for (;;) {
    DrainWakes(c);
    SccTcb* next = PopFront(c);
    if (next == self) {
      self->state = kThreadRunning;
      self->saved = kSavedNone;
      return;
    }
    if (next != nullptr) Resume(c, next);
    // A wake that found nothing to run: an interrupt whose handler
    // unparked no blocked thread.
    if (waited) ++c.park_spurious;
    waited = true;
    ++gIdleWaits;
    __asm__ volatile("sti; hlt; cli" ::: "memory");
  }
}

}  // namespace

void ThreadsAddMain(SccTcb* t) {
  gLive = 1;
  ThisCpu().current = t;
}

/* The yield at a routine's return (the slot entries, runtime_x64.h, when
   the reschedule flag is set): on the kernel stack, the routine done and
   its results in the TCB. Drains the wake list; if a thread is runnable,
   this one goes to the back of the run queue, left at its call
   (kSavedAtYield), and the first runs; else it returns and the routine's
   caller goes on. */
extern "C" void ThreadYieldAtReturn() {
  IrqOff off;
  Cpu& c = ThisCpu();
  DrainWakes(c);
  if (c.run_head == nullptr) return;
  SccTcb* self = CurrentTcb();
  ++gYields;
  SaveControl(self);
  self->state = kThreadRunnable;
  self->saved = kSavedAtYield;
  Push(c, self);
  Resume(c, PopFront(c));
}

uint64_t ThreadYields() { return gYields; }

SccTcb* KernelSpawn(const void* entry, uint64_t arg) {
  // The header of a TCB object for a thread with one scalar argument word.
  SccTcb* t = AllocSlot(3 | (kSccTcbFieldBytes / 8 + 1) << kHeaderNShift | uint64_t{1} << kHeaderLenShift,
                        false);
  uint64_t base = StackPoolTake(kSccStackBytes);
  if (base == 0) PANIC("KernelSpawn: no stack");
  t->stack_limit = base + kSccTcbHeadroom;
  t->stack_base = base;
  t->stack_top = base + kSccStackBytes;
  InitXsave(t->xsave, XsaveAreaBytes());
  *ThreadStackOf(t) = {};
  for (uint64_t& r : t->gpr) r = 0;
  t->gprs.rdi = arg;
  t->gprs.rsp = t->stack_top - 8;
  *reinterpret_cast<uint64_t*>(t->stack_top - 8) = 0;
  t->rip = reinterpret_cast<uint64_t>(entry);
  t->saved = kSavedFull;
  IrqOff off;
  ++gLive;
  ++gKernelThreads;
  t->state = kThreadRunnable;
  Push(ThisCpu(), t);
  return t;
}

/* scc_rt_alloc_tcb(h, k) (slot 1): a slot (AllocSlot, a unit request: its
   pages all checked for first, C-3) holding one object of header h
   (allocF's layout: m trace words below the header at tcb - 8, then n
   scalar words, the TCB's first). No slot or too few pages outside the
   reserve is scc's `threads` abort. Returns the ThreadId: the TCB with the
   caller's good colour (runtime_x64.cc, GoodColourOf). */
KRAKEN_SCC_ABI uint64_t SccRtAllocTcb(uint64_t h, uint64_t k) {
  uint64_t ret = UnitReturnAddress();
  uint64_t n = (h >> kHeaderNShift) & ((uint64_t{1} << kHeaderNBits) - 1);
  uint64_t m = (h >> kHeaderMShift) & ((uint64_t{1} << kHeaderMBits) - 1);
  if (k != 1) UnitFault(kSccRtAllocTcb, ret, "a TCB is one object (k = 1)");
  if (8 * n > offsetof(SccTcb, kernel_reserved) || 8 * (m + 1) > kTcbPrefix ||
      (h >> kHeaderLenShift) != 0) {
    UnitFault(kSccRtAllocTcb, ret, "the TCB object does not fit its slot");
  }
  SccTcb* t = AllocSlot(h | k << kHeaderLenShift, true);
  if (t == nullptr) UnitAbort(kAbortThreads, ret);  // C-2: the reserve is not the unit's
  uint64_t mask = CurrentTcb()->bad_mask;
  t->bad_mask = mask;
  return ThreadIdOf(t, mask);
}

/* scc_rt_thread_reserve() (slot 11), with Linux's semantics until
   thread_max: counts a spawn; past scc's maxThreads, the `threads` abort. */
KRAKEN_SCC_ABI uint64_t SccRtThreadReserve() {
  uint64_t i = __atomic_add_fetch(&gReserved, 1, __ATOMIC_RELAXED);
  if (i > kSccMaxThreads) UnitAbort(kAbortThreads, UnitReturnAddress());
  return i;
}

/* scc_rt_thread_init(tcb) (slot 12): as scc's threadInitF, a stack of class
   0 from the pool (none left: scc's stack abort) and self, limit, permit,
   exited, base and top; also its XSAVE area and stack state. Returns top. */
KRAKEN_SCC_ABI uint64_t SccRtThreadInit(uint64_t tcb) {
  uint64_t ret = UnitReturnAddress();
  uint64_t a = tcb & ~kColourMask;
  auto* t = reinterpret_cast<SccTcb*>(a);
  if (!IsSlotTcb(a) || t->state != kThreadAllocated) {
    UnitFault(kSccRtThreadInit, ret, "not a fresh TCB");
  }
  uint64_t base = StackPoolTake(kSccStackBytes);
  if (base == 0) UnitAbort(kAbortStack, ret);
  t->self = a;
  t->stack_limit = base + kSccTcbHeadroom;
  t->permit = 0;
  t->exited = 0;
  t->stack_base = base;
  t->stack_top = base + kSccStackBytes;
  t->kabi = nullptr;
  InitXsave(t->xsave, XsaveAreaBytes());
  *ThreadStackOf(t) = {};
  t->state = kThreadInit;
  return t->stack_top;
}

/* scc_rt_spawn(tcb, top, entry, arg, w1 .. w5) (slot 13; Scc/Lower/Raw.lean,
   spawnCall): six arguments in registers (System V), w3, w4 and w5 on the
   unit's stack, above the return address at the rsp the slot entry saved.
   The child starts at entry as a call would enter it (rsp = top - 8, at a
   return address word of 0; rbp 0, the end of the frame chain) with rdi =
   arg and rsi, rdx, rcx, r8, r9 = w1 .. w5, its parent's MXCSR and bad
   mask, when it first runs. Returns the child's slot index (> 0: slot 0 is
   main's); -1, which takes scc's `threads` branch, when tcb is not an
   initialised TCB or top is not its stack top. */
KRAKEN_SCC_ABI int64_t SccRtSpawn(uint64_t tcb, uint64_t top, uint64_t entry, uint64_t arg,
                                  uint64_t w1, uint64_t w2) {
  uint64_t a = tcb & ~kColourMask;
  auto* t = reinterpret_cast<SccTcb*>(a);
  if (!IsSlotTcb(a) || t->state != kThreadInit || top != t->stack_top) return -1;
  SccTcb* self = CurrentTcb();
  // The stack words; one past the caller's stack (fewer than nine
  // arguments, at the very top) is read as 0.
  uint64_t usp = self->gprs.rsp, w[3];
  for (uint64_t i = 0; i < 3; ++i) {
    uint64_t at = usp + 8 * (i + 1);
    w[i] = at >= self->stack_base && at + 8 <= self->stack_top
               ? *reinterpret_cast<const uint64_t*>(at)
               : 0;
  }
  for (uint64_t& r : t->gpr) r = 0;
  t->gprs.rdi = arg;
  t->gprs.rsi = w1;
  t->gprs.rdx = w2;
  t->gprs.rcx = w[0];
  t->gprs.r8 = w[1];
  t->gprs.r9 = w[2];
  t->gprs.rsp = top - 8;
  *reinterpret_cast<uint64_t*>(top - 8) = 0;
  t->rip = entry;
  t->bad_mask = self->bad_mask;  // the spawning thread's: the child starts in its phase
  __asm__ volatile("stmxcsr %0" : "=m"(*reinterpret_cast<uint32_t*>(t->xsave + kXsaveMxcsrOffset)));
  t->saved = kSavedFull;
  IrqOff off;
  ++gLive;
  ++gSpawns;
  t->state = kThreadRunnable;
  Push(ThisCpu(), t);
  // The caller yields to it at its next routine return.
  __atomic_store_n(&ThisCpu().resched, 1, __ATOMIC_RELAXED);
  return static_cast<int64_t>((a - kSlotWindowBase) / kSlotStride);
}

/* scc_rt_park() (slot 3): takes the permit if it is set (exchange with 0,
   acquire, as scc's parkF) and returns; else the thread blocks at its call
   (thread_x64.h) and others run until an unpark sets its permit; then it
   takes the permit. The test and the block run with interrupts masked, and
   the idle wait is `sti; hlt` (STI holds off interrupts until after the
   instruction that follows it, SDM Vol. 2B STI), so an unpark made by an
   interrupt handler in between is not lost: it ends the HLT. Park calls
   and spurious wakes (a wake that found no thread to run) are counted. */
KRAKEN_SCC_ABI void SccRtPark() {
  SccTcb* self = CurrentTcb();
  IrqOff off;
  Cpu& c = ThisCpu();
  ++c.park_calls;
  if (__atomic_exchange_n(&self->permit, 0, __ATOMIC_ACQUIRE) == 1) return;
  SaveControl(self);
  self->gprs.rax = self->gprs.rdx = self->gprs.rcx = 0;  // park returns nothing
  self->saved = kSavedAtCall;
  __atomic_store_n(&self->state, kThreadBlocked, __ATOMIC_SEQ_CST);
  // The permit again, after the state (both sequentially consistent):
  // either this sees an unpark's permit, or that unpark sees the thread
  // blocked and pushes it (ThreadUnparkTcb). On one CPU with interrupts
  // masked nothing comes in between; across CPUs (T3) this is the
  // handshake.
  if (__atomic_exchange_n(&self->permit, 0, __ATOMIC_SEQ_CST) == 1) {
    self->state = kThreadRunning;
    self->saved = kSavedNone;
    return;
  }
  ++gBlocks;
  Schedule(c, self);  // returns only if self runs on, its frames intact
  // Park's second take: the permit the wake found (Resume takes it on the
  // other path, where this thread was switched away).
  __atomic_exchange_n(&self->permit, 0, __ATOMIC_ACQUIRE);
}

/* scc_rt_exit_thread() (slot 6; the unit stored exited = 1 already): the
   thread's stack goes back to the pool (this runs on the kernel stack), and
   another thread runs; its slot stays (TCBs are not reclaimed). The last
   live thread's exit ends the process with status 0, as on Linux. A stack
   that moved to its tier-2 reservation is not given back yet. */
[[noreturn]] KRAKEN_SCC_ABI void SccRtExitThread() {
  SccTcb* self = CurrentTcb();
  __asm__ volatile("cli" ::: "memory");
  ++gExits;
  if (gLive == 1) SccRtExitProcess(0);  // the last thread: its stack stays
  self->state = kThreadExited;
  if (ThreadStackOf(self)->reserve_lo == 0 &&
      !StackPoolRelease(self->stack_base, self->stack_top - self->stack_base)) {
    PANIC("scc_rt_exit_thread: the thread's stack is not a pool range");
  }
  --gLive;
  Schedule(ThisCpu(), self);
  PANIC("an exited thread ran again");
  halt_forever();
}

void ThreadReport() {
  if (gSpawns == 0 && gKernelThreads == 0) return;
  DisplayString("threads: spawns ");
  DisplayUint64(gSpawns);
  DisplayString(", kernel threads ");
  DisplayUint64(gKernelThreads);
  DisplayString(", exits ");
  DisplayUint64(gExits);
  DisplayString(", blocks ");
  DisplayUint64(gBlocks);
  DisplayString(", switches ");
  DisplayUint64(gSwitches);
  DisplayString(", idle waits ");
  DisplayUint64(gIdleWaits);
  DisplayString(", wakes pushed ");
  DisplayUint64(readgsqword(offsetof(Cpu, wake_pushes)));
  DisplayString(", woken ");
  DisplayUint64(gWoken);
  DisplayString(", yields ");
  DisplayUint64(gYields);
  DisplayString("\n");
}
