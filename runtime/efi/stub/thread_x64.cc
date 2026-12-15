/*
 * Kraken EFI stub, x86-64: a raw unit's threads on one CPU (thread_x64.h).
 */
#include "thread_x64.h"

#include "debug.h"
#include "page_alloc_x64.h"  // PageAlloc: the save-area pool's pages
#include "stack_x64.h"    // StackPoolTake, ReleaseThreadStack, ThreadStackOf
#include "timer_queue_x64.h"  // TimerQueueLink, TimerQueueUnlink, TimerQueuePopExpired
#include "stub.h"         // halt_forever
#include "windows_x64.h"  // kSlotWindowBase, kSlotStride, kTcbPrefix, kColourMask
#include "x64.h"
#include "ord_x64.h"  // SpinAcquire32, SpinRelease32: the defer lock

extern Cpu gCpus[kMaxCpus];                       // stub_x64.cc
extern "C" void RuntimeEnterThread();            // runtime.asm
[[noreturn]] KRAKEN_SCC_ABI void SccRtExitProcess(uint64_t status);  // runtime_x64.cc
extern "C" void ThreadResumeAtCall();            // runtime.asm
extern uint64_t gTicksPerSecond;                 // stub_x64.cc: the TSC's rate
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
Cpu& ThisCpu() { return gCpus[ThisCpuIndex()]; }

// The TCB whose run-queue words are n (null for null).
SccTcb* TcbOf(RqNode* n) {
  return n != nullptr ? reinterpret_cast<SccTcb*>(reinterpret_cast<uint8_t*>(n) - offsetof(SccTcb, rq))
                      : nullptr;
}

// All with interrupts masked, on the BSP.
uint64_t gLive = 0;      // threads made runnable (main, spawns) and not exited
uint64_t gReserved = 0;  // scc_rt_thread_reserve's count (atomic)
uint64_t gSpawns = 0, gExits = 0, gBlocks = 0, gSwitches = 0, gIdleWaits = 0, gYields = 0;
uint64_t gWoken = 0;     // threads the wake list made runnable
uint64_t gKernelThreads = 0;  // KernelSpawn's

/* Preemption (thread_x64.h): a slice of kSliceUs; a preemption that is due
   at a point where it may not happen (kernel code on the thread's stack)
   is tried again kRetryUs later. */
constexpr uint64_t kSliceUs = 1000;
constexpr uint64_t kRetryUs = 20;
uint64_t SliceTicks() { return gTicksPerSecond / (1000000 / kSliceUs); }
uint64_t RetryTicks() { return gTicksPerSecond / (1000000 / kRetryUs); }
uint64_t UsTicks(uint64_t us) { return gTicksPerSecond / 1000000 * us; }

/* EEVDF's parameters (thread_x64.h, "Scheduling"): an
   ordinary thread has weight kRqW0 and a request of one slice (kSliceUs);
   a driver (ThreadMarkDriver) eight times the weight and a 100 us request.
   E-2's bound on a lag at a leave: 50 slices. Theorem 1 bounds a lag by
   max(r_max, q), q the longest quantum, and a quantum ends only when the
   timer's interrupt comes: a late one (QEMU TCG's LAPIC timer, at times
   several ms late) lengthens it. The guard is for lags no late timer
   explains; the self-test checks Theorem 1 itself against the measured q
   (RqQueue::max_quantum). */
constexpr uint64_t kDriverWeight = 8 * kRqW0;
constexpr uint64_t kDriverRequestUs = 100;
constexpr uint64_t kLagBoundUs = 50 * kSliceUs;

// An ordinary thread's parameters, for one that has never joined.
void RqDefaults(SccTcb* t) {
  if (t->rq.weight == 0) RqNodeInit(&t->rq, kRqW0, SliceTicks());
}

// t, runnable, joins this CPU's queue: at zero lag, or, delayed, with its
// lag; the running thread is charged first (RqWake).
void Enqueue(Cpu& c, SccTcb* t) {
  RqDefaults(t);
  RqWake(&c.rq, &t->rq, rdtsc());
}

// Whether the queue holds threads beside the running one.
bool Others(const Cpu& c) { return c.rq.root != nullptr; }

// The queue's pick, taken off it and made the running node; null if none.
SccTcb* PickNext(Cpu& c KRAKEN_DOM_PICK_PARAMS) { KRAKEN_DOM_PICK(c) return TcbOf(RqPickNext(&c.rq, rdtsc())); }

#if !defined(KRAKEN_PARK_BOUND_US)
#error "build with runtime/efi/build.sh: it says whether parks are bounded (PARK_BOUND_US)"
#endif
// Bounded parks (thread_x64.h): W in microseconds; 0, none.
constexpr uint64_t kParkBoundUs = KRAKEN_PARK_BOUND_US;
uint64_t BoundTicks() { return gTicksPerSecond / 1000000 * kParkBoundUs; }
// A parked thread's bound-list words (SccTcb::kernel_spare).
enum BoundWord { kBoundNext, kBoundPrev, kBoundDeadline, kBoundFlags };
constexpr uint64_t kBoundListed = 1;   // on its CPU's bound list
constexpr uint64_t kBoundExpired = 2;  // its bound ended a park not yet returned
SccTcb*& BoundLink(SccTcb* t, BoundWord w) { return *reinterpret_cast<SccTcb**>(&t->kernel_spare[w]); }
uint64_t& BoundFlags(SccTcb* t) { return t->kernel_spare[kBoundFlags]; }

static_assert(offsetof(Cpu, slice_end) == 136 && offsetof(Cpu, timer_armed) == 144 &&
                  offsetof(Cpu, preempt_pending) == 152 && offsetof(Cpu, preempt_area) == 160,
              "entry.asm, runtime.asm and stub_x64.cc (ThreadWakeKick) use these %gs offsets");

/* The save-area pool (thread_x64.h, "Preemption"): this CPU's free areas,
   each XsaveAreaBytes() rounded up to 64 bytes long and 64-byte aligned,
   with the free list's link in the word 8 bytes below it (inside the 64
   bytes before each area that are kept for it), so that the area itself,
   the XSAVE image, is never written by the list. Carved from zeroed pages:
   the header of every area starts zero, and XSAVE (standard form) writes
   only its XSTATE_BV, so XRSTOR never finds the reserved bytes set. All
   with interrupts masked on this CPU. */
constexpr uint64_t kSaveLinkBytes = 64;
uint8_t*& SaveLink(uint8_t* area) { return *reinterpret_cast<uint8_t**>(area - 8); }

void SaveAreaGive(Cpu& c, uint8_t* area) {
  SaveLink(area) = c.save_free;
  c.save_free = area;
}

uint8_t* SaveAreaTake(Cpu& c) {
  uint8_t* area = c.save_free;
  if (area != nullptr) c.save_free = SaveLink(area);
  return area;
}

/* At least one free area, made from a page if none (scheduler context:
   never in an interrupt, so PageAlloc's lock is never held by what this
   interrupted). Every preemption takes one and is followed by a Resume,
   which calls this, so a preemption always finds one. */
void SaveAreaReserve(Cpu& c) {
  if (c.save_free != nullptr) return;
  uint64_t stride = kSaveLinkBytes + ((XsaveAreaBytes() + 63) & ~uint64_t{63});
  if (stride > 4096) PANIC("a save area does not fit a page");
  uint64_t page = PageAlloc();
  for (uint64_t off = 0; off + stride <= 4096; off += stride) {
    SaveAreaGive(c, reinterpret_cast<uint8_t*>(page + off + kSaveLinkBytes));
    ++c.save_areas;
  }
}

/* The deadline queue (thread_x64.h): a sorted singly linked list. Its
   users are few (the slice, its retry, a test's entries; later the timer
   line's and the bounded parks', which come in deadline order), so a walk
   is short. With interrupts masked on this CPU. */
void TimerRearm(Cpu& c) {
  if (c.dl_head != nullptr) {
    ThreadTimerArm(c.dl_head->deadline);
  } else {
    ThreadTimerDisarm();
  }
}

// The list operations are timer_queue_x64.h's. An entry belongs to the
// queue it is in (queued holds that queue's head): an unlink or link on a
// CPU whose queue does not hold it stops the system instead of corrupting
// the owner's list (a migration across CPUs must hand an entry over explicitly).
void TimerLink(Cpu& c, TimerEntry* e, uint64_t deadline) {
  if (!TimerQueueLink(&c.dl_head, e, deadline)) PANIC("TimerLink: the entry is still queued");
}

void TimerUnlink(Cpu& c, TimerEntry* e) {
  if (!TimerQueueUnlink(&c.dl_head, e)) PANIC("TimerUnlink: the entry is in another CPU's queue");
}

void BoundExpire(TimerEntry*);

/* Bounded parks (thread_x64.h), with interrupts masked on this CPU. The
   entry follows the list's head: armed for its deadline, or out of the
   queue when the list is empty. The caller re-arms the timer. */
void BoundFollowHead(Cpu& c) {
  TimerUnlink(c, &c.bound_entry);
  c.bound_entry.fire = &BoundExpire;
  if (c.bound_head != nullptr) TimerLink(c, &c.bound_entry, c.bound_head->kernel_spare[kBoundDeadline]);
}

// t, which has just blocked in park, joins the list's tail.
void BoundAppend(Cpu& c, SccTcb* t) {
  t->kernel_spare[kBoundDeadline] = rdtsc() + BoundTicks();
  BoundLink(t, kBoundNext) = nullptr;
  BoundLink(t, kBoundPrev) = c.bound_tail;
  if (c.bound_tail != nullptr) {
    BoundLink(c.bound_tail, kBoundNext) = t;
  } else {
    c.bound_head = t;
  }
  c.bound_tail = t;
  BoundFlags(t) |= kBoundListed;
  if (c.bound_head == t) BoundFollowHead(c);
}

// t leaves the list, if it is on it.
void BoundRemove(Cpu& c, SccTcb* t) {
  if ((BoundFlags(t) & kBoundListed) == 0) return;
  SccTcb* next = BoundLink(t, kBoundNext);
  SccTcb* prev = BoundLink(t, kBoundPrev);
  (prev != nullptr ? BoundLink(prev, kBoundNext) : c.bound_head) = next;
  (next != nullptr ? BoundLink(next, kBoundPrev) : c.bound_tail) = prev;
  BoundLink(t, kBoundNext) = BoundLink(t, kBoundPrev) = nullptr;
  BoundFlags(t) &= ~kBoundListed;
  if (prev == nullptr) BoundFollowHead(c);
}

/* The bound entry's expiry (ThreadTimerExpire, in the timer interrupt):
   every thread whose deadline has passed leaves the list; one still
   blocked gets kBoundExpired and is pushed on the wake list as
   ThreadUnparkTcb pushes it (once: wake_pending), but with no permit. The
   entry then follows the new head, whose deadline is still ahead. */
void BoundExpire(TimerEntry*) {
  Cpu& c = ThisCpu();
  uint64_t now = rdtsc();
  while (c.bound_head != nullptr && c.bound_head->kernel_spare[kBoundDeadline] <= now) {
    SccTcb* t = c.bound_head;
    BoundRemove(c, t);
    if (t->state != kThreadBlocked) continue; KRAKEN_DOM_BOUND_REAP(c, t)
    BoundFlags(t) |= kBoundExpired;
    uint64_t idle = 0;
    if (!__atomic_compare_exchange_n(&t->wake_pending, &idle, 1, false, __ATOMIC_SEQ_CST,
                                     __ATOMIC_RELAXED)) {
      continue;  // on the wake list already
    }
    SccTcb* head = __atomic_load_n(&c.wake_head, __ATOMIC_RELAXED);
    do {
      t->wake_next = head;
    } while (!__atomic_compare_exchange_n(&c.wake_head, &head, t, false, __ATOMIC_ACQ_REL,
                                          __ATOMIC_RELAXED));
    ++c.wake_pushes;
    __atomic_store_n(&c.resched, 1, __ATOMIC_RELAXED);
  }
  BoundFollowHead(c);
}

/* Park's take of the permit (exchange with 0, acquire), for a thread that
   blocked in park and runs again: a return its bound ended with no permit
   is counted. Clears kBoundExpired. */
void ParkTake(Cpu& c, SccTcb* t) {
  uint64_t got = __atomic_exchange_n(&t->permit, 0, __ATOMIC_ACQUIRE);
  if ((BoundFlags(t) & kBoundExpired) == 0) return;
  BoundFlags(t) &= ~kBoundExpired;
  if (got == 0) ++c.bound_returns;
}

/* The running thread's slice: when another thread is queued, it ends when
   the thread's request does (RqTicksLeft; at least kRetryUs away), an
   entry of the deadline queue; else no slice. Either
   way a pending retry (ThreadPreemptCheck) is for the thread before, and
   goes. The timer is armed for the queue's head, or disarmed (tickless). */
void StartSlice(Cpu& c) {
  uint64_t left = RqTicksLeft(&c.rq);
  c.slice_end = rdtsc() + (left > RetryTicks() ? left : RetryTicks());
  if (c.slice_end == 0) c.slice_end = 1;
  TimerUnlink(c, &c.retry_entry);
  TimerUnlink(c, &c.slice_entry);
  TimerLink(c, &c.slice_entry, c.slice_end);
  TimerRearm(c);
}

void StopSlice(Cpu& c) {
  c.slice_end = 0;
  TimerUnlink(c, &c.retry_entry);
  TimerUnlink(c, &c.slice_entry);
  TimerRearm(c);
}

// The slice as the queue now asks: StartSlice with others queued, else StopSlice.
void ArmSlice(Cpu& c) {
  if (Others(c)) {
    StartSlice(c);
  } else {
    StopSlice(c);
  }
}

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

/* The thread's MXCSR and x87 control word into its TCB, where
   ThreadResumeAtCall loads them from. */
void SaveControl(SccTcb* t) {
  __asm__ volatile("stmxcsr %0\n  fnstcw %1" : "=m"(t->mxcsr), "=m"(t->fcw) : : "memory");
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
    __atomic_exchange_n(&t->wake_pending, 0, __ATOMIC_SEQ_CST); KRAKEN_DOM_WAKE_REAP(c, t, next)
    if (t->state == kThreadBlocked && (__atomic_load_n(&t->permit, __ATOMIC_SEQ_CST) != 0 ||
                                       (BoundFlags(t) & kBoundExpired) != 0)) {
      t->state = kThreadRunnable;
      ++gWoken;
      BoundRemove(c, t);
      Enqueue(c, t);
    }
    t = next;
  }
}

/* Runs t (interrupts masked; t is runnable, on no list, not the thread
   whose routine is running): its FS base, and either its routine's return
   (kSavedAtCall: it blocked in park, so it takes its permit, the rest of
   park's work), its first instruction (kSavedFull) or the instruction it
   was preempted at (kSavedPreempted: its save area goes back to the pool
   first; RuntimeEnterThread restores from it before anything can take it).
   Never returns: the kernel stack's frames are dropped. */
[[noreturn]] void Resume(Cpu& c, SccTcb* t) { KRAKEN_DOM_DISPATCH(c, t)
  ++gSwitches; KRAKEN_DRIVE_IDLE(c, "Resume"); KRAKEN_SMP_SWITCH_CHECK(c)
  wrmsr(kFsBaseMSR, reinterpret_cast<uint64_t>(t));
  c.current = t;
  SaveAreaReserve(c);
  // Others queued: t's next routine return asks the queue whether to yield
  // (ThreadYieldAtReturn), and so does its request's end (the slice).
  if (Others(c)) __atomic_store_n(&c.resched, 1, __ATOMIC_RELAXED);
  ArmSlice(c);
  t->state = kThreadRunning;
  SavedContext how = t->saved; KRAKEN_DRIVE_DISPATCH(c, t, how);
  t->saved = kSavedNone;
  if (how == kSavedAtCall || how == kSavedAtYield) {
    // A thread that blocked in park takes its permit now, the rest of
    // park's work; a yield at a routine's return takes nothing.
    if (how == kSavedAtCall) ParkTake(c, t);
#if KRAKEN_THREAD_NEG == 1
    ThreadResumeAtCallSkipR12();
#else
    ThreadResumeAtCall();
#endif
  } else if (how == kSavedFull) {
    t->rflags = 0x202;
    RuntimeEnterThread();
  } else if (how == kSavedPreempted) {
    SaveAreaGive(c, const_cast<uint8_t*>(t->xstate));
    --c.save_held; KRAKEN_DRIVE_RESUME_MID(c, t);
    RuntimeEnterThread();
  }
  PANIC("Resume: a runnable thread with no saved context");
  halt_forever();
}

/* Runs another thread (interrupts masked; self, running until now, is
   blocked or exited): self leaves the queue (at once, or delayed with its
   negative lag, E-1), then the queue's pick runs, after the wake list is
   drained, or, with none, the CPU waits for an interrupt (the idle loop)
   and looks again. Returns only if self is the one to run (it blocked and
   was woken while no other thread ran: its kernel frames are intact). */
void Schedule(Cpu& c, SccTcb* self) { KRAKEN_DRIVE_SWITCH_OUT(c);
  RqCharge(&c.rq, rdtsc());
  KRAKEN_DOM_LEAVE_CURR(c, self);
  bool waited = false;
  for (;;) {
    DrainWakes(c); KRAKEN_DOM_CAPPED_DECL
    SccTcb* next = PickNext(c KRAKEN_DOM_SCHED_PICK_ARGS);
    if (next == self) { KRAKEN_DOM_DISPATCH(c, self)
      self->state = kThreadRunning;
      self->saved = kSavedNone;
      ArmSlice(c);
      return;
    }
    if (next != nullptr) Resume(c, next); KRAKEN_DOM_IDLE(c)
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
  IrqOff off;
  Cpu& c = ThisCpu();
  c.current = t;
  SaveAreaReserve(c);
  RqInit(&c.rq, UsTicks(kLagBoundUs));
  RqDefaults(t);
  RqStartCurr(&c.rq, &t->rq, rdtsc()); KRAKEN_DOM_RUNNING(c, t)
}

void ThreadsStart() {
  IrqOff off;
  Cpu& c = ThisCpu();
  if (Others(c)) {
    __atomic_store_n(&c.resched, 1, __ATOMIC_RELAXED);
    StartSlice(c);
  }
}

void TimerInsert(TimerEntry* e, uint64_t deadline) {
  IrqOff off;
  Cpu& c = ThisCpu();
  TimerUnlink(c, e);
  TimerLink(c, e, deadline);
  TimerRearm(c);
}

void TimerRemove(TimerEntry* e) {
  IrqOff off;
  Cpu& c = ThisCpu();
  TimerUnlink(c, e);
  TimerRearm(c);
}

uint64_t TimerQueued() {
  IrqOff off;
  uint64_t n = 0;
  for (TimerEntry* e = ThisCpu().dl_head; e != nullptr; e = e->next) ++n;
  return n;
}

/* The timer interrupt (stub_x64.cc, InterruptStub, vector 32; interrupts
   masked): every entry whose deadline has passed leaves the queue, in
   order, and its fire runs; then the timer is armed for the new head. An
   interrupt that finds nothing expired (the LAPIC one-shot's count clamped
   at 2^32 - 1 fires early, or a wake kick) only re-arms: it is never taken
   for a deadline. A fire must not queue an entry that has already
   expired. */
void ThreadTimerExpire() {
  Cpu& c = ThisCpu();
  uint64_t now = rdtsc();
  while (TimerEntry* e = TimerQueuePopExpired(&c.dl_head, now)) {
    ++c.dl_fired;
    if (e->fire != nullptr) e->fire(e);
  }
  TimerRearm(c);
}

/* The decision at an interrupt's end (entry.asm, isr_standard_stub; IST 1,
   interrupts masked; frame: the CPU's frame, rip first). The queue decides:
   the woken threads join it, the running thread is charged (a request used
   up starts a new one, and the slice follows it), and a preemption is due
   when a pick would run another thread. It happens only in thread code: rsp on the running
   thread's stack and, unless the thread's code is the kernel's
   (SccTcb::kernel_code), rip outside the kernel's image (no routine is
   preempted, not even one that runs on the thread's stack: slot 4's and
   the leaf entries). Elsewhere: inside a routine on the kernel stack, the
   reschedule flag makes its return yield; kernel code on the thread's
   stack is short, and the timer tries again kRetryUs later. */
extern "C" void ThreadPreemptCheck(const uint64_t* frame KRAKEN_DRIVE_RBP_PARAM) {
  Cpu& c = ThisCpu();
  SccTcb* t = c.current;
  if (t == nullptr || t->state != kThreadRunning) return;  // idle, or no thread yet
  bool wake = __atomic_load_n(&c.wake_head, __ATOMIC_ACQUIRE) != nullptr;
  bool renewed = RqCharge(&c.rq, rdtsc());  // before any join: V counts its service
  if (wake) DrainWakes(c);
  if (renewed || c.slice_entry.queued == 0) ArmSlice(c); KRAKEN_DRIVE_CONTINUE(c, t, frame);
  if (!RqWouldSwitch(&c.rq)) return;
#if KRAKEN_THREAD_NEG == 3
  // THREAD_NEG=no_preempt: the self-test's negative control never preempts.
  return;
#endif
  const uint64_t rip = frame[0], cs = frame[1], rflags = frame[2], rsp = frame[3];
  if (cs != 0x08 || (rflags & 0x200) == 0 || rsp < t->stack_base || rsp >= t->stack_top) {
    __atomic_store_n(&c.resched, 1, __ATOMIC_RELAXED);
    ++c.rq_switch_resched;
    return;
  }
  if ((t->kernel_code == 0 && InKernelImage(rip)) || c.save_free == nullptr || KRAKEN_SMP_LOCKS_HELD(c)) {
    if (c.save_free == nullptr) ++c.preempt_no_area;
    ++c.rq_switch_retry;
    TimerUnlink(c, &c.retry_entry);
    TimerLink(c, &c.retry_entry, rdtsc() + RetryTicks());
    TimerRearm(c);
    return;
  } KRAKEN_DRIVE_START(c, t, frame);
  c.preempt_area = SaveAreaTake(c);
  c.preempt_pending = 1;
  if (wake) {
    ++c.preempt_wake;
  } else {
    ++c.preempt_slice;
  }
}

/* After the interrupt stub's tail saved the thread (runtime.asm,
   ThreadPreemptTail), on the kernel stack with interrupts masked: the
   woken threads join the queue, the thread goes back on it, and the
   queue's pick runs (picked again here: the decision's may be stale). */
extern "C" [[noreturn]] void ThreadPreempted() {
  Cpu& c = ThisCpu(); KRAKEN_DRIVE_SWITCH_OUT(c);
  SccTcb* self = c.current;
  ++c.save_held;
  self->state = kThreadRunnable;
  self->saved = kSavedPreempted; KRAKEN_DRIVE_SAVED_PREEMPTED(c, self);
  RqCharge(&c.rq, rdtsc());
  DrainWakes(c);
  RqPutCurr(&c.rq);
  Resume(c, KRAKEN_DOM_PICK_OR_SELF(c, self));
}

uint64_t ThreadPreemptions() {
  Cpu& c = ThisCpu();
  return c.preempt_slice + c.preempt_wake;
}

uint64_t ThreadSaveAreasHeld() { return ThisCpu().save_held; }

/* The yield at a routine's return (the slot entries, runtime_x64.h, when
   the reschedule flag is set): on the kernel stack, the routine done and
   its results in the TCB. Drains the wake list and charges the thread; if
   the queue's pick is another thread, this one goes back on the queue,
   left at its call (kSavedAtYield), and the pick runs; else it returns and
   the routine's caller goes on. */
extern "C" void ThreadYieldAtReturn() {
  IrqOff off;
  Cpu& c = ThisCpu();
  bool renewed = RqCharge(&c.rq, rdtsc());  // before any join: V counts its service
  DrainWakes(c);
  if (renewed || c.slice_entry.queued == 0) ArmSlice(c);
  if (!RqWouldSwitch(&c.rq)) { KRAKEN_DRIVE_YIELD_STAYS(c); return; }
  SccTcb* self = CurrentTcb(); KRAKEN_DRIVE_SWITCH_OUT(c);
  ++gYields;
  SaveControl(self);
  self->state = kThreadRunnable;
  self->saved = kSavedAtYield; KRAKEN_DRIVE_SAVED_AT_CALL(self);
  RqPutCurr(&c.rq);
  Resume(c, KRAKEN_DOM_PICK_OR_SELF(c, self));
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
  InitThreadXstate(t);
  t->kernel_code = 1; KRAKEN_DOM_HOME_ROOT(t);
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
  Cpu& c = ThisCpu();
  RqCharge(&c.rq, rdtsc());
  Enqueue(c, t);
  return t;
}

void ThreadMarkDriver() {
  IrqOff off;
  Cpu& c = ThisCpu();
  SccTcb* t = c.current;
  if (t == nullptr || (t->rq.meta & kRqDriver) != 0) return;
  RqCharge(&c.rq, rdtsc());
  RqSetParams(&c.rq, &t->rq, kDriverWeight, UsTicks(kDriverRequestUs));
  t->rq.meta |= kRqDriver;
  ArmSlice(c);
}

void ThreadSetSched(SccTcb* t, uint64_t weight, uint64_t request_us) {
  IrqOff off;
  Cpu& c = ThisCpu();
  if (c.current == t) RqCharge(&c.rq, rdtsc());
  RqDefaults(t);
  RqSetParams(&c.rq, &t->rq, weight, UsTicks(request_us));
}

RqQueue ThreadRunQueue() {
  IrqOff off;
  return ThisCpu().rq;
}

/* scc_rt_alloc_tcb(h, k) (slot 1): a slot (AllocSlot, a unit request: its
   pages all checked for first) holding one object of header h
   (allocF's layout: m trace words below the header at tcb - 8, then n
   scalar words, the TCB's first). No slot or too few pages outside the
   reserve is scc's `threads` abort. Returns the ThreadId: the TCB with the
   caller's good colour (runtime_x64.cc, GoodColourOf). */
KRAKEN_SCC_ABI uint64_t SccRtAllocTcb(uint64_t h, uint64_t k) {
  uint64_t ret = UnitReturnAddress();
  uint64_t n = (h >> kHeaderNShift) & ((uint64_t{1} << kHeaderNBits) - 1);
  uint64_t m = (h >> kHeaderMShift) & ((uint64_t{1} << kHeaderMBits) - 1);
  if (k != 1) UnitFault(kSccRtAllocTcb, ret, "a TCB is one object (k = 1)"); KRAKEN_DOM_SPAWN_SLOT(ret)
  if (8 * n > offsetof(SccTcb, acting) || 8 * (m + 1) > kTcbPrefix ||
      (h >> kHeaderLenShift) != 0) {
    UnitFault(kSccRtAllocTcb, ret, "the TCB object does not fit its slot");
  }
  SccTcb* t = AllocSlot(h | k << kHeaderLenShift, true);
  KRAKEN_DOM_SLOT_TAKEN(t) if (t == nullptr) UnitAbort(kAbortThreads, ret);  // The page reserve is not the unit's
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
  } KRAKEN_DOM_SPAWN_STACK(ret)
  uint64_t base = StackPoolTake(kSccStackBytes);
  KRAKEN_DOM_SEG_TAKEN(base, kSccStackBytes) if (base == 0) UnitAbort(kAbortStack, ret);
  t->self = a;
  t->stack_limit = base + kSccTcbHeadroom;
  t->permit = 0;
  t->exited = 0;
  t->stack_base = base;
  t->stack_top = base + kSccStackBytes;
  t->kabi = nullptr;
  InitThreadXstate(t);
  KRAKEN_DOM_TS_ZERO(ThreadStackOf(t));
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
  t->bad_mask = self->bad_mask; KRAKEN_DOM_HOME_SPAWN(t, self);  // the spawning thread's: the child starts in its phase
  __asm__ volatile("stmxcsr %0" : "=m"(t->mxcsr));
  // The self-tests' children run kernel code (thread_x64.h, "Preemption").
  t->kernel_code = InKernelImage(entry);
  t->saved = kSavedFull;
  IrqOff off; KRAKEN_DRIVE_CHILD(t);
  ++gLive;
  ++gSpawns;
  t->state = kThreadRunnable;
  Cpu& c = ThisCpu();
  RqCharge(&c.rq, rdtsc());
  Enqueue(c, t);
  // The caller asks the queue at its next routine return whether to yield
  // to it, or at its slice's end if it makes none.
  __atomic_store_n(&c.resched, 1, __ATOMIC_RELAXED);
  if (c.slice_end == 0) StartSlice(c);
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
  self->saved = kSavedAtCall; KRAKEN_DRIVE_SAVED_AT_CALL(self);
  __atomic_store_n(&self->state, kThreadBlocked, __ATOMIC_SEQ_CST);
  // The permit again, after the state (both sequentially consistent):
  // either this sees an unpark's permit, or that unpark sees the thread
  // blocked and pushes it (ThreadUnparkTcb). On one CPU with interrupts
  // masked nothing comes in between; across CPUs this is the
  // handshake.
  if (__atomic_exchange_n(&self->permit, 0, __ATOMIC_SEQ_CST) == 1) {
    self->state = kThreadRunning;
    self->saved = kSavedNone;
    return;
  }
  ++gBlocks;
  if (kParkBoundUs != 0) {
    BoundAppend(c, self);
    TimerRearm(c);
  }
  Schedule(c, self);  // returns only if self runs on, its frames intact
  // Park's second take: the permit the wake found (Resume takes it on the
  // other path, where this thread was switched away).
  ParkTake(c, self);
}

uint64_t ThreadBoundReturns() {
  IrqOff off;
  return ThisCpu().bound_returns;
}

/* scc_rt_exit_thread() (slot 6; the unit stored exited = 1 already): the
   thread's stack goes back (this runs on the kernel stack): a pool range to
   its free list, a tier-2 reservation's pages to the page allocator and
   its addresses to the next tier-2 thread (ReleaseThreadStack); then
   another thread runs; its slot stays (TCBs are not reclaimed). The last
   live thread's exit ends the process with status 0, as on Linux. */
[[noreturn]] KRAKEN_SCC_ABI void SccRtExitThread() {
  SccTcb* self = CurrentTcb();
  __asm__ volatile("cli" ::: "memory");
  ++gExits;
  if (gLive == 1) SccRtExitProcess(0);  // the last thread: its stack stays
  self->state = kThreadExited; KRAKEN_DOM_BUILD_EXIT(self)
  if (!ReleaseThreadStack(self)) PANIC("scc_rt_exit_thread: the thread's stack is not a pool range");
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
  const Cpu& c = ThisCpu();
  DisplayString(", preemptions ");
  DisplayUint64(c.preempt_slice + c.preempt_wake);
  DisplayString(" (slice ");
  DisplayUint64(c.preempt_slice);
  DisplayString(", wake ");
  DisplayUint64(c.preempt_wake);
  DisplayString("), save areas ");
  DisplayUint64(c.save_areas);
  DisplayString(", held ");
  DisplayUint64(c.save_held);
  DisplayString(", none free ");
  DisplayUint64(c.preempt_no_area);
  DisplayString("\n");
}

#if KRAKEN_DRIVE_POLICY
// The drive, last in the file so that no line above it moves (the PANIC
// lines of a build without it stay as they were).
static_assert(offsetof(Cpu, drive_active) == 552 && offsetof(Cpu, drive_dr7) == 560 &&
                  offsetof(Cpu, drive_routine_end) == 568,
              "entry.asm (DRIVE_ACTIVE, DRIVE_DR7) and runtime_x64.h (KRAKEN_DRIVE_END_AT_ENTRY) use "
              "these %gs offsets");
static_assert(offsetof(SccTcb, drive_flags) >= kSccTcbCompilerBytes, "at_safe_point is bit 0 of drive_flags"); static_assert(offsetof(SccTcb, KRAKEN_AT_SP_FIELD) % 8 == 0, "at_safe_point is bit 0 of KRAKEN_AT_SP_WORD");
namespace {
/* The drive (DRIVE_POLICY, build.sh): a thread the queue would
   preempt in unit code is not stopped
   where it stands but run on to its next safe points, at most two (the
   block's successors, SccNextSafePointsForThread), armed as execute
   breakpoints in DR0/DR1; the #DB at the first one it reaches (DriveStop)
   preempts it there, at a listed safe point. While a drive is live
   (Cpu::drive_active) every interrupt entry clears DR7 and its exit sets
   it again (entry.asm), the re-drive computes the
   stops again every kDriveRedriveUs from wherever the thread is (inside a
   callee the block's stop is its return address), and a full routine entry
   ends the drive (runtime_x64.h, KRAKEN_DRIVE_END_AT_ENTRY: the routine's
   return yields, a safe point). Kernel-made threads are not driven.
   The debug registers are this CPU's, not saved and restored per thread:
   a handler or another thread must never meet a drive's breakpoints, so
   no drive outlives a switch: every switch out ends a live
   drive (DriveEndAtSwitchOut, a backstop counted as a "switch end"), and
   every switch in asserts none is live (DriveAssertIdle). DRIVE_POLICY=never
   builds all of it and never drives: the cost baseline.
   DRIVE_POLICY=in-cycle drives only while
   Cpu::drive_cycle_armed is set. There is no collector yet, so a test hook arms
   it: a deadline-queue entry (DriveCycleFire) that turns it on and off every
   DRIVE_CYCLE_US / 2 (a measurement aid, not a collector stand-in).
   at_safe_point (bit 0 of SccTcb::drive_flags) records
   whether a switched-out thread was left at a listed safe point: set at a
   drive's stop and at a preemption that found the thread at one (both
   checked again on the saved registers: DriveSavedPreempted), and at a
   routine's blocking or yield (left at the routine's return); clear for a
   preemption mid-block. A mid-block thread (kSavedPreempted, bit clear) is
   dispatched with the drive armed from its saved registers whenever the
   policy drives (DriveResumeMid, the re-drive rule), so
   it is switched out again at its first stop. A TF single-step stop (DRIVE_STEP)
   will never set the bit: it may lie inside a fused test-and-access. */
constexpr uint64_t kDriveRedriveUs = KRAKEN_DRIVE_REDRIVE_US;
constexpr bool kDriveAlways = KRAKEN_DRIVE_POLICY == 2;
constexpr bool kDriveInCycle = KRAKEN_DRIVE_POLICY == 3;
constexpr uint64_t kDriveCycleUs = KRAKEN_DRIVE_CYCLE_US;

// Whether a preemption on this CPU drives now: `always`, or `in-cycle`
// inside a cycle.
bool DriveWanted(const Cpu& c) { return kDriveAlways || (kDriveInCycle && c.drive_cycle_armed != 0); }

void WriteDr0(uint64_t a) { __asm__ volatile("movq %0, %%dr0" : : "r"(a)); }
void WriteDr1(uint64_t a) { __asm__ volatile("movq %0, %%dr1" : : "r"(a)); }
uint64_t ReadDr6() {
  uint64_t v;
  __asm__ volatile("movq %%dr6, %0" : "=r"(v));
  return v;
}
uint64_t ReadDr7() {
  uint64_t v;
  __asm__ volatile("movq %%dr7, %0" : "=r"(v));
  return v;
}
void WriteDr7(uint64_t v) { __asm__ volatile("movq %0, %%dr7" : : "r"(v)); }
void ClearDr6() { __asm__ volatile("movq %0, %%dr6" : : "r"(uint64_t{0xFFFF0FF0})); }

/* Arms the stops out[0 .. n) (n = 1 or 2): DR0/DR1 now, DR7 at the
   interrupt's exit (entry.asm), and the re-drive. L0 (and L1), R/W 00
   (execute), LEN 00 (SDM Vol. 3B 19.2.4). */
void DriveArm(Cpu& c, const uint64_t* out, int n) {
  WriteDr0(out[0]);
  WriteDr1(n == 2 ? out[1] : 0);
  c.drive_dr7 = n == 2 ? 0x5 : 0x1;
  c.drive_active = 1;
  TimerUnlink(c, &c.drive_redrive);  // a stale one, from a drive a routine entry ended
  c.drive_redrive.fire = nullptr;
  TimerLink(c, &c.drive_redrive, rdtsc() + UsTicks(kDriveRedriveUs));
  TimerRearm(c);
}

void DriveEnd(Cpu& c) {
  c.drive_active = 0;
  c.drive_mid = 0;
  c.drive_dr7 = 0;
  TimerUnlink(c, &c.drive_redrive);
  TimerRearm(c);
}

/* The preemption itself, with the save area taken: the interrupt stub's
   tail saves the thread (ThreadPreemptTail). at_sp: the thread is at a
   listed safe point (ThreadPreempted sets at_safe_point from it,
   DriveSavedPreempted). False with none free. */
bool PreemptNow(Cpu& c, bool at_sp) {
  if (c.save_free == nullptr) {
    ++c.drive_no_area;
    return false;
  }
  c.preempt_area = SaveAreaTake(c);
  c.preempt_pending = 1;
  c.drive_sp_pending = at_sp ? 1 : 0;
  return true;
}

/* in-cycle's test hook: the cycle turns on and off every
   kDriveCycleUs / 2, from the deadline queue (in the timer interrupt,
   interrupts masked). Started at the first unit preemption. */
void DriveCycleFire(TimerEntry* e) {
  Cpu& c = ThisCpu();
  c.drive_cycle_armed ^= 1;
  if (c.drive_cycle_armed != 0) ++c.drive_cycle_windows;
  const uint64_t half = UsTicks(kDriveCycleUs / 2), now = rdtsc(), next = e->deadline + half;
  TimerLink(c, e, next > now ? next : now + half);
}

void DriveCycleStart(Cpu& c) {
  if (!kDriveInCycle || c.drive_cycle.fire != nullptr) return;
  c.drive_cycle.fire = &DriveCycleFire;
  TimerLink(c, &c.drive_cycle, rdtsc() + UsTicks(kDriveCycleUs / 2));
  TimerRearm(c);
}

/* Where the thread at frame (rip, rsp) with rbp goes from here: 1 or 2
   stops in out (a drive), 0 to preempt it now (it is at a safe point, or a
   block with no successor, or the lookup refused: counted), or -1 when it
   is in a routine trampoline (not driven: its routine's entry ends it).
   With 0, out[0] is rip exactly when the thread is at a safe point. */
int DriveStops(Cpu& c, uint64_t rip, uint64_t rbp, uint64_t rsp, uint64_t* out) {
  out[0] = 0;
  int n = SccNextSafePointsForThread(rip, rbp, rsp, out, 2);
  if (n == kSccGcNoBlock) {
    ++c.drive_tramp;
    return -1;
  }
  if (n < 0) {
    ++c.drive_refused;
    out[0] = 0;
    return 0;
  }
  if (n == 0) {
    ++c.drive_none;
    out[0] = 0;
    return 0;
  }
  if (n == 1 && out[0] == rip) return 0;
  return n;
}

}  // namespace

/* An interrupt's end while a drive is live (thread code: unit code on its
   stack): when the re-drive has fired, the stops again from here, or the
   preemption at once at a safe point. Elsewhere (kernel code on the
   thread's stack: a leaf routine) the re-drive is queued again for one
   more period (so the next try is kDriveRedriveUs away, not the
   next slice's interrupt). */
void DriveContinue(Cpu& c, SccTcb* t, const uint64_t* frame, uint64_t rbp) {
  if (c.drive_redrive.queued != 0) return;
  const uint64_t rip = frame[0], rsp = frame[3];
  if (InKernelImage(rip) || rsp < t->stack_base || rsp >= t->stack_top) {
    ++c.drive_relinks;
    TimerLink(c, &c.drive_redrive, rdtsc() + UsTicks(kDriveRedriveUs));
    TimerRearm(c);
    return;
  }
  ++c.drive_redrives;
  uint64_t out[2];
  int n = DriveStops(c, rip, rbp, rsp, out);
  if (n > 0) {
    DriveArm(c, out, n);
    return;
  }
  DriveEnd(c);
  if (n == 0) {
    ++c.drive_redrive_at_sp;
    PreemptNow(c, out[0] == rip);
  } else {
    __atomic_store_n(&c.resched, 1, __ATOMIC_RELAXED);
  }
}

/* At the switch-out points: ThreadPreempted, ThreadYieldAtReturn's switch,
   and Schedule's top (reached also when Schedule then returns self with no
   switch; harmless, since a routine's entry has already ended any drive
   there). A drive still live here (a path to a switch that neither stopped nor
   entered a full routine; none exists today) ends: DR7 and
   DR6 cleared, the re-drive dropped, counted (drive_switch_end; qemu_smoke
   wants 0 except in THREAD_NEG=drive_no_end's image). The thread is
   preempted mid-block and re-driven from its pc when it runs again. */
void DriveEndAtSwitchOut(Cpu& c) {
  if (c.drive_active == 0) return;
  __asm__ volatile("movq %0, %%dr7" : : "r"(uint64_t{0}));
  ClearDr6();
  DriveEnd(c);
  ++c.drive_switch_end;
}

/* No drive is live and DR7 is 0 (the debug registers are per CPU): at every
   switch in (Resume). */
void DriveAssertIdle(Cpu& c, const char* where) {
  if (c.drive_active != 0 || (ReadDr7() & 0xFF) != 0) {
    DisplayString("drive: live across a switch at ");
    DisplayString(where);
    DisplayString("\n");
    PANIC("drive: live across a switch");
  }
}

/* ThreadPreemptCheck's decision taken, for a unit thread under `always`:
   true when the drive takes it over (stops armed, or a trampoline whose
   routine entry yields); false to preempt at once (counted). */
bool DriveStart(Cpu& c, SccTcb* t, const uint64_t* frame, uint64_t rbp) {
  if (t->kernel_code != 0) return false;
  DriveCycleStart(c);
  if (!DriveWanted(c)) {  // `never`, or in-cycle outside a cycle: mid-block
    if (kDriveInCycle) ++c.drive_off_cycle;
    return false;
  }
  uint64_t out[2];
  int n = DriveStops(c, frame[0], rbp, frame[3], out);
  if (n > 0) {  // counted at its stop (drive_stops), not as a preemption
    ++c.drive_starts;
    DriveArm(c, out, n);
    c.drive_mid = 0;  // a routine entry's end (asm) leaves it as it was
    return true;
  }
  if (n < 0) {
    // A trampoline: it leads to a routine entry. A FULL routine's
    // entry yields at its return (a safe point). A leaf's does not: the
    // flag stays set, the leaf returns into unit code, and the next
    // interrupt's check drives from there (a delay of at most a slice,
    // never a mid-block switch).
    __atomic_store_n(&c.resched, 1, __ATOMIC_RELAXED);
    return true;
  }
  if (out[0] == frame[0]) {  // at a safe point: preempted at once (below), and it says so
    ++c.drive_at_sp;
    c.drive_sp_pending = 1;
  }
  return false;  // or no successor, or refused (counted): preempted mid-block
}

/* The #DB of a drive's stop (entry.asm, DriveDbEntry; IST 1, interrupts
   masked, DR7 already 0; frame: the CPU's frame, rip first): the thread
   reached a stop, a listed safe point, in unit code on its stack. The
   drive ends and the thread is preempted there (the save area is taken
   now; with none free it runs on, counted, and the next slice tries
   again). Any other #DB stops the system: a breakpoint lies only in unit
   text and DR7 is 0 in every handler and in kernel code (entry.asm), so
   no #DB can come while an IST 1 frame is live (stub_x64.cc, the IST
   comment). */
extern "C" void DriveStop(const uint64_t* frame, uint64_t rbp) {
  Cpu& c = ThisCpu();
  SccTcb* t = c.current;
  const uint64_t dr6 = ReadDr6();
  ClearDr6();
  const uint64_t rip = frame[0], rsp = frame[3];
  const uint64_t ist1_top = c.isr_stack_top;
  if (c.drive_active == 0 || (dr6 & 3) == 0 || t == nullptr || !SccPcInUnitCode(rip) ||
      rsp < t->stack_base || rsp >= t->stack_top || (rsp < ist1_top && rsp >= ist1_top - gIsrStackBytes)) {
    DisplayString("drive: a #DB that is not a drive's stop: rip ");
    DisplayUint64(rip);
    DisplayString(", dr6 ");
    DisplayUint64(dr6);
    DisplayString("\n");
    PANIC("drive: unexpected #DB");
  }
  // The stop must be a listed safe point for a thread at rip (case 3 of
  // SccNextSafePoints: the answer is {rip}); the switch saves it there.
  uint64_t here[2];
  if (SccNextSafePointsForThread(rip, rbp, rsp, here, 2) != 1 ||
      here[0] != rip) {
    DisplayString("drive: a stop that is not a safe point: rip ");
    DisplayUint64(rip); KRAKEN_DRIVE_STOP_DIAG(t, rip, rbp, rsp);
    DisplayString("\n");
    PANIC("drive: stop not at a safe point");
  }
  if (c.drive_mid != 0) ++c.drive_mid_stops;
  DriveEnd(c);
  ++c.drive_stops;
  PreemptNow(c, true);
}

/* ThreadPreempted, the thread t saved (kSavedPreempted): at_safe_point from
   the preemption (PreemptNow), checked again on the saved registers when
   set: the lookup must answer {rip} (counted; qemu_smoke wants none bad).
   THREAD_NEG=drive_sp_lie, a negative control, sets it at every
   preemption, so the check must find bad ones. */
void DriveSavedPreempted(Cpu& c, SccTcb* t) {
#if KRAKEN_THREAD_NEG == 8
  c.drive_sp_pending = t->kernel_code == 0 ? 1 : 0;
#endif
  KRAKEN_AT_SP_WORD(t) = (KRAKEN_AT_SP_WORD(t) & ~uint64_t{1}) | (c.drive_sp_pending & 1);
  c.drive_sp_pending = 0;
  if ((KRAKEN_AT_SP_WORD(t) & 1) == 0) return;
  ++c.drive_sp_saves;
  uint64_t here[2];
  if (SccNextSafePointsForThread(t->rip, t->gprs.rbp, t->gprs.rsp, here, 2) != 1 || here[0] != t->rip) {
    ++c.drive_sp_bad;
    KRAKEN_AT_SP_WORD(t) &= ~uint64_t{1};
  }
}

/* Resume, for a kSavedPreempted thread t (its save area back in the pool,
   interrupts masked): when the policy drives now and t was left mid-block
   (at_safe_point clear), the stops from its saved registers are armed,
   DR7 included (no handler runs before the iretq, and kernel code never
   reaches a unit address), so it runs on to its first stop and is
   switched out there (the mid-block dispatch). Kernel-made
   threads are not driven. THREAD_NEG=drive_no_mid, a negative control,
   skips it (mid-block dispatches 0). */
void DriveResumeMid(Cpu& c, SccTcb* t) {
#if KRAKEN_THREAD_NEG == 7
  return;
#endif
  if (t->kernel_code != 0 || (KRAKEN_AT_SP_WORD(t) & 1) != 0 || !DriveWanted(c)) return;
  uint64_t out[2];
  int n = DriveStops(c, t->rip, t->gprs.rbp, t->gprs.rsp, out);
  if (n <= 0) return;  // at a safe point after all, no successor, refused, or a trampoline
  ++c.drive_mid_starts;
  DriveArm(c, out, n);
  c.drive_mid = 1;
  WriteDr7(c.drive_dr7);
}

/* The drive's counts (DRIVE_POLICY), after ThreadReport at the unit's end. */
void DriveReport() {
  const Cpu& c = ThisCpu();
  const uint64_t v[] = {c.drive_starts, c.drive_stops, c.drive_redrives, c.drive_redrive_at_sp,
                        c.drive_routine_end, c.drive_at_sp, c.drive_none, c.drive_tramp,
                        c.drive_refused, c.drive_no_area, c.drive_switch_end};
  const char* const name[] = {"drive: starts ", ", stops ", ", re-drives ", " (at a safe point ",
                              "), routine ends ", ", at a safe point ", ", no successor ",
                              ", trampoline ", ", refused ", ", no save area ", ", switch ends "};
  DisplayString(kDriveAlways ? "drive: policy always\n" : kDriveInCycle ? "drive: policy in-cycle\n" : "drive: policy never\n");
  for (int i = 0; i < 11; ++i) {
    DisplayString(name[i]);
    DisplayUint64(v[i]);
  }
  DisplayString("\n");
  const uint64_t w[] = {c.drive_mid_starts, c.drive_mid_stops, c.drive_sp_saves, c.drive_sp_bad,
                        c.drive_off_cycle, c.drive_cycle_windows, c.drive_relinks};
  const char* const wname[] = {"drive: mid-block dispatches ", ", their stops ", ", safe-point saves ",
                               " (not at one ", "), off-cycle preemptions ", ", cycle windows ",
                               ", re-drive relinks "};
  for (int i = 0; i < 7; ++i) {
    DisplayString(wname[i]);
    DisplayUint64(w[i]);
  }
  DisplayString("\n");
}
#endif  // KRAKEN_DRIVE_POLICY

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
// ---- DOMAINS K5: the kill's thread side (domain_x64.h, "K5"; thread_x64.h,
// "DOMAINS K5"). At the end, called through macros on existing lines, so
// that a build without DOMAINS keeps every object byte for byte. ----
#include "domain_x64.h"  // DomDoomedRunnable, DomCycleStarts, the kill
#include "dom_k10_x64.h"  // DomK10SpawnTarget (the spawn guard)
namespace {
/* DOMAINS K5 (domain_x64.h, "K5"; its steps 3 and 5), with interrupts
   masked on this CPU unless said otherwise.
   running[] (step 3, K1): each dispatch (Resume, and Schedule's own thread
   running on) publishes running[cpu] = t, a full fence, then re-checks
   t's HOME state (DomDispatch); idle publishes nullptr. DomStopVictims
   scans it after step 1's stamp and fence: the Dekker pair, so either
   the kill sees t running or the dispatch sees DYING. A dispatch that sees
   DYING is a run or queue site that missed RunnableOrReap: PANIC (the
   step 5's assert). One 64-byte line per CPU, indexed by LAPIC id (the
   xAPIC limit, <= 255 ids; x2APIC needs more).
   Lazy reaping (step 5): every site that runs or queues a thread calls
   RunnableOrReap(c, t) first: PickNext (a dead pick is dropped and the
   pick loops, at most kDeadPerPick removals per call; then the
   idle path, or the yielding thread itself, with resched set), DrainWakes
   and BoundExpire. One CAS on t's state, a live state -> kThreadKilled,
   decides who reaps it (Reap): the winner un-counts it (gLive), gives a
   preempted thread's save area back, takes it off the bound list and
   queues its stack. unpark needs no test: once reaped the state is not
   kThreadBlocked, so ThreadUnparkTcb pushes nothing (refused); a blocked
   victim's earlier wake is reaped by DrainWakes. The two spawn Enqueue
   sites (KernelSpawn, SccRtSpawn) need none: the spawn guard
   refuses alloc_tcb/thread_init for a dying domain and a spawn that
   passed it before step 1 is reaped by PickNext. Any future migration or
   steal site must call RunnableOrReap too.
   Deferred stack free: a reaped thread's stack is never freed at
   its discovery; it joins gDeferNew, which closes into gDeferOld with a
   snapshot of every CPU's dispatch count, and gDeferOld is freed
   (ReleaseThreadStack) at a later dispatch once every CPU that ran a
   thread at the close has dispatched again or gone idle (the ack round)
   AND every cycle started by the close has ended (DomCycleEndedSince; no
   cycle runs before K7). The TCB slot stays (a reused slot
   must zero acting/home/drive_flags then, not in K5).
   Not covered until K4: refill and stack growth (morestack)
   of a victim do not test DYING; today's bump refill never sleeps (it
   panics at OOM), and no victim runs after step 1 on this CPU. */
struct alignas(64) DomRun {
  SccTcb* t;            // running[cpu]: what this CPU runs; nullptr when idle
  uint64_t dispatches;  // this CPU's dispatches, for the ack round
};
DomRun gDomRun[kMaxCpus];
constexpr uint32_t kDeadPerPick = 8;  // dead picks per PickNext (step 5)
uint64_t gK5Reaped = 0, gK5ReapPick = 0, gK5ReapWake = 0, gK5ReapBound = 0, gK5ParkKilled = 0;
uint64_t gK5Capped = 0, gK5Deferred = 0, gK5Freed = 0, gK5Rounds = 0;
#if KRAKEN_DOM_SELFTEST >= 3
uint64_t gK5VictimDispatches = 0;  // the trace: dispatches of a victim (0 unless K5_NEG=2)
#endif
uint32_t gDeferLock = 0;
SccTcb* gDeferNew = nullptr;  // reaped since the last close
SccTcb* gDeferOld = nullptr;  // closed; freed after its ack round and cycle end
uint64_t gDeferCycle = 0;     // the cycle-start count at the close
uint64_t gDeferSnap[kMaxCpus];  // each CPU's dispatches at the close; ~0: idle then
SccTcb*& DeferLink(SccTcb* t) { return *reinterpret_cast<SccTcb**>(&t->kernel_spare2[kDomDeferWord]); }
uint32_t CpuIndex(const Cpu& c) { return c.index; }
void DeferLock() { SpinAcquire32(&gDeferLock); KRAKEN_SMP_LOCK_DEPTH(1) }
void DeferUnlock() { SpinRelease32(&gDeferLock); KRAKEN_SMP_LOCK_DEPTH(-1) }

bool LiveState(ThreadState s) {
  return s == kThreadInit || s == kThreadRunnable || s == kThreadRunning || s == kThreadBlocked;
}

// The reap: the CAS live -> KILLED; true for the one that wins it.
bool Reap(Cpu& c, SccTcb* t) {
  ThreadState s = __atomic_load_n(&t->state, __ATOMIC_ACQUIRE);
  for (;;) {
    if (!LiveState(s)) return false;
    if (__atomic_compare_exchange_n(&t->state, &s, kThreadKilled, false, __ATOMIC_ACQ_REL,
                                    __ATOMIC_ACQUIRE))
      break;
  }
  --gLive;
  ++gK5Reaped;
  if (t->saved == kSavedPreempted) {  // its save area is this CPU's
    SaveAreaGive(c, const_cast<uint8_t*>(t->xstate));
    --c.save_held;
  }
  t->saved = kSavedNone;
  BoundRemove(c, t);
  DeferLock();
  DeferLink(t) = gDeferNew;
  gDeferNew = t;
  ++gK5Deferred;
  DeferUnlock();
  return true;
}

// RunnableOrReap (K5 step 5): true if t may run or be queued; else t is
// a victim and is reaped (by this call or an earlier one).
bool RunnableOrReap(Cpu& c, SccTcb* t) {
  if (!DomDoomedRunnable(t)) return true;
  Reap(c, t);
  return false;
}

// The ack round: every CPU that ran a thread at the close has dispatched
// since, or is idle now.
bool AckDone() {
  for (uint32_t i = 0; i < kMaxCpus; ++i) {
    if (gDeferSnap[i] == ~uint64_t{0}) continue;
    if (__atomic_load_n(&gDomRun[i].t, __ATOMIC_ACQUIRE) == nullptr) continue;
    if (__atomic_load_n(&gDomRun[i].dispatches, __ATOMIC_ACQUIRE) <= gDeferSnap[i]) return false;
  }
  return true;
}

void DeferPoll() {
  if (__atomic_load_n(&gDeferNew, __ATOMIC_RELAXED) == nullptr &&
      __atomic_load_n(&gDeferOld, __ATOMIC_RELAXED) == nullptr)
    return;
  DeferLock();
  if (gDeferOld != nullptr && AckDone() && DomCycleEndedSince(gDeferCycle)) {
    for (SccTcb* t = gDeferOld; t != nullptr;) {
      SccTcb* next = DeferLink(t);
      DeferLink(t) = nullptr;
      if (!ReleaseThreadStack(t)) PANIC("K5: a killed thread's stack is not a pool range");
      ++gK5Freed;
      t = next;
    }
    gDeferOld = nullptr;
    ++gK5Rounds;
  }
  if (gDeferOld == nullptr && gDeferNew != nullptr) {
    gDeferOld = gDeferNew;
    gDeferNew = nullptr;
    for (uint32_t i = 0; i < kMaxCpus; ++i)
      gDeferSnap[i] = __atomic_load_n(&gDomRun[i].t, __ATOMIC_ACQUIRE) != nullptr
                          ? __atomic_load_n(&gDomRun[i].dispatches, __ATOMIC_ACQUIRE)
                          : ~uint64_t{0};
    gDeferCycle = DomCycleStarts();
  }
  DeferUnlock();
}

}  // namespace

// The dispatch of t on this CPU (K1): publish, full fence, re-check.
void DomDispatch(Cpu& c, SccTcb* t) {
  DomRun& r = gDomRun[CpuIndex(c)];
  __atomic_store_n(&r.t, t, __ATOMIC_RELAXED);
  __atomic_thread_fence(__ATOMIC_SEQ_CST);
#if KRAKEN_K5_NEG != 2
  if (DomDoomedRunnable(t)) PANIC("K5: a victim reached dispatch (a run or queue site without RunnableOrReap)");
#endif
#if KRAKEN_DOM_SELFTEST >= 3
  if (DomDoomedRunnable(t)) ++gK5VictimDispatches;
#endif
  __atomic_store_n(&r.dispatches, r.dispatches + 1, __ATOMIC_RELEASE);
  DeferPoll(); DomAllocSwitch(c, t);  // K4: the allowance back, the charge record := t's
}

void DomIdle(Cpu& c) { __atomic_store_n(&gDomRun[CpuIndex(c)].t, nullptr, __ATOMIC_RELEASE); DomAllocSwitch(c, nullptr); }

// The queue's pick with dead picks dropped (RunnableOrReap), at most
// kDeadPerPick per call. When the cap is spent and the next pick is dead
// too, it goes back, resched is set and the pick is fallback (the
// yielding or preempted thread, on the tree, if it is no victim) or
// nullptr with *capped set (Schedule then runs its idle path without HLT).
SccTcb* DomPickNext(Cpu& c, SccTcb* fallback, bool* capped) {
  for (uint32_t dead = 0;;) {
    SccTcb* t = TcbOf(RqPickNext(&c.rq, rdtsc()));
#if KRAKEN_K5_NEG == 0
    if (t == nullptr || !DomDoomedRunnable(t)) return t;
#else
    // K5_NEG=no_reap_pick (1) and no_recheck (2): the pick does not reap.
    (void)fallback;
    (void)capped;
    return t;
#endif
    if (dead == kDeadPerPick) {
      RqPutCurr(&c.rq);
      ++gK5Capped;
      __atomic_store_n(&c.resched, 1, __ATOMIC_RELAXED);
      if (fallback != nullptr && !DomDoomedRunnable(fallback)) {
        RqTakeNode(&c.rq, &fallback->rq, rdtsc());
        return fallback;
      }
      if (capped != nullptr) *capped = true;
      return nullptr;
    }
    Reap(c, t);
    RqDropCurr(&c.rq);
    ++gK5ReapPick;
    ++dead;
  }
}

bool DomRunnableOrReap(Cpu& c, SccTcb* t, uint32_t site) {
  if (RunnableOrReap(c, t)) return true;
  if (site == 1) ++gK5ReapWake;
  if (site == 2) ++gK5ReapBound;
  return false;
}

void DomLeaveCurr(Cpu& c, SccTcb* self) {
  if (self->state == kThreadKilled) {
    RqDropCurr(&c.rq);  // a killed thread leaves for good (DomParkKilled)
  } else {
    RqLeaveCurr(&c.rq);
  }
}

SccTcb* DomPickOrSelf(Cpu& c, SccTcb* self) {
  SccTcb* next = DomPickNext(c, self, nullptr);
  if (next == nullptr) PANIC("K5: a preempted or yielding victim with nothing else to run (a remote kill is T3's)");
  return next;
}

void DomRunning(Cpu& c, SccTcb* t) { __atomic_store_n(&gDomRun[CpuIndex(c)].t, t, __ATOMIC_RELEASE); DomAllocSwitch(c, t); }
void DomStopVictims(const SccTcb* self) {
  uint64_t give_up = rdtsc() + gTicksPerSecond;
  for (;;) {
    bool any = false;
    for (uint32_t i = 0; i < kMaxCpus && !any; ++i) {
      const SccTcb* t = __atomic_load_n(&gDomRun[i].t, __ATOMIC_ACQUIRE);
      any = t != nullptr && t != self && DomDoomedRunnable(t);
    }
    if (!any) return;
    if (rdtsc() > give_up) PANIC("K5 step 3: a CPU still runs a victim after 1 s (the IPI is T3's)");
    __asm__ volatile("pause");
  }
}

[[noreturn]] void DomParkKilled(SccTcb* self) {
  __asm__ volatile("cli" ::: "memory");
  Cpu& c = ThisCpu();
  if (c.current != self || !Reap(c, self)) PANIC("K5: DomParkKilled not on the running, live thread");
  ++gK5ParkKilled;
  Schedule(c, self);
  PANIC("K5: a killed thread ran again");
  halt_forever();
}

void DomSpawnGuard(SccTcb* self) {
  // The new thread's HOME: K10 spawn h_D's target D, else the spawner's (K3).
  uint64_t target = DomK10SpawnTarget(self);
  uint64_t home = DomNewThreadHome(self);
  if (home == 0 || (__atomic_load_n(&reinterpret_cast<DomRecord*>(home)->hdr, __ATOMIC_ACQUIRE) & 0xFF) == kDomAlive)
    return;
  // A dying foreign D costs the spawner the spawn, not its life:
  // when the new home is not the spawner's HOME (spawn
  // h_D's target, or the chain top inside build h_D) and the spawner is not
  // doomed, go on. DomKSpawn re-tests D after alloc_tcb and takes `else`
  // (K10, dom_k10_x64.h); a plain spawn inside a build makes a victim that
  // RunnableOrReap reaps at its first dispatch.
  (void)target;
  bool foreign = home != __atomic_load_n(&self->home, __ATOMIC_ACQUIRE);
#if KRAKEN_DOM_NEG == 3  // DOM_NEG=guard_no_target: the spawner parks (t5b and t6k must FAIL)
  foreign = false;
#endif
  if (foreign && !DomDoomed(self)) return;
  DomParkKilled(self);
}

#if KRAKEN_DOM_SELFTEST >= 3
void DomK5ThreadCounts(uint64_t out[6]) {
  IrqOff off;
  out[0] = gK5Reaped;
  out[1] = gK5Deferred;
  out[2] = gK5Freed;
  out[3] = gK5Rounds;
  out[4] = gK5VictimDispatches;
  out[5] = gK5ParkKilled;
}
#endif

void DomThreadKillReport() {
  DisplayString("domains: K5 threads: reaped ");
  DisplayUint64(gK5Reaped);
  DisplayString(" (pick ");
  DisplayUint64(gK5ReapPick);
  DisplayString(", wake ");
  DisplayUint64(gK5ReapWake);
  DisplayString(", bound ");
  DisplayUint64(gK5ReapBound);
  DisplayString(", parked killed ");
  DisplayUint64(gK5ParkKilled);
  DisplayString("), capped picks ");
  DisplayUint64(gK5Capped);
  DisplayString(", stacks deferred ");
  DisplayUint64(gK5Deferred);
  DisplayString(", freed ");
  DisplayUint64(gK5Freed);
  DisplayString(", ack rounds ");
  DisplayUint64(gK5Rounds);
#if KRAKEN_DOM_SELFTEST >= 3
  DisplayString(", victim dispatches ");
  DisplayUint64(gK5VictimDispatches);
#endif
  DisplayString("\n");
}
#endif

#if KRAKEN_DRIVE_POLICY && KRAKEN_DRIVE_C3
// The drive's TF single-step: after the in-cycle section, so that no line of it moves (a
// build without DRIVE_STEP keeps the same objects, PANIC lines included).
namespace {
/* The drive's TF single-step (DRIVE_STEP=on|all|refuse, build.sh), and
   the checks that go with it.
   - The TF single-step . Where a drive finds no
     successor (a block with nNext 0, the lookup's 0 not at a safe point;
     the drive alone preempts it mid-block), the thread is single-stepped: TF in
     the frame it resumes from (the interrupt's, or the TCB's at a
     mid-block dispatch). Each single-step #DB (DriveDb, DriveStep) asks
     the lookup again: {pc} is a stop, and the thread is preempted there
     WITHOUT at_safe_point (a step's stop may lie inside a fused
     test-and-access, so no checkpoint may take it);
     1 or 2 stops hand the thread to the breakpoints (the drive goes on as
     a breakpoint drive's); no successor, or a trampoline (its jmp leads into the kernel),
     steps on. A step into kernel code (a trampoline's jmp to a routine's
     entry) ends it at once: TF is cleared at that #DB, so exactly one
     kernel instruction ran under TF (any later kernel #DB would
     find no step live and stop the system), and the routine's return
     yields (a full routine; a leaf returns and the next check drives).
     At most DRIVE_STEP_MAX steps; then the thread is preempted mid-block
     (counted). On a CPU that runs a driver the step is refused and
     the thread preempted mid-block (counted): nothing marks a driver yet, so
     DRIVE_STEP=refuse makes every CPU one and tries a step at every
     drive, the refusal's test.
     DRIVE_STEP=all steps every drive (coverage: stepping reaches
     safe points that the breakpoints would, and trampolines).
   - TF hygiene: every exit from a step (a stop, a hand-off,
     the bound, a refused lookup, a kernel entry) clears TF in the frame,
     which is the live RFLAGS after the iretq or the saved one after
     ThreadPreemptTail; a step still live at a switch out is ended there
     (counted, want 0); and every switch out of a preempted thread checks
     its saved RFLAGS.TF is clear (DriveSavedPreempted3). THREAD_NEG=
     drive_tf_leak keeps TF at the exits that preempt, so that check must
     stop the system.
   - #DB: one entry for both causes. DR6.BS is a single-step,
     DR6.Bn a breakpoint only when the drive's DR7 enables it (any DR6.Bn may be
     set for breakpoints that are not enabled, SDM Vol. 3B 19.2.3: DR0/DR1
     keep an ended drive's stops); both may come in one #DB, and then the
     stop wins and the step ends. Each is counted.
   - The spawn child: its entry (the child stub's first address,
     scc_rt_thr_F) must be a listed safe point; at_safe_point is set when
     it is (counted: want none bad).
   - ms_ret: stops at morestack's ret label are counted.
   - RF: a thread resumed at an armed stop gets RF (counted, want 0: a
     thread at a stop is preempted, never driven). Not at an interrupt's
     return: an interrupt is taken before a code breakpoint's fault
     on the same instruction (SDM Vol. 3A 7.9, priorities 6 and 7), so
     the iretq must let the fault come.
   The IST 1 argument at DriveDbEntry (entry.asm) still holds: TF is set
   only in a unit thread's frame, every interrupt gate clears it for the
   handler, and a step ends at the first kernel instruction, which runs on
   the thread's stack (a routine's entry), never in an IST 1 frame. */
constexpr int kDriveStepMode = KRAKEN_DRIVE_STEP;  // 0 none, 1 on, 2 all, 3 refuse
constexpr uint64_t kDriveStepMax = KRAKEN_DRIVE_STEP_MAX;
// all and refuse try a step at every drive (refuse: each one refused).
constexpr bool kDriveStepEvery = kDriveStepMode == 2 || kDriveStepMode == 3;
constexpr uint64_t kRflagsTf = uint64_t{1} << 8;
constexpr uint64_t kRflagsRf = uint64_t{1} << 16;
constexpr uint64_t kDr6Bs = uint64_t{1} << 14;

uint64_t ReadDr0() {
  uint64_t v;
  __asm__ volatile("movq %%dr0, %0" : "=r"(v));
  return v;
}
uint64_t ReadDr1() {
  uint64_t v;
  __asm__ volatile("movq %%dr1, %0" : "=r"(v));
  return v;
}

// Whether this CPU runs a driver (none is marked yet; every CPU under
// DRIVE_STEP=refuse).
bool DriveCpuHasDriver(const Cpu&) { return kDriveStepMode == 3; }

#if defined(KRAKEN_DRIVE_PROBE)
/* DRIVE_STEP_PROBE (build.sh; tests only):
   - force (1, with DRIVE_STEP=on): every 4th drive that found stops
     begins a step instead of arming them, so the step's first #DB finds
     successors and hands them to the breakpoints (the hand-off).
   - both (2, with DRIVE_STEP=all): every step that finds successors also
     arms them (TF kept), so a step that lands on an armed stop brings
     DR6.BS and DR6.Bn in one #DB: the stop wins and the step ends.
     A step that ends any other way ends the drive with it.
   BSP-only counters (units run on the BSP), in their own line. */
constexpr int kDriveProbe = KRAKEN_DRIVE_PROBE;
uint64_t gProbeDrives, gProbeForced, gProbeArms, gProbeBothStops;
#endif

// morestack's ret label in the unit at pc, or 0.
uint64_t DriveMsRet(uint64_t pc) {
  SccGcUnit u;
  return SccGcFindUnit(pc, &u) >= 0 ? u.ms_ret : 0;
}

// rip at one of the live drive's armed stops: RF in *rflags, counted.
void DriveRfIfArmed(Cpu& c, uint64_t rip, uint64_t* rflags) {
  if (c.drive_active == 0) return;
  if (((c.drive_dr7 & 1) != 0 && rip == ReadDr0()) || ((c.drive_dr7 & 4) != 0 && rip == ReadDr1())) {
    *rflags |= kRflagsRf;
    ++c.drive_rf;
  }
}

// Ends the live step: TF out of *rflags. THREAD_NEG=drive_tf_leak keeps it
// at the exits that preempt (the switch out's check must catch it).
void DriveStepEnd(Cpu& c, uint64_t* rflags, bool preempts) {
#if KRAKEN_THREAD_NEG == 9
  if (!preempts) *rflags &= ~kRflagsTf;
#else
  (void)preempts;
  *rflags &= ~kRflagsTf;
#endif
  c.drive_step = 0;
  c.drive_step_n = 0;
}

// A step for the thread whose RFLAGS word is *rflags; false (the caller
// preempts mid-block) without DRIVE_STEP or on a driver's CPU.
bool DriveStepBegin(Cpu& c, uint64_t* rflags) {
  if (kDriveStepMode == 0) return false;
  if (DriveCpuHasDriver(c)) {
    ++c.drive_step_refuse;
    return false;
  }
  *rflags |= kRflagsTf;
  c.drive_step = 1;
  c.drive_step_n = 0;
  ++c.drive_step_starts;
  return true;
}

// A step ends with the thread preempted where it is: at a stop (not
// at_safe_point; DriveSavedPreempted3 checks) or mid-block.
void DriveStepPreempt(Cpu& c, uint64_t* frame, bool stop) {
  DriveStepEnd(c, &frame[2], true);
  c.drive_step_stop = stop ? 1 : 0;
  if (!PreemptNow(c, false)) c.drive_step_stop = 0;
}

/* One single-step #DB (DR6.BS, a step live; frame: the CPU's, rip first). */
void DriveStep(Cpu& c, uint64_t* frame, uint64_t rbp) {
  SccTcb* t = c.current;
  const uint64_t rip = frame[0], rsp = frame[3];
  ++c.drive_steps;
  if (InKernelImage(rip)) {  // one kernel instruction ran under TF, and no other will
    ++c.drive_step_kernel;
#if defined(KRAKEN_DRIVE_PROBE) && KRAKEN_DRIVE_PROBE == 2
    if (c.drive_active != 0) DriveEnd(c);
#endif
    DriveStepEnd(c, &frame[2], false);
    __atomic_store_n(&c.resched, 1, __ATOMIC_RELAXED);
    return;
  }
  if (t == nullptr || t->kernel_code != 0 || !SccPcInUnitCode(rip) || rsp < t->stack_base ||
      rsp >= t->stack_top) {
    DisplayString("drive: a single-step outside unit code on the thread's stack: rip ");
    DisplayUint64(rip);
    DisplayString("\n");
    PANIC("drive: stray single-step");
  }
  uint64_t out[2];
  int n = SccNextSafePointsForThread(rip, rbp, rsp, out, 2);
#if defined(KRAKEN_DRIVE_PROBE) && KRAKEN_DRIVE_PROBE == 2
  // DRIVE_STEP_PROBE=both: a step that ends here without the armed stop's
  // #DB ends the probe's drive with it (no drive reaches a switch).
  const bool probe_go_on = n > 0 && !(n == 1 && out[0] == rip) && c.drive_step_n + 1 < kDriveStepMax;
  if (!probe_go_on && c.drive_active != 0) DriveEnd(c);
#endif
  if (n == 1 && out[0] == rip) {  // a listed safe point: the step's stop
    ++c.drive_step_stops;
    if (rip == DriveMsRet(rip)) ++c.drive_ms_ret_stops;
    DriveStepPreempt(c, frame, true);
    return;
  }
  if (n > 0 && kDriveStepMode != 2) {  // the breakpoints take over
    ++c.drive_step_handoffs;
    DriveStepEnd(c, &frame[2], false);
    DriveArm(c, out, n);
    c.drive_mid = 0;
    DriveRfIfArmed(c, rip, &frame[2]);
    WriteDr7(c.drive_dr7);  // nothing runs between this and the #DB's iretq
    return;
  }
  if (n < 0 && n != kSccGcNoBlock) {
    ++c.drive_step_lookup_refused;
    DriveStepPreempt(c, frame, false);
    return;
  }
  // No successor, a trampoline, or DRIVE_STEP=all: one more step, bounded.
  if (++c.drive_step_n >= kDriveStepMax) {
    ++c.drive_step_max;
    DriveStepPreempt(c, frame, false);
    return;
  }
#if defined(KRAKEN_DRIVE_PROBE) && KRAKEN_DRIVE_PROBE == 2
  if (probe_go_on) {  // arm the successors too, TF kept: the next #DBs may be both
    ++gProbeArms;
    DriveArm(c, out, n);
    c.drive_mid = 0;
    WriteDr7(c.drive_dr7);  // IF=0 (#DB's interrupt gate): nothing runs before the iretq
  }
#endif
}

#if KRAKEN_SCHED_DRIVE
/* SCHED_DRIVE=1 (build.sh), the
   drive's debug mode: a unit thread is driven from block to block for the
   whole of its run, and switched out only at a stop.
   - Every dispatch (Resume) and every full routine's return into unit
     code (ThreadYieldAtReturn, which every such return now reaches:
     runtime_x64.h) arms the next stops: the successors of the block at a
     safe point (SccBlockSuccessors; a ret label's is the return address when
     that is a safe point, else its block's stops), or the drive's stops from mid-block. An interrupt's end in unit code
     with no drive live (after a leaf routine's return, which is not
     armed) starts one, the re-drive goes on as always, and the timer never
     preempts a unit thread.
   - A slice is 1 .. SCHED_DRIVE_BLOCKS stops, drawn at each dispatch from
     a xorshift64 seeded with SCHED_DRIVE_SEED (one interleaving per seed,
     up to the timer's interrupts). At a stop with blocks left the drive
     goes on from there; at the last one the thread is preempted there.
   - The watchdog is a deadline-queue entry (the timer queue,
     line_x64.cc, on the LAPIC/TSC-deadline timer that also ends slices;
     not the slice timer itself) every 100 ms, linked at the first
     dispatch: a fire that finds a drive live and no stop and no switch
     since the previous fire marks the CPU, and the same interrupt's end
     (ThreadPreemptCheck) prints the thread's pc and stops the system.
     THREAD_NEG=drive_no_redrive, the negative control, turns the re-drive
     off: a thread in a callee that spins until another thread acts never
     reaches the call's return address, and the watchdog must fire. */
constexpr uint64_t kSchedBlocks = KRAKEN_SCHED_DRIVE_BLOCKS;
constexpr uint64_t kSchedWatchdogUs = 100000;

void SchedWatchdogFire(TimerEntry* e) {
  Cpu& c = ThisCpu();
  const uint64_t progress = c.drive_stops + c.drive_step_stops + gSwitches;
  if (progress == c.sched_wd_seen && (c.drive_active | c.drive_step) != 0) c.sched_wd_fired = 1;
  c.sched_wd_seen = progress;
  ++c.sched_wd_checks;
  TimerLink(c, e, rdtsc() + UsTicks(kSchedWatchdogUs));
}

// A new slice for the thread being dispatched: its length in stops, and
// the watchdog's first link.
void SchedNewSlice(Cpu& c) {
  if (c.sched_rng == 0) c.sched_rng = KRAKEN_SCHED_DRIVE_SEED;
  c.sched_rng ^= c.sched_rng << 13;
  c.sched_rng ^= c.sched_rng >> 7;
  c.sched_rng ^= c.sched_rng << 17;
  c.sched_left = 1 + c.sched_rng % kSchedBlocks;
  if (c.sched_wd.fire != nullptr) return;
  c.sched_wd.fire = &SchedWatchdogFire;
  TimerLink(c, &c.sched_wd, rdtsc() + UsTicks(kSchedWatchdogUs));
  TimerRearm(c);
}

// Arms the next stops of a unit thread at (rip, rbp, rsp): the drive's from
// mid-block, the block's successors at a safe point. RF into *rflags when
// rip is one of them (a block that loops to itself), if rflags is given.
// True when a drive is live.
bool SchedArmAt(Cpu& c, uint64_t rip, uint64_t rbp, uint64_t rsp, uint64_t* rflags) {
  uint64_t out[2];
  int n = DriveStops(c, rip, rbp, rsp, out);
  if (n == 0 && out[0] == rip) n = SccBlockSuccessors(rip, rsp, out, 2);
  if (n <= 0) {
    ++c.sched_unarmed;
    return false;
  }
  DriveArm(c, out, n);
  c.drive_mid = 0;
  if (rflags != nullptr) DriveRfIfArmed(c, rip, rflags);
  return true;
}

/* A drive's stop with blocks left in the slice (DriveDb): the drive goes
   on from it (true), or false when the slice is over or the stop has no
   successor, and the stop preempts as a drive's. */
bool SchedGoOn(Cpu& c, uint64_t* frame, uint64_t rbp) {
  SccTcb* t = c.current;
  const uint64_t rip = frame[0], rsp = frame[3];
  if (t == nullptr || t->kernel_code != 0 || --c.sched_left == 0) {
    ++c.sched_slices;
    return false;
  }
  uint64_t here[2], out[2];
  if (SccNextSafePointsForThread(rip, rbp, rsp, here, 2) != 1 || here[0] != rip ||
      SccBlockSuccessors(rip, rsp, out, 2) <= 0) {
    ++c.sched_slices;
    return false;  // DriveStop checks the stop, and it preempts
  }
  ClearDr6();
  if (c.drive_mid != 0) ++c.drive_mid_stops;
  DriveEnd(c);
  ++c.drive_stops;
  ++c.sched_blocks;
  SchedArmAt(c, rip, rbp, rsp, &frame[2]);
  WriteDr7(c.drive_dr7);  // nothing runs between this and the #DB's iretq
  return true;
}
#endif
}  // namespace

/* #DB under DRIVE_STEP (entry.asm, DriveDbEntry, in place of DriveStop;
   IST 1, interrupts masked, DR7 already 0): a step, a stop, or both. */
extern "C" void DriveDb(uint64_t* frame, uint64_t rbp) {
  Cpu& c = ThisCpu();
  const uint64_t dr6 = ReadDr6();
  const uint64_t en = c.drive_active != 0 ? ((c.drive_dr7 & 1) | ((c.drive_dr7 >> 1) & 2)) : 0;
  const bool bs = (dr6 & kDr6Bs) != 0, bp = (dr6 & en) != 0;
  if (bs) ++c.drive_db_bs;
  if (bp) ++c.drive_db_bp;
  if (bs && bp) ++c.drive_db_both;
  if ((dr6 & 0xF & ~en) != 0) ++c.drive_db_stale;
  if (bs && !bp && c.drive_step == 0) {
    DisplayString("drive: a single-step with no step live: rip ");
    DisplayUint64(frame[0]);
    DisplayString(", dr6 ");
    DisplayUint64(dr6);
    DisplayString("\n");
    PANIC("drive: TF leaked");
  }
  if (bp) {  // the stop wins; a step live ends with it
#if defined(KRAKEN_DRIVE_PROBE) && KRAKEN_DRIVE_PROBE == 2
    if (bs && c.drive_step != 0) ++gProbeBothStops;
#endif
    if (c.drive_step != 0) DriveStepEnd(c, &frame[2], false);
    if (frame[0] == DriveMsRet(frame[0])) ++c.drive_ms_ret_stops;
#if KRAKEN_SCHED_DRIVE
    if (SchedGoOn(c, frame, rbp)) return;
#endif
    DriveStop(frame, rbp);  // reads and clears DR6
    return;
  }
  ClearDr6();
  if (bs) {
    DriveStep(c, frame, rbp);
    return;
  }
  DriveStop(frame, rbp);  // neither: not a drive's #DB, stops the system
}

/* KRAKEN_DRIVE_START under DRIVE_STEP: all (and refuse) step every drive;
   otherwise the in-cycle drive, and a step where it found no successor. */
bool DriveStart3(Cpu& c, SccTcb* t, const uint64_t* frame, uint64_t rbp) {
  uint64_t* f = const_cast<uint64_t*>(frame);  // the CPU's frame on IST 1
  if (kDriveStepEvery && t->kernel_code == 0) {
    DriveCycleStart(c);
    if (DriveWanted(c)) {
      uint64_t out[2];
      const uint64_t none0 = c.drive_none;
      int n = DriveStops(c, frame[0], rbp, frame[3], out);
      if (n < 0) {  // a trampoline, as DriveStart
        __atomic_store_n(&c.resched, 1, __ATOMIC_RELAXED);
        return true;
      }
      if ((n > 0 || c.drive_none != none0) && DriveStepBegin(c, &f[2])) return true;
      if (n == 0 && out[0] == frame[0]) {
        ++c.drive_at_sp;
        c.drive_sp_pending = 1;
      }
      return false;
    }
  }
#if defined(KRAKEN_DRIVE_PROBE) && KRAKEN_DRIVE_PROBE == 1
  // DRIVE_STEP_PROBE=force: every 4th drive with stops steps instead.
  if (t->kernel_code == 0 && DriveWanted(c)) {
    uint64_t out[2];
    const int n = SccNextSafePointsForThread(frame[0], rbp, frame[3], out, 2);
    if (n > 0 && !(n == 1 && out[0] == frame[0]) && (++gProbeDrives & 3) == 0 && DriveStepBegin(c, &f[2])) {
      ++gProbeForced;
      return true;
    }
  }
#endif
  const uint64_t none0 = c.drive_none;
  if (DriveStart(c, t, frame, rbp)) return true;
  return c.drive_none != none0 && DriveStepBegin(c, &f[2]);
}

/* KRAKEN_DRIVE_CONTINUE under DRIVE_STEP: a live step runs on to its end
   (its #DBs decide, DRIVE_STEP_MAX bounds it); a drive as without DRIVE_STEP. */
void DriveContinue3(Cpu& c, SccTcb* t, const uint64_t* frame, uint64_t rbp) {
  if (c.drive_step != 0) return;
#if KRAKEN_THREAD_NEG == 10
  return;  // THREAD_NEG=drive_no_redrive (SCHED_DRIVE): no re-drive
#endif
  DriveContinue(c, t, frame, rbp);
}

/* KRAKEN_DRIVE_RESUME_MID under DRIVE_STEP: the mid-block dispatch, with
   a step where the drive finds no successor (every one under all), TF in
   the TCB's RFLAGS for RuntimeEnterThread's iretq; RF at an armed stop. */
void DriveResumeMid3(Cpu& c, SccTcb* t) {
#if KRAKEN_THREAD_NEG == 7
  return;
#endif
#if KRAKEN_SCHED_DRIVE
  if (t->kernel_code != 0) return;
  SchedNewSlice(c);
  if ((KRAKEN_AT_SP_WORD(t) & 1) != 0) {  // at a stop: on from its block
    if (SchedArmAt(c, t->rip, t->gprs.rbp, t->gprs.rsp, &t->rflags)) {
      ++c.sched_dispatch_arms;
      WriteDr7(c.drive_dr7);
    }
    return;
  }
#endif
  if (kDriveStepEvery) {
    if (t->kernel_code != 0 || (KRAKEN_AT_SP_WORD(t) & 1) != 0 || !DriveWanted(c)) return;
    uint64_t out[2];
    const uint64_t none0 = c.drive_none;
    int n = DriveStops(c, t->rip, t->gprs.rbp, t->gprs.rsp, out);
    if ((n > 0 || c.drive_none != none0) && DriveStepBegin(c, &t->rflags)) ++c.drive_step_mid;
    return;
  }
  const uint64_t none0 = c.drive_none;
  DriveResumeMid(c, t);
  if (c.drive_active != 0) {
    DriveRfIfArmed(c, t->rip, &t->rflags);
    return;
  }
  if (c.drive_none != none0 && DriveStepBegin(c, &t->rflags)) ++c.drive_step_mid;
}

/* KRAKEN_DRIVE_SAVED_PREEMPTED under DRIVE_STEP: the in-cycle at_safe_point check, then
   a step's stop saved without it (counted if not) and no TF in
   the saved RFLAGS: TF there would step the thread from its next
   dispatch with no step live). */
void DriveSavedPreempted3(Cpu& c, SccTcb* t) {
  const bool stop = c.drive_step_stop != 0;
  c.drive_step_stop = 0;
  DriveSavedPreempted(c, t);
  if (stop && (KRAKEN_AT_SP_WORD(t) & 1) != 0) ++c.drive_step_sp_set;
  if ((t->rflags & kRflagsTf) != 0) {
    DisplayString("drive: TF set in a switched-out thread's saved RFLAGS: rip ");
    DisplayUint64(t->rip);
    DisplayString("\n");
    PANIC("drive: TF leaked");
  }
}

/* KRAKEN_DRIVE_SWITCH_OUT under DRIVE_STEP: the in-cycle one, and a step still live
   ends (TF out of the thread's saved RFLAGS; counted, want 0). */
void DriveEndAtSwitchOut3(Cpu& c) {
  DriveEndAtSwitchOut(c);
  if (c.drive_step == 0) return;
  if (c.current != nullptr) c.current->rflags &= ~kRflagsTf;
  c.drive_step = 0;
  c.drive_step_n = 0;
  ++c.drive_step_switch_end;
}

/* KRAKEN_DRIVE_IDLE under DRIVE_STEP: the in-cycle one, and no step live. */
void DriveAssertIdle3(Cpu& c, const char* where) {
  DriveAssertIdle(c, where);
  if (c.drive_step != 0) {
    DisplayString("drive: a step live across a switch at ");
    DisplayString(where);
    DisplayString("\n");
    PANIC("drive: step live across a switch");
  }
}

/* KRAKEN_DRIVE_CHILD (SccRtSpawn, interrupts masked): a unit thread's
   child starts at its entry, which must be a listed safe point;
   at_safe_point says so. */
void DriveChild3(SccTcb* t) {
  if (t->kernel_code != 0) return;
  Cpu& c = ThisCpu();
  uint64_t out[2];
  if (SccNextSafePointsForThread(t->rip, 0, t->gprs.rsp, out, 2) == 1 && out[0] == t->rip) {
    KRAKEN_AT_SP_WORD(t) |= 1;
    ++c.drive_child_ok;
  } else {
    KRAKEN_AT_SP_WORD(t) &= ~uint64_t{1};
    ++c.drive_child_bad;
  }
}

#if KRAKEN_SCHED_DRIVE
/* KRAKEN_DRIVE_CONTINUE under SCHED_DRIVE (ThreadPreemptCheck, after the
   queue's charge): the watchdog's mark stops the system with the pc; a
   live drive or step goes on; a unit thread in its code with none live is
   driven from here; a unit thread is never preempted by the timer (true).
   Kernel-made threads take the usual path (false). */
bool DriveSchedCheck3(Cpu& c, SccTcb* t, const uint64_t* frame, uint64_t rbp) {
  if (c.sched_wd_fired != 0) {
    DisplayString("drive: SCHED_DRIVE watchdog: no stop in 100 ms; rip ");
    DisplayUint64(frame[0]);
    DisplayString("\n");
    PANIC("drive: SCHED_DRIVE watchdog");
  }
  if ((c.drive_active | c.drive_step) != 0) {
    DriveContinue3(c, t, frame, rbp);
    return true;
  }
  if (t->kernel_code != 0) return false;
  const uint64_t rip = frame[0], rsp = frame[3];
  if (frame[1] == 0x08 && SccPcInUnitCode(rip) && rsp >= t->stack_base && rsp < t->stack_top &&
      SchedArmAt(c, rip, rbp, rsp, const_cast<uint64_t*>(&frame[2]))) {
    ++c.sched_starts;
  }
  return true;
}

/* KRAKEN_DRIVE_DISPATCH (Resume, before its switch on how): a unit thread
   resumed at its first instruction or at a routine's return gets a new
   slice and the stops from there (both are safe points); kSavedPreempted
   is DriveResumeMid3's. The routine's return address is at the saved
   %rsp (thread_rsp, runtime.asm; ThreadResumeAtCall's ret). DR7 now:
   interrupts are masked and kernel code never reaches a unit address. */
void DriveDispatch3(Cpu& c, SccTcb* t, int how) {
  if (t->kernel_code != 0 || how == kSavedPreempted || how == kSavedNone) return;
  SchedNewSlice(c);
  const uint64_t rsp = t->gprs.rsp;
  const uint64_t rip = how == kSavedFull ? t->rip : *reinterpret_cast<const uint64_t*>(rsp);
  if (SchedArmAt(c, rip, t->gprs.rbp, how == kSavedFull ? rsp : rsp + 8, nullptr)) {
    ++c.sched_dispatch_arms;
    WriteDr7(c.drive_dr7);
  }
}

/* KRAKEN_DRIVE_YIELD_STAYS (ThreadYieldAtReturn, no switch): the routine
   returns into unit code, at the return address at the saved %rsp; the
   stops from there. Interrupts are masked until the routine's entry code
   returns; an interrupt after that clears and sets DR7 as any. */
void DriveYieldStays3(Cpu& c) {
  SccTcb* t = c.current;
  if (t == nullptr || t->kernel_code != 0) return;
  const uint64_t rsp = t->gprs.rsp;
  if (SchedArmAt(c, *reinterpret_cast<const uint64_t*>(rsp), t->gprs.rbp, rsp + 8, nullptr)) {
    ++c.sched_return_arms;
    WriteDr7(c.drive_dr7);
  }
}
#endif

/* The drive's counts with the step's two lines (three with SCHED_DRIVE). */
void DriveReport3() {
  DriveReport();
  const Cpu& c = ThisCpu();
  DisplayString(kDriveStepMode == 1   ? "drive: step on"
                : kDriveStepMode == 2 ? "drive: step all"
                : kDriveStepMode == 3 ? "drive: step refuse"
                                      : "drive: step none");
  const uint64_t v[] = {c.drive_step_starts, c.drive_step_mid, c.drive_steps, c.drive_step_stops,
                        c.drive_step_handoffs, c.drive_step_max, c.drive_step_lookup_refused,
                        c.drive_step_refuse, c.drive_step_kernel, c.drive_step_switch_end,
                        c.drive_step_sp_set};
  const char* const name[] = {", begun ", " (mid-block ", "), single-steps ", ", at a safe point ",
                              ", to breakpoints ", ", at the bound ", ", refused lookups ",
                              ", refused on a driver's CPU ", ", kernel steps ", ", switch ends ",
                              ", stops with at_safe_point "};
  for (int i = 0; i < 11; ++i) {
    DisplayString(name[i]);
    DisplayUint64(v[i]);
  }
  DisplayString("\n");
  const uint64_t w[] = {c.drive_db_bs, c.drive_db_bp, c.drive_db_both, c.drive_db_stale,
                        c.drive_child_ok, c.drive_child_bad, c.drive_ms_ret_stops, c.drive_rf};
  const char* const wname[] = {"drive: #DB single-step ", ", breakpoint ", ", both ", ", stale bits ",
                               "; children at a safe point ", " (not ", "), ms_ret stops ", ", RF "};
  for (int i = 0; i < 8; ++i) {
    DisplayString(wname[i]);
    DisplayUint64(w[i]);
  }
  DisplayString("\n");
#if defined(KRAKEN_DRIVE_PROBE)
  DisplayString(kDriveProbe == 1 ? "drive: probe force, drives with stops " : "drive: probe both, drives with stops ");
  DisplayUint64(gProbeDrives);
  DisplayString(", steps forced ");
  DisplayUint64(gProbeForced);
  DisplayString(", arms under a step ");
  DisplayUint64(gProbeArms);
  DisplayString(", stops in a both #DB ");
  DisplayUint64(gProbeBothStops);
  DisplayString("\n");
#endif
#if KRAKEN_SCHED_DRIVE
  const uint64_t x[] = {c.sched_slices, c.sched_blocks, c.sched_starts, c.sched_dispatch_arms,
                        c.sched_return_arms, c.sched_unarmed, c.sched_wd_checks};
  const char* const xname[] = {"drive: sched slices ", ", blocks ", ", interrupt-end starts ",
                               ", dispatch arms ", ", return arms ", ", nothing to arm ",
                               ", watchdog checks "};
  for (int i = 0; i < 7; ++i) {
    DisplayString(xname[i]);
    DisplayUint64(x[i]);
  }
  DisplayString("\n");
#endif
}

/* KRAKEN_DRIVE_STOP_DIAG (DriveStop's "not a safe point" stop,
   before its PANIC): what the lookup said there, the stack word at %rsp,
   the stack's bounds and the first frame records. */
void DriveStopDiag3(const SccTcb* t, uint64_t rip, uint64_t rbp, uint64_t rsp) {
  uint64_t here[2] = {0, 0};
  const int n = SccNextSafePointsForThread(rip, rbp, rsp, here, 2);
  DisplayString(", lookup ");
  DisplayUint64(static_cast<uint64_t>(static_cast<int64_t>(n)));
  DisplayString(" -> ");
  DisplayUint64(here[0]);
  DisplayString(" ");
  DisplayUint64(here[1]);
  DisplayString(", rsp ");
  DisplayUint64(rsp);
  DisplayString(" [rsp] ");
  DisplayUint64(*reinterpret_cast<const uint64_t*>(rsp));
  DisplayString(", stack ");
  DisplayUint64(t->stack_base);
  DisplayString(" - ");
  DisplayUint64(t->stack_top);
  uint64_t fp = rbp;
  for (int k = 0; k < 6 && fp >= t->stack_base && fp + 16 <= t->stack_top && fp % 8 == 0; ++k) {
    const uint64_t* rec = reinterpret_cast<const uint64_t*>(fp);
    DisplayString("\n  fp ");
    DisplayUint64(fp);
    DisplayString(" ra ");
    DisplayUint64(rec[1]);
    fp = rec[0];
  }
}
#endif  // KRAKEN_DRIVE_POLICY && KRAKEN_DRIVE_C3

#if defined(KRAKEN_THREADS_SMP) && KRAKEN_THREADS_SMP
/* THREADS_SMP (smp_x64.cc): an AP's scheduler state at its join: an empty
   run queue, no thread, a save area. */
void ThreadsApInit() {
  IrqOff off;
  Cpu& c = ThisCpu();
  c.current = nullptr;
  SaveAreaReserve(c);
  RqInit(&c.rq, UsTicks(kLagBoundUs));
}

/* An AP's idle loop, interrupts masked but in the wait: the wake list is
   drained and the queue's pick runs, or the CPU waits for an interrupt (a
   wake or a call, the timer). Never returns. */
[[noreturn]] void ThreadsApIdle() {
  __asm__ volatile("cli" ::: "memory");
  Cpu& c = ThisCpu();
  DebugSetIdleStatus();
  for (;;) {
    DrainWakes(c); KRAKEN_DOM_CAPPED_DECL
    SccTcb* next = PickNext(c KRAKEN_DOM_SCHED_PICK_ARGS);
    if (next != nullptr) Resume(c, next); KRAKEN_DOM_IDLE(c)
    __asm__ volatile("sti; hlt; cli" ::: "memory");
  }
}
#endif  // KRAKEN_THREADS_SMP
