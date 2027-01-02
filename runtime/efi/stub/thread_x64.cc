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
#include "ord_x64.h"  // SpinAcquire32, SpinRelease32: the defer lock; IrqSaveCli, IrqRestore; OrdLoad64
#include "ord_cpu_x64.h"  // IrqDisable, IdleStiHltCli, IrqWindow, TlbGateSelf
#include "smp_ord_x64.h"  // Xadd64, Xchg64, Cas64, OrdStore64; the counted defer lock
#include "stat_x64.h"  // the per-CPU statistics
#include "rseq_x64.h"  // RseqRestart: the drive skips windows; KRAKEN_RSEQ_TEST_PREEMPTED
#include "gc_driver_x64.h"  // GC_RECLAIM: the driver's TCB, the end's block
#include "zero_x64.h"  // the zero wait: ZeroQueue, ZeroResumed, ZeroDrop
void ZeroResume(SccTcb* t);      // the zero wait's resume, before park's take of the permit (below)
void ZeroPermitBack(SccTcb* t);  // and after it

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

// Changed only by locked adds (Xadd64) from any CPU, after ThreadsAddMain's store.
uint64_t gLive = 0;      // threads made runnable (main, spawns) and not exited
KRAKEN_RESERVE_COUNT_DECL  // scc_rt_thread_reserve's count: self-test images only (thread_x64.h)
// The report's counts, per CPU (stat_x64.h): each bumped with interrupts
// off on its own CPU. woken: threads the wake list made runnable;
// kernel_threads: KernelSpawn's; exits/kernel_exits: the exits of threads without/with kernel_code (the report sums both; kernel_exits is a tripwire: 0 in production).
struct alignas(64) ThreadStats {
  uint64_t spawns, exits, blocks, switches, idle_waits, yields, woken, kernel_threads, kernel_exits;
};
ThreadStats gThreadStats[kMaxCpus];  // kMaxCpus, not kStatCpus: stat_x64.h
ThreadStats& St() { return gThreadStats[StatCpu()]; }
uint64_t StSum(uint64_t ThreadStats::*f) {
  uint64_t n = 0;
  for (uint32_t i = 0; i < kStatCpus; ++i) n += StatLoad(&(gThreadStats[i].*f));
  return n;
}

/* Preemption (thread_x64.h): a slice of kSliceUs; a preemption that is due
   at a point where it may not happen (kernel code on the thread's stack)
   is tried again kRetryUs later. */
constexpr uint64_t kSliceUs = KRAKEN_SLICE_US;  // 1000 unless SLICE_US (build.sh)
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
constexpr uint64_t kWakeListed = 4;    // on its home's local wake list (smp_ord_x64.asm's WAKE_LISTED)
static_assert(kBoundFlags == 3 && kWakeListed == 4, "smp_ord_x64.asm: TCB_BOUND_FLAGS, WAKE_LISTED");
SccTcb*& BoundLink(SccTcb* t, BoundWord w) { return *reinterpret_cast<SccTcb**>(&t->kernel_spare[w]); }
uint64_t& BoundFlags(SccTcb* t) { return t->kernel_spare[kBoundFlags]; }

static_assert(offsetof(Cpu, slice_end) == 136 && offsetof(Cpu, timer_armed) == 144 && offsetof(Cpu, wake_remote) == KRAKEN_ASM_CPU_WAKE_REMOTE &&
                  offsetof(Cpu, preempt_pending) == 152 && offsetof(Cpu, preempt_area) == 160 && offsetof(Cpu, wake_head) == 96 && offsetof(Cpu, wake_head) == KRAKEN_ASM_CPU_WAKE_HEAD && offsetof(Cpu, rseq_fb_r) == KRAKEN_ASM_RSEQ_FB_R && offsetof(Cpu, rseq_fb_c) == KRAKEN_ASM_RSEQ_FB_C && offsetof(Cpu, rseq_fb_n) == KRAKEN_ASM_RSEQ_FB_N && offsetof(Cpu, rseq_fb_due) == KRAKEN_ASM_RSEQ_FB_DUE && offsetof(Cpu, rseq_fb_t) == KRAKEN_ASM_RSEQ_FB_T && offsetof(Cpu, rseq_fb_act) == KRAKEN_ASM_RSEQ_FB_ACT && offsetof(Cpu, rseq_fb_act) == KRAKEN_ORD_RSEQ_FB_ACT && offsetof(Cpu, rseq_fb_l) == KRAKEN_ASM_RSEQ_FB_L && offsetof(Cpu, rseq_rewinds) == KRAKEN_ASM_RSEQ_REWINDS && offsetof(Cpu, rseq_fb) == KRAKEN_ASM_RSEQ_FB && offsetof(Cpu, rseq_fb_overrun) == KRAKEN_ASM_RSEQ_FB_OVERRUN && offsetof(Cpu, rseq_fb_skipped) == KRAKEN_ASM_RSEQ_FB_SKIPPED && offsetof(Cpu, rseq_drive_hits) == KRAKEN_ASM_RSEQ_DRIVE_HITS && offsetof(Cpu, current) == KRAKEN_ASM_CPU_CURRENT && 8 * kRseqEStart == KRAKEN_ASM_RSEQ_E_START && 8 * kRseqECommit == KRAKEN_ASM_RSEQ_E_COMMIT && 8 * kRseqERestart == KRAKEN_ASM_RSEQ_E_RESTART && 8 * kRseqEFail == KRAKEN_ASM_RSEQ_E_FAIL && 8 * kRseqEKind == KRAKEN_ASM_RSEQ_E_KIND && offsetof(Cpu, cpu_word_992) == 992 && offsetof(Cpu, rseq_kwin) == KRAKEN_ASM_RSEQ_KWIN && offsetof(Cpu, rseq_k1) == KRAKEN_ASM_RSEQ_K1 && offsetof(Cpu, rseq_entries) == KRAKEN_ASM_RSEQ_ENTRIES,
              "entry.asm, runtime.asm and stub_x64.cc (ThreadWakeKick) use these %gs offsets; entry.asm and ord_x64.asm the RSEQ_* ones, entry.asm CPU_CURRENT and the table entry words RSEQ_E_* and the window counts (build.sh reads their equ lines)");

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
// the owner's list (a migration must hand an entry over explicitly).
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
   blocked gets kBoundExpired and is pushed on the local wake list as
   ThreadUnparkTcb pushes it (once: kWakeListed), but with no permit. The
   entry then follows the new head, whose deadline is still ahead. */
void BoundExpire(TimerEntry*) {
  Cpu& c = ThisCpu();
  uint64_t now = rdtsc();
  while (c.bound_head != nullptr && c.bound_head->kernel_spare[kBoundDeadline] <= now) {
    SccTcb* t = c.bound_head;
    BoundRemove(c, t);
    if (t->state != kThreadBlocked) continue; KRAKEN_DOM_BOUND_REAP(c, t)
    BoundFlags(t) |= kBoundExpired;
    if ((BoundFlags(t) & kWakeListed) != 0) continue;  // on the local list already
    // This CPU is t's home (its bound list is), interrupts masked, the only
    // writer of t's flags and of the local list: plain stores.
    BoundFlags(t) |= kWakeListed;
    t->wake_next = c.wake_head;
    c.wake_head = t;
    ++c.wake_pushes;
    c.resched = 1;  // this CPU's, interrupts masked
  }
  BoundFollowHead(c);
}

/* Park's take of the permit, for a thread that blocked in park and runs
   again: a return its bound ended with no permit is counted. Clears
   kBoundExpired. */
void ParkTake(Cpu& c, SccTcb* t) {
  // The home, interrupts masked, the only writer of t's permit: plain.
  uint64_t got = t->permit;
  t->permit = 0; KRAKEN_PARK_RACE_PARK(t, 4)
  if ((BoundFlags(t) & kBoundExpired) == 0) return;
  BoundFlags(t) &= ~kBoundExpired;
  if (got == 0) { KRAKEN_BOUND_RETURN_COUNT(t) ++c.bound_returns; }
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
  IrqOff() : rflags(IrqSaveCli()) {}
  ~IrqOff() { IrqRestore(rflags); }
  uint64_t rflags;
};

/* The thread's MXCSR and x87 control word into its TCB, where
   ThreadResumeAtCall loads them from. */
void SaveControl(SccTcb* t) {
  __asm__ volatile("stmxcsr %0\n  fnstcw %1" : "=m"(t->mxcsr), "=m"(t->fcw) : : "memory");
}

}  // namespace

// ThreadUnparkTcb's remote branch (smp_ord_x64.asm), interrupts masked,
// its claim of t's request word won: t pushed on the remote list of t's
// home (the request word's store, then the locked push), then the wake IPI
// (SendIpi exchanges the home's pending word after the push). A push on
// this CPU's own list (t's home read again after the claim is this CPU)
// sets the reschedule flag instead. An unpark from an interrupt handler on
// another CPU than t's home is counted. A run on one CPU has no other
// home.
extern "C" KRAKEN_SCC_ABI void ThreadUnparkRemote(SccTcb* t, uint32_t home, uint64_t in_handler) {
  Cpu& c = ThisCpu(); KRAKEN_SPAWN_NEG_DROP_WAKE(home, c)
  WakePushRemote(&gCpus[home].wake_remote, t);
  if (home == c.index) {
    c.resched = 1;  // this CPU's, interrupts masked
    return;
  }
  if (in_handler != 0) ++c.cross_handler_wakes;  // this CPU's, interrupts masked
  SendIpi(home, 0);
}

namespace {

/* Drains this CPU's wake lists (interrupts masked, this CPU the threads'
   home): clears the reschedule flag; takes the local list whole and, oldest
   push first, clears each thread's kWakeListed and, if it is still blocked
   with its permit set (or its bound expired), makes it runnable; a thread
   found not blocked, or with no permit, is dropped (a later unpark pushes
   it again, kWakeListed being clear). Then the remote list (DrainRemote). */
// The home's application of a remote request for t (interrupts masked):
// one permit, and t runnable if it is parked.
bool DrainApply(Cpu& c, SccTcb* t);
// The home's walk of its remote list (interrupts masked), DrainWakes'
// second half and park's first step.
void DrainRemote(Cpu& c);

void DrainWakes(Cpu& c) {
  c.resched = 0;  // this CPU's, interrupts masked
  // The local list: written only by this CPU with interrupts masked
  // (ThreadUnparkTcb's local branch, BoundExpire), so a plain take.
  SccTcb* t = c.wake_head;
  c.wake_head = nullptr;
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
    BoundFlags(t) &= ~kWakeListed;
    if (OrdLoad32(&t->cpu_home) != c.index) PANIC("thread: a wake on a CPU that is not the thread's home");
    KRAKEN_DOM_WAKE_REAP(c, t, next)
    if (t->state == kThreadBlocked && (t->permit != 0 || (BoundFlags(t) & kBoundExpired) != 0)) {
      KRAKEN_PARK_RACE_DIVERT(t, next) t->state = kThreadRunnable;
      StatAdd(&St().woken, 1);
      BoundRemove(c, t);
      Enqueue(c, t);
    }
    t = next;
  }
  DrainRemote(c);
}

/* The remote list: other CPUs push claimed requests with a locked
   compare-exchange; this CPU, only when a plain load sees the list
   non-empty, clears its wake IPI's pending word and then takes the whole
   list (one routine), then reads each request word: the next link first,
   then the request is cleared (an exchange) and applied, in this one
   interrupts-masked section. t takes the permit only later, on this CPU,
   so the clear comes before any take of it, and an unpark whose claim
   fails before the clear finds its permit applied. Taken newest first.
   A spawn homes t before t is named, so every request names this CPU. */
void DrainRemote(Cpu& c) {
  SccTcb* hand = nullptr; if (RemoteWork2(reinterpret_cast<uint64_t*>(&c.wake_remote), reinterpret_cast<uint64_t*>(&c.hand_remote)) == 0) return;
  SccTcb* t = IpiPendingClearThenTake2(&c.ipi_pending[0], &c.wake_remote, &c.hand_remote, &hand); ThreadDrainHand(c, hand);
  while (t != nullptr) {
    const uint64_t link = OrdLoad64(&t->remote_link);
    if ((link & 1) == 0) PANIC("thread: a remote wake list entry with no request");
    if (OrdLoad32(&t->cpu_home) != c.index) PANIC("thread: a remote wake on a CPU that is not the thread's home");
    SccTcb* const next = reinterpret_cast<SccTcb*>(link & ~uint64_t{1});
    RemoteClear(t);
    DrainApply(c, t);
    t = next;
  }
}

bool DrainApply(Cpu& c, SccTcb* t) {
  t->permit = 1;
  if (t->state != kThreadBlocked) return false;
  KRAKEN_DOM_APPLY_REAP(c, t)
  t->state = kThreadRunnable;
  StatAdd(&St().woken, 1);
  BoundRemove(c, t);
  Enqueue(c, t);
  return true;
}

/* Runs t (interrupts masked; t is runnable, on no list, not the thread
   whose routine is running): its FS base, and either its routine's return
   (kSavedAtCall: it blocked in park, so it takes its permit, the rest of
   park's work), its first instruction (kSavedFull) or the instruction it
   was preempted at (kSavedPreempted: its save area goes back to the pool
   first; RuntimeEnterThread restores from it before anything can take it).
   Never returns: the kernel stack's frames are dropped. */
[[noreturn]] void Resume(Cpu& c, SccTcb* t) { HeapBudgetGiveBack(); KRAKEN_PHASE_DISPATCH(c, t) KRAKEN_DOM_DISPATCH(c, t) KRAKEN_COLOUR_BD5(t) KRAKEN_DT_SWITCH(c, t) KRAKEN_GC_ONE_CPU(c, t) KRAKEN_MARK_TW_TIME_SWITCH(c, t)
  StatAdd(&St().switches, 1); KRAKEN_DRIVE_IDLE(c, "Resume"); KRAKEN_SMP_SWITCH_CHECK(c)
  wrmsr(kFsBaseMSR, reinterpret_cast<uint64_t>(t)); t->alloc_blk = KRAKEN_N1_BLK(c);
  c.current = t;
  SaveAreaReserve(c);
  // Others queued: t's next routine return asks the queue whether to yield
  // (ThreadYieldAtReturn), and so does its request's end (the slice).
  if (Others(c)) c.resched = 1;
  ArmSlice(c);
  t->state = kThreadRunning;
  SavedContext how = t->saved; KRAKEN_DRIVE_DISPATCH(c, t, how);
  t->saved = kSavedNone; KRAKEN_ALLOC_WAIT_RESUME(c, t, how)
  if (how == kSavedAtCall || how == kSavedAtYield) {
    // A thread that blocked in park takes its permit now, the rest of
    // park's work; a yield at a routine's return takes nothing.
    if (how == kSavedAtCall) { ZeroResume(t); ParkTake(c, t); ZeroPermitBack(t); } KRAKEN_ALLOC_WAIT_PERMIT(t) KRAKEN_YIELD_HOLD_TAKE(c, t, how)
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
    --c.save_held; KRAKEN_DRIVE_RESUME_MID(c, t); KRAKEN_PHASE_RESUME_MID(c)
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
void Schedule(Cpu& c, SccTcb* self) { KRAKEN_DRIVE_SWITCH_OUT(c); KRAKEN_MARK_TW_TIME_BLOCK(self)
  RqCharge(&c.rq, rdtsc());
  KRAKEN_DOM_LEAVE_CURR(c, self);
  bool waited = false;
  for (;;) {
    // The idle loop's test hooks too: once a CPU's zeroer runs, a CPU with nothing to run idles here (or in
    // ScheduleIdle), never again in ThreadsApIdle's loop. Empty outside their test images.
    KRAKEN_SMP_TEST_POLL() KRAKEN_PARK_RACE_AP_PRE() DrainWakes(c); KRAKEN_PARK_RACE_AP_POST() KRAKEN_DOM_CAPPED_DECL
    SccTcb* next = PickNext(c KRAKEN_DOM_SCHED_PICK_ARGS); KRAKEN_DOM_END_DUE(c)
    if (next == self) { KRAKEN_PHASE_DISPATCH(c, self) KRAKEN_DOM_DISPATCH(c, self) KRAKEN_COLOUR_BD5(self)
      self->state = kThreadRunning;
      self->saved = kSavedNone;
      ArmSlice(c);
      return;
    }
    if (next != nullptr) Resume(c, next); KRAKEN_DOM_IDLE(c) HeapBudgetGiveBack();
    // A wake that found nothing to run: an interrupt whose handler
    // unparked no blocked thread.
    if (waited) ++c.park_spurious;
    waited = true;
    StatAdd(&St().idle_waits, 1); KRAKEN_PARK_RACE_PARK(self, 5)
    KRAKEN_SMP_IDLE_ENTER(c) KRAKEN_COLOUR_IDLE_BEFORE() IdleStiHltCli(); KRAKEN_COLOUR_IDLE_AFTER() KRAKEN_SMP_IDLE_LEAVE(c) KRAKEN_STOP_POINT_C(c)
  }
}

}  // namespace

void ThreadsAddMain(SccTcb* t) {
  gLive = 1;
  IrqOff off;
  Cpu& c = ThisCpu();
  t->cpu_home = c.index;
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
    c.resched = 1;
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
    if (e->fire != nullptr) e->fire(e); KRAKEN_DT_STALE(c, e)
  }
  TimerRearm(c);
}

#if defined(KRAKEN_ALARM_SLOTS) && KRAKEN_ALARM_SLOTS
/* TIMER K1 and K2 (runtime_x64.h, slots 51, 53 and 54; only with
   KRAKEN_ALARM_SLOTS). A thread's alarm is its SccThreadStack::alarm entry,
   linked only in its home's deadline queue (the thread rearms on its home;
   homes do not change), with interrupts masked there: the rearm, the
   expiry, the exit and the reap are serialised by that. */
#if !defined(KRAKEN_ALARM_NEG)
#define KRAKEN_ALARM_NEG 0
#endif
constexpr uint64_t kUsPerSecond = 1000000;

/* The deadline's distance for d_us microseconds: ceil(d_us x TPS / 10^6),
   split so that no product overflows (the whole seconds times TPS, then
   the rest, under 10^6, times TPS, rounded up), for rearm's S + d_us
   while the result fits 64 bits. */
uint64_t AlarmTicks(uint64_t d_us) {
  uint64_t q = d_us / kUsPerSecond, r = d_us % kUsPerSecond;
  uint64_t ticks = q * gTicksPerSecond + (r * gTicksPerSecond + kUsPerSecond - 1) / kUsPerSecond;
#if KRAKEN_ALARM_NEG == 1
  ticks -= 1;  // ALARM_NEG=early_by_1: one tick short (k1 must FAIL)
#endif
  return ticks;
}

// The expiry, in the timer interrupt on the thread's home: its unpark, the
// local branch of ThreadUnparkTcb (no IPI: the entry is in the home's queue).
void AlarmFire(TimerEntry* e) { ThreadUnparkTcb(reinterpret_cast<SccTcb*>(e->arg)); }

/* Whole microseconds in `ticks` TSC ticks, rounded down: floor(ticks x
   10^6 / TPS), split as AlarmTicks is. r x 10^6 stays below 2^64 for
   TPS < 2^44; q x 10^6 for any 64-bit tick count once TPS >= 10^6 (a TSC
   of at least 1 MHz), since q <= 2^64 / TPS. */
uint64_t AlarmElapsedUs(uint64_t ticks) {
  uint64_t q = ticks / gTicksPerSecond, r = ticks % gTicksPerSecond;
#if KRAKEN_ALARM_NEG == 2
  return q * kUsPerSecond + (r * kUsPerSecond + gTicksPerSecond - 1) / gTicksPerSecond;  // ALARM_NEG=rearm_round_up (k3r must FAIL)
#else
  return q * kUsPerSecond + r * kUsPerSecond / gTicksPerSecond;
#endif
}

/* alarm_rearm (slot 54; runtime_x64.h). The refusal comes first and
   changes nothing. Then, with interrupts masked on the home, which
   serialises it with the expiry, the exit and the reap: the pending alarm
   leaves the queue whether or not its deadline has passed (one that is
   due but whose interrupt has not run yet is not left to fire), so after
   the call only the alarm it armed is pending. The TSC is read by
   LfenceRdtsc (smp_ord_x64.asm), so the reading is not taken before the
   caller's earlier instructions complete. The thread's clock words are
   its own and change only here: T = floor((now - origin) / tick-per-us)
   never decreases between calls (one core: the thread does not migrate),
   so e = min(T - S, cap) and S += e keep S <= T, and S == T after a
   return below the cap. */
KRAKEN_SCC_ABI int64_t SccRtAlarmRearm(uint64_t d_us) {
  SccTcb* self = CurrentTcb();
#if KRAKEN_ALARM_NEG == 4
  // ALARM_NEG=any_thread: the may-arm test dropped (k7' must FAIL).
  if (d_us != kAlarmNone && d_us > kAlarmMaxUs) return -1;
#else
  // The one production check: the may-arm word, which only spawn_flags sets.
  if (OrdLoad64(ThreadAlarmMayOf(self)) == 0 || (d_us != kAlarmNone && d_us > kAlarmMaxUs)) return -1;
#endif
  TimerEntry* e = ThreadAlarmOf(self);
  SccThreadStack* k = ThreadAlarmClockOf(self);
  IrqOff off;
  Cpu& c = ThisCpu();
  TimerUnlink(c, e);  // whatever its deadline
  const uint64_t now = LfenceRdtsc();
  if (k->alarm_t0 == 0) {
    k->alarm_t0 = now;
    k->alarm_s = 0;
  }
  const uint64_t s_entry = k->alarm_s;
  uint64_t el = AlarmElapsedUs(now - k->alarm_t0) - s_entry;
  if (el > kAlarmCapUs) el = kAlarmCapUs;
  k->alarm_s = s_entry + el;
  if (d_us != kAlarmNone) {
    e->fire = &AlarmFire;
    e->arg = reinterpret_cast<uint64_t>(self);
    TimerLink(c, e, k->alarm_t0 + AlarmTicks(s_entry + d_us));
  }
  TimerRearm(c);
  return static_cast<int64_t>(el);
}

// K2: the home core, a hint.
KRAKEN_SCC_ABI uint64_t SccRtHomeCore() { return CurrentTcb()->cpu_home; }

/* spawn_flags (slot 53) on t before its spawn, by its maker; the grant is t's may-arm word, which no other code writes (a racing
   call after t's spawn changes only it). spawn_on: core in the scheduler; t's spawn_pin := core + 1 (SpawnTarget sends t there). */
// spawn_on's bound: a core the scheduler runs (every x64 image is SMP; gCpuCount
// counts the CPUs started, at most kMaxCpus). A core at or past it would reach
// SpawnHandOver with no CPU behind it (SendIpi PANICs: the core_bound NEG).
// gCpuCount is fixed once the APs have started, before any unit runs.
extern "C" uint32_t gCpuCount;  // stub_x64.cc: the CPUs started
#define KRAKEN_SPAWN_CORE_OK(core) ((core) < gCpuCount)
KRAKEN_SCC_ABI int64_t SccRtSpawnFlags(uint64_t tcb, uint64_t flags, uint64_t core) {
  uint64_t a = tcb & ~kColourMask;
  auto* t = reinterpret_cast<SccTcb*>(a);
  if (!IsSlotTcb(a) || t->state != kThreadInit || (flags & ~(kSpawnMayArm | kSpawnCore)) != 0) return -1;
  if (!KRAKEN_DOM_TIMER_FLAGS_OK(CurrentTcb(), t)) return -1;
  if ((flags & kSpawnCore) != 0 && !KRAKEN_SPAWN_CORE_OK(core)) return -1;
  if ((flags & kSpawnMayArm) != 0) OrdStore64(ThreadAlarmMayOf(t), 1);
  if ((flags & kSpawnCore) != 0) *ThreadSpawnPinOf(t) = core + 1;  // read by this thread's SccRtSpawn only
  return 0;
}

/* The exit and the reap (on t's home, interrupts masked) take t's alarm
   out of the queue if it is there: inline, so that with no alarm armed
   they make no call (one load and one branch). The entry's queued word is
   written only on the home with interrupts masked, as here. */
#if KRAKEN_ALARM_NEG == 3
#define KRAKEN_ALARM_DROP(c, t)  // ALARM_NEG=no_reap_unlink (k5 must FAIL)
#else
#define KRAKEN_ALARM_DROP(c, t) \
  if (ThreadAlarmOf(t)->queued != 0) TimerUnlink(c, ThreadAlarmOf(t));
#endif
#else
// Without KRAKEN_ALARM_SLOTS slots 49-54 are absent (runtime_x64.cc), so no
// thread has an alarm and the exit and the reap test none.
#define KRAKEN_ALARM_DROP(c, t)
#endif  // KRAKEN_ALARM_SLOTS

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
   stack is short, and the timer tries again kRetryUs later. First, before
   any return, rule L's gate (TlbGateSelf): every interrupt's end is a flush
   point, so a laggard's wake (TlbLaggards, x64.h) bounds a tag's wait on a
   CPU whose one thread runs with no tick. tlb_seen's bit 63 is clear here:
   an interrupt that woke the idle wait ran the idle exit at its entry. */
extern "C" void ThreadPreemptCheck(const uint64_t* frame, uint64_t work KRAKEN_DRIVE_RBP_PARAM) {
#ifndef KRAKEN_TLB_NEG_no_tlb_bound  // TLB_NEG=no_tlb_bound (build.sh; TLB_SELFTEST=3 only): no gate here
  TlbGateSelf();
#endif
  Cpu& c = ThisCpu(); KRAKEN_MARK_TW_TIME_INTERRUPT() KRAKEN_DT_STALE_GUARD(c)
  SccTcb* t = c.current;
  if (t == nullptr || t->state != kThreadRunning) return; KRAKEN_STOP_POINT_A(c, t, frame)  // idle, or no thread yet
  bool wake = work != 0;  // wake_head | wake_remote, loaded by entry.asm (isr_standard_stub) after InterruptStub
  bool renewed = RqCharge(&c.rq, rdtsc());  // before any join: V counts its service
  if (wake) DrainWakes(c); KRAKEN_DTR_TICK(c, frame[0])
  if (renewed || c.slice_entry.queued == 0) ArmSlice(c); KRAKEN_PHASE_RETRY(c) KRAKEN_DRIVE_CONTINUE(c, t, frame);
  if (!KRAKEN_DT_WOULD_SWITCH(c) KRAKEN_STOP_FORCED KRAKEN_PHASE_FORCED KRAKEN_DOM_END_FORCED(c)) return;
#if KRAKEN_THREAD_NEG == 3
  // THREAD_NEG=no_preempt: the self-test's negative control never preempts.
  return;
#endif
  const uint64_t rip = frame[0], cs = frame[1], rflags = frame[2], rsp = frame[3];
  if (cs != 0x08 || (rflags & 0x200) == 0 || rsp < t->stack_base || rsp >= t->stack_top) {
    c.resched = 1;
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
  } HeapPreemptGuard(t->kernel_code, rip); KRAKEN_PHASE_ACCRUE(c) KRAKEN_DRIVE_START(c, t, frame);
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
  Cpu& c = ThisCpu(); KRAKEN_DRIVE_SWITCH_OUT(c); KRAKEN_DT_OUT(c, 1)
  SccTcb* self = c.current;
  ++c.save_held;
  self->state = kThreadRunnable;
  self->saved = kSavedPreempted; KRAKEN_DRIVE_SAVED_PREEMPTED(c, self); KRAKEN_PHASE_SWITCH_OUT(c, self) KRAKEN_RSEQ_TEST_PREEMPTED(self)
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
  IrqOff off; KRAKEN_STOP_POINT_B()
  Cpu& c = ThisCpu(); KRAKEN_YIELD_HOLD_PARK(c) KRAKEN_DT_YIELD(c)
  bool renewed = RqCharge(&c.rq, rdtsc());  // before any join: V counts its service
  DrainWakes(c);
  if (renewed || c.slice_entry.queued == 0) ArmSlice(c);
  if (!RqWouldSwitch(&c.rq) KRAKEN_STOP_FORCED KRAKEN_PHASE_FORCED KRAKEN_DOM_END_FORCED(c)) { KRAKEN_DRIVE_YIELD_STAYS(c); KRAKEN_DT_STAYS(c) return; }
  SccTcb* self = CurrentTcb(); KRAKEN_DRIVE_SWITCH_OUT(c); KRAKEN_DT_OUT(c, 2)
  StatAdd(&St().yields, 1);
  SaveControl(self);
  self->state = kThreadRunnable;
  self->saved = kSavedAtYield; KRAKEN_DRIVE_SAVED_AT_CALL(self); KRAKEN_PHASE_SWITCH_OUT(c, self)
  RqPutCurr(&c.rq);
  Resume(c, KRAKEN_DOM_PICK_OR_SELF(c, self));
}

uint64_t ThreadYields() { return StSum(&ThreadStats::yields); }

SccTcb* KernelSpawn(const void* entry, uint64_t arg, bool counted) {
  // The header of a TCB object for a thread with one scalar argument word.
  SccTcb* t = AllocSlot(3 | (kSccTcbFieldBytes / 8 + 1) << kHeaderNShift | uint64_t{1} << kHeaderLenShift,
                        false);
  uint64_t base = StackPoolTake(kSccStackBytes);
  if (base == 0) PANIC("KernelSpawn: no stack");
  t->stack_limit = base + kSccTcbHeadroom; KRAKEN_COLOUR_INIT_MASK(t)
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
  if (counted) Xadd64(&gLive, 1);  // a detached one never touches gLive (no +1 then -1 around another's last exit)
  StatAdd(&St().kernel_threads, 1);
  t->state = kThreadRunnable;
  Cpu& c = ThisCpu();
  t->cpu_home = c.index;  // homed where it is queued
  RqCharge(&c.rq, rdtsc());
  Enqueue(c, t);
#if KRAKEN_THREAD_NEG != 27  // THREAD_NEG=spawn_no_slice: the spawn arms no slice
  // As SccRtSpawn: the running thread asks the queue at its next routine return, or at its slice's end.
  // A CPU that ran one thread has no slice (tickless); it gets one here, so a running thread that makes
  // no routine call (a kernel thread's loop) gives the CPU up within a slice, not at an unrelated interrupt.
  c.resched = 1;
  if (c.slice_end == 0) StartSlice(c);
#endif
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

#if defined(KRAKEN_TID_TEST) && KRAKEN_TID_TEST
uint64_t PhaseGenNow();  // phase_x64.cc: gPhaseGen (TID_TEST needs PHASE_HS=1)
#endif
/* scc_rt_alloc_tcb(h, k) (slot 1): a slot (AllocSlot, a unit request: its
   pages all checked for first) holding one object of header h
   (allocF's layout: m trace words below the header at tcb - 8, then n
   scalar words, the TCB's first). No slot or too few pages outside the
   reserve is scc's `threads` abort. Returns the ThreadId: the TCB's address
   with the caller's good colour (runtime_x64.cc, ThreadIdOf), also the new
   TCB's id word. TID_TEST=1 (a test build) first
   prints the phase's generation and good colour (qemu_smoke.py --tid-test). */
KRAKEN_SCC_ABI uint64_t SccRtAllocTcb(uint64_t h, uint64_t k) {
  uint64_t ret = UnitReturnAddress();
  uint64_t n = (h >> kHeaderNShift) & ((uint64_t{1} << kHeaderNBits) - 1);
  uint64_t m = (h >> kHeaderMShift) & ((uint64_t{1} << kHeaderMBits) - 1);
  // Test-only (the no-hedge rule; kUnitChecks, runtime_x64.h):
  // scc passes k = 1 and tcbLayout's header, whose fit it checks at compile time.
  if (kUnitChecks && k != 1) UnitFault(kSccRtAllocTcb, ret, "a TCB is one object (k = 1)");
  if (kUnitChecks && (8 * n > offsetof(SccTcb, acting) || 8 * (m + 1) > kTcbPrefix ||
                      (h >> kHeaderLenShift) != 0)) {
    UnitFault(kSccRtAllocTcb, ret, "the TCB object does not fit its slot");
  }
  KRAKEN_DOM_SPAWN_SLOT(ret)
  SccTcb* t = AllocSlot(h | k << kHeaderLenShift, true);
  KRAKEN_DOM_SLOT_TAKEN(t) if (t == nullptr) UnitAbort(kAbortThreads, ret);  // the reserve is not the unit's
  const uint64_t mask = CurrentTcb()->bad_mask;
  ThreadMaskSet(t, mask);
#if defined(KRAKEN_TID_TEST) && KRAKEN_TID_TEST
  DisplayString("tid test: generation ");
  DisplayUint64(PhaseGenNow());
  DisplayString(" good ");
  DisplayUint64(PhaseGood() >> kColourShift);
  DisplayString("\n");
#endif
  return ThreadIdOf(t, mask);  // t->tid (ThreadMaskSet); TID_NEG=unwritten leaves tid 0, not this
}

/* scc_rt_thread_reserve() (slot 11): bare metal has no thread maximum; a
   spawn that memory refuses takes `threads` in alloc_tcb or thread_init. The
   index (SccTcb::index) has no runtime reader; self-tests count (thread_x64.h). */
KRAKEN_SCC_ABI uint64_t SccRtThreadReserve() {
  const uint64_t i = KRAKEN_RESERVE_COUNT(); KRAKEN_RESERVE_CAP(i)
  return i;
}

/* scc_rt_thread_init(tcb) (slot 12): as scc's threadInitF, a stack of class
   0 from the pool (none left: scc's stack abort) and self, limit, permit,
   exited, base and top; also its XSAVE area and stack state. Returns top. */
KRAKEN_SCC_ABI uint64_t SccRtThreadInit(uint64_t tcb) {
  uint64_t ret = UnitReturnAddress(); KRAKEN_KABI_SEEN(kSccRtThreadInit, tcb)
  uint64_t a = tcb & ~kColourMask;
  auto* t = reinterpret_cast<SccTcb*>(a);
  // Test-only: tcb is alloc_tcb's fresh result in the same spawn.
  if (kUnitChecks && (!IsSlotTcb(a) || t->state != kThreadAllocated)) {
    UnitFault(kSccRtThreadInit, ret, "not a fresh TCB");
  }
  KRAKEN_DOM_SPAWN_STACK(ret)
  uint64_t why = 0;
  uint64_t base = StackPoolTake(kSccStackBytes, &why);
  KRAKEN_DOM_SEG_TAKEN(base, kSccStackBytes) if (base == 0) {
    RecordAbortCause(why);
    UnitAbort(kAbortStack, ret);
  }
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
#include "thread_unrun_real_x64.h"  // GC_DRIVER_TEST=unrun_real (on this line: no line moves)
/* scc_rt_spawn(tcb, top, entry, arg, w1 .. w5) (slot 13; Scc/Lower/Raw.lean,
   spawnCall): six arguments in registers (System V), w3, w4 and w5 on the
   unit's stack, above the return address at the rsp the slot entry saved.
   The child starts at entry as a call would enter it (rsp = top - 8, at a
   return address word of 0; rbp 0, the end of the frame chain) with rdi =
   arg and rsi, rdx, rcx, r8, r9 = w1 .. w5, its parent's MXCSR and bad
   mask, when it first runs. Returns the child's slot index (> 0: slot 0 is
   main's). Under UNIT_CHECKS (a test build) also -1, which takes
   scc's `threads` branch, when tcb is not an initialised TCB or top is not
   its stack top. */
KRAKEN_SCC_ABI int64_t SccRtSpawn(uint64_t tcb, uint64_t top, uint64_t entry, uint64_t arg,
                                  uint64_t w1, uint64_t w2) {
  uint64_t a = tcb & ~kColourMask; KRAKEN_KABI_SEEN(kSccRtSpawn, tcb)
  auto* t = reinterpret_cast<SccTcb*>(a);
  // Test-only: tcb and top come from the same spawn's alloc_tcb and thread_init.
  if (kUnitChecks && (!IsSlotTcb(a) || t->state != kThreadInit || top != t->stack_top)) {
    RecordAbortCause(kCauseThreadsSpawnCheck);  // scc's `threads` branch aborts next
    return -1;
  }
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
  // Another CPU may read t's words without a lock once it sees t's home or
  // takes t off a hand-over list (ThreadUnparkTcb, the drain), so they are
  // collected here, on this CPU's stack, and SpawnPublish (smp_ord_x64.asm)
  // stores them, then state, then cpu_home, then (placed elsewhere) the
  // push, one NASM routine; the live count's locked add comes first in it.
  // The bad mask is the spawning thread's: the child starts in its phase.
  // The self-tests' children run kernel code (thread_x64.h, "Preemption").
  SpawnInit in{arg, w1, w2, w[0], w[1], w[2], top - 8, entry, self->bad_mask, InKernelImage(entry), nullptr};
  KRAKEN_DOM_HOME_SPAWN(t, self);
  KRAKEN_ZERO_XDOM_SPAWNED(t, self, arg, w1, w2, w[1])
  IrqOff off;
#if KRAKEN_DRIVE_C3  // the drive decision, counted; its bit is not published: a child's first dispatch (kSavedFull) reads none
  DriveChildFlags3(entry, top - 8, InKernelImage(entry), 0);
#endif
  in.live = KRAKEN_SPAWN_PUBLISH_LIVE;
  StatAdd(&St().spawns, 1);
  Cpu& c = ThisCpu(); KRAKEN_UNRUN_REAL_HOLD(c, t, &in, entry, static_cast<int64_t>((a - kSlotWindowBase) / kSlotStride)) KRAKEN_SMP_SPAWN_PLACE(c, t, &in, static_cast<int64_t>((a - kSlotWindowBase) / kSlotStride))
  SpawnPublish(t, &in, c.index, nullptr);  // homed where it is queued
  RqCharge(&c.rq, rdtsc());
  Enqueue(c, t);
  // The caller asks the queue at its next routine return whether to yield
  // to it, or at its slice's end if it makes none.
  c.resched = 1;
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
  // The home, interrupts masked: the requests it has received first, then
  // its own permit, plain (no other CPU writes it).
  DrainRemote(c);
  if (self->permit == 1 && KRAKEN_TIMER_TEST_FAST_OK(self)) {
    self->permit = 0;
    return;
  }
  SaveControl(self);
  self->gprs.rax = self->gprs.rdx = self->gprs.rcx = 0;  // park returns nothing
  self->saved = kSavedAtCall; KRAKEN_DRIVE_SAVED_AT_CALL(self); KRAKEN_PHASE_SWITCH_OUT(c, self)
  // Blocked, plain: no other CPU writes the permit, so there is no retake.
  // A request that arrives from now on is applied by Schedule's drain (an
  // IPI pending at its sti; hlt is taken there).
  self->state = kThreadBlocked; KRAKEN_PARK_RACE_PARK(self, 1)
  StatAdd(&St().blocks, 1); KRAKEN_PARK_RACE_PARK(self, 2) KRAKEN_TIMER_TEST_BLOCK(self)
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
   live thread's exit ends the process with status 0, as on Linux.
   Entered from SccRtExitThreadEntry (ord_x64.asm) with interrupts masked. */
extern "C" [[noreturn]] KRAKEN_SCC_ABI void ExitThreadIrqOff() {
  if (readrflags() & kRflagsIf) PANIC("scc_rt_exit_thread's body entered with interrupts on");  // kernel assertion
  SccTcb* self = CurrentTcb();
  StatAdd(self->kernel_code != 0 ? &St().kernel_exits : &St().exits, 1);  // one count per exit, before the last-exit test
  // The count goes down first (a locked add, as threads exit on several
  // CPUs): the exit that takes it from 1 to 0 is the last, and ends the
  // process on its own stack, which stays.
  if (KRAKEN_SPAWN_LIVE_DEC() == 1) SccRtExitProcess(0);
  KRAKEN_ALARM_DROP(ThisCpu(), self) KRAKEN_PHASE_EXIT(ThisCpu(), self) self->state = kThreadExited; KRAKEN_DOM_BUILD_EXIT(self)
  if (!KRAKEN_STACK_NEG_RELEASE(self)) PANIC("scc_rt_exit_thread: the thread's stack is not a pool range");
  StackTrimKick(); Schedule(ThisCpu(), self);  // the kick: rule L's trim, no lock held
  PANIC("an exited thread ran again");
  halt_forever();
}

extern "C" uint32_t gCpuCount;  /* stub_x64.cc: the CPUs started */ static uint64_t CpuSum(uint64_t Cpu::*f) { uint64_t s = 0; for (uint32_t j = 0; j < gCpuCount; ++j) s += OrdLoad64(&(gCpus[j].*f)); return s; }  // a per-CPU count over every CPU (the reports)

void ThreadReport() {
  if (StSum(&ThreadStats::spawns) == 0 && StSum(&ThreadStats::kernel_threads) == 0) return;
  DisplayString("threads: spawns ");
  DisplayUint64(StSum(&ThreadStats::spawns));
  DisplayString(", kernel threads ");
  DisplayUint64(StSum(&ThreadStats::kernel_threads));
  DisplayString(", exits ");
  DisplayUint64(StSum(&ThreadStats::exits) + StSum(&ThreadStats::kernel_exits));
  DisplayString(", blocks ");
  DisplayUint64(StSum(&ThreadStats::blocks));
  DisplayString(", switches ");
  DisplayUint64(StSum(&ThreadStats::switches));
  DisplayString(", idle waits ");
  DisplayUint64(StSum(&ThreadStats::idle_waits));
  DisplayString(", wakes pushed ");
  DisplayUint64(CpuSum(&Cpu::wake_pushes));
  DisplayString(", woken ");
  DisplayUint64(StSum(&ThreadStats::woken));
  DisplayString(", yields ");
  DisplayUint64(StSum(&ThreadStats::yields));
  const uint64_t slice = CpuSum(&Cpu::preempt_slice), wake = CpuSum(&Cpu::preempt_wake);  // every CPU's, as the sums above
  DisplayString(", preemptions ");
  DisplayUint64(slice + wake);
  DisplayString(" (slice ");
  DisplayUint64(slice);
  DisplayString(", wake ");
  DisplayUint64(wake);
  DisplayString("), save areas ");
  DisplayUint64(CpuSum(&Cpu::save_areas));
  DisplayString(", held ");
  DisplayUint64(CpuSum(&Cpu::save_held));
  DisplayString(", none free ");
  DisplayUint64(CpuSum(&Cpu::preempt_no_area));
  uint64_t cross = 0, placed = 0;
  for (uint32_t j = 0; j < gCpuCount; ++j) { cross += OrdLoad64(&gCpus[j].cross_handler_wakes); placed += OrdLoad64(&gCpus[j].spawns_remote); }
  DisplayString(", cross-CPU handler wakes ");
  DisplayUint64(cross); DisplayString(", spawns placed on another CPU "); DisplayUint64(placed);
  DisplayString(", kernel threads exited "); DisplayUint64(StSum(&ThreadStats::kernel_exits)); DisplayString("\n"); KRAKEN_COLOUR_IDLE_REPORT()
}

#if KRAKEN_DRIVE_POLICY
// The drive, last in the file so that no line above it moves (the PANIC
// lines of a build without it stay as they were).
static_assert(offsetof(Cpu, drive_active) == KRAKEN_DRIVE_ACTIVE_OFF && offsetof(Cpu, drive_dr7) == KRAKEN_DRIVE_ACTIVE_OFF + 8 &&
                  offsetof(Cpu, drive_routine_end) == KRAKEN_DRIVE_ACTIVE_OFF + 16,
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
   every switch in asserts none is live (DriveAssertIdle).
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
constexpr uint64_t kDriveRedriveUs = KRAKEN_DRIVE_REDRIVE_US;  int DriveCtAdd(Cpu& c, uint64_t rip, uint64_t* out, int n); void DriveCtKeep(Cpu& c, const uint64_t* out, int n); void DriveCtStop(Cpu& c, uint64_t rip); void DriveCtReport();  // the call-target stop, at the file's end
static_assert(KRAKEN_DRIVE_POLICY == 2, "DRIVE_POLICY: always is the one policy (build.sh)");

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

/* DriveStops' sequence filter: the entry holding stop a, unless a is an allocation block's start (then
   -1: kept). RSEQ_NEG=drive_drop_restart (a test build): the old filter, every stop in [restart, commit)
   dropped, a block's start included. */
#if defined(KRAKEN_RSEQ_NEG_DRIVE_DROP_RESTART)
#define KRAKEN_DRIVE_RSEQ_FILTER(w, a) (w)
#else
#define KRAKEN_DRIVE_RSEQ_FILTER(w, a) \
  ((w) >= 0 && RseqKind(static_cast<uint64_t>(w)) == kRseqKindAlloc && (a) == RseqStart(static_cast<uint64_t>(w)) \
       ? -1                                                                                                         \
       : (w))
#endif

/* The window (rseq_x64.h) whose [restart, commit) holds a, or -1: a bisect
   on the sorted restarts. The table is read-only once a unit runs. */
int RseqWindowAt(uint64_t a) {
  const uint64_t n = gRseqN;
  if (n == 0 || a < gRseqLo || a >= gRseqHi) return -1;
  uint64_t lo = 0, hi = n;  // the last restart <= a is in [lo, hi)
  while (hi - lo > 1) {
    const uint64_t mid = (lo + hi) / 2;
    if (RseqRestart(mid) <= a) lo = mid;
    else hi = mid;
  }
  return a < RseqCommit(lo) ? static_cast<int>(lo) : -1;
}

/* Where the thread at frame (rip, rsp) with rbp goes from here: 1 or 2
   stops in out (a drive), 0 to preempt it now (it is at a safe point, or a
   block with no successor, or the lookup refused: counted), or -1 when it
   is in a routine trampoline (not driven: its routine's entry ends it).
   With 0, out[0] is rip exactly when the thread is at a safe point. */
int DriveStops(Cpu& c, uint64_t rip, uint64_t rbp, uint64_t rsp, uint64_t* out) {
  out[0] = 0;
  int n = KRAKEN_DT_LK(c, 0, SccNextSafePointsForThread(rip, rbp, rsp, out, 2)); KRAKEN_DT_LOOKUP(c) n = DriveCtAdd(c, rip, out, n);
  if (n > 0) {  // no breakpoint inside a sequence (rseq_x64.h): dropped, counted
    // A stop at an allocation block's start is kept: it is a block entry with its own map, where nothing
    // of the block has run, and the block restarts there (restart == start, rseq_x64.h). Every other stop
    // in an entry's [restart, commit) is dropped, as before.
    int k = 0;
    for (int i = 0; i < n; ++i) {
      const int w = KRAKEN_DRIVE_RSEQ_FILTER(RseqWindowAt(out[i]), out[i]);
      if (w < 0) out[k++] = out[i];
    }
    if (k < n) ++c.drive_rseq_drops;
    if (k == 0) n = -1;  // refused, below
    else n = k;
  } DriveCtKeep(c, out, n);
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
  uint64_t out[2]; KRAKEN_DT_SITE(c, 4)
  int n = DriveStops(c, rip, rbp, rsp, out); KRAKEN_DTR_REDRIVE(c, rip, out, n)
  if (n > 0) {
    DriveArm(c, out, n);
    return;
  }
  DriveEnd(c);
  if (n == 0) {
    ++c.drive_redrive_at_sp;
    PreemptNow(c, out[0] == rip);
  } else {
    c.resched = 1;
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
  uint64_t out[2];
  int n = DriveStops(c, frame[0], rbp, frame[3], out); KRAKEN_DTR_DECIDE(c, frame[0], out, n)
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
    c.resched = 1;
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
  Cpu& c = ThisCpu(); KRAKEN_DT_STOP(c)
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
  if (KRAKEN_DT_LK(c, 2, SccNextSafePointsForThread(rip, rbp, rsp, here, 2)) != 1 ||
      here[0] != rip) {
    DisplayString("drive: a stop that is not a safe point: rip ");
    DisplayUint64(rip); KRAKEN_DRIVE_STOP_DIAG(t, rip, rbp, rsp);
    DisplayString("\n");
    PANIC("drive: stop not at a safe point");
  }
  if (c.drive_mid != 0) ++c.drive_mid_stops; DriveCtStop(c, rip);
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
  if (KRAKEN_DT_LK(c, 3, SccNextSafePointsForThread(t->rip, t->gprs.rbp, t->gprs.rsp, here, 2)) != 1 || here[0] != t->rip) {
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
  if (t->kernel_code != 0 || (KRAKEN_AT_SP_WORD(t) & 1) != 0) return;
  uint64_t out[2]; KRAKEN_DT_MID0(c)
  int n = DriveStops(c, t->rip, t->gprs.rbp, t->gprs.rsp, out);
  if (n <= 0) { KRAKEN_DT_MID1(c, 0) return; }  // at a safe point after all, no successor, refused, or a trampoline
  ++c.drive_mid_starts;
  DriveArm(c, out, n);
  c.drive_mid = 1;
  WriteDr7(c.drive_dr7); KRAKEN_DT_MID1(c, n)
}

/* The drive's counts (DRIVE_POLICY), every CPU's summed, after ThreadReport at the unit's end. */
void DriveReport() {
  // Each CPU counts its own drives; the report runs on one CPU, so it sums them (CpuSum).
  const uint64_t v[] = {CpuSum(&Cpu::drive_starts), CpuSum(&Cpu::drive_stops), CpuSum(&Cpu::drive_redrives), CpuSum(&Cpu::drive_redrive_at_sp),
                        CpuSum(&Cpu::drive_routine_end), CpuSum(&Cpu::drive_at_sp), CpuSum(&Cpu::drive_none), CpuSum(&Cpu::drive_tramp),
                        CpuSum(&Cpu::drive_refused), CpuSum(&Cpu::drive_no_area), CpuSum(&Cpu::drive_switch_end)};
  const char* const name[] = {"drive: starts ", ", stops ", ", re-drives ", " (at a safe point ",
                              "), routine ends ", ", at a safe point ", ", no successor ",
                              ", trampoline ", ", refused ", ", no save area ", ", switch ends "};
  DisplayString("drive: policy always\n");
  for (int i = 0; i < 11; ++i) {
    DisplayString(name[i]);
    DisplayUint64(v[i]);
  }
  DisplayString("\n");
  const uint64_t w[] = {CpuSum(&Cpu::drive_mid_starts), CpuSum(&Cpu::drive_mid_stops), CpuSum(&Cpu::drive_sp_saves), CpuSum(&Cpu::drive_sp_bad),
                        CpuSum(&Cpu::drive_off_cycle), CpuSum(&Cpu::drive_cycle_windows), CpuSum(&Cpu::drive_relinks)};
  const char* const wname[] = {"drive: mid-block dispatches ", ", their stops ", ", safe-point saves ",
                               " (not at one ", "), off-cycle preemptions ", ", cycle windows ",
                               ", re-drive relinks "};
  for (int i = 0; i < 7; ++i) {
    DisplayString(wname[i]);
    DisplayUint64(w[i]);
  }
  DisplayString("\n"); DriveCtReport();
}
#endif  // KRAKEN_DRIVE_POLICY

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
// ---- DOMAINS K5: the kill's thread side (domain_x64.h, "K5"; thread_x64.h,
// "DOMAINS K5"). At the end, called through macros on existing lines, so
// that a build without DOMAINS keeps every object byte for byte. ----
#include "domain_x64.h"  // DomDoomedRunnable, DomCycleStarts, the kill
#include "dom_k10_x64.h"  // DomK10SpawnTarget (the spawn guard)
namespace {
/* DOMAINS K5 (domain_x64.h, "K5"; the kill's steps 3 and 5), with interrupts
   masked on this CPU unless said otherwise.
   running[] (step 3, K1): each dispatch (Resume, and Schedule's own thread
   running on) publishes running[cpu] = t, a full fence, then re-checks
   t's HOME state (DomDispatch); idle publishes nullptr. DomStopVictims
   scans it after step 1's stamp and fence: the Dekker pair, so either
   the kill sees t running or the dispatch sees DYING. A dispatch that sees
   DYING is a run or queue site that missed RunnableOrReap: PANIC (the kill's
   step 5's assert). One 64-byte line per CPU, indexed by LAPIC id (the
   xAPIC limit, <= 255 ids; x2APIC would need more).
   The lazy reap (step 5): every site that runs or queues a thread calls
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
   steal site (SMP) must call RunnableOrReap too, and store its CPU's alloc_block in SccTcb::alloc_blk, as Resume does.
   Deferred stack free (stacks outlive the reap): a reaped thread's stack is never freed at
   its discovery; it joins gDeferNew, which closes into gDeferOld with a
   snapshot of every CPU's dispatch count, and gDeferOld is freed
   (ReleaseThreadStack) at a later dispatch once every CPU that ran a
   thread at the close has dispatched again or gone idle (the ack round)
   AND every cycle started by the close has ended (DomCycleEndedSince; no
   cycle runs before K7). The TCB slot stays (slots are never reused; a reused slot
   must zero acting/home/drive_flags and, with KRAKEN_ALARM_SLOTS, alarm_may, spawn_pin, alarm.queued then).
   Not covered until K4: refill and stack growth (morestack)
   of a victim do not test DYING; today's bump refill never sleeps (it
   panics at OOM), and no victim runs after step 1 on this CPU. */
struct alignas(64) DomRun {
  SccTcb* t;            // running[cpu]: what this CPU runs; nullptr when idle
  uint64_t dispatches;  // this CPU's dispatches, for the ack round
};
DomRun gDomRun[kMaxCpus]; static_assert(__builtin_offsetof(DomRun, t) == 0 && __builtin_offsetof(DomRun, dispatches) == 8, "dom_x64.asm's RUN_*");
constexpr uint32_t kDeadPerPick = 8;  // dead picks removed per call (the kill's step 5)
struct alignas(64) K5Stats {  // K5 counts bumped on the victim's home CPU, per CPU (stat_x64.h)
  uint64_t reaped, reap_pick, reap_wake, reap_bound, park_killed, capped, victim_dispatches; };  // last: DOM_SELFTEST>=3
K5Stats gK5Stats[kMaxCpus]; K5Stats& K5St() { return gK5Stats[StatCpu()]; }
uint64_t K5Sum(uint64_t K5Stats::*f) { return StatSum(gK5Stats, f); }
uint64_t gK5Deferred = 0, gK5Freed = 0, gK5Rounds = 0;  // under gDeferLock
uint32_t gDeferLock = 0;
SccTcb* gDeferNew = nullptr;  // reaped since the last close
SccTcb* gDeferOld = nullptr;  // closed; freed after its ack round and cycle end
uint64_t gDeferCycle = 0;     // the cycle-start count at the close
uint64_t gDeferSnap[kMaxCpus];  // each CPU's dispatches at the close; ~0: idle then
SccTcb*& DeferLink(SccTcb* t) { return *reinterpret_cast<SccTcb**>(&t->kernel_spare2[kDomDeferWord]); }
uint32_t CpuIndex(const Cpu& c) { return c.index; }
void DeferLock() { SpinAcquireCounted32(&gDeferLock); }
void DeferUnlock() { SpinReleaseCounted32(&gDeferLock); }

bool LiveState(ThreadState s) {
  return s == kThreadInit || s == kThreadRunnable || s == kThreadRunning || s == kThreadBlocked;
}

// The reap: the CAS live -> KILLED; true for the one that wins it.
bool Reap(Cpu& c, SccTcb* t) {
  // Every caller (PickNext, DrainWakes, BoundExpire) runs on t's home with
  // interrupts masked, the only CPU that changes t's state: a plain test
  // and store. Other CPUs only read it (an unpark's test).
  if (OrdLoad32(&t->cpu_home) != c.index) PANIC("thread: a reap off the thread's home");
  if (!LiveState(t->state)) return false;
  OrdStore64(reinterpret_cast<uint64_t*>(&t->state), kThreadKilled);
  if (Xadd64(&gLive, ~uint64_t{0}) == 1 && KRAKEN_GLIVE_NEG != 1) c.end_due = c.resched = 1;  // the last: KRAKEN_DOM_END_DUE
  StatAdd(&K5St().reaped, 1);
  if (t->saved == kSavedPreempted) {  // its save area is this CPU's
    SaveAreaGive(c, const_cast<uint8_t*>(t->xstate));
    --c.save_held;
  }
  t->saved = kSavedNone;
  BoundRemove(c, t); KRAKEN_ALARM_DROP(c, t)
  KRAKEN_ALLOC_WAIT_DROP(t)  // a thread reaped while waiting leaves the wait list
  ZeroDrop(t);  // and the zero wait's FIFO; a run it holds is given back
  DeferLock();
  DeferLink(t) = gDeferNew;
  gDeferNew = t;
  ++gK5Deferred;
  DeferUnlock();
  return true;
}

// RunnableOrReap (the kill's step 5): true if t may run or be queued; else t is
// a victim and is reaped (by this call or an earlier one).
bool RunnableOrReap(Cpu& c, SccTcb* t) {
  if (!DomDoomedRunnable(t)) return true;
  Reap(c, t);
  return false;
}

// The ack round: every CPU that ran a thread at the close has dispatched
// since, or is idle now. The K5 loops here and in DomStopVictims stop at
// gCpuCount, not kMaxCpus: the BSP gives each CPU its index (gCpuCount++,
// stub_x64.cc) before any AP starts, so no CPU at or past gCpuCount ever runs
// DomRunning, and its gDomRun[i].t stays nullptr (skipped by every loop).
bool AckDone() {
  for (uint32_t i = 0; i < gCpuCount; ++i) {
    if (gDeferSnap[i] == ~uint64_t{0}) continue;
    if (OrdLoad64(reinterpret_cast<uint64_t*>(&gDomRun[i].t)) == 0) continue;
    if (OrdLoad64(&gDomRun[i].dispatches) <= gDeferSnap[i]) return false;
  }
  return true;
}

// The deferred work, run when DomDispatchAsm's two loads (gDeferNew,
// gDeferOld; dom_x64.asm) saw either list set: everything else here is
// under gDeferLock.
void DeferPollSlow() {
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
    for (uint32_t i = 0; i < gCpuCount; ++i)
      gDeferSnap[i] = OrdLoad64(reinterpret_cast<uint64_t*>(&gDomRun[i].t)) != 0
                          ? OrdLoad64(&gDomRun[i].dispatches)
                          : ~uint64_t{0};
    gDeferCycle = DomCycleStarts();
  }
  DeferUnlock(); StackTrimKick();  // the reaped reservations' trim, after the unlock
}

}  // namespace

// The dispatch of t on this CPU (K1): publish, full fence, re-check.
void DomDispatch(Cpu& c, SccTcb* t) {
  // DomDispatchAsm (dom_x64.asm): the publish (XCHG, locked), so the re-check's loads come after it (11.2.2);
  const uint64_t f = DomDispatchAsm(&gDomRun[CpuIndex(c)], t, &gDeferNew, &gDeferOld);  // the re-check, dispatches, lists
#if KRAKEN_K5_NEG != 2
  if (f & kDomDispatchVictim) PANIC("K5: a victim reached dispatch (a run or queue site without RunnableOrReap)");
#endif
#if KRAKEN_DOM_SELFTEST >= 3
  if (f & kDomDispatchVictim) StatAdd(&K5St().victim_dispatches, 1);
#endif
  if (f & kDomDispatchDeferred) DeferPollSlow();
  DomAllocSwitch(c, t);  // K4: the allowance back, the charge record := t's
}

void DomIdle(Cpu& c) { OrdStore64(reinterpret_cast<uint64_t*>(&gDomRun[CpuIndex(c)].t), 0); DomAllocSwitch(c, nullptr); }

// The queue's pick with dead picks dropped (RunnableOrReap), at most
// kDeadPerPick per call. When the cap is spent and the next pick is dead
// too, it goes back, resched is set and the pick is fallback (the
// yielding or preempted thread, on the tree, if it is no victim) or
// nullptr with *capped set (Schedule then runs its idle path without HLT).
SccTcb* DomPickNext(Cpu& c, SccTcb* fallback, bool* capped) {
  KRAKEN_KR3_CAP_DECL(c) for (uint32_t dead = 0;;) {
    SccTcb* t = TcbOf(RqPickNext(&c.rq, rdtsc()));
#if KRAKEN_K5_NEG == 0
    if (t == nullptr || !DomDoomedRunnable(t)) return t;
#else
    // K5_NEG=no_reap_pick (1) and no_recheck (2): the pick does not reap.
    (void)fallback;
    (void)capped;
    return t;
#endif
    if (dead == KRAKEN_KR3_CAP) { KRAKEN_KR3_CAP_FIRED(c)
      RqPutCurr(&c.rq);
      StatAdd(&K5St().capped, 1);
      c.resched = 1;
      if (fallback != nullptr && !DomDoomedRunnable(fallback)) {
        RqTakeNode(&c.rq, &fallback->rq, rdtsc());
        return fallback;
      }
      if (capped != nullptr) *capped = true;
      return nullptr;
    }
    Reap(c, t);
    RqDropCurr(&c.rq);
    StatAdd(&K5St().reap_pick, 1);
    ++dead;
  }
}

bool DomRunnableOrReap(Cpu& c, SccTcb* t, uint32_t site) {
  if (RunnableOrReap(c, t)) return true;
  if (site == 1) StatAdd(&K5St().reap_wake, 1);
  if (site == 2) StatAdd(&K5St().reap_bound, 1);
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
  KRAKEN_KR3_POS(c, 1) SccTcb* next = DomPickNext(c, self, nullptr); KRAKEN_KR3_POS(c, 0) KRAKEN_DOM_END_DUE(c)
  if (next == nullptr) { KRAKEN_KICK_IDLE(c, self) PANIC("K5: a preempted or yielding victim with nothing else to run (a remote kill is T3's)"); }
  return next;
}

void DomRunning(Cpu& c, SccTcb* t) { OrdStore64(reinterpret_cast<uint64_t*>(&gDomRun[CpuIndex(c)].t), reinterpret_cast<uint64_t>(t)); DomAllocSwitch(c, t); }
void DomStopVictims(const SccTcb* self) {
  uint64_t give_up = rdtsc() + gTicksPerSecond; KRAKEN_KILL_KICKS_DECL
  for (;;) {
    bool any = false;
    for (uint32_t i = 0; i < gCpuCount && !any; ++i) {  // gCpuCount: AckDone's comment
      const SccTcb* t = reinterpret_cast<const SccTcb*>(OrdLoad64(reinterpret_cast<uint64_t*>(&gDomRun[i].t)));
      any = t != nullptr && t != self && DomDoomedRunnable(t);
    }
    if (!any) return; KRAKEN_KILL_KICKS(self)
    if (rdtsc() > give_up) PANIC("K5 step 3: a CPU still runs a victim after 1 s (the IPI is T3's)");
    __asm__ volatile("pause");
  }
}

extern "C" [[noreturn]] KRAKEN_SCC_ABI void DomParkKilledIrqOff(SccTcb* self) {
  if (readrflags() & kRflagsIf) PANIC("K5: DomParkKilled's body entered with interrupts on");  // kernel assertion
  Cpu& c = ThisCpu();
  if (c.current != self || !Reap(c, self)) PANIC("K5: DomParkKilled not on the running, live thread");
  StatAdd(&K5St().park_killed, 1);
  Schedule(c, self);
  PANIC("K5: a killed thread ran again");
  halt_forever();
}

void DomSpawnGuard(SccTcb* self) {
  // The new thread's HOME: K10 spawn h_D's target D, else the spawner's (K3).
  uint64_t target = DomK10SpawnTarget(self);
  uint64_t home = DomNewThreadHome(self);
  if (home == 0 || (OrdLoad64(&reinterpret_cast<DomRecord*>(home)->hdr) & 0xFF) == kDomAlive)
    return;
  // A dying foreign D costs the spawner the spawn, not its life (the build
  // rule, generalised): when the new home is not the spawner's HOME (spawn
  // h_D's target, or the chain top inside build h_D) and the spawner is not
  // doomed, go on. DomKSpawn re-tests D after alloc_tcb and takes `else`
  // (K10 item 8, p3); a plain spawn inside a build makes a victim that
  // the lazy reap takes at its first dispatch.
  (void)target;
  bool foreign = home != OrdLoad64(&self->home);
#if KRAKEN_DOM_NEG == 3  // DOM_NEG=guard_no_target: the spawner parks (t5b and t6k must FAIL)
  foreign = false;
#endif
  if (foreign && !DomDoomed(self)) return;
  DomParkKilled(self);
}

#if KRAKEN_DOM_SELFTEST >= 3
void DomK5ThreadCounts(uint64_t out[6]) {
  IrqOff off;
  out[0] = K5Sum(&K5Stats::reaped);
  out[1] = gK5Deferred;
  out[2] = gK5Freed;
  out[3] = gK5Rounds;
  out[4] = K5Sum(&K5Stats::victim_dispatches);
  out[5] = K5Sum(&K5Stats::park_killed);
}
#endif

void DomThreadKillReport() {
  DisplayString("domains: K5 threads: reaped ");
  DisplayUint64(K5Sum(&K5Stats::reaped));
  DisplayString(" (pick ");
  DisplayUint64(K5Sum(&K5Stats::reap_pick));
  DisplayString(", wake ");
  DisplayUint64(K5Sum(&K5Stats::reap_wake));
  DisplayString(", bound ");
  DisplayUint64(K5Sum(&K5Stats::reap_bound));
  DisplayString(", parked killed ");
  DisplayUint64(K5Sum(&K5Stats::park_killed));
  DisplayString("), capped picks ");
  DisplayUint64(K5Sum(&K5Stats::capped));
  DisplayString(", stacks deferred ");
  DisplayUint64(gK5Deferred);
  DisplayString(", freed ");
  DisplayUint64(gK5Freed);
  DisplayString(", ack rounds ");
  DisplayUint64(gK5Rounds);
#if KRAKEN_DOM_SELFTEST >= 3
  DisplayString(", victim dispatches ");
  DisplayUint64(K5Sum(&K5Stats::victim_dispatches));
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
     a hit bit a breakpoint only when the drive's DR7 enables it (hit bits may be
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
     DR6.BS and a hit bit in one #DB: the stop wins and the step ends.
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
    c.resched = 1;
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
  int n = 0;
  bool looked = false;
#ifndef KRAKEN_RSEQ_NEG_DRIVE_STEP_WINDOW
  // In a window (after DriveDbEntry's rewind): stepped, it would rewind at
  // every step. The window runs at full speed instead, to its commit or its
  // fail target, armed; the step resumes there (DriveDb, drive_rseq_over).
  // RSEQ_NEG=drive_step_window: stepped on. An allocation block's start
  // (DriveStops' exception) is the step's stop when it is one (its own
  // lookup is {rip}: a map key, which it is only when another label shares
  // it); otherwise the block runs at full speed too, since a step on from
  // the start would enter it and be rewound to it at every step.
  // drive_step_n kept: DRIVE_STEP_MAX bounds the whole step.
  int w = RseqWindowAt(rip);
  if (w >= 0 && KRAKEN_DRIVE_RSEQ_FILTER(w, rip) < 0) {
    n = SccNextSafePointsForThread(rip, rbp, rsp, out, 2);
    looked = true;
    if (n == 1 && out[0] == rip) w = -1;
  }
  if (w >= 0) {
    frame[2] &= ~kRflagsTf;
    c.drive_step = 0;
    const uint64_t to[2] = {RseqCommit(w), RseqFail(w)};
    DriveArm(c, to, 2);
    c.drive_mid = 0;
    c.drive_rseq_over = 1;
    ++c.drive_rseq_overs;
    WriteDr7(c.drive_dr7);  // nothing runs between this and the #DB's iretq
    return;
  }
#endif
  if (!looked) n = SccNextSafePointsForThread(rip, rbp, rsp, out, 2);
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
     on this CPU since the previous fire marks it; the same interrupt's end judges
     it: unit code interrupted stops the system, kernel code clears it.
     THREAD_NEG=drive_no_redrive, the negative control, turns the re-drive
     off: a thread in a callee that spins until another thread acts never
     reaches the call's return address, and the watchdog must fire. */
constexpr uint64_t kSchedBlocks = KRAKEN_SCHED_DRIVE_BLOCKS;
constexpr uint64_t kSchedWatchdogUs = 100000;

void SchedWatchdogFire(TimerEntry* e) {
  Cpu& c = ThisCpu();
  const uint64_t progress = c.drive_stops + c.drive_step_stops + StatLoad(&St().switches);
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
  if (bp && c.drive_rseq_over != 0) {  // a window stepped over: the step resumes here
    ClearDr6();
    c.drive_rseq_over = 0;
    DriveEnd(c);
    frame[2] |= kRflagsTf;
    c.drive_step = 1;
    DriveStep(c, frame, rbp);
    return;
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
    {
      uint64_t out[2];
      const uint64_t none0 = c.drive_none;
      int n = DriveStops(c, frame[0], rbp, frame[3], out);
      if (n < 0) {  // a trampoline, as DriveStart
        c.resched = 1;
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
  if (t->kernel_code == 0) {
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
  if (c.drive_step != 0 || c.drive_rseq_over != 0) return;  // a window stepped over: its #DB resumes the step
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
    if (t->kernel_code != 0 || (KRAKEN_AT_SP_WORD(t) & 1) != 0) return;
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
  c.drive_rseq_over = 0;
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
uint64_t DriveChildFlags3(uint64_t rip, uint64_t rsp, uint64_t kernel_code, uint64_t flags) {
  if (kernel_code != 0) return flags;
  Cpu& c = ThisCpu();
  uint64_t out[2];
  if (SccNextSafePointsForThread(rip, 0, rsp, out, 2) == 1 && out[0] == rip) {
    ++c.drive_child_ok;
    return flags | 1;
  }
  ++c.drive_child_bad;
  return flags & ~uint64_t{1};
}
void DriveChild3(SccTcb* t) { KRAKEN_AT_SP_WORD(t) = DriveChildFlags3(t->rip, t->gprs.rsp, t->kernel_code, KRAKEN_AT_SP_WORD(t)); }

#if KRAKEN_SCHED_DRIVE
/* KRAKEN_DRIVE_CONTINUE under SCHED_DRIVE (ThreadPreemptCheck, after the queue's charge): the watchdog's mark (judged:
   SchedWdJudge, at the file's end) stops the system with the pc; a live drive or step goes on; a unit thread in its code
   with none live is driven from here; a unit thread is never preempted by the timer (true). Kernel-made threads: false.
   A mark found in kernel code is cleared and counted (kernel skips), not judged.
   SCHED_WD_KSPIN=1 is the test image for that (SchedWdKspin, at the file's end). */
bool DriveSchedCheck3(Cpu& c, SccTcb* t, const uint64_t* frame, uint64_t rbp) {
  if (c.sched_wd_fired != 0 && SchedWdJudge(c, t, frame)) {
    DisplayString("drive: SCHED_DRIVE watchdog: no stop in 100 ms; rip "); DisplayUint64(frame[0]);
    DisplayString(" in unit code, kernel skips "); DisplayUint64(c.sched_wd_kernel_skips);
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
  // Every CPU's counts, as DriveReport's (CpuSum).
  DisplayString(kDriveStepMode == 1   ? "drive: step on"
                : kDriveStepMode == 2 ? "drive: step all"
                : kDriveStepMode == 3 ? "drive: step refuse"
                                      : "drive: step none");
  const uint64_t v[] = {CpuSum(&Cpu::drive_step_starts), CpuSum(&Cpu::drive_step_mid), CpuSum(&Cpu::drive_steps), CpuSum(&Cpu::drive_step_stops),
                        CpuSum(&Cpu::drive_step_handoffs), CpuSum(&Cpu::drive_step_max), CpuSum(&Cpu::drive_step_lookup_refused),
                        CpuSum(&Cpu::drive_step_refuse), CpuSum(&Cpu::drive_step_kernel), CpuSum(&Cpu::drive_step_switch_end),
                        CpuSum(&Cpu::drive_step_sp_set)};
  const char* const name[] = {", begun ", " (mid-block ", "), single-steps ", ", at a safe point ",
                              ", to breakpoints ", ", at the bound ", ", refused lookups ",
                              ", refused on a driver's CPU ", ", kernel steps ", ", switch ends ",
                              ", stops with at_safe_point "};
  for (int i = 0; i < 11; ++i) {
    DisplayString(name[i]);
    DisplayUint64(v[i]);
  }
  DisplayString("\n");
  const uint64_t w[] = {CpuSum(&Cpu::drive_db_bs), CpuSum(&Cpu::drive_db_bp), CpuSum(&Cpu::drive_db_both), CpuSum(&Cpu::drive_db_stale),
                        CpuSum(&Cpu::drive_child_ok), CpuSum(&Cpu::drive_child_bad), CpuSum(&Cpu::drive_ms_ret_stops), CpuSum(&Cpu::drive_rf)};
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
  // Kernel skips: every CPU's (each its own CPU's count), as are the other counts here (CpuSum).
  uint64_t skips = 0;
  for (uint32_t j = 0; j < kMaxCpus; ++j) skips += OrdLoad64(&gCpus[j].sched_wd_kernel_skips);
  const uint64_t x[] = {CpuSum(&Cpu::sched_slices), CpuSum(&Cpu::sched_blocks), CpuSum(&Cpu::sched_starts), CpuSum(&Cpu::sched_dispatch_arms),
                        CpuSum(&Cpu::sched_return_arms), CpuSum(&Cpu::sched_unarmed), CpuSum(&Cpu::sched_wd_checks), skips};
  const char* const xname[] = {"drive: sched slices ", ", blocks ", ", interrupt-end starts ",
                               ", dispatch arms ", ", return arms ", ", nothing to arm ",
                               ", watchdog checks ", ", kernel skips "};
  for (int i = 0; i < 8; ++i) { DisplayString(xname[i]); DisplayUint64(x[i]); }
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

/* smp_x64.cc: an AP's scheduler state at its join: an empty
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
  IrqDisable();
  Cpu& c = ThisCpu();
  DebugSetIdleStatus();
  for (;;) {
    KRAKEN_SMP_TEST_POLL() KRAKEN_PARK_RACE_AP_PRE() DrainWakes(c); KRAKEN_PARK_RACE_AP_POST() KRAKEN_DOM_CAPPED_DECL
    SccTcb* next = PickNext(c KRAKEN_DOM_SCHED_PICK_ARGS); KRAKEN_DOM_END_DUE(c)
    if (next != nullptr) Resume(c, next); KRAKEN_DOM_IDLE(c) HeapBudgetGiveBack();
    KRAKEN_SMP_IDLE_ENTER(c) IdleStiHltCli(); KRAKEN_SMP_IDLE_LEAVE(c) KRAKEN_STOP_POINT_C(c)
  }
}

#if defined(KRAKEN_SMP_PARK_RACE) && KRAKEN_SMP_PARK_RACE
/* SMP_PARK_RACE (build.sh; 3 CPUs or more): park and
   unpark of the test's main thread t (homed on the boot CPU) against
   unparks from CPUs 1 and 2. A "play" asks one or both of them (their idle
   loops, interrupts masked) to unpark t and drain their own lists, and
   waits until they have. A probe in park (1: right after the Blocked store;
   2: after the block is counted; 4: right after a take of the permit) runs
   a play when the round armed it. A drain on another CPU than t's home
   that would make t runnable stops the system (a kernel assertion), so the
   count "a drain on CPU 1 wanted t" stays 0. A round's park that only
   returns because its bound ran out, or because the rescue below unparked
   t, FAILs the round.
   0: a same-CPU unpark, then park: park returns at once, t's request word
      stays 0 and the boot CPU takes no wake IPI.
   1: a play at probe 1: park blocks, and the request from CPU 1 makes t
      runnable again on its home.
   2: the same at probe 2.
   3: a play before park, with interrupts masked from the play to the
      park: park returns without blocking (its own drain applied the
      request; the wake IPI could not, being held off).
   4: a play at probe 1 (the first request), then a play at probe 4 (the
      second) after t took the first one's permit; then t parks again and
      must return without blocking: the first request word was cleared
      before its permit was taken, so the second claim won and park's drain
      applies it. (Were the clear left to the next drain, the second claim
      would fail, no permit would be left and the park would block: CPU 1
      then waits for the test's bound and unparks t itself, the rescue, and
      the round FAILs.)
   5: plays by CPUs 1 and 2 at once at probe 1: exactly one claim wins, so
      the boot CPU's remote list holds t once (seen at the probe, after
      both played); park blocks and returns.
   6: a play at probe 5, in the idle loop after its last drain, right
      before `sti; hlt`: the wake IPI is then pending with interrupts
      masked, and STI holds it off until HLT has begun (SDM Vol. 2B STI),
      so the HLT ends, the loop drains and park returns. CPU 2 stands by
      as the rescue (it unparks t and sends the boot CPU a wake IPI after
      the bound), which FAILs the round.
   7: the pending gap: CPUs 1 and 2 unpark t without pause while t parks
      kPrStormParks times, the boot CPU idling at each block; every park
      returns, with no stall of the bound (CPU 1 watches t's progress and,
      at a stall, clears the boot CPU's pending word and sends it a wake
      IPI, which FAILs the round).
   8: the remote wake: CPU 1 spawns a thread there (homed on CPU 1),
      which parks; the boot CPU unparks it, and it runs again on CPU 1
      within the bound, CPU 1 having taken a wake IPI. After it CPU 1
      idles in that thread's park and plays no more.
   9: the remote wake preempts: t spawns v on the boot CPU (queued, not
      yet run), then CPU 2 unparks v (a remote request and the wake IPI) while t spins with no routine call (t is
      kernel code, so preemptible anywhere). v must run while t still
      spins, the boot CPU counting a preemption for the wake: t makes no
      routine call, so only the interrupt end's wake test (entry.asm,
      isr_standard_stub: wake_head | wake_remote) drains v's request at
      the wake IPI; without it v waits for t's next slice end. */
#include "runtime_x64.h"  // KabiRoutine, kSccRtExitProcess
extern "C" KRAKEN_SCC_ABI void ThreadUnparkTcb(SccTcb* t);
extern "C" uint32_t gCpuCount;  // stub_x64.cc: the CPUs started
namespace {
constexpr uint64_t kPrWait = uint64_t{1} << 34;  // TSC ticks
constexpr uint32_t kPrCpus = 3;                  // the boot CPU and the two players
SccTcb* gPrT = nullptr;      // the test's thread
uint64_t gPrProbe = 0;       // the probe that plays next (0: none)
uint64_t gPrProbeNext = 0;   // the probe armed once it has played
uint64_t gPrProbeCpus = 0;   // the players of a probe's play (bit k: CPU k)
uint64_t gPrPlays = 0;       // plays asked for (the boot CPU's)
uint64_t gPrGo[kPrCpus];     // the play each player is asked for
uint64_t gPrTaken[kPrCpus];  // the last play each player took
uint64_t gPrDone[kPrCpus];   // the last play each player finished (unpark and drain)
uint64_t gPrRescue = 0;      // bit k: CPU k's play waits for gPrCalm, or the bound, before its unpark
uint64_t gPrCalm = 0;        // the park the rescue watches returned
uint64_t gPrRescued = 0;     // the rescue unparked t
uint64_t gPrListLen = 0;     // entries on the boot CPU's remote list at the last probe (5)
uint64_t gPrListT = 0;       // 1: that list was t alone, its request word 1
uint64_t gPrDivert = 0;      // drains on another CPU that wanted t
uint64_t gPrKind[kPrCpus];   // what a player's play is: kPrUnpark, kPrStorm, kPrSpawn
constexpr uint64_t kPrUnpark = 0, kPrStorm = 1, kPrSpawn = 2, kPrUnparkV = 3;
constexpr uint64_t kPrStormParks = 5000;
uint64_t gPrStorm = 0;       // 1 while the round 7 storm runs
uint64_t gPrProgress = 0;    // t's parks returned in the storm
uint64_t gPrStalls = 0;      // the storm's stalls that CPU 1 broke
SccTcb* gPrW = nullptr;      // round 8's thread on CPU 1
uint64_t gPrWRuns = 0;       // its runs (each after a park returned, and the first)
uint64_t gPrWCpu = ~uint64_t{0};  // the CPU of its last run
SccTcb* gPrV = nullptr;      // round 9's thread on the boot CPU
uint64_t gPrVRuns = 0;       // its runs
uint64_t gPrSpin = 0;        // round 9: 1 while t spins, then 2
uint64_t gPrVSaw = 0;        // gPrSpin as v's last run found it
bool gPrOk = true;           // no wait timed out
void PrWait(const uint64_t* w, uint64_t v) {
  const uint64_t t0 = rdtsc();
  while (OrdLoad64(w) != v) {
    if (rdtsc() - t0 > kPrWait) {
      gPrOk = false;
      return;
    }
    cpu_relax();
  }
}
// Asks the players in cpus (bit k: CPU k) for a play of kind kind.
uint64_t PrAsk(uint64_t cpus, uint64_t kind = kPrUnpark) {
  const uint64_t id = ++gPrPlays;
  for (uint32_t k = 1; k < kPrCpus; ++k) {
    if ((cpus >> k & 1) != 0) {
      OrdStore64(&gPrKind[k], kind);
      OrdStore64(&gPrGo[k], id);
    }
  }
  for (uint32_t k = 1; k < kPrCpus; ++k) {
    if ((cpus >> k & 1) != 0) SendIpi(k, 0);
  }
  return id;
}
void PrWaitDone(uint64_t cpus, uint64_t id) {
  for (uint32_t k = 1; k < kPrCpus; ++k) {
    if ((cpus >> k & 1) != 0) PrWait(&gPrDone[k], id);
  }
}
// One play: the players unpark t and drain; returns once they have.
void PrPlay(uint64_t cpus, uint64_t kind = kPrUnpark) { PrWaitDone(cpus, PrAsk(cpus, kind)); }
// The boot CPU's remote list, read at a probe (interrupts masked): its
// length (at most 4 counted) and whether it is t alone.
void PrReadList() {
  uint64_t n = 0;
  uint64_t e = OrdLoad64(reinterpret_cast<uint64_t*>(&gCpus[0].wake_remote));
  const uint64_t first = e;
  while (e != 0 && n < 4) {
    ++n;
    e = OrdLoad64(&reinterpret_cast<SccTcb*>(e)->remote_link) & ~uint64_t{1};
  }
  gPrListLen = n;
  gPrListT = n == 1 && first == reinterpret_cast<uint64_t>(gPrT) && OrdLoad64(&gPrT->remote_link) == 1;
}
}  // namespace

void SmpParkRacePark(SccTcb* self, int where) {
  if (self != gPrT || OrdLoad64(&gPrProbe) != static_cast<uint64_t>(where)) return;
  OrdStore64(&gPrProbe, OrdLoad64(&gPrProbeNext));
  OrdStore64(&gPrProbeNext, 0);
  const uint64_t cpus = OrdLoad64(&gPrProbeCpus);
  PrPlay(cpus);
  if (cpus == 6) PrReadList();
}

// The rescue's wake: the boot CPU's pending word cleared, then a wake IPI.
void PrKick() {
  Xchg64(&gCpus[0].ipi_pending[0], 0);
  SendIpi(0, 0);
}

// Round 7's storm, on a player (interrupts masked, its idle loop): unparks
// of t with short pauses until the round ends; CPU 1 also watches t's
// progress and breaks a stall of the bound.
void PrStorm(uint32_t me) {
  uint64_t seen = OrdLoad64(&gPrProgress), since = rdtsc(), x = rdtsc() | 1;
  while (OrdLoad64(&gPrStorm) != 0) {
    ThreadUnparkTcb(gPrT);
    x ^= x << 13, x ^= x >> 7, x ^= x << 17;
    for (uint64_t n = x % 512; n != 0; --n) cpu_relax();
    if (me != 1) continue;
    const uint64_t now = OrdLoad64(&gPrProgress);
    if (now != seen) {
      seen = now;
      since = rdtsc();
    } else if (rdtsc() - since > kPrWait / 4) {
      OrdStore64(&gPrStalls, OrdLoad64(&gPrStalls) + 1);
      PrKick();
      since = rdtsc();
    }
  }
}

// Round 9's thread (homed on the boot CPU): notes t's spin, counts its
// runs and parks.
[[noreturn]] KRAKEN_SCC_ABI void PrVEntry(uint64_t) {
  for (;;) {
    OrdStore64(&gPrVSaw, OrdLoad64(&gPrSpin));
    OrdStore64(&gPrVRuns, OrdLoad64(&gPrVRuns) + 1);
    SccRtPark();
  }
}

// Round 8's thread (homed on CPU 1): counts its runs and parks.
[[noreturn]] KRAKEN_SCC_ABI void PrWEntry(uint64_t) {
  for (;;) {
    OrdStore64(&gPrWCpu, ThisCpuIndex());
    OrdStore64(&gPrWRuns, OrdLoad64(&gPrWRuns) + 1);
    SccRtPark();
  }
}

void SmpParkRaceApPre() {
  const uint32_t me = ThisCpuIndex();
  if (me == 0 || me >= kPrCpus) return;
  const uint64_t g = OrdLoad64(&gPrGo[me]);
  if (g == 0 || g == gPrTaken[me]) return;
  gPrTaken[me] = g;
  const uint64_t kind = OrdLoad64(&gPrKind[me]);
  if (kind == kPrStorm) {
    PrStorm(me);
    return;
  }
  if (kind == kPrUnparkV) {  // round 9: v, homed on the boot CPU
    ThreadUnparkTcb(gPrV);
    return;
  }
  if (kind == kPrSpawn) {
    SccTcb* const w = KernelSpawn(reinterpret_cast<const void*>(&PrWEntry), 0, false);
    // not a live thread (not counted): the unit's end does not wait for it
    OrdStore64(reinterpret_cast<uint64_t*>(&gPrW), reinterpret_cast<uint64_t>(w));
    return;
  }
  if ((OrdLoad64(&gPrRescue) >> me & 1) != 0) {
    const uint64_t t0 = rdtsc();
    while (OrdLoad64(&gPrCalm) == 0 && rdtsc() - t0 <= kPrWait) cpu_relax();
    if (OrdLoad64(&gPrCalm) != 0) return;
    OrdStore64(&gPrRescued, 1);
    ThreadUnparkTcb(gPrT);
    PrKick();
    return;
  }
  ThreadUnparkTcb(gPrT);
}

void SmpParkRaceApPost() {
  const uint32_t me = ThisCpuIndex();
  if (me == 0 || me >= kPrCpus || gPrTaken[me] == 0) return;
  if (OrdLoad64(&gPrDone[me]) != gPrTaken[me]) OrdStore64(&gPrDone[me], gPrTaken[me]);
}

bool SmpParkRaceDivert(SccTcb* t) {
  if (t != gPrT || ThisCpuIndex() == 0) return false;
  OrdStore64(&gPrDivert, OrdLoad64(&gPrDivert) + 1);
  return true;
}

KRAKEN_SCC_ABI void SmpParkRaceMain(SccTcb* me, const void*) {
  DisplayString("smp park race: start\n");
  gPrT = me;
  uint64_t failures = 0;
  static const char* const kWhat[] = {
      "smp park race 0: a same-CPU unpark: no request word, no wake IPI, park returns: one owner",
      "smp park race 1: an unpark from CPU 1 right after park's Blocked store: one owner",
      "smp park race 2: an unpark from CPU 1 after park counted its block: one owner",
      "smp park race 3: an unpark from CPU 1 before park: park returns without blocking: one owner",
      "smp park race 4: an unpark from CPU 1 after park took the last permit: the next park returns: one owner",
      "smp park race 5: unparks from CPUs 1 and 2 at once: one request, applied once: one owner",
      "smp park race 6: an unpark from CPU 1 right before the idle loop's sti; hlt: the wait ends: one owner",
      "smp park race 7: unparks from CPUs 1 and 2 without pause against 5000 parks: no stall: one owner",
      "smp park race 8: a thread homed on CPU 1 unparked from the boot CPU runs again there: one owner",
      "smp park race 9: a thread unparked from CPU 2 preempts the boot CPU's spinning thread: one owner"};
  uint64_t pr_wake = 0, pr_slice = 0;  // round 9: the boot CPU's preemptions for a wake, at a slice's end
  uint64_t pr_vfirst = 0;  // round 9: v's runs and ThreadState before the spin
  for (uint64_t r = 0; r <= 9; ++r) {
    {
      IrqOff off;  // its home, interrupts masked: the only writer
      me->permit = 0;
    }
    gPrDivert = 0;
    gPrOk = true;
    gPrRescued = 0;
    gPrListLen = gPrListT = 0;
    const uint64_t plays0 = gPrPlays;
    const uint64_t taken0 = OrdLoad64(&gCpus[0].ipi_taken[0]);
    const uint64_t blocks0 = StSum(&ThreadStats::blocks);
    const uint64_t bound0 = ThreadBoundReturns();
    bool extra = true;  // the round's own condition
    uint64_t want_plays = 1, want_blocks = 1;
    if (r == 0) {
      const uint64_t word0 = OrdLoad64(&me->remote_link);
      ThreadUnparkTcb(me);
      const uint64_t word1 = OrdLoad64(&me->remote_link);
      SccRtPark();
      extra = word0 == 0 && word1 == 0 && OrdLoad64(&me->remote_link) == 0 &&
              OrdLoad64(&gCpus[0].ipi_taken[0]) == taken0;
      want_plays = want_blocks = 0;
    } else if (r == 3) {
      // Masked from the play to the park: the wake IPI stays pending, so
      // only park's own drain can apply the request before its permit
      // test.
      IrqOff off;
      PrPlay(2);
      SccRtPark();
      want_blocks = 0;
    } else if (r == 4) {
      OrdStore64(&gPrProbeCpus, 2);
      OrdStore64(&gPrProbeNext, 4);
      OrdStore64(&gPrProbe, 1);
      SccRtPark();  // a request at probe 1, another at probe 4 (after the take)
      extra = OrdLoad64(&gPrProbe) == 0;  // probe 4 played
      OrdStore64(&gPrProbe, 0);
      // The next park, watched: a rescue play that unparks t only if the
      // park has not returned within the bound.
      OrdStore64(&gPrCalm, 0);
      OrdStore64(&gPrRescue, 2);
      const uint64_t id = PrAsk(2);
      SccRtPark();
      OrdStore64(&gPrCalm, 1);
      PrWaitDone(2, id);
      OrdStore64(&gPrRescue, 0);
      extra = extra && OrdLoad64(&gPrRescued) == 0;
      want_plays = 3;
    } else if (r >= 5 && gCpuCount < kPrCpus) {
      extra = false;  // needs CPU 2
      want_plays = want_blocks = 0;
    } else if (r == 6) {
      const uint64_t waits0 = StSum(&ThreadStats::idle_waits);
      OrdStore64(&gPrCalm, 0);
      OrdStore64(&gPrRescue, 4);
      const uint64_t id = PrAsk(4);  // CPU 2: the rescue
      OrdStore64(&gPrProbeCpus, 2);
      OrdStore64(&gPrProbe, 5);
      SccRtPark();
      OrdStore64(&gPrCalm, 1);
      PrWaitDone(4, id);
      OrdStore64(&gPrRescue, 0);
      extra = OrdLoad64(&gPrRescued) == 0 && StSum(&ThreadStats::idle_waits) != waits0 &&
              OrdLoad64(&gPrProbe) == 0 && OrdLoad64(&gCpus[0].ipi_taken[0]) != taken0;
      want_plays = 2;
    } else if (r == 8) {
      PrPlay(2, kPrSpawn);
      SccTcb* const w = reinterpret_cast<SccTcb*>(OrdLoad64(reinterpret_cast<uint64_t*>(&gPrW)));
      PrWait(&gPrWRuns, 1);
      // Parked (its state read for its value only; CPU 1 writes it).
      const uint64_t t0 = rdtsc();
      while (OrdLoad64(reinterpret_cast<uint64_t*>(&w->state)) != kThreadBlocked && rdtsc() - t0 <= kPrWait) cpu_relax();
      const uint64_t taken1 = OrdLoad64(&gCpus[1].ipi_taken[0]);
      const bool first = OrdLoad64(&gPrWRuns) == 1 && OrdLoad64(&gPrWCpu) == 1 && OrdLoad32(&w->cpu_home) == 1;
      ThreadUnparkTcb(w);
      PrWait(&gPrWRuns, 2);
      const bool ran = OrdLoad64(&gPrWRuns) == 2;
      if (!ran) SendIpi(1, 0);  // the rescue: the thread's park ends, the round FAILs
      extra = first && ran && OrdLoad64(&gPrWCpu) == 1 && OrdLoad64(&gCpus[1].ipi_taken[0]) != taken1;
      want_blocks = ~uint64_t{0};  // the thread's own parks, on CPU 1
    } else if (r == 9 && gCpuCount < kPrCpus) {
      extra = false;  // needs CPU 2
      want_plays = want_blocks = 0;
    } else if (r == 9) {
      SccTcb* const v = KernelSpawn(reinterpret_cast<const void*>(&PrVEntry), 0, false);
      // not a live thread (not counted): the unit's end does not wait for it
      OrdStore64(reinterpret_cast<uint64_t*>(&gPrV), reinterpret_cast<uint64_t>(v));
      // v is queued (runnable, never run) and stays so while t spins:
      // nothing preempts t until an interrupt end's test says to.
      const uint64_t vr0 = OrdLoad64(&gPrVRuns);
      pr_vfirst = vr0 << 8 | OrdLoad64(reinterpret_cast<const uint64_t*>(&v->state));
      const uint64_t wake0 = OrdLoad64(&gCpus[0].preempt_wake), slice0 = OrdLoad64(&gCpus[0].preempt_slice);
      OrdStore64(&gPrSpin, 1);
      const uint64_t id = PrAsk(4, kPrUnparkV);
      // The spin: no routine call until v has run again, or a quarter of
      // the bound.
      const uint64_t t1 = rdtsc();
      while (OrdLoad64(&gPrVRuns) == vr0 && rdtsc() - t1 <= kPrWait / 4) cpu_relax();
      OrdStore64(&gPrSpin, 2);
      PrWaitDone(4, id);
      // v's runs: its unpark found it runnable, so its permit makes its
      // first park return; it runs once or twice, then parks.
      const uint64_t t2 = rdtsc();
      while (OrdLoad64(&gPrVRuns) == vr0 && rdtsc() - t2 <= kPrWait) cpu_relax();
      pr_wake = OrdLoad64(&gCpus[0].preempt_wake) - wake0;
      pr_slice = OrdLoad64(&gCpus[0].preempt_slice) - slice0;
      // The wake itself must preempt t (its interrupt end's wake test); a
      // switch only at t's next slice end is the delay this round exists
      // to catch.
      extra = vr0 == 0 && OrdLoad64(&gPrVRuns) != 0 && OrdLoad64(&gPrVSaw) == 1 && pr_wake != 0;
      want_blocks = ~uint64_t{0};  // v's parks
    } else if (r == 7) {
      OrdStore64(&gPrProgress, 0);
      OrdStore64(&gPrStalls, 0);
      OrdStore64(&gPrStorm, 1);
      const uint64_t id = PrAsk(6, kPrStorm);
      for (uint64_t i = 0; i < kPrStormParks; ++i) {
        SccRtPark();
        OrdStore64(&gPrProgress, i + 1);
      }
      OrdStore64(&gPrStorm, 0);
      PrWaitDone(6, id);
      extra = OrdLoad64(&gPrStalls) == 0;
      want_blocks = ~uint64_t{0};  // any number
    } else {
      OrdStore64(&gPrProbeCpus, r == 5 ? 6 : 2);
      OrdStore64(&gPrProbe, r == 5 ? 1 : r);
      SccRtPark();
      if (r == 5) extra = gPrListLen == 1 && gPrListT == 1;
    }
    OrdStore64(&gPrProbe, 0);
    OrdStore64(&gPrProbeNext, 0);
    const uint64_t plays = gPrPlays - plays0;
    const uint64_t blocks = StSum(&ThreadStats::blocks) - blocks0;
    const uint64_t bound = ThreadBoundReturns() - bound0;
    const uint64_t divert = OrdLoad64(&gPrDivert);
    DisplayString("smp park race ");
    DisplayUint64(r);
    DisplayString(": plays ");
    DisplayUint64(plays);
    DisplayString(", waits ok ");
    DisplayUint64(gPrOk);
    DisplayString(", park blocks ");
    DisplayUint64(blocks);
    DisplayString(", bound returns ");
    DisplayUint64(bound);
    DisplayString(", rescued ");
    DisplayUint64(gPrRescued);
    if (r == 5) {
      DisplayString(", remote list ");
      DisplayUint64(gPrListLen);
    }
    if (r == 8) {
      DisplayString(", its runs ");
      DisplayUint64(OrdLoad64(&gPrWRuns));
      DisplayString(" on CPU ");
      DisplayUint64(OrdLoad64(&gPrWCpu));
    }
    if (r == 9) {
      DisplayString(", v's runs ");
      DisplayUint64(OrdLoad64(&gPrVRuns));
      DisplayString(", spin seen ");
      DisplayUint64(OrdLoad64(&gPrVSaw));
      DisplayString(", preemptions for a wake ");
      DisplayUint64(pr_wake);
      DisplayString(", at a slice's end ");
      DisplayUint64(pr_slice);
      DisplayString(", v before the spin (runs<<8|state) ");
      DisplayUint64(pr_vfirst);
    }
    if (r == 7) {
      DisplayString(", parks returned ");
      DisplayUint64(OrdLoad64(&gPrProgress));
      DisplayString(", stalls ");
      DisplayUint64(OrdLoad64(&gPrStalls));
    }
    if (!gPrOk) {
      DisplayString(", play ");
      DisplayUint64(gPrPlays);
      for (uint32_t k = 1; k < kPrCpus; ++k) {
        DisplayString(k == 1 ? ", taken/done " : " ");
        DisplayUint64(OrdLoad64(&gPrTaken[k]));
        DisplayString("/");
        DisplayUint64(OrdLoad64(&gPrDone[k]));
      }
    }
    DisplayString(", a drain on CPU 1 wanted t ");
    DisplayUint64(divert);
    DisplayString("\n");
    const bool ok = plays == want_plays && gPrOk && divert == 0 &&
                    (blocks == want_blocks || want_blocks == ~uint64_t{0}) && bound == 0 && extra;
    DisplayString(kWhat[r]);
    DisplayString(ok ? ": ok\n" : ": FAILED\n");
    if (!ok) ++failures;
  }
  DisplayString("smp park race: done, failures ");
  DisplayUint64(failures);
  DisplayString("\n");
  using ExitFn = KRAKEN_SCC_ABI void (*)(uint64_t);
  reinterpret_cast<ExitFn>(const_cast<void*>(KabiRoutine(kSccRtExitProcess)))(failures);
  halt_forever();
}
#endif  // KRAKEN_SMP_PARK_RACE

#if defined(KRAKEN_SMP_TEST_JOBS)
/* The tests' threads on other CPUs (thread_x64.h, TestThreadOn). A request
   is a job stored in its CPU's slot (a plain store, before the wake IPI's
   exchange); the CPU's idle loop takes it with an exchange and spawns a
   kernel thread there, so the thread's home is that CPU. */
#include "dom_kill_selftest_x64.h"  // DomKillSelfTestAp
#include "devmem_x64.h"             // DevMemEndHoldTestAp
#include "line_x64.h"               // LineStopTestAp
#include "ir_selftest_x64.h"        // IrToApSmpStart, IrToApSmpWait
extern "C" uint32_t gCpuCount;  // stub_x64.cc: the CPUs started
constexpr uint32_t kTestJobSlots = 4;
uint64_t gTestJobs[kMaxCpus][kTestJobSlots];

[[noreturn]] KRAKEN_SCC_ABI void TestThreadEntry(uint64_t job) {
  const uint64_t rflags = IrqSaveCli();  // masked, as the AP's entry ran it
#if defined(KRAKEN_DOM_SELFTEST) && KRAKEN_DOM_SELFTEST == 3
  // The job ran on an AP that ran no thread, and it spins masked without a
  // dispatch: this CPU reads as idle to the kill's deferred free (its ack
  // round), as it did then.
  DomIdle(ThisCpu());
#endif
  reinterpret_cast<void (*)()>(job)();
  IrqRestore(rflags);
  for (;;) SccRtPark();  // parked for good: nothing unparks it
}

void TestThreadOn(uint32_t cpu, void (*job)()) {
  if (cpu == 0 || cpu >= gCpuCount) PANIC("test: a test thread for no AP");
  for (uint32_t k = 0; k < kTestJobSlots; ++k) {
    if (OrdLoad64(&gTestJobs[cpu][k]) == 0) {
      OrdStore64(&gTestJobs[cpu][k], reinterpret_cast<uint64_t>(job));
      SendIpi(cpu, 0);
      return;
    }
  }
  PANIC("test: no free test-job slot");
}

void TestThreadPoll() {
  const uint32_t me = ThisCpuIndex();
  for (uint32_t k = 0; k < kTestJobSlots; ++k) {
    if (OrdLoad64(&gTestJobs[me][k]) == 0) continue;
    const uint64_t job = Xchg64(&gTestJobs[me][k], 0);
    KernelSpawn(reinterpret_cast<const void*>(&TestThreadEntry), job, false);
    // not a live thread (not counted): the unit's end does not wait for it
  }
}

void SmpTestJobsStart() { KRAKEN_GC_AP_FIRST() KRAKEN_HEAL_DRILL_BEGIN() KRAKEN_PHASE_COLOUR_AP_JOBS() KRAKEN_HEAP_JOBS() KRAKEN_PHASE_FLIPPER_AP_JOB()
#if defined(KRAKEN_DOM_SELFTEST) && KRAKEN_DOM_SELFTEST == 3
  for (uint32_t j = 1; j < gCpuCount; ++j) TestThreadOn(j, &DomKillSelfTestAp);
#endif
#if defined(KRAKEN_END_HOLD_TEST) && KRAKEN_END_HOLD_TEST >= 3
  TestThreadOn(1, &DevMemEndHoldTestAp);
#endif
#if defined(KRAKEN_LINE_STOP_TEST) && KRAKEN_LINE_STOP_TEST
  TestThreadOn(1, &LineStopTestAp);
#endif
#if defined(KRAKEN_UNIT_STOP_TEST) && KRAKEN_UNIT_STOP_TEST
  StopTestJobsStart();
#endif
#if defined(KRAKEN_IR_TO_AP) && KRAKEN_IR_TO_AP
  IrToApSmpStart();
  IrToApSmpWait();
#endif
#if defined(KRAKEN_ALARM_SELFTEST) && KRAKEN_ALARM_SELFTEST
  for (uint32_t j = 1; j < gCpuCount; ++j) TestThreadOn(j, &AlarmSelfTestAp);
#endif
}
#endif  // KRAKEN_SMP_TEST_JOBS

/* The unit-end stop's thread side (thread_x64.h; smp_x64.cc, UnitStopRound):
   the acks. At the file's end, called through macros on existing lines. */

/* This CPU stops for good: it runs no thread from now on (with DOMAINS its
   running word is cleared, so that no K5 wait on another CPU waits for it),
   says where it acked, and halts with interrupts masked. No lock-depth
   check: the wait's ack (smp_x64.cc) may come with the call's hold or the
   round's lock counted, and this CPU never runs again, so nothing reads it.
   Its last stores to its own state come before the ack's (store order),
   and the ending CPU reads the ack before that state (load order). */
[[noreturn]] void StopAckAndHalt(uint64_t point) {
  IrqDisable();
  StopDomClearSelf();
  OrdStore64(&ThisCpu().stop_acked, point);
  halt_forever();
}

void StopDomClearSelf() {
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  OrdStore64(reinterpret_cast<uint64_t*>(&gDomRun[CpuIndex(ThisCpu())].t), 0);
#endif
}

/* A kick at a point (interrupts masked; t this CPU's current thread): the
   bit kept while t is still a victim, which forces the switch (the forced
   switch's pick reaps t; KRAKEN_STOP_FORCED); else the bit cleared. */
static void KickPoint(Cpu& c, const SccTcb* t) {
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
#if defined(KRAKEN_DOM_NEG) && KRAKEN_DOM_NEG == 10
  // DOM_NEG=kill_no_retest: the bit forces a switch from whatever runs.
  if (t != nullptr) return;
#else
  if (t != nullptr && DomDoomedRunnable(t)) return;
#endif
#endif
  (void)t;
  c.stop_pending &= ~kStopKick;
}

/* Point a, at the end of an interrupt with the stop pending (the call
   vector set it): the thread acks where it was interrupted if a
   preemption could switch away there (ThreadPreemptCheck's frame and
   kernel-image tests) and no counted lock is held. Elsewhere the reschedule
   flag makes a routine's return ack (point b), and the retry timer brings
   this test back for kernel code on the thread's stack or a held lock.
   ThreadPreemptCheck returns right after (the macro): its slice step
   would unlink the retry (StopSlice). With only a kick pending: KickPoint,
   and ThreadPreemptCheck goes on (its charge, drain and slice steps run). */
uint64_t StopPointA(Cpu& c, SccTcb* t, const uint64_t* frame) {
  if ((c.stop_pending & kStopUnit) == 0) {
    KickPoint(c, t);
    return kStopGo;
  }
  const uint64_t rip = frame[0], cs = frame[1], rflags = frame[2], rsp = frame[3];
  if (cs == 0x08 && (rflags & 0x200) != 0 && rsp >= t->stack_base && rsp < t->stack_top &&
      !((t->kernel_code == 0 && InKernelImage(rip)) KRAKEN_STACKB_POINT_A_REFUSED(t)) && !KRAKEN_SMP_LOCKS_HELD(c)) {
    StopAckAndHalt(kStopAckThread);
  }
  TimerUnlink(c, &c.retry_entry);
  TimerLink(c, &c.retry_entry, rdtsc() + RetryTicks());
  TimerRearm(c);
  return kStopRet;
}

// Point b (a routine's return, interrupts masked).
void StopPointB() {
  Cpu& c = ThisCpu();
#if !(defined(KRAKEN_DOM_NEG) && KRAKEN_DOM_NEG == 9)
  if ((c.stop_pending & kStopUnit) != 0)
#endif
    StopAckAndHalt(kStopAckReturn);
  KickPoint(c, c.current);
}

// Point c (the idle wait's end, interrupts masked): no thread to switch
// from, so a kick is dropped.
void StopPointC(Cpu& c) {
#if !(defined(KRAKEN_DOM_NEG) && KRAKEN_DOM_NEG == 9)
  if ((c.stop_pending & kStopUnit) != 0)
#endif
    StopAckAndHalt(kStopAckIdle);
  c.stop_pending &= ~kStopKick;
}

/* Spawn placement and the hand-over list (thread_x64.h). Here,
   at the file's end, so that no line above moves. */

/* The hand-over list as DrainRemote took it (interrupts masked): threads
   made runnable on another CPU and homed here (a spawn placed here). Each
   joins this CPU's queue, its link read first; nothing else of it is
   written (not its request word, its kWakeListed bit or its permit). A
   doomed one is reaped where any queued thread is, by the queue's pick. */
void ThreadDrainHand(Cpu& c, SccTcb* t) {
  while (t != nullptr) {
    SccTcb* const next = t->wake_next;
    t->wake_next = nullptr; KRAKEN_PHASE_HAND_OVER(c, t)
    // Kernel assertions: the spawn stored this CPU as the home, made the
    // thread runnable and never put it on a wake list.
    if (OrdLoad32(&t->cpu_home) != c.index) PANIC("thread: a handed-over thread not homed here");
    if (t->state != kThreadRunnable || (BoundFlags(t) & kWakeListed) != 0)
      PANIC("thread: a handed-over thread not runnable, or on a wake list");
    Enqueue(c, t);
    t = next;
  }
}

namespace {

// The most CPUs one spawn's scan for an idle CPU looks at.
constexpr uint32_t kSpawnScan = 8;

#if defined(KRAKEN_SPAWN_NEG) && KRAKEN_SPAWN_NEG == 1
// SPAWN_NEG=idle_noclaim: the idle word read is taken as the claim (two
// spawns can then place on one CPU).
bool SpawnClaim(uint32_t* idle) { return OrdLoad32(idle) == 1; }
#else
// The claim of an idle CPU: its idle word exchanged with 0 returned 1.
bool SpawnClaim(uint32_t* idle) { return Xchg32(idle, 0) == 1; }
#endif

// The CPU after j in index order (wrapping), not self; n >= 2.
uint32_t NextOther(uint32_t j, uint32_t self, uint32_t n) {
  j = j + 1 < n ? j + 1 : 0;
  if (j == self) j = j + 1 < n ? j + 1 : 0;
  return j;
}

}  // namespace

/* The CPU a spawn from CPU c places its child on (interrupts masked, at
   the spawn): c if its queue holds no thread beside the spawner; else the
   first CPU in idle wait that this spawn claims, among up to kSpawnScan
   CPUs after the one c's last scan ended at; else c. Placement only: a
   claim lost to another spawner, or a CPU that leaves its wait on its own,
   costs a worse placement, never the child, which reaches the CPU through
   its hand-over list and wake IPI either way. The plain-value load first
   keeps the locked exchange off CPUs that are busy. */
#if (defined(KRAKEN_THREAD_SELFTEST) && KRAKEN_THREAD_SELFTEST == 5) || (defined(KRAKEN_DOM_SELFTEST) && KRAKEN_DOM_SELFTEST == 3) || (defined(KRAKEN_LEAF_RACE_TEST) && KRAKEN_LEAF_RACE_TEST)
// THREAD_SELFTEST=5 (test only): nonzero while its share phase spawns, so
// that its workers stay on main's CPU and its one-CPU predicate applies.
// DOM_SELFTEST=3: while a kick case's test thread spawns its threads on
// its AP (dom_kill_selftest_x64.cc); LEAF_RACE_TEST: case P's holder.
uint64_t gSpawnLocalTest = 0;
#endif

/* With KRAKEN_ALARM_SLOTS (KRAKEN_SPAWN_PIN_PARAM), t is the child: one
   spawn_flags pinned (spawn_on, its spawn pin the core plus 1) goes to that
   core, this one or another, with no scan, so a pinned child claims no
   CPU's idle word (a claim is placement only; a later spawn may take that
   word, as when a CPU leaves its wait on its own). */
uint32_t SpawnTarget(Cpu& c KRAKEN_SPAWN_PIN_PARAM) {
  if (c.lock_depth != 0) PANIC("thread: a spawn placed holding a counted spin lock");  // kernel assertion
#if defined(KRAKEN_ALARM_SLOTS) && KRAKEN_ALARM_SLOTS && KRAKEN_ALARM_NEG != 6
  // Another core: the caller hands t over as for a scan's placement
  // (SpawnHandOver: SpawnPublish, smp_ord_x64.asm, stores t's words, then
  // its home, then pushes it onto that core's hand-over list, locked, one
  // routine; then the wake IPI, which takes the core out of its idle wait).
  // No other publication of t: a pinned child crosses CPUs only that way,
  // under the same order argument (SpawnPublish's comment).
  // This core: the spawn goes on here, as for no other CPU.
  if (const uint64_t pin = *ThreadSpawnPinOf(t); pin != 0) return static_cast<uint32_t>(pin - 1);
#elif defined(KRAKEN_ALARM_SLOTS) && KRAKEN_ALARM_SLOTS
  (void)t;  // ALARM_NEG=pin_ignored: the spawn pin not read (k3-place and k3-on must FAIL)
#endif
#if (defined(KRAKEN_THREAD_SELFTEST) && KRAKEN_THREAD_SELFTEST == 5) || (defined(KRAKEN_DOM_SELFTEST) && KRAKEN_DOM_SELFTEST == 3) || (defined(KRAKEN_LEAF_RACE_TEST) && KRAKEN_LEAF_RACE_TEST)
  if (OrdLoad64(&gSpawnLocalTest) != 0) return c.index;
#endif
  KRAKEN_DTR_PLACE(c) if (!Others(c)) return c.index;
  const uint32_t n = gCpuCount;
  const uint32_t scan = n - 1 < kSpawnScan ? n - 1 : kSpawnScan;
  uint32_t j = c.spawn_scan;
  for (uint32_t k = 0; k < scan; ++k) {
    j = NextOther(j, c.index, n);
    if (OrdLoad32(&gCpus[j].idle) == 1 && SpawnClaim(&gCpus[j].idle)) {
      c.spawn_scan = j;
      return j;
    }
  }
  c.spawn_scan = j;
  return c.index;
}

/* Hands t, spawned on CPU c, to CPU to (interrupts masked; no other
   thread can name t yet: a unit learns its id only when spawn returns):
   SpawnPublish stores in's words, state, then t's home := to, then pushes
   t onto to's hand-over list (locked), one NASM routine; then the wake
   IPI (its pending word's exchange after the push). c's queue is not
   touched; to's drain queues t (ThreadDrainHand). */
void SpawnHandOver(Cpu& c, SccTcb* t, uint32_t to, const SpawnInit* in) {
#if defined(KRAKEN_SPAWN_NEG) && KRAKEN_SPAWN_NEG == 3
  // SPAWN_NEG=home_skip: the home is left the spawner's (the drain PANICs).
  SpawnPublish(t, in, c.index, &gCpus[to].hand_remote);
#elif defined(KRAKEN_SPAWN_NEG) && KRAKEN_SPAWN_NEG == 4
  // SPAWN_NEG=hand_as_wake: published as a remote wake request; the drain
  // finds it not blocked and drops it, so it never runs.
  SpawnPublish(t, in, to, nullptr);
  WakePushRemote(&gCpus[to].wake_remote, t);
#else
  SpawnPublish(t, in, to, &gCpus[to].hand_remote);  // the words, home, the push
#endif
  // The two NASM routines in program order, no C++ access to shared memory
  // between them: the count (this CPU's; others read it only as a
  // statistic) comes after.
  SendIpi(to, 0);
  ++c.spawns_remote;  // this CPU's, interrupts masked
}
static_assert(offsetof(Cpu, hand_remote) == 704 && offsetof(Cpu, hand_remote) == KRAKEN_ASM_CPU_HAND_REMOTE && offsetof(Cpu, wake_remote) == 712 && offsetof(Cpu, ipi_pending) == 720 && offsetof(Cpu, ipi_pending) + sizeof(Cpu::ipi_pending) <= 768 && offsetof(Cpu, idle) == 768, "entry.asm: CPU_HAND_REMOTE; the remote line holds hand_remote, wake_remote and ipi_pending alone");

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
/* The remote kill's kicks (thread_x64.h, KRAKEN_KILL_KICKS), from
   DomStopVictims' wait: each other CPU whose running word holds a victim,
   once per kill (kicked: a bit per CPU): its kick word := 1 (Xchg64), then
   a call IPI (SendIpi's pending exchange after it). No wait, so the killer
   may have interrupts masked; it goes on polling the running words. */
void KillKicks(const SccTcb* self, uint64_t* kicked) {
#if defined(KRAKEN_DOM_NEG) && KRAKEN_DOM_NEG == 8
  // DOM_NEG=kill_no_kick: no kick (step 3's wait PANICs).
  (void)self;
  (void)kicked;
  return;
#endif
  const uint32_t me = ThisCpuIndex();
  for (uint32_t i = 0; i < gCpuCount; ++i) {
    const uint64_t bit = uint64_t{1} << (i % 64);
    if (i == me || (kicked[i / 64] & bit) != 0) continue;
    const SccTcb* t = reinterpret_cast<const SccTcb*>(OrdLoad64(reinterpret_cast<uint64_t*>(&gDomRun[i].t)));
    if (t == nullptr || t == self || !DomDoomedRunnable(t)) continue;
    kicked[i / 64] |= bit;  // this CPU's stack, before the two routines
    // The kick word's exchange, then the IPI: two NASM routines in program
    // order, no C++ access to shared memory between them.
    Xchg64(&gCpus[i].kill_kick, 1);
    SendIpi(i, 1);
  }
}

/* The kick in this CPU's call vector (interrupts masked; IpiPendingClearThenLoad
   read the word set): taken back to 0, then, if the current thread is a
   victim, kStopKick and the reschedule flag set: its next point (a, b)
   switches away from it. A kick that finds no victim running is dropped:
   a victim can't be dispatched after its kill's stamp (DomDispatch). */
void KillKickTake(Cpu& c) {
  Xchg64(&c.kill_kick, 0);
  if (c.current == nullptr || !DomDoomedRunnable(c.current)) return;
  c.stop_pending |= kStopKick;  // this CPU's, interrupts masked
  c.resched = 1; KRAKEN_KICK_MARKED(c)
}

/* The idle entry after a kick's forced switch found nothing to run
   (DomPickOrSelf, KRAKEN_KICK_IDLE; interrupts masked, on this CPU's kernel
   stack: ThreadPreempted after the stub's tail, or ThreadYieldAtReturn).
   The thread switched from is not named: DomPickNext either reaped it
   (killed, dropped as the queue's current node, its save area back) or,
   with the dead-pick cap spent, put the capped pick back and left it on the
   tree, runnable and a victim, for a later pick to reap. Either way the
   queue has no current node, so there is nothing to charge or to leave:
   Schedule's loop with no thread of its own. Never returns. */
[[noreturn]] void ScheduleIdle(Cpu& c) {
  bool waited = false;
  for (;;) {
    KRAKEN_SMP_TEST_POLL() KRAKEN_PARK_RACE_AP_PRE() DrainWakes(c); KRAKEN_PARK_RACE_AP_POST() KRAKEN_DOM_CAPPED_DECL
    SccTcb* next = PickNext(c KRAKEN_DOM_SCHED_PICK_ARGS); KRAKEN_DOM_END_DUE(c)
    if (next != nullptr) Resume(c, next); KRAKEN_DOM_IDLE(c) HeapBudgetGiveBack();
    if (waited) ++c.park_spurious;
    waited = true;
    StatAdd(&St().idle_waits, 1);
    KRAKEN_SMP_IDLE_ENTER(c) IdleStiHltCli(); KRAKEN_SMP_IDLE_LEAVE(c) KRAKEN_STOP_POINT_C(c)
  }
}

#if defined(KRAKEN_DOM_SELFTEST) && KRAKEN_DOM_SELFTEST == 3
uint64_t gKickIdle[2];
void KickIdleNote(const SccTcb* self) { Xadd64(&gKickIdle[self->state == kThreadKilled ? 0 : 1], 1); }
uint64_t KickIdleCount(uint32_t which) { return OrdLoad64(&gKickIdle[which]); }
uint64_t gKickMarked[kMaxCpus];
void KickMarked(const Cpu& c) { Xadd64(&gKickMarked[c.index], 1); }
uint64_t KickMarkedCount(uint32_t cpu) { return OrdLoad64(&gKickMarked[cpu]); }
#endif
#endif

#if defined(KRAKEN_SPAWN_NEG) && KRAKEN_SPAWN_NEG == 6
// SPAWN_NEG=drop_wake (thread_x64.h, KRAKEN_SPAWN_NEG_DROP_WAKE): set by the
// storm self-test (thread_selftest_x64.cc); the wakes dropped.
uint64_t gSpawnNegDropArm = 0;
uint64_t gSpawnNegDropped = 0;
#endif

#if defined(KRAKEN_DRIVE_POLICY) && KRAKEN_DRIVE_POLICY && KRAKEN_DRIVE_C3 && KRAKEN_SCHED_DRIVE
/* The SCHED_DRIVE watchdog's mark (DriveSchedCheck3) counts only when this
   interrupt stopped unit code on the thread: a drive live there for 100 ms
   without a stop is the fault. In kernel code (a routine the thread called,
   a fire held over an IF=0 section and taken at its sti) no unit
   instruction ran, so no stop could come: the mark is cleared, counted, and
   the next 100 ms judged afresh. A drive stuck in unit code is then caught
   at the first fire that lands in unit code: within 100 ms times one more
   than the run of fires that landed in kernel code before it. Not covered:
   a fire held over kernel code that keeps IF=0 up to its return into unit
   code (an exception handler's iretq) is taken at the first unit
   instruction and judged. True: stop the system. */
bool SchedWdJudge(Cpu& c, const SccTcb* t, const uint64_t* frame) {
  c.sched_wd_fired = 0;
  if (t->kernel_code == 0 && frame[1] == 0x08 && SccPcInUnitCode(frame[0]) && frame[3] >= t->stack_base &&
      frame[3] < t->stack_top) {
    return true;
  }
  ++c.sched_wd_kernel_skips;
  return false;
}
#endif

#if defined(KRAKEN_SCHED_WD_KSPIN)
/* SCHED_WD_KSPIN=1 (page_alloc_x64.h, KRAKEN_WD_KSPIN): once, on a unit
   thread with a drive live and the watchdog linked, 250 ms of kernel work
   with interrupts on, so that at least one watchdog mark (a fire that finds
   no progress) falls in kernel code. The flags are restored after.
   SCHED_WD_KSPIN=2 waits until 8 threads were spawned, so that the other
   CPUs run (and switch) while this one spins. */
void SchedWdKspin() {
  static bool done = false;
  Cpu& c = ThisCpu();
  SccTcb* t = c.current;
  if (done || t == nullptr || t->kernel_code != 0 || (c.drive_active | c.drive_step) == 0 ||
      c.sched_wd.fire == nullptr) {
    return;
  }
#if KRAKEN_SCHED_WD_KSPIN == 2
  if (StSum(&ThreadStats::spawns) < 8) return;
#endif
  done = true;
  uint64_t flags;
  __asm__ volatile("pushfq\n\tpopq %0" : "=r"(flags)::"memory");
  const uint64_t until = rdtsc() + UsTicks(250000);
  __asm__ volatile("sti" ::: "memory");
  while (rdtsc() < until) __asm__ volatile("pause");
  if ((flags & 0x200) == 0) disable_interrupts();
}
#endif

// A kernel thread as KernelSpawn's, not counted live: the unit's end does not wait for it (rule L's trimmer,
// stack_x64.cc).
SccTcb* KernelSpawnDetached(const void* entry, uint64_t arg) {
  SccTcb* t = KernelSpawn(entry, arg, false);  // never counted: an add and a later untested subtract
  // could take gLive 1 -> 0 behind the last live thread's exit, which then saw 2 -> 1 (no end)
  return t;
}

#if defined(KRAKEN_DTIME_DRIVER) && KRAKEN_DTIME_DRIVER
/* DTIME_DRIVER=1 (build.sh; drive_timing_x64.cc, DtSwitch): ThreadMarkDriver's
   marking for t, the thread Resume is switching c to (interrupts masked;
   Resume arms the slice after). False when t is not c's queue's running
   node (not marked; tried again at its next switch in). The unit is not
   changed. DTIME_DRIVER_NEG=no_mark, a negative control, leaves t as it
   is, so its report says "driver no". */
bool ThreadMarkDriverTcb(Cpu& c, SccTcb* t) {
  if (c.rq.curr != &t->rq) return false;
#if !(defined(KRAKEN_DTIME_DRIVER_NEG) && KRAKEN_DTIME_DRIVER_NEG == 1)
  if ((t->rq.meta & kRqDriver) != 0) return true;
  RqCharge(&c.rq, rdtsc());
  RqSetParams(&c.rq, &t->rq, kDriverWeight, UsTicks(kDriverRequestUs));
  t->rq.meta |= kRqDriver;
#endif
  return true;
}
#endif

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS  // the kill's walk (domain_x64.cc), K5_HANDOFF, K7B
// The hand-off of a victim to its home (the kill's walk; K5_HANDOFF): a thread
// whose HOME is not ALIVE is reaped only on its home CPU (Reap), so the
// caller, on any CPU, never reaps it. Every victim gets a wake, whatever
// state it is read in: ThreadUnparkTcb sets the permit on the home and
// makes the victim runnable only if it is parked there, so a blocked victim
// is reaped by its home's DrainWakes (DomRunnableOrReap, the wake site), a
// queued one by its home's pick (DomPickNext), and one that is running now
// and parks later returns from that park at once (no lost wake). The caller
// names the victim, or K7B's TCB walk finds it (dom_k7b_x64.cc).
// K5_HANDOFF=no_handoff (2): nothing is handed (the self-test's checks
// FAIL); reap_off_home (3): Reap is called on a CPU that is not the
// victim's home (its PANIC); it needs a second CPU, and PANICs without one.
struct alignas(64) K5HandOffStat { uint64_t n, spare[7]; }; K5HandOffStat gK5HandOff[kMaxCpus];  // hand-offs, per CPU (stat_x64.h; Xadd64 on the caller's CPU's block)
void DomHandOffVictim(SccTcb* t) {
  if (!DomDoomed(t)) PANIC("K5: a hand-off of a thread whose HOME is ALIVE");
#if defined(KRAKEN_K5_HANDOFF) && KRAKEN_K5_HANDOFF == 3
  {
    IrqOff off;
    Cpu& c = ThisCpu();
    const uint32_t home = OrdLoad32(&t->cpu_home);
    if (gCpuCount < 2) PANIC("K5: reap_off_home needs a second CPU");
    Reap(c.index != home ? c : gCpus[(home + 1) % gCpuCount], t);
  }
#endif
#if (!defined(KRAKEN_K5_HANDOFF) || KRAKEN_K5_HANDOFF != 2) && !(defined(KRAKEN_MARKER_DOM_HOLD) && KRAKEN_MARKER_DOM_HOLD)
  Xadd64(&gK5HandOff[StatCpu()].n, 1);
  SccRtUnpark(t);
#endif
}

void DomK5HandOffCounts(uint64_t out[2]) {
  out[0] = StatSum(gK5HandOff, &K5HandOffStat::n);
  out[1] = K5Sum(&K5Stats::reap_wake);
}
#endif

#if defined(KRAKEN_PHASE_HS) && KRAKEN_PHASE_HS
/* PHASE_HS (phase_x64.cc, PhaseArmRunning): ThreadPreemptCheck's retry,
   kRetryUs from now, so that the running thread is interrupted even with
   no slice (interrupts masked, on c). */
void ThreadRetrySoon(Cpu& c) {
  TimerUnlink(c, &c.retry_entry);
  TimerLink(c, &c.retry_entry, rdtsc() + RetryTicks());
  TimerRearm(c);
}

/* Flip progress bound (phase_x64.cc, PhaseProgressStart): c's progress tick, a slice away, linked at the
   round's arm and put-off and re-linked at each fire while c is armed or pending, so that a
   thread alone on its CPU (tickless) still meets a preemption check each slice (the check, not
   the fire, adds progress). Not unlinked when c resolves: at most one stale fire, which links
   nothing. Interrupts masked, on c; a fire links an entry a slice ahead, never an expired one. */
namespace {
void PhaseTickFire(TimerEntry* e) {
  Cpu& c = ThisCpu();
  if (PhaseWdLive(c)) TimerLink(c, e, rdtsc() + SliceTicks());
}
}  // namespace

// PhaseProgressDispatch's assert admits kPhaseDriverWeight: a driver's weight must be it.
static_assert(kDriverWeight == kPhaseDriverWeight, "phase_x64.h kPhaseDriverWeight != kDriverWeight");

void PhaseTickLink(Cpu& c) {
  c.wd_tick.fire = &PhaseTickFire;
  TimerUnlink(c, &c.wd_tick);
  TimerLink(c, &c.wd_tick, rdtsc() + SliceTicks());
  TimerRearm(c);
}
#endif


#if defined(KRAKEN_GC_RECLAIM_TEST) && KRAKEN_GC_RECLAIM_TEST
// reclaim_x64.cc: the unit's spawns so far (its oracle walks the collecting thread only).
uint64_t ReclaimUnitSpawns() { return StSum(&ThreadStats::spawns); }
#endif

#if (defined(KRAKEN_GC_RECLAIM) && KRAKEN_GC_RECLAIM) || (defined(KRAKEN_LOS) && KRAKEN_LOS)
/* GC_RECLAIM=1 (build.sh; the product release, reclaim_x64.h): the allocation wait. A unit thread
   whose allocation the heap refused (Place: the budget, or no free group for the next block or run)
   waits for the collector instead of ending the unit at once.
   - WaitRefused (SccRtAlloc, interrupts back on) blocks the thread as park does, left at its call
     (kSavedAtCall), with h, k and u in its register block's rdi, rsi and r8: words no walk of a thread
     left at a call reads (MarkRegsOf reads the callee-saved registers and rsp), none a heap reference.
     It waits for generation g + 2 to settle, g the generation published at the refusal: a retired
     block is in the snapshot of g + 1 or of g + 2.
   - Settled (ReclaimSettled): that generation's mark end has run and no dead list of a generation up
     to it is pending. It turns true only inside reclaim's lock, in the mark end, the snapshot's arm
     and the release, each on the flipper, which stores the highest settled generation in one word
     before dropping that lock; ReclaimSettled reads the word and takes no lock. After the mark end
     and the release, with that lock dropped, WaitWakeSettled (debug.h, KRAKEN_RECLAIM_MARK_END and
     KRAKEN_RECLAIM_RELEASE) wakes every settled waiter. There is no timer and no deadline.
   - The wait list is linked through the thread's own words (stack_x64.h, wait_next and wait_gen),
     under gWaitLock; reclaim's lock is never taken under it. A waiter tests the settle and links
     itself under gWaitLock, and the waker tests and unlinks under it after the settle word is
     stored, so a wake is never lost. Every link is checked as a slot TCB (IsSlotTcb) on the list
     before it is followed.
   - A wake is ThreadUnparkTcb: the thread's permit, as an unpark sets it. The resume (Resume, or
     Schedule running the thread on) unlinks it if it is still listed (a unit's unpark woke it first),
     and re-enters the allocation from the unit's call: WaitRetryCall is stored as a return address
     in the word below the unit's rsp, so ThreadResumeAtCall's `ret` reaches it with the unit's rsp;
     it loads h, k, u and enters WaitKabiRetry, slot 0's entry with WaitRetryAlloc as its target,
     which runs SccRtAlloc whole (the place, then the bump), marked as the wait's retry. The waiter
     blocks with permit 0, as park does (a local unpark pushes a blocked thread on the wake list only
     when its permit was 0), and the permit it held is set aside; that permit, or the one the wake
     set, is kept for its next park, so a unit's unpark is never lost (the wait's own wake may leave
     one spurious park return, as park allows).
   - A thread still listed at its resume was woken by something other than the settle (a unit's
     unpark, which may come at any time): its generation need not be settled, so a refusal of that
     retry waits again as a first wait does, spending none of the re-waits below. A unit that keeps
     unparking its waiter keeps it waiting, one retry per unpark, until a retry places or the
     retry after a settle's wake is refused.
   - A retry refused again after a settle's wake is final (the heap abort), unless its search was
     refused at the rescan cap (heap_x64.cc: a release overlapped every pass, Place's
     KRAKEN_ALLOC_WAIT_REFUSAL): then it waits again, at most kMaxCpus times per allocation.
   - A reap unlinks a listed thread (a domain kill's victim) before its slot is deferred.
   - Kernel-code threads never wait: the driver would wait for a cycle only it can run.
   LOS=1 (heap_x64.h, L; runtime_x64.cc HeapCpuLos) adds a second kind, kWaitLos, with or without
   GC_RECLAIM: a large-object take that L could not serve yet waits for L's zeroer or a reap. Its
   word holds L's wait epoch, read before the take. A raiser (the zeroer after a pass that pushed
   frames ready, and every Reaping -> Free, each after its lock is released) raises the epoch, then
   reads the LOS waiter count, and only if it is nonzero wakes, under gWaitLock, every thread on
   gWaitLosHead, which holds kWaitLos waiters only (WaitWakeLos). A waiter, under gWaitLock, counts
   itself first and then tests the epoch; it links only if the epoch is still the one it read. Each
   side is a locked add followed by a load, so either the waiter sees the raise or the raiser sees
   the count and then finds the waiter listed: no wake is lost. With nobody waiting a raise costs
   one locked add and one load, no lock and no interrupt mask. Its
   resume retries SccRtAlloc whole, as a settle's does, and counts as a wake before the settle
   (kWaitEarly), so a GC refusal of that retry waits as a first wait. The settle's waker never
   meets a kWaitLos waiter (they are on their own list). */
#if defined(KRAKEN_GC_RECLAIM) && KRAKEN_GC_RECLAIM
bool ReclaimSettled(uint64_t g);  // reclaim_x64.cc
#define KRAKEN_WAIT_SETTLED(g) ReclaimSettled(g)
// ALLOC_WAIT_SETTLE_CHECK=1 (build.sh, a test build): each settle wake re-tests the generation under reclaim's lock
// (ReclaimSettledLocked, taken under gWaitLock in this build only) and PANICs if it is not settled there.
#if defined(KRAKEN_ALLOC_WAIT_SETTLE_CHECK) && KRAKEN_ALLOC_WAIT_SETTLE_CHECK
bool ReclaimSettledLocked(uint64_t g);  // reclaim_x64.cc
#define KRAKEN_WAIT_SETTLE_CHECK(g) \
  if (!ReclaimSettledLocked(g)) PANIC("wait: woken before its generation settled");
#else
#define KRAKEN_WAIT_SETTLE_CHECK(g)
#endif
uint64_t PhaseGenLoad();          // phase_x64.cc
#else
#define KRAKEN_WAIT_SETTLE_CHECK(g)
#define KRAKEN_WAIT_SETTLED(g) false  // LOS without GC_RECLAIM: only kWaitLos waits
#endif
extern "C" KRAKEN_SCC_ABI uint64_t SccRtAlloc(uint64_t h, uint64_t k, uint64_t u);  // runtime_x64.cc

namespace {
constexpr uint64_t kWaitLinked = uint64_t{1} << 63;  // wait_gen: on the wait list
constexpr uint64_t kWaitArmed = uint64_t{1} << 62;   // wait_gen: blocked in the wait (its resume retries)
#if defined(KRAKEN_LOS) && KRAKEN_LOS
constexpr uint64_t kWaitLos = uint64_t{1} << 61;     // wait_gen: a large-object take's wait (low bits: L's epoch)
constexpr uint64_t kWaitGen = kWaitLos - 1;          // wait_gen: the generation it waits to settle, or L's epoch
#else
constexpr uint64_t kWaitGen = kWaitArmed - 1;        // wait_gen: the generation it waits to settle
#endif
constexpr uint64_t kWaitRetrying = 1;                // wait_retry: the wait's retry is running; above: its capped re-waits
constexpr uint64_t kWaitEarly = uint64_t{1} << 63;   // wait_retry: the last wake came before the settle (still listed)
// ALLOC_WAIT_FORCE_CAPPED=1 (build.sh, a test build): the first retry's refusal of each allocation reads as refused at
// the rescan cap, so the capped re-wait runs (no row makes a real cap during a retry).
#if defined(KRAKEN_ALLOC_WAIT_FORCE_CAPPED) && KRAKEN_ALLOC_WAIT_FORCE_CAPPED
[[maybe_unused]] constexpr bool kWaitForceCapped = true;
#else
[[maybe_unused]] constexpr bool kWaitForceCapped = false;  // LOS without GC_RECLAIM: no WaitRefused
#endif
// ALLOC_WAIT_EARLY_WAKE=1 (build.sh, a test build): a waiter that links itself is unparked at once, as a unit's unpark
// would wake it, once per wait that follows a settle's wake (or the allocation's first).
#if defined(KRAKEN_ALLOC_WAIT_EARLY_WAKE) && KRAKEN_ALLOC_WAIT_EARLY_WAKE
constexpr bool kWaitEarlyWake = true;
#else
constexpr bool kWaitEarlyWake = false;
#endif
static_assert(offsetof(SccTcb, gprs.rsi) == 192 && offsetof(SccTcb, gprs.rdi) == 200 && offsetof(SccTcb, gprs.r8) == 224,
              "WaitRetryCall's %fs offsets");
// The DOMAINS slot setup asserts the same with its fields; this covers every image with the wait.
static_assert(kTcbPrefix + ((sizeof(SccTcb) + 63) & ~uint64_t{63}) + sizeof(SccThreadStack) <= 4096,
              "the TCB and SccThreadStack, the waiter's words with them, keep the slot one page");

uint32_t gWaitLock;
SccTcb* gWaitHead;     // under gWaitLock
uint64_t gWaitListed;  // the threads on the list: written under gWaitLock (OrdStore64), read by the report
#if defined(KRAKEN_LOS) && KRAKEN_LOS
uint64_t gWaitLosEpoch;    // L's wait epoch: raised (Xadd64) by WaitWakeLos before its count test
SccTcb* gWaitLosHead;      // the kWaitLos waiters, and only they: under gWaitLock
uint64_t gWaitLosWaiters;  // kWaitLos waiters counted before their epoch test, until unlinked or woken at once
struct WaitLosN {
  uint64_t waits, wakes;  // kWaitLos blocks; wakes at once (WaitBlock) and by WaitWakeLos (Xadd64)
  uint64_t locked, most;  // raises that took gWaitLock, the most one woke (under gWaitLock, OrdStore64)
};
WaitLosN gWaitLosN;
#if defined(KRAKEN_LOS_PARK_TEST) && KRAKEN_LOS_PARK_TEST
uint64_t gWaitLosCovered;  // LOS_PARK_TEST: the largest epoch whose raiser finished (WaitLosCheck)
#endif
#endif

struct WaitCounts {
  uint64_t waits, refused_block, refused_run, capped_rewaits, wakes, settle_wakes, refused_after_wait, reaped;
};
WaitCounts gWaitN;  // Xadd64 only
void WaitCount(uint64_t WaitCounts::*f) { Xadd64(&(gWaitN.*f), 1); }

// t, a thread on the wait list (gWaitLock held): its words, after the slot test.
SccThreadStack* WaitListed(SccTcb* t) {
  if (!IsSlotTcb(reinterpret_cast<uint64_t>(t))) PANIC("wait: a wait list link that is not a slot TCB");
  SccThreadStack* ts = ThreadStackOf(t);
  if ((ts->wait_gen & kWaitLinked) == 0) PANIC("wait: a thread on the wait list not marked listed");
  return ts;
}

// The list a waiter with word gen goes on: gWaitLosHead for kWaitLos, else gWaitHead.
SccTcb** WaitHeadOf(uint64_t gen) {
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  if ((gen & kWaitLos) != 0) return &gWaitLosHead;
#endif
  (void)gen;
  return &gWaitHead;
}

// The listed thread whose link *pp is, with words ts, off its wait list (gWaitLock held).
void WaitUnlinkAt(SccTcb** pp, SccThreadStack* ts) {
  *pp = ts->wait_next;
  ts->wait_next = nullptr;
  ts->wait_gen &= ~kWaitLinked;
  OrdStore64(&gWaitListed, gWaitListed - 1);
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  if ((ts->wait_gen & kWaitLos) != 0) Xadd64(&gWaitLosWaiters, ~uint64_t{0});  // counted at its block
#endif
}

// t off its wait list if it is on one (gWaitLock held).
void WaitUnlink(SccTcb* t) {
  SccThreadStack* const ts = ThreadStackOf(t);
  if ((ts->wait_gen & kWaitLinked) == 0) return;
  SccTcb** pp = WaitHeadOf(ts->wait_gen);
  while (*pp != t) {
    if (*pp == nullptr) PANIC("wait: a thread marked listed is not on the wait list");
    pp = &WaitListed(*pp)->wait_next;
  }
  WaitUnlinkAt(pp, ts);
}

[[noreturn]] void WaitBlock(SccTcb* self, uint64_t h, uint64_t k, uint64_t u, uint64_t g) {
  IrqOff off;
  Cpu& c = ThisCpu();
  DrainRemote(c);
  if (kGcPermitHeldTest) self->permit = 1;
  self->gprs.rdi = h;
  self->gprs.rsi = k;
  self->gprs.r8 = u;
  SaveControl(self);
  self->gprs.rax = self->gprs.rdx = self->gprs.rcx = 0;
  self->saved = kSavedAtCall; KRAKEN_DRIVE_SAVED_AT_CALL(self); KRAKEN_PHASE_SWITCH_OUT(c, self)
  SccThreadStack* const ts = ThreadStackOf(self);
  // Blocked with permit 0, as park blocks: a local unpark pushes a blocked thread on the wake list only when its
  // permit was 0. The permit it held (its own DrainRemote may just have applied one) is kept for its next park.
  ts->wait_permit = 1 + self->permit;
  self->permit = 0;
  self->state = kThreadBlocked;
  StatAdd(&St().blocks, 1);
  const uint64_t fl = SpinAcquireIrq32(&gWaitLock);
  ts->wait_gen = kWaitArmed | g;
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  if ((g & kWaitLos) != 0) Xadd64(&gWaitLosWaiters, 1);  // before the epoch test: a raise after it sees the count
  if ((g & kWaitLos) != 0 ? OrdLoad64(&gWaitLosEpoch) != (g & kWaitGen) : KRAKEN_WAIT_SETTLED(g)) {
    // a raise since the take, or settled already: woken at once, as the waker would
    if ((g & kWaitLos) != 0) {
      Xadd64(&gWaitLosWaiters, ~uint64_t{0});
      Xadd64(&gWaitLosN.wakes, 1);
    } else {
      KRAKEN_WAIT_SETTLE_CHECK(g)
      WaitCount(&WaitCounts::settle_wakes);
    }
    ThreadUnparkTcb(self);
  } else {
#else
  if (ReclaimSettled(g)) {  // settled already: woken at once, as the waker would
    KRAKEN_WAIT_SETTLE_CHECK(g)
    WaitCount(&WaitCounts::settle_wakes);
    ThreadUnparkTcb(self);
  } else {
#endif
    SccTcb** const head = WaitHeadOf(g);
    ts->wait_next = *head;
    ts->wait_gen |= kWaitLinked;
    *head = self;
    OrdStore64(&gWaitListed, gWaitListed + 1);
    if (kWaitEarlyWake && (ts->wait_retry & kWaitEarly) == 0) ThreadUnparkTcb(self);
  }
  SpinReleaseIrq32(&gWaitLock, fl);
  Schedule(c, self);  // returns only if self runs on, its frames intact: the retry from here
  WaitResume(c, self);
  ParkTake(c, self);
  WaitPermitBack(self);
  ThreadResumeAtCall();  // the kernel stack's frames are dropped
  __builtin_unreachable();
}
}  // namespace

extern "C" void WaitKabiRetry();
extern "C" void WaitRetryCall();
__asm__(".text\n" KRAKEN_KABI_ENTRY_CALL("WaitKabiRetry", 0, "WaitRetryAlloc"));
__asm__(".globl WaitRetryCall\nWaitRetryCall:\n"
        "  movq %fs:200, %rdi\n  movq %fs:192, %rsi\n  movq %fs:224, %rdx\n"
        "  jmp WaitKabiRetry\n");

// The wait's retry (WaitKabiRetry): SccRtAlloc whole, marked as the retry; placed, the wait is over.
extern "C" KRAKEN_SCC_ABI uint64_t WaitRetryAlloc(uint64_t h, uint64_t k, uint64_t u) {
  SccThreadStack* const ts = ThreadStackOf(CurrentTcb());
  ts->wait_retry |= kWaitRetrying;
  const uint64_t r = SccRtAlloc(h, k, u);
  ts->wait_retry = 0;
  return r;
}

#if defined(KRAKEN_GC_RECLAIM) && KRAKEN_GC_RECLAIM
void WaitRefused(bool capped, bool run, uint64_t h, uint64_t k, uint64_t u) {
  SccTcb* const self = CurrentTcb();
  if (self->kernel_code != 0) {  // kernel code never waits (D:3208 (2)); the driver and L's zeroer never allocate
    if (self == GcDriverTcb()) PANIC("driver: a refusal on the driver thread (it never waits)"); KRAKEN_LOS_ZEROER_REFUSED(self)
    PANIC("heap: kernel code waited on the heap (a refused allocation's wait)");
  }
  if ((readrflags() & kRflagsIf) == 0) PANIC("wait: a refused allocation with interrupts off");
  SccThreadStack* const ts = ThreadStackOf(self);
  const bool rewait = (ts->wait_retry & kWaitRetrying) != 0;
  if (rewait) ts->wait_retry &= ~kWaitRetrying;  // the retry, refused again
  // After a wake before the settle the retry's refusal is not final: it waits again as a first wait.
  const bool settled = rewait && (ts->wait_retry & kWaitEarly) == 0;
  if (settled) {
    capped = capped || (kWaitForceCapped && ts->wait_retry == 0);
    if (!capped || (ts->wait_retry >> 1) >= kMaxCpus) {
      WaitCount(&WaitCounts::refused_after_wait);
      ts->abort_cause |= kCauseAfterWait;  // the retry's place stored its cause (SccRtAlloc)
      ts->wait_retry = 0;
      return;
    }
    ts->wait_retry += 2;
  }
  uint64_t WaitCounts::*const kind = settled ? &WaitCounts::capped_rewaits
                                     : run  ? &WaitCounts::refused_run
                                            : &WaitCounts::refused_block;
  // The kind and the wait, counted together (one masked section), so waits == block + run + capped re-waits
  // at every report.
  const uint64_t fl = IrqSaveCli();
  WaitCount(kind);
  WaitCount(&WaitCounts::waits);
  IrqRestore(fl);
  WaitBlock(self, h, k, u, PhaseGenLoad() + 2);
}
#endif

#if defined(KRAKEN_LOS) && KRAKEN_LOS
uint64_t WaitLosEpoch() { return OrdLoad64(&gWaitLosEpoch); }

void WaitLos(uint64_t h, uint64_t k, uint64_t u, uint64_t epoch) {
  SccTcb* const self = CurrentTcb();
  if (self->kernel_code != 0) {  // kernel code never waits (D:3208 (2), D:3216 (1)); L's zeroer never allocates
    KRAKEN_LOS_ZEROER_REFUSED(self)
    PANIC("heap: kernel code waited on the heap (a large-object wait)");
  }
  if ((readrflags() & kRflagsIf) == 0) PANIC("wait: a large-object wait with interrupts off");
  ThreadStackOf(self)->wait_retry &= ~kWaitRetrying;  // a retry short again waits again: each wake follows a pass
  Xadd64(&gWaitLosN.waits, 1);
  WaitBlock(self, h, k, u, kWaitLos | (epoch & kWaitGen));
}

#if defined(KRAKEN_LOS_PARK_TEST) && KRAKEN_LOS_PARK_TEST
/* LOS_PARK_TEST=1: the lost-wake watchdog, at the end of every raise. A raise that finished (its scan done, or its
   count test read 0) covers its epoch e: gWaitLosCovered >= e. After a raise's add to e, a waiter links only if it
   counted itself before that add (the raise's count test then reads it and its scan unlinks it) or its saved epoch
   is >= e. So a listed waiter whose saved epoch is below the covered one was passed over: the PANIC. Several
   raisers need no order: the covered epoch only grows. No clock, no hang; the walk is over L's waiters only. */
void WaitLosCheck(uint64_t e) {
  for (uint64_t c = OrdLoad64(&gWaitLosCovered); c < e && Cas64(&gWaitLosCovered, c, e) != c;) {
    c = OrdLoad64(&gWaitLosCovered);
  }
  const uint64_t fl = SpinAcquireIrq32(&gWaitLock);
  const uint64_t covered = OrdLoad64(&gWaitLosCovered) & kWaitGen;
  for (SccTcb* t = gWaitLosHead; t != nullptr;) {
    SccThreadStack* const ts = WaitListed(t);
    if ((ts->wait_gen & kWaitGen) < covered) PANIC("los wait: a parked allocation not woken");
    t = ts->wait_next;
  }
  SpinReleaseIrq32(&gWaitLock, fl);
}
#define KRAKEN_WAIT_LOS_CHECK(e) WaitLosCheck(e);
#else
#define KRAKEN_WAIT_LOS_CHECK(e) (void)(e);
#endif

void WaitWakeLos() {
#if defined(KRAKEN_LOS_NEG_count_first) && KRAKEN_LOS_NEG_count_first
  // LOS_NEG=count_first (with LOS_PARK_TEST): the count read before the raise, the window held open; a waiter that
  // counts itself and links inside it is passed over, and the watchdog names it.
  const bool none = OrdLoad64(&gWaitLosWaiters) == 0;
  for (const uint64_t t0 = rdtsc(); rdtsc() - t0 < gTicksPerSecond / 1000;) cpu_relax();
  const uint64_t e = Xadd64(&gWaitLosEpoch, 1) + 1;
#else
  const uint64_t e = Xadd64(&gWaitLosEpoch, 1) + 1;  // after the raiser's pushes, before the count test
  const bool none = OrdLoad64(&gWaitLosWaiters) == 0;
#endif
#if defined(KRAKEN_LOS_NEG_no_wake) && KRAKEN_LOS_NEG_no_wake  // LOS_NEG=no_wake (with LOS_PARK_TEST): the epoch, no wake
  KRAKEN_WAIT_LOS_CHECK(e)
  return;
#endif
  if (none) {  // nobody counted: one locked add and one load
    KRAKEN_WAIT_LOS_CHECK(e)
    return;
  }
  const uint64_t fl = SpinAcquireIrq32(&gWaitLock);
  uint64_t n = 0;
  while (gWaitLosHead != nullptr) {  // L's waiters only: the hold is as long as the threads it wakes
    SccTcb* const t = gWaitLosHead;
    WaitUnlinkAt(&gWaitLosHead, WaitListed(t));
    ++n;
    ThreadUnparkTcb(t);
  }
  OrdStore64(&gWaitLosN.locked, gWaitLosN.locked + 1);
  if (n > gWaitLosN.most) OrdStore64(&gWaitLosN.most, n);
  SpinReleaseIrq32(&gWaitLock, fl);
  Xadd64(&gWaitLosN.wakes, n);
  KRAKEN_WAIT_LOS_CHECK(e)
}

// waits, wakes, bumps (the epoch), raises that took gWaitLock, the most one raise woke (a report: plain loads).
void WaitLosCounts(uint64_t out[5]) {
  out[0] = OrdLoad64(&gWaitLosN.waits);
  out[1] = OrdLoad64(&gWaitLosN.wakes);
  out[2] = OrdLoad64(&gWaitLosEpoch);
  out[3] = OrdLoad64(&gWaitLosN.locked);
  out[4] = OrdLoad64(&gWaitLosN.most);
}
#endif

void WaitResume(Cpu& c, SccTcb* t) {
  (void)c;
#if defined(KRAKEN_GC_RECLAIM) && KRAKEN_GC_RECLAIM
  if (GcEndResume(t)) return;  // the end's thread: it re-enters the end
#endif
  SccThreadStack* const ts = ThreadStackOf(t);
  if ((ts->wait_gen & kWaitArmed) == 0) return;  // a park's resume
  const uint64_t fl = SpinAcquireIrq32(&gWaitLock);
  // Still listed: the settle's waker, which unlinks first, did not wake it, so its generation may not be settled.
  if ((ts->wait_gen & kWaitLinked) != 0) {
    ts->wait_retry |= kWaitEarly;
  } else {
    ts->wait_retry &= ~kWaitEarly;
  }
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  if ((ts->wait_gen & kWaitLos) != 0) ts->wait_retry |= kWaitEarly;  // an L wake is no settle (above)
#endif
  WaitUnlink(t);
  ts->wait_gen = 0;
  SpinReleaseIrq32(&gWaitLock, fl);
  WaitCount(&WaitCounts::wakes);
  ts->wait_permit = 1 + ((ts->wait_permit - 1) | t->permit);  // the permit held at the block, or the one the wake set
  if (t->gprs.rsp - 8 < t->stack_base) PANIC("wait: no room below the unit's rsp for the retry's return word");
  t->gprs.rsp -= 8;
  *reinterpret_cast<uint64_t*>(t->gprs.rsp) = reinterpret_cast<uint64_t>(&WaitRetryCall);
}

void WaitPermitBack(SccTcb* t) {
  SccThreadStack* const ts = ThreadStackOf(t);
  if (ts->wait_permit == 0) return;
  t->permit = ts->wait_permit - 1;
  ts->wait_permit = 0;
}

#if defined(KRAKEN_GC_RECLAIM) && KRAKEN_GC_RECLAIM
void WaitWakeSettled() {
  const uint64_t fl = SpinAcquireIrq32(&gWaitLock);
  for (SccTcb** pp = &gWaitHead; *pp != nullptr;) {
    SccTcb* const t = *pp;
    SccThreadStack* const ts = WaitListed(t);
#if defined(KRAKEN_LOS) && KRAKEN_LOS
    if ((ts->wait_gen & kWaitLos) != 0 || !ReclaimSettled(ts->wait_gen & kWaitGen)) {  // kWaitLos: the zeroer's
#else
    if (!ReclaimSettled(ts->wait_gen & kWaitGen)) {
#endif
      pp = &ts->wait_next;
      continue;
    }
    KRAKEN_WAIT_SETTLE_CHECK(ts->wait_gen & kWaitGen)
    WaitUnlinkAt(pp, ts);
    WaitCount(&WaitCounts::settle_wakes);
    ThreadUnparkTcb(t);
  }
  SpinReleaseIrq32(&gWaitLock, fl);
}
#endif

void WaitDrop(SccTcb* t) {
  const uint64_t fl = SpinAcquireIrq32(&gWaitLock);
  if ((ThreadStackOf(t)->wait_gen & kWaitLinked) != 0) WaitCount(&WaitCounts::reaped);
  WaitUnlink(t);
  SpinReleaseIrq32(&gWaitLock, fl);
}

// The unit's end path takes no lock: plain loads (a report).
void WaitReport() {
  const uint64_t* src = reinterpret_cast<const uint64_t*>(&gWaitN);
  uint64_t v[sizeof(WaitCounts) / 8];
  for (uint64_t i = 0; i < sizeof(WaitCounts) / 8; ++i) v[i] = OrdLoad64(src + i);
  const uint64_t listed = OrdLoad64(&gWaitListed);
  DisplayString("wait: waits ");
  DisplayUint64(v[0]);
  DisplayString(" (block ");
  DisplayUint64(v[1]);
  DisplayString(", run ");
  DisplayUint64(v[2]);
  DisplayString(", capped re-waits ");
  DisplayUint64(v[3]);
  DisplayString("), wakes ");
  DisplayUint64(v[4]);
  DisplayString(" (by a settle ");
  DisplayUint64(v[5]);
  DisplayString("), refused after a wait ");
  DisplayUint64(v[6]);
  DisplayString(", reaped while waiting ");
  DisplayUint64(v[7]);
  DisplayString(", waiting at the report ");
  DisplayUint64(listed);
  DisplayString("\n");
}

#if defined(KRAKEN_GC_RECLAIM) && KRAKEN_GC_RECLAIM
uint64_t WaitListedNow() { return OrdLoad64(&gWaitListed); }  // the driver's run rule and its acknowledgement

/* The unit's end, waiting for the collection driver's acknowledgement (gc_driver_x64.cc, GcDriverEnd; interrupts
   on). The thread blocks as WaitBlock leaves it, at its call of scc_rt_exit_process, with the status in its
   register block's rdi; the driver's acknowledgement unparks it, and its resume re-enters the end from the unit's
   call (GcEndRetryCall, stored below the unit's rsp as WaitRetryCall is), which now goes on. */
namespace {
uint64_t gEndParked;  // the end's TCB while it is blocked here (its resume re-enters the end), else 0
}  // namespace

extern "C" void GcEndKabiRetry();
extern "C" void GcEndRetryCall();
extern "C" [[noreturn]] KRAKEN_SCC_ABI void GcEndExit(uint64_t status) { SccRtExitProcess(status); }  // GcEndKabiRetry's target
__asm__(".text\n" KRAKEN_KABI_ENTRY_CALL("GcEndKabiRetry", 7, "GcEndExit"));
__asm__(".globl GcEndRetryCall\nGcEndRetryCall:\n"
        "  movq %fs:200, %rdi\n"
        "  jmp GcEndKabiRetry\n");
static_assert(kSccRtExitProcess == 7, "GcEndKabiRetry's slot");

bool GcEndResume(SccTcb* t) {
  if (OrdLoad64(&gEndParked) != reinterpret_cast<uint64_t>(t)) return false;
  OrdStore64(&gEndParked, 0);
  if (t->gprs.rsp - 8 < t->stack_base) PANIC("driver: no room below the unit's rsp for the end's return word");
  t->gprs.rsp -= 8;
  *reinterpret_cast<uint64_t*>(t->gprs.rsp) = reinterpret_cast<uint64_t>(&GcEndRetryCall);
  return true;
}

[[noreturn]] void GcEndBlock(SccTcb* self, uint64_t status) {
  IrqOff off;
  Cpu& c = ThisCpu();
  DrainRemote(c);
  if (kGcPermitHeldTest) self->permit = 1;
  self->gprs.rdi = status;
  SaveControl(self);
  self->gprs.rax = self->gprs.rdx = self->gprs.rcx = 0;
  self->saved = kSavedAtCall; KRAKEN_DRIVE_SAVED_AT_CALL(self); KRAKEN_PHASE_SWITCH_OUT(c, self)
  self->permit = 0;  // blocked with permit 0, as park blocks, so a local unpark finds it; the process ends here
  self->state = kThreadBlocked;
  StatAdd(&St().blocks, 1);
  Xchg64(&gEndParked, reinterpret_cast<uint64_t>(self));  // locked, before the acknowledgement's load
  if (GcDriverAcked()) ThreadUnparkTcb(self);  // acknowledged already: woken at once, as the driver would
  Schedule(c, self);  // returns only if self runs on, its frames intact: the re-entry from here
  GcEndResume(self);
  ParkTake(c, self);
  ThreadResumeAtCall();  // the kernel stack's frames are dropped
  __builtin_unreachable();
}
#endif  // GC_RECLAIM: the driver's run rule and the end's block
#endif  // GC_RECLAIM or LOS: the allocation wait

#if defined(KRAKEN_DOM_PUB_SELFTEST) && KRAKEN_DOM_PUB_SELFTEST
// DOM_PUB_SELFTEST (dom_pub_selftest_x64.cc): this CPU's dispatch switches.
uint64_t DomPubTestSwitches() { return StatLoad(&St().switches); }
#endif

#if KRAKEN_DRIVE_POLICY
/* The call-target stop, here at the file's end so that no line above it
   moves (DriveStops, DriveStop and DriveReport call in on their own lines).
   Its declarations (beside kDriveRedriveUs) and its calls are appended to
   existing lines on purpose: splitting them onto lines of their own would
   move every PANIC line below them in a DRIVE_POLICY image.
   When a drive's one stop is the return address of a direct call to a unit
   function whose entry is a safe point by itself, that entry is armed too
   (DR1), so a thread descending a deep chain of such calls stops at the
   next entry instead of after the whole chain returns. The trusted reader
   is not changed: DriveStop asks it at every stop. A callee whose entry is
   not a safe point by itself (a trampoline, morestack's start) is not
   armed; such a call still runs to its return. Per CPU, written on its own
   CPU with interrupts masked; summed by DriveReport. armed and dropped
   describe the last DriveStops only. */
namespace {
struct alignas(64) DriveCt {
  uint64_t arms;         // lookups that added a callee entry
  uint64_t stops;        // drive stops at that entry
  uint64_t guard_drops;  // calls whose callee entry is not a safe point by itself
  uint64_t not_e8;       // call entries whose call is not E8 rel32 into unit code
  uint64_t refused;      // call-entry lookups the reader refused
  uint64_t armed;        // the callee entry the last DriveStops added, or 0
  uint64_t dropped;      // the callee the last DriveStops' guard dropped, or 0
  uint64_t noguard;      // THREAD_NEG=drive_ct_noguard: arms the guard would have dropped
};
DriveCt gDriveCt[kMaxCpus];

/* ret is a drive's one stop. 1 with *target set when ret is a call's return
   address (the map keys a call entry there), the call is E8 rel32 into unit
   code, and the callee's entry is a safe point by itself (SccNextSafePoints
   answers exactly it); 0 otherwise, with *target the decoded callee when the
   guard dropped it (else 0). */
int CallTarget(DriveCt& k, uint64_t ret, uint64_t* target) {
  *target = 0;
  SccGcUnit u;
  if (SccGcFindUnit(ret, &u) < 0) return 0;
  const SccGcMapEntry* e = nullptr;
  bool slots_only = false;
  const int r = SccGcChooseEntry(&u, ret, kSccGcCallerFrame, &e, &slots_only);
  if (r == kSccGcRefused) {
    ++k.refused;
    return 0;
  }
  if (r != 1) return 0;  // not a call's return address
  if (!SccPcInUnitCode(ret - 5)) {
    ++k.not_e8;
    return 0;
  }
  const uint8_t* p = reinterpret_cast<const uint8_t*>(ret - 5);
  int32_t rel;
  __builtin_memcpy(&rel, p + 1, 4);
  const uint64_t callee = ret + static_cast<uint64_t>(static_cast<int64_t>(rel));
  if (p[0] != 0xE8 || !SccPcInUnitCode(callee)) {
    ++k.not_e8;
    return 0;
  }
  uint64_t s[2];
  if (SccNextSafePoints(callee, s, 2) == 1 && s[0] == callee) {
    *target = callee;
    return 1;
  }
  *target = callee;
#if KRAKEN_THREAD_NEG == 28
  ++k.noguard;  // the negative control arms it anyway: DriveStop's check must PANIC there
  return 1;
#else
  ++k.guard_drops;
  return 0;
#endif
}

/* DriveStops, after its lookup (n stops in out): with one stop that is not
   the thread's own pc (a thread at its stop is preempted there), the
   callee's entry as a second stop when CallTarget admits it. */
int DriveCtAdd(Cpu& c, uint64_t rip, uint64_t* out, int n) {
  DriveCt& k = gDriveCt[c.index];
  k.armed = 0;
  k.dropped = 0;
  if (n != 1 || out[0] == rip) return n;
  uint64_t target;
  if (CallTarget(k, out[0], &target) != 1) {
    k.dropped = target;
    return n;
  }
  out[1] = target;
  ++k.arms;
  k.armed = target;
  return 2;
}

/* DriveStops, after the restartable-window filter: armed stays only if the
   added entry is still among the n stops. */
void DriveCtKeep(Cpu& c, const uint64_t* out, int n) {
  DriveCt& k = gDriveCt[c.index];
  if (k.armed == 0) return;
  for (int i = 0; i < n; ++i) {
    if (out[i] == k.armed) return;
  }
  k.armed = 0;
}

/* DriveStop, after the reader's check: a stop at the added entry. */
void DriveCtStop(Cpu& c, uint64_t rip) {
  DriveCt& k = gDriveCt[c.index];
  if (k.armed != 0 && rip == k.armed) ++k.stops;
}

#if defined(KRAKEN_DRIVE_CT_GUARD_TEST) && KRAKEN_DRIVE_CT_GUARD_TEST
/* DRIVE_CT_GUARD_TEST (a test image): CallTarget at every call's return
   address in the loaded unit, with no preemption needed. For each callee:
   its call sites, whether CallTarget would arm it, and what DriveStop's
   judge answers at its entry (SccNextSafePointsForThread at the callee with
   [sp] the return address, as a thread there has it): "admits" only for
   exactly {callee}. The guard and the judge agree on every callee in the
   product form; under THREAD_NEG=drive_ct_noguard the guard arms callees
   the judge refuses. Callees are printed as their unit-window addresses.
   A callee's line carries its first site's answers; "mixed" marks a callee
   a later site answered differently (the guard reads only the callee, the
   judge also [sp], i.e. the site). The summary counts per site. */
void DriveCtGuardTest() {
  constexpr uint32_t kCallees = 64;
  struct Callee {
    uint64_t pc, sites;
    int armed, admits, mixed;
  };
  static Callee seen[kCallees];
  uint32_t n = 0;
  uint64_t sites = 0, armed = 0, judged_refused_armed = 0, over = 0, mixed = 0;
  DriveCt scratch = {};
  const uint64_t lo = gRawUnitCode.code_lo, hi = gRawUnitCode.code_hi;
  SccGcUnit u;
  if (lo == 0 || hi <= lo + 5 || SccGcFindUnit(lo, &u) < 0) {
    DisplayString("drive: ct guard test: no unit\n");
    return;
  }
  for (uint64_t ret = lo + 5; ret < hi; ++ret) {
    const SccGcMapEntry* e = nullptr;
    bool slots_only = false;
    if (SccGcChooseEntry(&u, ret, kSccGcCallerFrame, &e, &slots_only) != 1) continue;
    uint64_t target;
    const int a = CallTarget(scratch, ret, &target);
    if (target == 0) continue;  // not E8 rel32 into unit code (counted in scratch)
    ++sites;
    uint64_t frame[2] = {ret, 0};  // the callee's entry: [sp] is the return address
    uint64_t s[2];
    const int admits = SccNextSafePointsForThread(target, 0, reinterpret_cast<uint64_t>(frame), s, 2) == 1 && s[0] == target;
    if (a == 1) {
      ++armed;
      if (!admits) ++judged_refused_armed;
    }
    uint32_t i = 0;
    while (i < n && seen[i].pc != target) ++i;
    if (i == n) {
      if (n == kCallees) {
        ++over;
        continue;
      }
      seen[n++] = Callee{target, 0, a, admits, 0};
    }
    ++seen[i].sites;
    if ((seen[i].armed != a || seen[i].admits != admits) && seen[i].mixed == 0) {
      seen[i].mixed = 1;
      ++mixed;
    }
  }
  for (uint32_t i = 0; i < n; ++i) {
    DisplayString("drive: ct guard callee ");
    DisplayUint64(seen[i].pc);
    DisplayString(": sites ");
    DisplayUint64(seen[i].sites);
    DisplayString(seen[i].armed == 1 ? ", armed yes" : ", armed no");
    DisplayString(seen[i].admits ? ", judge admits" : ", judge refuses");
    DisplayString(seen[i].mixed != 0 ? ", mixed\n" : "\n");
  }
  DisplayString("drive: ct guard test: call sites ");
  DisplayUint64(sites);
  DisplayString(", callees ");
  DisplayUint64(n);
  DisplayString(", armed ");
  DisplayUint64(armed);
  DisplayString(", guard drops ");
  DisplayUint64(scratch.guard_drops);
  DisplayString(", armed but judge refuses ");
  DisplayUint64(judged_refused_armed);
  DisplayString(", not-e8 ");
  DisplayUint64(scratch.not_e8);
  DisplayString(", callees past the table ");
  DisplayUint64(over);
  DisplayString(", mixed callees ");
  DisplayUint64(mixed);
  DisplayString("\n");
}
#endif

/* DriveReport's last line, every CPU's counts summed. */
void DriveCtReport() {
  uint64_t v[6] = {};
  for (uint32_t j = 0; j < gCpuCount; ++j) {
    const DriveCt& k = gDriveCt[j];
    v[0] += OrdLoad64(&k.arms);
    v[1] += OrdLoad64(&k.stops);
    v[2] += OrdLoad64(&k.guard_drops);
    v[3] += OrdLoad64(&k.not_e8);
    v[4] += OrdLoad64(&k.refused);
    v[5] += OrdLoad64(&k.noguard);
  }
  const char* const name[] = {"drive: call-target arms ", ", stops ", ", guard drops ", ", not-e8 ", ", refused "};
  for (int i = 0; i < 5; ++i) {
    DisplayString(name[i]);
    DisplayUint64(v[i]);
  }
  DisplayString("\n");
#if KRAKEN_THREAD_NEG == 28
  DisplayString("drive: noguard arms to non-safe-point targets ");
  DisplayUint64(v[5]);
  DisplayString("\n");
#endif
#if defined(KRAKEN_DRIVE_CT_GUARD_TEST) && KRAKEN_DRIVE_CT_GUARD_TEST
  DriveCtGuardTest();
#endif
}
}  // namespace

#if defined(KRAKEN_DRIVE_TIMING) && KRAKEN_DRIVE_TIMING
/* For drive_timing_x64.cc: this CPU's call-target arms so far, and the
   callee its last DriveStops' guard dropped (0: none). */
uint64_t DriveCtArms(const Cpu& c) { return gDriveCt[c.index].arms; }
uint64_t DriveCtDropped(const Cpu& c) { return gDriveCt[c.index].dropped; }
#endif
#endif  // KRAKEN_DRIVE_POLICY

/* The zero wait at SccRtAlloc's call (zero_x64.h): SccRtAlloc's place found
   no zero group but a dirty one (code 4), or this thread holds a run still
   being zeroed (5). Interrupts back on (ZeroWaitCheck's conditions). It
   blocks as park does, left at its call (kSavedAtCall), with h, k and u in
   its register block's rdi, rsi and r8 (no walk of a thread left at a call
   reads them), its request queued on this CPU's zeroer, permit 0 (the one it
   held kept in its request). Its resume (Resume, or Schedule running it on)
   ends the wait (ZeroResumed), keeps the permit held at the block or one an
   unpark set during the wait (the service's or a peer's), puts it back after
   park's take (ZeroPermitBack), and stores
   ZeroRetryCall below the caller's rsp, so ThreadResumeAtCall's `ret`
   reaches it: it loads h, k, u and enters ZeroKabiRetry, slot 0's entry
   with ZeroRetryAlloc as its target, which calls slot 0's own target again
   (gSccKabiTarget[0]: SccRtAlloc, the fast path, or GC_VERIFY's
   SccGcVerifyAlloc, which records the object), as the unit's call did. Only
   a slot entry's call waits: the entry left the unit's rsp in the TCB and
   runs on this CPU's kernel stack; a direct call on the thread's own stack
   is a PANIC. */
extern "C" const void* const gSccKabiTarget[];  // runtime_x64.cc: the routines the slot entries call
extern "C" void ZeroKabiRetry();
extern "C" void ZeroRetryCall();
__asm__(".text\n" KRAKEN_KABI_ENTRY_CALL("ZeroKabiRetry", 0, "ZeroRetryAlloc"));
__asm__(".globl ZeroRetryCall\nZeroRetryCall:\n"
        "  movq %fs:200, %rdi\n  movq %fs:192, %rsi\n  movq %fs:224, %rdx\n"
        "  jmp ZeroKabiRetry\n");
static_assert(offsetof(SccTcb, gprs.rsi) == 192 && offsetof(SccTcb, gprs.rdi) == 200 && offsetof(SccTcb, gprs.r8) == 224,
              "ZeroRetryCall's %fs offsets");

extern "C" KRAKEN_SCC_ABI uint64_t ZeroRetryAlloc(uint64_t h, uint64_t k, uint64_t u) {
  using AllocFn = KRAKEN_SCC_ABI uint64_t (*)(uint64_t, uint64_t, uint64_t);
  const uint64_t r = reinterpret_cast<AllocFn>(const_cast<void*>(gSccKabiTarget[kSccRtAlloc]))(h, k, u);
#if defined(KRAKEN_GC_RECLAIM) && KRAKEN_GC_RECLAIM
  ThreadStackOf(CurrentTcb())->wait_retry = 0;  // placed: an allocation wait's retry that met a zero wait is over too
#endif
  return r;
}

#if defined(KRAKEN_ZERO_NEG) && (KRAKEN_ZERO_NEG & 32)
constexpr bool kZeroResumePermitLost = true;  // ZERO_NEG=resume_permit_lost: only the block's permit is kept
#else
constexpr bool kZeroResumePermitLost = false;
#endif

// Resume's, for a thread left at its call, before park's take of its permit (interrupts masked, t's home).
void ZeroResume(SccTcb* t) {
  ZeroReq& r = ThreadStackOf(t)->zero;
  if (r.armed == 0) return;  // a park's resume
  ZeroResumed(t);
  // The permit held at the block, or the one an unpark set during the wait, for the next park: that park may
  // return at once (spurious, as park allows), but an unpark is never lost.
  if (!kZeroResumePermitLost) r.permit = 1 + ((r.permit - 1) | t->permit);
  if (t->gprs.rsp - 8 < t->stack_base) PANIC("zero: no room below the caller's rsp for the retry's return word");
  t->gprs.rsp -= 8;
  *reinterpret_cast<uint64_t*>(t->gprs.rsp) = reinterpret_cast<uint64_t>(&ZeroRetryCall);
}

// Resume's, after park's take: the permit ZeroResume kept, back on t (interrupts masked, t's home).
void ZeroPermitBack(SccTcb* t) {
  ZeroReq& r = ThreadStackOf(t)->zero;
  if (r.permit == 0) return;
  t->permit = r.permit - 1;
  r.permit = 0;
}

[[noreturn]] void ZeroWaitAlloc(uint64_t h, uint64_t k, uint64_t u) {
  SccTcb* const self = CurrentTcb();
  ZeroWaitCheck(self);
  // D:3208: the retry runs SccRtAlloc again with the arguments saved here, which kernel code does not keep.
  if (self->kernel_code != 0) PANIC("heap: kernel code waited on the heap (the zero wait)");
  const uint64_t sp = reinterpret_cast<uint64_t>(__builtin_frame_address(0));
  if (sp >= self->stack_base && sp < self->stack_top) PANIC("zero: a zero wait in SccRtAlloc called directly, not by slot 0's entry");
  IrqOff off;
  Cpu& c = ThisCpu();
  DrainRemote(c);
  self->gprs.rdi = h;
  self->gprs.rsi = k;
  self->gprs.r8 = u;
  SaveControl(self);
  self->gprs.rax = self->gprs.rdx = self->gprs.rcx = 0;
  self->saved = kSavedAtCall; KRAKEN_DRIVE_SAVED_AT_CALL(self); KRAKEN_PHASE_SWITCH_OUT(c, self)
  ZeroReq& r = ThreadStackOf(self)->zero;
  r.permit = 1 + self->permit;
  self->permit = 0;
  r.armed = 1;
  self->state = kThreadBlocked;
  StatAdd(&St().blocks, 1);
  ZeroQueue(self);
  Schedule(c, self);  // returns only if self runs on, its frames intact: the retry from here
  ZeroResume(self);
  ParkTake(c, self);
  ZeroPermitBack(self);
  ThreadResumeAtCall();  // the kernel stack's frames are dropped
  __builtin_unreachable();
}

// The zeroers' stalled-wait watchdog (zero_x64.cc): e on this CPU's deadline queue (interrupts masked).
void ZeroTimerLink(TimerEntry* e, uint64_t deadline, bool rearm) {
  Cpu& c = ThisCpu();
  TimerLink(c, e, deadline);
  if (rearm) TimerRearm(c);
}
