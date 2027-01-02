/*
 * Kraken EFI stub, x86-64: a raw unit's threads on one CPU, cooperative
 * (the thread routines: slots 1, 3, 6, 11, 12, 13; slot 4, unpark, is
 * runtime_x64.cc's, for thread and handler context alike).
 *
 * Threads. Every thread's TCB is in a slot of the slot window (AllocSlot,
 * runtime_x64.h). The unit's main thread is AllocThread's; scc_rt_alloc_tcb
 * hands out a slot for each spawn, scc_rt_thread_init gives it a stack of
 * class 0 from the stack pool, and scc_rt_spawn makes it runnable. Slots are
 * not reused before thread_max (TCBs are not reclaimed), so a TCB names one
 * thread for the unit's whole run.
 *
 * Scheduling. Threads stay on the CPU that entered the unit (the BSP). The
 * CPU's record holds the scheduler's state (x64.h, Cpu): the current
 * thread, the run queue (EEVDF, below), the wake list, the reschedule flag
 * and the park counts. scc_rt_spawn makes a thread runnable and returns. unpark
 * (slot 4; runtime_x64.cc, ThreadUnparkTcb) is lock-free, so that it may
 * run in an interrupt handler: on the thread's home CPU it sets the permit
 * and, if the thread is blocked, pushes it onto that CPU's wake list (once:
 * the kWakeListed bound flag) and sets the reschedule flag (Cpu::resched);
 * on another CPU it hands the home a request (SccTcb::remote_link), which
 * the home applies at its next drain. The scheduling points drain the wake list
 * onto the run queue: park (no permit) and exit, which then run the queue's
 * first; the idle loop, with no runnable thread (`sti; hlt`, then look
 * again); and every routine's return through a full slot entry while the
 * flag is set, where the caller yields to a woken thread
 * (ThreadYieldAtReturn) and resumes later with the routine's results. The
 * flag is also set by a spawn and by a switch that leaves the run queue
 * non-empty, so threads that never block take turns at their routine
 * returns. A thread that calls no routine is switched away from by
 * preemption (below). The run queue is touched only with interrupts masked, on that one
 * CPU; it needs a lock once threads run on several CPUs, and a wake from
 * another CPU an IPI.
 *
 * Kernel stack (one per CPU). Every routine runs on the CPU's kernel stack,
 * entered through its slot entry, which saves the unit's callee-saved
 * registers and rsp in the TCB (runtime_x64.h, KRAKEN_KABI_ENTRY_CALL). A
 * thread that blocks keeps no kernel frame: it is left "at its call"
 * (SccTcb::saved = kSavedAtCall), with its MXCSR and x87 control word (both
 * callee-saved under System V) stored in its XSAVE area's legacy part, and
 * the kernel stack is reused by whatever runs next. It resumes at its
 * routine's return (ThreadResumeAtCall, runtime.asm): those registers and
 * the routine's results (rax, rdx, rcx; 0 for park) loaded, `ret`. No vector state is saved at such a switch: at a call every
 * vector register is caller-saved. A new thread starts with every register
 * in its TCB (kSavedFull), through RuntimeEnterThread.
 *
 * The rule this gives every routine: one that can block does so only at its
 * entry, before it changes anything, so that what it still has to do when
 * the thread resumes is done by the scheduler (park: take the permit).
 *
 * Preemption (one CPU; preempt anywhere in unit code until the drive
 * exists). An involuntary switch happens only at the end of an interrupt
 * that came in thread code (entry.asm, isr_standard_stub, then
 * ThreadPreemptCheck): the interrupted rsp on the running thread's stack,
 * and its rip outside the kernel's image, so never inside a routine, not
 * even the ones that run on the thread's stack (slot 4's entry, the leaf
 * entries, the slot entries' first and last instructions). Threads whose
 * code is the kernel's (KernelSpawn's, and the self-tests', which start in
 * the kernel's image: SccTcb::kernel_code) may be preempted anywhere on
 * their own stack. It is due when a wake is pending (a handler, or a
 * thread, unparked a blocked thread) or when the running thread's slice
 * (1 ms) is over and another thread is runnable. Inside a routine on the
 * kernel stack the reschedule flag makes the routine's return yield
 * instead; at kernel code on the thread's stack the timer tries again
 * 20 us later. The interrupt stub's tail (runtime.asm, ThreadPreemptTail)
 * saves every register in the TCB and the extended state (XSAVE) in a save
 * area from this CPU's pool, and the thread goes to the back of the run
 * queue (kSavedPreempted); it resumes through RuntimeEnterThread, which
 * gives the area back. Only a preempted thread holds a save area: a
 * blocked, yielded or new thread holds none (its MXCSR and x87 control
 * word are TCB words), and a TCB holds no XSAVE area.
 * The one-shot timer is armed for the slice's end only while another
 * thread is runnable (tickless otherwise): TSC-deadline mode when the CPU
 * has it, else the LAPIC one-shot (TIMER_LAPIC=1 forces it, build.sh). A
 * thread-context unpark that pushes a wake with no timer armed arms it to
 * fire at once (stub_x64.cc, ThreadWakeKick), so a woken thread does not
 * wait for a spinning unparker.
 *
 * The run queue (sched_eevdf.h) is one CPU's
 * EEVDF queue: the eligible thread with the earliest virtual deadline runs.
 * Every thread that becomes runnable (a spawn, an unpark from a thread or
 * a handler, a bounded park's expiry, all through DrainWakes) joins at
 * zero lag; a thread that parks or exits with negative lag stays, delayed,
 * until a pick takes it out or a wake clears the flag (E-1). The running
 * thread is charged its service at every scheduling point and at every
 * interrupt's end; its slice ends where its request does. The decision at
 * an interrupt's end, a routine's return (the yield) and a slice's end is
 * one question: would a pick run another thread? An ordinary thread has
 * weight kRqW0 and a request of one slice (1 ms); a thread that binds a
 * handler with rebind becomes a driver (ThreadMarkDriver: eight times the
 * weight, a 100 us request).
 *
 * The scheduler's state machine, run queue, wake list, preemption decision
 * and save-area pool are written with no assembly: the switch is the one
 * hook (ThreadResumeAtCall, RuntimeEnterThread and ThreadPreemptTail), so
 * that they can move to a file shared with AArch64.
 */
#ifndef KRAKEN_EFI_THREAD_X64_H_
#define KRAKEN_EFI_THREAD_X64_H_

#include <stdint.h>  // clang's own header

#include "runtime_x64.h"

struct TimerEntry;  // x64.h: an entry of a CPU's deadline queue

/* scc's Layout.maxThreads (Scc/Config.lean, 1023) does not bind bare metal:
   scc_rt_thread_reserve takes no abort, and more than 1023 spawns run beyond
   what the certified source semantics describes. Linux keeps its cap; here a
   spawn memory refuses takes `threads` (alloc_tcb, thread_init). */
/* scc's abort code for a thread that cannot be created (AbortKind.threads). */
constexpr uint64_t kAbortThreads = 5;

/* The unit's main thread, t (AllocThread): counted live; the save-area
   pool's first areas. */
void ThreadsAddMain(SccTcb* t);
/* Before the main thread's first instruction (EnterThread): with a thread
   already runnable beside it (KernelSpawn), its slice starts. */
void ThreadsStart();
/* Preemptions on this CPU so far, and the save areas preempted threads
   hold now. */
uint64_t ThreadPreemptions();
uint64_t ThreadSaveAreasHeld();
/* The one-shot timer for a slice (ord_x64.asm, NASM): armed to fire at
   the TSC value deadline (Cpu::timer_armed set), or disarmed. Both do
   nothing in the builds whose periodic tick owns the timer
   (PARK_TEST_TICKS, LINE_SELFTEST), whose every tick ends with the check. */
extern "C" void ThreadTimerArm(uint64_t deadline);
extern "C" void ThreadTimerDisarm();
/* The deadline queue (timer_selftest_x64.cc tests it): one
   per CPU (Cpu::dl_head), replacing the single slice deadline. The slice's
   end and its retry are entries; so are a test's (TIMER_SELFTEST), and
   later the timer line's and the bounded parks'. The one-shot timer is
   armed for the head, and disarmed when the queue is empty (tickless).
   TimerInsert queues e at deadline on this CPU (first taking it out if it
   is queued); TimerRemove takes it out (nothing if it is not queued);
   TimerQueued counts this CPU's entries. All three mask interrupts
   themselves. ThreadTimerExpire is the timer interrupt's part. */
void TimerInsert(TimerEntry* e, uint64_t deadline);
void TimerRemove(TimerEntry* e);
uint64_t TimerQueued();
void ThreadTimerExpire();
/* Bounded parks (PARK_BOUND_US=W, build.sh;
   form (a)): a thread that blocks in park joins its CPU's bound list with
   the deadline now + W, and leaves it when it is made runnable. The list
   is in park order, so in deadline order, and one deadline-queue entry
   (Cpu::bound_entry) is armed for its head. At the deadline a thread still
   blocked is pushed on the wake list as an unpark pushes it, with
   kBoundExpired set but no permit, and the scheduler runs a blocked thread
   whose permit is set or whose bound expired. It resumes in park, whose
   exchange of the permit with 0 is the one decision: a permit that raced
   in is taken, with its acquire (a normal return); none, and the return is
   spurious (Cpu::bound_returns). Such a return synchronises with nothing;
   that a lost interrupt ends in a timeout is a tested runtime property. W
   = 0 (the default): no bound, and no bound list. */
uint64_t ThreadBoundReturns();

/* The routines (slots 1, 3, 6, 11, 12, 13), as their slot entries call them. */
KRAKEN_SCC_ABI uint64_t SccRtAllocTcb(uint64_t h, uint64_t k);
KRAKEN_SCC_ABI void SccRtPark();
extern "C" [[noreturn]] KRAKEN_SCC_ABI void ExitThreadIrqOff();  // slot 6's body (SccRtExitThreadEntry)
KRAKEN_SCC_ABI uint64_t SccRtThreadReserve();
KRAKEN_SCC_ABI uint64_t SccRtThreadInit(uint64_t tcb);
KRAKEN_SCC_ABI int64_t SccRtSpawn(uint64_t tcb, uint64_t top, uint64_t entry, uint64_t arg,
                                  uint64_t w1, uint64_t w2);

/* One line of counts ("threads: spawns ..."), when the unit spawned. For
   the paths that end the unit. */
void ThreadReport();
/* Yields at a routine's return so far (ThreadYieldAtReturn). */
uint64_t ThreadYields();
/* A thread the kernel makes, before the unit's main thread runs: a kernel
   slot and a class-0 stack, started at entry(arg) like a spawned thread
   (no unit routine made it), runnable, counted live. For the tests that
   need a second thread beside a unit (THREAD_COMPUTE, build.sh). */
SccTcb* KernelSpawn(const void* entry, uint64_t arg, bool counted = true);  // counted: in gLive (a unit thread's end waits)
/* The calling thread binds a handler (rebind, line_x64.cc): it becomes a
   driver, for the unit's run. */
void ThreadMarkDriver();
/* For the self-tests: t's weight and request (microseconds), from now on
   (t running, or not yet joined). */
void ThreadSetSched(SccTcb* t, uint64_t weight, uint64_t request_us);
/* A copy of this CPU's run queue (its counts, for the self-tests). */
RqQueue ThreadRunQueue();

/* The drive (DRIVE_POLICY, build.sh; thread_x64.cc, "The drive", at the
   file's end). Its hooks are macros appended to existing lines, empty
   without it, so that a build without it keeps every object byte for byte
   (the PANIC lines included). */
#if KRAKEN_DRIVE_POLICY
#include "gctab_x64.h"  // SccNextSafePointsForThread, SccPcInUnitCode
struct Cpu;  // x64.h
void DriveContinue(Cpu& c, SccTcb* t, const uint64_t* frame, uint64_t rbp);
bool DriveStart(Cpu& c, SccTcb* t, const uint64_t* frame, uint64_t rbp);
void DriveAssertIdle(Cpu& c, const char* where);
void DriveEndAtSwitchOut(Cpu& c);
void DriveReport();
void DriveSavedPreempted(Cpu& c, SccTcb* t);
extern "C" uint64_t DriveDbEntry;  // entry.asm: #DB, a drive's stop
// at_safe_point's word (bit 0). Every read and write of the bit goes through
// KRAKEN_AT_SP_WORD, so that moving it into another TCB word changes
// KRAKEN_AT_SP_FIELD alone. The word is drive_flags, the TCB's kernel-only
// drive word (runtime_x64.h, offset 456, past the compiler prefix).
#define KRAKEN_AT_SP_FIELD drive_flags
#define KRAKEN_AT_SP_WORD(t) ((t)->KRAKEN_AT_SP_FIELD)
// ThreadPreemptCheck's third argument: the interrupted rbp (entry.asm).
#define KRAKEN_DRIVE_RBP_PARAM , uint64_t rbp
#if KRAKEN_DRIVE_C3
/* SCHED_DRIVE (build.sh; thread_x64.cc, at the file's end): the #DB's causes,
   the spawn child's safe point, and SCHED_DRIVE: every interrupt end in a
   unit thread drives it (no preemption by the timer), every dispatch and
   every full routine's return into unit code arms the next stops. Its
   hooks replace the in-cycle ones where they differ. */
#if !(defined(KRAKEN_SCHED_DRIVE) && KRAKEN_SCHED_DRIVE)
#error "KRAKEN_DRIVE_C3 is SCHED_DRIVE's (build.sh)"
#endif
void DriveContinue3(Cpu& c, SccTcb* t, const uint64_t* frame, uint64_t rbp);
void DriveReport3();
void DriveChild3(SccTcb* t); uint64_t DriveChildFlags3(uint64_t rip, uint64_t rsp, uint64_t kernel_code, uint64_t flags);
void DriveStopDiag3(const SccTcb* t, uint64_t rip, uint64_t rbp, uint64_t rsp);
bool DriveSchedCheck3(Cpu& c, SccTcb* t, const uint64_t* frame, uint64_t rbp); bool SchedWdJudge(Cpu& c, const SccTcb* t, const uint64_t* frame);
void DriveDispatch3(Cpu& c, SccTcb* t, int how);
void DriveYieldStays3(Cpu& c);
#define KRAKEN_DRIVE_CONTINUE(c, t, frame) \
  if (DriveSchedCheck3(c, t, frame, rbp)) return;
#define KRAKEN_DRIVE_DISPATCH(c, t, how) DriveDispatch3(c, t, how)
#define KRAKEN_DRIVE_YIELD_STAYS(c) DriveYieldStays3(c)
#define KRAKEN_DRIVE_START(c, t, frame) \
  if (DriveStart(c, t, frame, rbp)) return;
#define KRAKEN_DRIVE_IDLE(c, where) DriveAssertIdle(c, where)
#define KRAKEN_DRIVE_SWITCH_OUT(c) DriveEndAtSwitchOut(c)
#define KRAKEN_DRIVE_REPORT() DriveReport3()
#define KRAKEN_DRIVE_SAVED_PREEMPTED(c, t) DriveSavedPreempted(c, t)
#define KRAKEN_DRIVE_CHILD(t) DriveChild3(t)
#define KRAKEN_DRIVE_STOP_DIAG(t, rip, rbp, rsp) DriveStopDiag3(t, rip, rbp, rsp)
#else
// A live drive: the decision is taken, the drive runs on to its stop.
#define KRAKEN_DRIVE_CONTINUE(c, t, frame) \
  if ((c).drive_active) {                  \
    KRAKEN_DT_DC0(c) DriveContinue(c, t, frame, rbp); KRAKEN_DT_DC1(c) \
    return;                                \
  }
#define KRAKEN_DRIVE_START(c, t, frame) \
  if (DriveStart(c, t, frame, rbp)) return;
#define KRAKEN_DRIVE_IDLE(c, where) DriveAssertIdle(c, where)
#define KRAKEN_DRIVE_SWITCH_OUT(c) DriveEndAtSwitchOut(c)
#define KRAKEN_DRIVE_REPORT() DriveReport()
#define KRAKEN_DRIVE_SAVED_PREEMPTED(c, t) DriveSavedPreempted(c, t)
#define KRAKEN_DRIVE_CHILD(t)
#define KRAKEN_DRIVE_STOP_DIAG(t, rip, rbp, rsp)
#define KRAKEN_DRIVE_DISPATCH(c, t, how)
#define KRAKEN_DRIVE_YIELD_STAYS(c)
#endif
// at_safe_point (thread_x64.cc, "The drive"; bit 0 of KRAKEN_AT_SP_WORD).
#define KRAKEN_DRIVE_SAVED_AT_CALL(t) (KRAKEN_AT_SP_WORD(t) |= 1)
// #DB to DriveDbEntry on IST 1 (stub_x64.cc, the IDT; the argument why that
// is sound is at DriveDbEntry, entry.asm).
#define KRAKEN_DRIVE_DB_GATE(isrs) (isrs)[1] = &DriveDbEntry
#define KRAKEN_DRIVE_DB_IST(desc, i) \
  if ((i) == 1) (desc).ist = 1
#else
#define KRAKEN_DRIVE_RBP_PARAM
#define KRAKEN_DRIVE_CONTINUE(c, t, frame)
#define KRAKEN_DRIVE_START(c, t, frame)
#define KRAKEN_DRIVE_IDLE(c, where)
#define KRAKEN_DRIVE_SWITCH_OUT(c)
#define KRAKEN_DRIVE_REPORT()
#define KRAKEN_DRIVE_SAVED_PREEMPTED(c, t)
#define KRAKEN_DRIVE_SAVED_AT_CALL(t)
#define KRAKEN_DRIVE_CHILD(t)
#define KRAKEN_DRIVE_DISPATCH(c, t, how)
#define KRAKEN_DRIVE_YIELD_STAYS(c)
#define KRAKEN_DRIVE_DB_GATE(isrs)
#define KRAKEN_DRIVE_DB_IST(desc, i)
#endif

/* DOMAINS K3 (build.sh DOMAINS=1; domain_x64.h, "K3"): a thread's HOME
   word (SccTcb::home, TCB v2) is set where its TCB is made: the root's name
   for the main thread and kernel-made threads (AllocThread, KernelSpawn),
   the spawner's HOME for a unit spawn (SccRtSpawn; spawn
   inside a build of D makes a D thread is K10's). Here, at the end, and
   called on existing lines, so that a build without DOMAINS keeps every
   object byte for byte. */
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
void DomTcbHomeRoot(SccTcb* t);
void DomTcbHomeSpawn(SccTcb* t, const SccTcb* spawner);
void DomThreadReport();
#define KRAKEN_DOM_HOME_ROOT(t) DomTcbHomeRoot(t)
#define KRAKEN_DOM_HOME_SPAWN(t, self) DomTcbHomeSpawn(t, self)
#define KRAKEN_DOM_THREAD_REPORT() DomThreadReport()
/* TIMER K1/K3 (dom_k10_x64.cc; KRAKEN_ALARM_SLOTS only): whether self may
   give t spawn flags: self's HOME is the timer domain and t's slot was
   charged to it. */
bool DomTimerFlagsOk(const SccTcb* self, const SccTcb* t);
#define KRAKEN_DOM_TIMER_FLAGS_OK(self, t) DomTimerFlagsOk(self, t)
#else
#define KRAKEN_DOM_TIMER_FLAGS_OK(self, t) true
#define KRAKEN_DOM_HOME_ROOT(t)
#define KRAKEN_DOM_HOME_SPAWN(t, self)
#define KRAKEN_DOM_THREAD_REPORT()
#endif

/* DOMAINS K5 (domain_x64.h, "K5"; thread_x64.cc, at its end): the kill's
   thread side, through macros on existing lines of thread_x64.cc and
   stub_x64.cc, so that without DOMAINS every object stays byte for byte
   (the PANIC lines included). With DOMAINS: each dispatch publishes
   running[cpu], fences and re-checks (DomDispatch); the dispatch and queue
   sites call RunnableOrReap (the lazy reap): PickNext (DomPickNext, at most kDeadPerPick
   dead picks per call), DrainWakes and BoundExpire; a killed thread leaves
   the queue for good (DomLeaveCurr); the spawn guard runs at alloc_tcb and
   thread_init (DomSpawnGuard). */
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
struct Cpu;
SccTcb* DomPickNext(Cpu& c, SccTcb* fallback, bool* capped);
SccTcb* DomPickOrSelf(Cpu& c, SccTcb* self);
bool DomRunnableOrReap(Cpu& c, SccTcb* t, uint32_t site);
void DomDispatch(Cpu& c, SccTcb* t);
void DomIdle(Cpu& c);
void DomLeaveCurr(Cpu& c, SccTcb* self);
void DomRunning(Cpu& c, SccTcb* t);
void DomSpawnGuard(SccTcb* self);
#define KRAKEN_DOM_PICK_PARAMS , SccTcb* fallback = nullptr, bool* capped = nullptr
#define KRAKEN_DOM_PICK(c) return DomPickNext(c, fallback, capped);
#define KRAKEN_DOM_BOUND_REAP(c, t) \
  if (!DomRunnableOrReap(c, t, 2)) continue;
#define KRAKEN_DOM_WAKE_REAP(c, t, next)                               \
  if (t->state == kThreadBlocked && !DomRunnableOrReap(c, t, 1)) { \
    t = next;                                                      \
    continue;                                                      \
  }
#define KRAKEN_DOM_APPLY_REAP(c, t) \
  if (!DomRunnableOrReap(c, t, 1)) return false;
#define KRAKEN_DOM_DISPATCH(c, t) DomDispatch(c, t);
#define KRAKEN_DOM_LEAVE_CURR(c, self) DomLeaveCurr(c, self)
#define KRAKEN_DOM_CAPPED_DECL bool capped = false;
#define KRAKEN_DOM_SCHED_PICK_ARGS , nullptr, &capped
// The dead-pick cap spent: the idle drain goes on in chunks, with
// interrupts let in between and no HLT; else this CPU is idle.
#define KRAKEN_DOM_IDLE(c)                               \
  if (capped) {                                          \
    IrqWindow();                                         \
    continue;                                            \
  }                                                      \
  DomIdle(c);
#define KRAKEN_DOM_PICK_OR_SELF(c, self) DomPickOrSelf(c, self)
#define KRAKEN_DOM_RUNNING(c, t) DomRunning(c, t);
#define KRAKEN_DOM_SPAWN_GUARD() DomSpawnGuard(CurrentTcb());
void DomBuildThreadExit(SccTcb* t);
#define KRAKEN_DOM_BUILD_EXIT(t) DomBuildThreadExit(t);  // K10b-1: an unbalanced build reset
#else
#define KRAKEN_DOM_PICK_PARAMS
#define KRAKEN_DOM_PICK(c)
#define KRAKEN_DOM_BOUND_REAP(c, t)
#define KRAKEN_DOM_WAKE_REAP(c, t, next)
#define KRAKEN_DOM_APPLY_REAP(c, t)
#define KRAKEN_DOM_DISPATCH(c, t)
#define KRAKEN_DOM_LEAVE_CURR(c, self) RqLeaveCurr(&(c).rq)
#define KRAKEN_DOM_CAPPED_DECL
#define KRAKEN_DOM_SCHED_PICK_ARGS
#define KRAKEN_DOM_IDLE(c)
#define KRAKEN_DOM_PICK_OR_SELF(c, self) PickNext(c)
#define KRAKEN_DOM_RUNNING(c, t)
#define KRAKEN_DOM_SPAWN_GUARD()
#define KRAKEN_DOM_BUILD_EXIT(t)
#endif
/* DOM_SELFTEST=3 (build.sh): the K5 kill self-test's main thread in place
   of the unit's, and its AP side (dom_kill_selftest_x64.h). */
#if defined(KRAKEN_DOM_SELFTEST) && KRAKEN_DOM_SELFTEST == 3
KRAKEN_SCC_ABI void DomKillSelfTestMain(SccTcb* me, const SccStartBlock* start);
void DomKillSelfTestAp();
#define KRAKEN_DOM_MAIN_ENTRY(e) reinterpret_cast<const void*>(&DomKillSelfTestMain)
#define KRAKEN_DOM_AP_HOOK() ((void)0)  // a test thread on each AP runs it (TestThreadOn)
#elif defined(KRAKEN_DOM_SELFTEST) && KRAKEN_DOM_SELFTEST == 4
/* DOM_SELFTEST=4: the K4 allocation self-test's main thread in place of
   the unit's (dom_alloc_selftest_x64.h). */
KRAKEN_SCC_ABI void DomAllocSelfTestMain(SccTcb* me, const SccStartBlock* start);
#define KRAKEN_DOM_MAIN_ENTRY(e) reinterpret_cast<const void*>(&DomAllocSelfTestMain)
#define KRAKEN_DOM_AP_HOOK() ((void)0)
#elif defined(KRAKEN_DOM_SELFTEST) && KRAKEN_DOM_SELFTEST == 5
/* DOM_SELFTEST=5: the K10a handle-routine self-test's main thread
   (dom_k10_selftest_x64.cc). */
KRAKEN_SCC_ABI void DomK10SelfTestMain(SccTcb* me, const SccStartBlock* start);
#define KRAKEN_DOM_MAIN_ENTRY(e) reinterpret_cast<const void*>(&DomK10SelfTestMain)
#define KRAKEN_DOM_AP_HOOK() ((void)0)
#elif defined(KRAKEN_DOM_SELFTEST) && KRAKEN_DOM_SELFTEST == 7
/* DOM_SELFTEST=7: the heal self-test's main thread (heal_selftest_x64.cc). */
KRAKEN_SCC_ABI void HealSelfTestMain(SccTcb* me, const SccStartBlock* start);
#define KRAKEN_DOM_MAIN_ENTRY(e) reinterpret_cast<const void*>(&HealSelfTestMain)
#define KRAKEN_DOM_AP_HOOK() ((void)0)
#elif defined(KRAKEN_DOM_PUB_SELFTEST) && KRAKEN_DOM_PUB_SELFTEST
/* DOM_PUB_SELFTEST=1 (the DOMAINS marker image, DOM_SELFTEST=0): the domain publication self-test's main thread
   (dom_pub_selftest_x64.cc). */
KRAKEN_SCC_ABI void DomPubSelfTestMain(SccTcb* me, const SccStartBlock* start);
#define KRAKEN_DOM_MAIN_ENTRY(e) reinterpret_cast<const void*>(&DomPubSelfTestMain)
#define KRAKEN_DOM_AP_HOOK() ((void)0)
#elif defined(KRAKEN_DOM_FREE_TEST) && KRAKEN_DOM_FREE_TEST
/* DOM_FREE_TEST=1 (the DOMAINS marker image with DOM_FREE, DOM_SELFTEST=0): the record free self-test's main
   thread (dom_free_selftest_x64.cc). */
KRAKEN_SCC_ABI void DomFreeSelfTestMain(SccTcb* me, const SccStartBlock* start);
#define KRAKEN_DOM_MAIN_ENTRY(e) reinterpret_cast<const void*>(&DomFreeSelfTestMain)
#define KRAKEN_DOM_AP_HOOK() ((void)0)
#elif defined(KRAKEN_DOM_RETURN_TEST) && KRAKEN_DOM_RETURN_TEST
/* DOM_RETURN_TEST=1 (the DOMAINS marker image, DOM_SELFTEST=0): the carve return self-test's main thread
   (dom_return_selftest_x64.cc). */
KRAKEN_SCC_ABI void DomReturnSelfTestMain(SccTcb* me, const SccStartBlock* start);
#define KRAKEN_DOM_MAIN_ENTRY(e) reinterpret_cast<const void*>(&DomReturnSelfTestMain)
#define KRAKEN_DOM_AP_HOOK() ((void)0)
#elif defined(KRAKEN_LEAF_RACE_TEST) && KRAKEN_LEAF_RACE_TEST
/* LEAF_RACE_TEST=1 (build.sh; DOM_SELFTEST=0): the I-TB C3 leaf-race test's
   main thread (leafrace_selftest_x64.cc). */
KRAKEN_SCC_ABI void LeafRaceSelfTestMain(SccTcb* me, const SccStartBlock* start);
extern uint64_t gLeafRaceStep3[2];  // kill step 3's start and end (domain_x64.cc), TSC
extern uint64_t gLeafRaceDev;       // the virtio-net function's device (stub_x64.cc)
// The boot's K6 self-test (stub_x64.cc) is replaced: it leaves the lend pool exhausted; the
// test's device is the virtio-net function's.
#define KRAKEN_LEAF_RACE_OR_K6(k6) (gLeafRaceDev = reinterpret_cast<uint64_t>(&gVirtioNetObject))
// DomKill's step 3 (domain_x64.cc), timed for case P's wait (at least the leaf hold).
#define KRAKEN_LEAF_RACE_STEP3(stop) \
  OrdStore64(&gLeafRaceStep3[0], rdtsc()); stop; OrdStore64(&gLeafRaceStep3[1], rdtsc())
#define KRAKEN_DOM_MAIN_ENTRY(e) reinterpret_cast<const void*>(&LeafRaceSelfTestMain)
#define KRAKEN_DOM_AP_HOOK() ((void)0)
#elif defined(KRAKEN_ZERO_XDOM_TEST) && KRAKEN_ZERO_XDOM_TEST
/* ZERO_XDOM_TEST=1|2 (build.sh; DOMAINS=1, DOM_SELFTEST=0): the zeroers' cross-domain self-test's main thread
   (zero_xdom_selftest_x64.cc). */
KRAKEN_SCC_ABI void ZeroXdomSelfTestMain(SccTcb* me, const SccStartBlock* start);
extern const void* gZeroXdomUnit;  // zxl's entry
#define KRAKEN_DOM_MAIN_ENTRY(e) (gZeroXdomUnit = (e), reinterpret_cast<const void*>(&ZeroXdomSelfTestMain))
#define KRAKEN_DOM_AP_HOOK() ((void)0)
#elif defined(KRAKEN_ZERO_ORPHAN_TEST) && KRAKEN_ZERO_ORPHAN_TEST
/* ZERO_ORPHAN_TEST=1 (build.sh; DOMAINS=1, DOM_SELFTEST=0): the zeroers' orphan self-test's main thread
   (zero_orphan_selftest_x64.cc). */
KRAKEN_SCC_ABI void ZeroOrphanSelfTestMain(SccTcb* me, const SccStartBlock* start);
#define KRAKEN_DOM_MAIN_ENTRY(e) reinterpret_cast<const void*>(&ZeroOrphanSelfTestMain)
#define KRAKEN_DOM_AP_HOOK() ((void)0)
#elif defined(KRAKEN_MARKQ_SELFTEST) && KRAKEN_MARKQ_SELFTEST == 5
/* MARKQ_SELFTEST=5 (build.sh; the DOMAINS marker image): the slice drill's main thread
   (markq_slice_selftest_x64.cc). */
KRAKEN_SCC_ABI void MarkqSliceSelfTestMain(SccTcb* me, const SccStartBlock* start);
#define KRAKEN_DOM_MAIN_ENTRY(e) reinterpret_cast<const void*>(&MarkqSliceSelfTestMain)
#define KRAKEN_DOM_AP_HOOK() ((void)0)
#elif defined(KRAKEN_MARKQ_SELFTEST) && (KRAKEN_MARKQ_SELFTEST == 3 || KRAKEN_MARKQ_SELFTEST == 4)
/* MARKQ_SELFTEST=3/4 (build.sh; the DOMAINS marker image): the close drills' main thread
   (markq_close_selftest_x64.cc). */
KRAKEN_SCC_ABI void MarkqCloseSelfTestMain(SccTcb* me, const SccStartBlock* start);
#define KRAKEN_DOM_MAIN_ENTRY(e) reinterpret_cast<const void*>(&MarkqCloseSelfTestMain)
#define KRAKEN_DOM_AP_HOOK() ((void)0)
#else
#define KRAKEN_DOM_MAIN_ENTRY(e) (e)
#define KRAKEN_DOM_AP_HOOK() ((void)0)
#endif
#if !(defined(KRAKEN_LEAF_RACE_TEST) && KRAKEN_LEAF_RACE_TEST)
#define KRAKEN_LEAF_RACE_STEP3(stop) stop
#define KRAKEN_LEAF_RACE_OR_K6(k6) k6
#endif
/* HEDGE_SELFTEST=1..4 (build.sh; it sets UNIT_CHECKS): the hedge
   self-test's main thread in place of the unit's (hedge_selftest_x64.cc). */
#if defined(KRAKEN_HEDGE_SELFTEST) && KRAKEN_HEDGE_SELFTEST
KRAKEN_SCC_ABI void HedgeSelfTestMain(SccTcb* me, const SccStartBlock* start);
#define KRAKEN_ALARM_MAIN_ENTRY(e) reinterpret_cast<const void*>(&HedgeSelfTestMain)
#elif defined(KRAKEN_ALARM_SELFTEST) && KRAKEN_ALARM_SELFTEST
KRAKEN_SCC_ABI void AlarmSelfTestMain(SccTcb* me, const SccStartBlock* start);
void AlarmSelfTestAp();
#define KRAKEN_ALARM_MAIN_ENTRY(e) reinterpret_cast<const void*>(&AlarmSelfTestMain)
#else
#define KRAKEN_ALARM_MAIN_ENTRY(e) (e)
#endif
/* The APs in the scheduler, the IPIs, CpuCall and CpuRound (smp_x64.cc). */
// The round (CpuRound) has one production caller, PhaseFlip (PHASE_HS=1,
// phase_x64.cc); otherwise only the SMP self-test (SMP_SELFTEST, which every
// SMP_NEG needs) and the unit-stop test run one: compiled in those images only.
#if (defined(KRAKEN_SMP_SELFTEST) && KRAKEN_SMP_SELFTEST) || (defined(KRAKEN_UNIT_STOP_TEST) && KRAKEN_UNIT_STOP_TEST) || (defined(KRAKEN_PHASE_HS) && KRAKEN_PHASE_HS)
#define KRAKEN_SMP_ROUNDS 1
#else
#define KRAKEN_SMP_ROUNDS 0
#endif
// A call's function, on the call's CPU in its handler, interrupts masked:
// in[0..2] its inputs, out[0..2] its results (a result word the fn does not
// write is unspecified), both arrays on that CPU's stack.
using SmpCallFn = void (*)(const uint64_t in[3], uint64_t out[3]);
// Sends CPU cpu the wake (which 0) or the call (1) interrupt, unless one is
// pending there; returns whether it sent. Any context.
bool SendIpi(uint32_t cpu, uint32_t which);
// InterruptStub: the IPI vectors' handler (no EOI); false for other vectors.
bool SmpVector(uint64_t vector);
// fn(in, out) on CPU cpu, in its handler, interrupts masked, with in =
// {a0, a1, a2}; returns once it ran, its results in out. On this CPU it
// runs at once. Interrupts enabled, no spin lock held.
void CpuCall(uint32_t cpu, SmpCallFn fn, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t out[3]);
#if KRAKEN_SMP_ROUNDS
using SmpFn = void (*)(void*);
// fn(arg) once on every CPU in the scheduler, this one included; returns
// once all ran. As CpuCall. fn takes no lock, allocates nothing, never waits.
// Test images and PHASE_HS=1 (KRAKEN_SMP_ROUNDS).
void CpuRound(SmpFn fn, void* arg);
#endif
// Whether CpuCall or CpuRound may be called here (CheckCaller's rules, which
// PANIC instead): every CPU joined, interrupts enabled, no spin lock held.
bool CallerOk();
[[noreturn]] void SmpApJoin(struct Cpu* self);
void SmpBspBarrier();
void SmpApTimer(volatile uint32_t* lapic);  // stub_x64.cc
void ThreadsApInit();                       // thread_x64.cc
[[noreturn]] void ThreadsApIdle();          // thread_x64.cc
#define KRAKEN_SMP_AP_JOIN(self) SmpApJoin(self);
/* The unit-end stop (smp_x64.cc, UnitStopClaim and UnitStopRound): every
   end path claims the end first (a CPU that loses acks and halts), turns
   the handed-out functions' interrupts off, and stops every other CPU in
   the scheduler: a call IPI, then a wait for each CPU's ack, serving its
   own calls and rounds meanwhile. A CPU acks only where no routine is half
   done and it holds no counted lock (the points below; the one exception
   is a call's or a round's wait on a CPU that acked, smp_x64.cc), and then
   halts with interrupts masked. Where it acked, its Cpu::stop_acked: */
enum : uint64_t {
  kStopAckThread = 1,  // a: thread code interrupted (ThreadPreemptCheck)
  kStopAckReturn = 2,  // b: a routine's return (ThreadYieldAtReturn)
  kStopAckIdle = 3,    // c: the idle loop
  kStopAckSkip = 4,    // a call's or a round's wait on a CPU that acked
  kStopAckLost = 5,    // its own end lost the claim
  kStopAckRound = 6,   // a round asked for after the claim
  kStopAckVector = 7,  // UNIT_STOP_NEG=ack_in_routine only: at once, in the vector
  kStopAckTrap = 8,    // a CPU exception after another CPU's claim (TrapStub)
};
void UnitStopClaim();                                         // smp_x64.cc
void UnitStopRound();                                         // smp_x64.cc
[[noreturn]] void StopAckAndHalt(uint64_t point);             // thread_x64.cc
void StopDomClearSelf();                                      // thread_x64.cc
// Cpu::stop_pending's bits (this CPU's word, interrupts masked; the call
// vector ors them in): the unit's end, and a remote kill's kick (the
// current thread is a victim: switch away at the next point).
enum : uint64_t { kStopUnit = 1, kStopKick = 2 };
// The points' dispatchers (thread_x64.cc), with stop_pending nonzero: the
// unit's end acks (B and C halt; A returns kStopRet); else the kick, cleared
// unless the current thread is still a victim. A kick bit still set after
// the point forces the switch the queue would not make (A and B).
enum : uint64_t { kStopGo = 0, kStopRet = 1 };
uint64_t StopPointA(struct Cpu& c, SccTcb* t, const uint64_t* frame);  // thread_x64.cc
void StopPointB();                                                  // thread_x64.cc
void StopPointC(struct Cpu& c);                                     // thread_x64.cc
#define KRAKEN_UNIT_STOP_CLAIM() UnitStopClaim();
#define KRAKEN_UNIT_STOP_ROUND() StopHandedOutInterrupts(); UnitStopRound();
#define KRAKEN_UNIT_STOP() UnitStopClaim(); StopHandedOutInterrupts(); UnitStopRound();
/* A CPU exception (TrapStub, stub_x64.cc) is an end path too, on a CPU in
   the scheduler: TrapStopClaim claims first, as UnitStopClaim does. A CPU
   that finds another's claim records the trap in its own record
   (smp_x64.cc, gTrapRec), acks there (kStopAckTrap) and halts, before any line: nothing
   (no serial lock, no output) stands between its trap and the ack the
   ending CPU waits for, which prints the record after its round; the
   handed-out functions are the unit's, and the ending CPU turns them off. A CPU that wins (or traps in
   its own end) gives the trap's frame and lines, turns the handed-out
   functions off and runs the round. A CPU not in the scheduler: 0, today's
   halt. */
bool TrapStopClaim(uint64_t vector, uint64_t error, uint64_t rip, uint64_t cr2, uint64_t rsp);  // smp_x64.cc
#define KRAKEN_TRAP_STOP_CLAIM(vector, error, rip, cr2, rsp) \
  const bool trap_claimed_ = TrapStopClaim(vector, error, rip, cr2, rsp);
#define KRAKEN_UNIT_STOP_ROUND_TRAP() if (trap_claimed_) UnitStopRound();
#define KRAKEN_STOP_POINT_A(c, t, frame) \
  if ((c).stop_pending != 0 && StopPointA(c, t, frame) == kStopRet) return;
#define KRAKEN_STOP_POINT_B() if (readgsqword(offsetof(Cpu, stop_pending)) != 0) StopPointB();
#define KRAKEN_STOP_POINT_C(c) if ((c).stop_pending != 0) StopPointC(c);
// A kick forces the switch the queue would not make (ThreadPreemptCheck,
// ThreadYieldAtReturn: tested only when the queue would not switch).
#define KRAKEN_STOP_FORCED && (c.stop_pending & kStopKick) == 0
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
/* The remote kill (the stop step, with threads on several CPUs): a CPU whose
   running word holds a victim is kicked once per kill (KillKicks: the kick
   word's Xchg64, then a call IPI, no wait; interrupts may be masked), and
   its call vector marks the kick (KillKickTake) if its current thread is
   still a victim. Its next point switches away from it, and the pick reaps
   it (DomPickNext); with nothing left to run that CPU goes idle
   (DomPickOrSelf, KRAKEN_KICK_IDLE: ScheduleIdle, which never returns, so
   DomPickOrSelf's PANIC after it is unreachable). */
void KillKicks(const SccTcb* self, uint64_t* kicked);
void KillKickTake(struct Cpu& c);
#define KRAKEN_KILL_KICKS_DECL uint64_t kicked_[kMaxCpus / 64] = {};
#define KRAKEN_KILL_KICKS(self) KillKicks(self, kicked_);
#define KRAKEN_KILL_KICK_TAKE(c, kick) \
  if ((kick) != 0) KillKickTake(c);
[[noreturn]] void ScheduleIdle(struct Cpu& c);
#if defined(KRAKEN_DOM_SELFTEST) && KRAKEN_DOM_SELFTEST == 3
// DOM_SELFTEST=3 (test only): the idle entries counted by the switched-from
// thread's state, KILLED (its pick reaped it) or not (the dead-pick cap
// left it on the queue): KickIdleCount(0) and (1); and the kicks marked
// by a call vector, per CPU: KickMarkedCount(cpu).
void KickIdleNote(const SccTcb* self);
uint64_t KickIdleCount(uint32_t which);
void KickMarked(const struct Cpu& c);
uint64_t KickMarkedCount(uint32_t cpu);
#define KRAKEN_KICK_IDLE(c, self) KickIdleNote(self); ScheduleIdle(c);
#define KRAKEN_KICK_MARKED(c) KickMarked(c);
#else
#define KRAKEN_KICK_IDLE(c, self) ScheduleIdle(c);
#define KRAKEN_KICK_MARKED(c)
#endif
#else
#define KRAKEN_KILL_KICKS_DECL
#define KRAKEN_KILL_KICKS(self)
#define KRAKEN_KILL_KICK_TAKE(c, kick)
#define KRAKEN_KICK_IDLE(c, self)
#endif
/* The tests that use a CPU other than the boot CPU (DOM_SELFTEST=3,
   END_HOLD_TEST=3/4, LINE_STOP_TEST, HEAL_T20, ZERO_XDOM_TEST, ZERO_ORPHAN_TEST): the AP
   joins first and runs its CPU side on a test thread homed there
   (TestThreadOn, thread_x64.cc), interrupts masked as before. The boot CPU
   asks for them right after the join. */
#if (defined(KRAKEN_DOM_SELFTEST) && KRAKEN_DOM_SELFTEST == 3) || \
    (defined(KRAKEN_END_HOLD_TEST) && KRAKEN_END_HOLD_TEST >= 3) || \
    (defined(KRAKEN_LINE_STOP_TEST) && KRAKEN_LINE_STOP_TEST) || (defined(KRAKEN_LINE_PLACE_TEST) && KRAKEN_LINE_PLACE_TEST) || (defined(KRAKEN_LINE_CAP_TEST) && KRAKEN_LINE_CAP_TEST) || (defined(KRAKEN_IR_TO_AP) && KRAKEN_IR_TO_AP) || \
    (defined(KRAKEN_UNIT_STOP_TEST) && KRAKEN_UNIT_STOP_TEST) || \
    (defined(KRAKEN_ALARM_SELFTEST) && KRAKEN_ALARM_SELFTEST) || (defined(KRAKEN_HEAL_T20) && KRAKEN_HEAL_T20) || (defined(KRAKEN_HEAL_T24) && KRAKEN_HEAL_T24) || \
    (defined(KRAKEN_RSEQ_SELFTEST) && KRAKEN_RSEQ_SELFTEST) || (defined(KRAKEN_GC_VERIFY_APFIRST) && KRAKEN_GC_VERIFY_APFIRST) || (defined(KRAKEN_GC_VERIFY_ALLCPU) && KRAKEN_GC_VERIFY_ALLCPU) || (defined(KRAKEN_HEAL_DRILL) && KRAKEN_HEAL_DRILL) || \
    (defined(KRAKEN_LEAF_RACE_TEST) && KRAKEN_LEAF_RACE_TEST) || (defined(KRAKEN_HEAP_SELFTEST) && KRAKEN_HEAP_SELFTEST) || (defined(KRAKEN_PHASE_FLIPPER_CPU) && KRAKEN_PHASE_FLIPPER_CPU) || \
    (defined(KRAKEN_ZERO_XDOM_TEST) && KRAKEN_ZERO_XDOM_TEST) || \
    (defined(KRAKEN_ZERO_ORPHAN_TEST) && KRAKEN_ZERO_ORPHAN_TEST)
#define KRAKEN_SMP_TEST_JOBS 1
// Asks CPU cpu (in the scheduler) to run job() on a test thread homed there,
// interrupts masked while job runs; the thread then parks for good and
// does not count as live (the unit's end does not wait for it).
void TestThreadOn(uint32_t cpu, void (*job)());
// From an AP's idle loop: starts the test threads asked of this CPU.
void TestThreadPoll();
// The boot CPU, after the join: asks each test's CPUs for its side.
void SmpTestJobsStart();
#if defined(KRAKEN_HEAP_SELFTEST) && KRAKEN_HEAP_SELFTEST
void HeapSelfTestJobs();  // heap_selftest_x64.cc: the other CPUs' allocation stress
#define KRAKEN_HEAP_JOBS() HeapSelfTestJobs();
#endif
#if defined(KRAKEN_UNIT_STOP_TEST) && KRAKEN_UNIT_STOP_TEST
void StopTestJobsStart();  // smp_x64.cc: UNIT_STOP_TEST's threads on the APs
#endif
#define KRAKEN_SMP_TEST_POLL() TestThreadPoll();
#define KRAKEN_SMP_BARRIER() SmpBspBarrier(); SmpTestJobsStart();
#else
#define KRAKEN_SMP_TEST_POLL()
#define KRAKEN_SMP_BARRIER() SmpBspBarrier();
#endif
#define KRAKEN_SMP_VECTOR_OR(v) SmpVector(v) ||
// A spin lock that a thread may take with interrupts enabled is a counted
// one (smp_ord_x64.asm): Cpu::lock_depth +1 before the take, -1 after the
// release (CpuCall and CpuRound PANIC while it is nonzero). The count is the CPU's, so a holder never leaves its CPU:
// preemption waits while it is nonzero (KRAKEN_SMP_LOCKS_HELD, the retry of
// ThreadPreemptCheck), and a switch with it nonzero (a holder that blocks)
// PANICs (KRAKEN_SMP_SWITCH_CHECK, in Resume).
#define KRAKEN_SMP_LOCKS_HELD(c) ((c).lock_depth != 0)
#define KRAKEN_SMP_SWITCH_CHECK(c) \
  if ((c).lock_depth != 0) PANIC("thread: a switch holding a counted spin lock");
// The idle wait's placement word (Cpu::idle; thread_x64.cc, SpawnTarget):
// 1 from right before the wait (interrupts masked until its sti; hlt), 0
// after it.
#define KRAKEN_SMP_IDLE_ENTER(c) OrdStore32(&(c).idle, 1);
#define KRAKEN_SMP_IDLE_LEAVE(c) OrdStore32(&(c).idle, 0);
// Spawn placement (thread_x64.cc, at its end): the CPU a spawn from c
// places its child on, and the child's hand-over to that CPU; the hand-over
// list's drain (DrainRemote).
// With KRAKEN_ALARM_SLOTS, SpawnTarget's second parameter t is the child
// (its spawn pin); without, it has none.
#if defined(KRAKEN_ALARM_SLOTS) && KRAKEN_ALARM_SLOTS
#define KRAKEN_SPAWN_PIN_PARAM , SccTcb* t
#define KRAKEN_SPAWN_TARGET(c, t) SpawnTarget(c, t)
#else
#define KRAKEN_SPAWN_PIN_PARAM
#define KRAKEN_SPAWN_TARGET(c, t) SpawnTarget(c)
#endif
uint32_t SpawnTarget(Cpu& c KRAKEN_SPAWN_PIN_PARAM);
struct SpawnInit;  // smp_ord_x64.h
void SpawnHandOver(Cpu& c, SccTcb* t, uint32_t to, const SpawnInit* in);
void ThreadDrainHand(Cpu& c, SccTcb* t);
// SccRtSpawn, interrupts masked: a child placed on another CPU is published
// and handed over there (in: its words) and spawn returns ret; else the
// spawn goes on here.
#define KRAKEN_SMP_SPAWN_PLACE(c, t, in, ret)                      \
  if (const uint32_t to_ = KRAKEN_SPAWN_TARGET(c, t); to_ != (c).index) { \
    SpawnHandOver(c, t, to_, in);                              \
    return ret;                                                \
  }
// The unit's first routine call (runtime_x64.cc, the GC dump's synthetic
// entry state): threads on several CPUs may make it at once, so the first
// to take the word (OnceTry32, an XCHG) is the one.
#define KRAKEN_ENTRY_ONCE_DECL static uint32_t entry_once = 0;
#define KRAKEN_ENTRY_ONCE_TEST (OnceTry32(&entry_once) != 0)
#define KRAKEN_ENTRY_ONCE_SET
// The live-thread count at a spawn and at a thread's exit (thread_x64.cc):
// locked adds (Xadd64); SPAWN_NEG=glive_plain (build.sh) makes them plain,
// which loses counts across CPUs.
#if defined(KRAKEN_SPAWN_NEG) && KRAKEN_SPAWN_NEG == 2
// The load and the store apart by 256 PAUSEs (the window widened, so that
// the self-test's concurrent spawns and exits land in it); the old count.
#define KRAKEN_SPAWN_NEG_LIVE_ADD(d)                               \
  ({                                                               \
    const uint64_t v_ = gLive;                                     \
    for (int i_ = 0; i_ < 256; ++i_) __builtin_ia32_pause();       \
    gLive = v_ + (d);                                              \
    v_;                                                            \
  })
#define KRAKEN_SPAWN_LIVE_INC() KRAKEN_SPAWN_NEG_LIVE_ADD(1)
// The spawn (SpawnPublish): the plain add in C++, no locked one.
#define KRAKEN_SPAWN_PUBLISH_LIVE (KRAKEN_SPAWN_LIVE_INC(), static_cast<uint64_t*>(nullptr))
#define KRAKEN_SPAWN_LIVE_DEC() KRAKEN_SPAWN_NEG_LIVE_ADD(~uint64_t{0})
#else
#define KRAKEN_SPAWN_LIVE_INC() Xadd64(&gLive, 1)
// The spawn: SpawnPublish's locked add on gLive.
#define KRAKEN_SPAWN_PUBLISH_LIVE (&gLive)
#define KRAKEN_SPAWN_LIVE_DEC() Xadd64(&gLive, ~uint64_t{0})
#endif

/* SMP_PARK_RACE (build.sh; thread_x64.cc, at its end): the park/unpark race
   test's probes, and its main thread in place of the unit's. Empty without
   it. */
#if defined(KRAKEN_SMP_PARK_RACE) && KRAKEN_SMP_PARK_RACE
void SmpParkRacePark(SccTcb* self, int where);
bool SmpParkRaceDivert(SccTcb* t);
void SmpParkRaceApPre();
void SmpParkRaceApPost();
KRAKEN_SCC_ABI void SmpParkRaceMain(SccTcb* me, const void* start);
#define KRAKEN_PARK_RACE_PARK(self, n) SmpParkRacePark(self, n);
#define KRAKEN_PARK_RACE_DIVERT(t, next) \
  if (SmpParkRaceDivert(t)) {            \
    t = next;                            \
    continue;                            \
  }
#define KRAKEN_PARK_RACE_AP_PRE() SmpParkRaceApPre();
#define KRAKEN_PARK_RACE_AP_POST() SmpParkRaceApPost();
#define KRAKEN_PARK_RACE_ENTRY(e) reinterpret_cast<const void*>(&SmpParkRaceMain)
#else
#define KRAKEN_PARK_RACE_PARK(self, n)
#define KRAKEN_PARK_RACE_DIVERT(t, next)
#define KRAKEN_PARK_RACE_AP_PRE()
#define KRAKEN_PARK_RACE_AP_POST()
#define KRAKEN_PARK_RACE_ENTRY(e) (e)
#endif

/* TIMER_SELFTEST=3 (timer_selftest_x64.cc), in park's block path: the
   self-test's main thread's blocks, counted by a locked add on whichever CPU
   it blocks on, so the test reads its own count across one park exactly
   (a migration or another thread's block cannot move it). With
   PARK_TEST_NEG=block_with_permit (the count's negative control) park's
   permit fast path is refused to that thread, which then blocks with its
   permit set. Elsewhere: no count, and the fast path as always. */
#if defined(KRAKEN_TIMER_SELFTEST) && KRAKEN_TIMER_SELFTEST == 3
extern SccTcb* gTimerTestMain;
extern uint64_t gTimerTestMainBlocks;
#define KRAKEN_TIMER_TEST_BLOCK(t) \
  if ((t) == gTimerTestMain) Xadd64(&gTimerTestMainBlocks, 1);
#else
#define KRAKEN_TIMER_TEST_BLOCK(t)
#endif
#if defined(KRAKEN_PARK_TEST_NEG_BLOCK) && KRAKEN_PARK_TEST_NEG_BLOCK
#define KRAKEN_TIMER_TEST_FAST_OK(t) ((t) != gTimerTestMain)
#else
#define KRAKEN_TIMER_TEST_FAST_OK(t) true
#endif

// SPAWN_NEG=drop_wake (build.sh; the spawn storm's negative control), in
// ThreadUnparkRemote after the claim: once the storm self-test arms it, one
// wake to another CPU's home is dropped, so its thread stays parked and the
// storm's exit check must fail. Empty elsewhere.
#if defined(KRAKEN_SPAWN_NEG) && KRAKEN_SPAWN_NEG == 6
extern uint64_t gSpawnNegDropArm, gSpawnNegDropped;
#define KRAKEN_SPAWN_NEG_DROP_WAKE(home, c)                                                        \
  if ((home) != (c).index && OrdLoad64(&gSpawnNegDropArm) != 0 && Xchg64(&gSpawnNegDropArm, 0) != 0) { \
    Xadd64(&gSpawnNegDropped, 1);                                                                 \
    return;                                                                                       \
  }
#else
#define KRAKEN_SPAWN_NEG_DROP_WAKE(home, c)
#endif

// DRIVE_TIMING=1 (build.sh; drive_timing_x64.cc): TSC probes on the drive's
// path, one drive at a preemption by part: the interrupt's entry (InterruptStub), the
// last lookup (DriveStops), the decision with the drive armed
// (ThreadPreemptCheck, through KRAKEN_DRIVE_START), the stop (DriveStop),
// the switch-out kind (ThreadPreempted 1, ThreadYieldAtReturn 2) and the
// switch in (Resume), kept as per-CPU histograms and printed after the
// drive's lines; with PARK_TEST_TICKS, a timer-sourced wake (the tick's
// unpark of the unit's main thread) to its run. Hooks on existing lines,
// empty without it.
#if defined(KRAKEN_DRIVE_TIMING) && KRAKEN_DRIVE_TIMING
struct Cpu;  // x64.h
void DtIrq();
void DtLookup(Cpu& c);
bool DtDriveStart(Cpu& c, SccTcb* t, const uint64_t* frame, uint64_t rbp);
void DtStop(Cpu& c);
void DtOut(Cpu& c, uint32_t kind);
void DtStays(Cpu& c);
void DtSwitch(Cpu& c, SccTcb* t);
void DtWake(SccTcb* t);
void DtReport(); uint64_t DriveCtArms(const Cpu& c); uint64_t DriveCtDropped(const Cpu& c);  // thread_x64.cc: call-target arms so far, last guard-dropped callee
#undef KRAKEN_DRIVE_START
#define KRAKEN_DRIVE_START(c, t, frame) \
  if (DtDriveStart(c, t, frame, rbp)) return;
#define KRAKEN_DT_IRQ() DtIrq();
#define KRAKEN_DT_LOOKUP(c) DtLookup(c);
#define KRAKEN_DT_STOP(c) DtStop(c);
#define KRAKEN_DT_OUT(c, k) DtOut(c, k);
#define KRAKEN_DT_STAYS(c) DtStays(c);
#define KRAKEN_DT_SWITCH(c, t) DtSwitch(c, t);
#define KRAKEN_DT_WAKE(t) DtWake(t);
#define KRAKEN_DT_REPORT() DtReport();
#else
#define KRAKEN_DT_IRQ()
#define KRAKEN_DT_LOOKUP(c)
#define KRAKEN_DT_STOP(c)
#define KRAKEN_DT_OUT(c, k)
#define KRAKEN_DT_STAYS(c)
#define KRAKEN_DT_SWITCH(c, t)
#define KRAKEN_DT_WAKE(t)
#define KRAKEN_DT_REPORT()
#endif

// SLICE_US=N (build.sh; a measurement build): the slice and an ordinary
// thread's request, kSliceUs (thread_x64.cc), in microseconds; 1000 unless set.
#ifndef KRAKEN_SLICE_US
#define KRAKEN_SLICE_US 1000
#endif

// DTIME_LINE=1 (build.sh; with DRIVE_TIMING=1 and PARK_TEST_TICKS): the
// wake-to-run row's line source. At boot a test line on the boot CPU is bound to a
// handler in the unit's convention (line_selftest.asm, LineTestHandler,
// mode 0) whose unpark is DtLineUnpark (drive_timing_x64.cc): the wake mark
// (DtWake), then slot 4's entry. Every K ticks the tick sends that line a
// self-IPI instead of unparking main itself, so the wake's t0 is the line
// interrupt's entry and the unpark runs in the line's handler. Without it,
// the tick unparks main as before (the timer source).
#if defined(KRAKEN_DTIME_LINE_TEST) && KRAKEN_DTIME_LINE_TEST
void DtLineSetup(uint32_t bsp_index, SccTcb* main);
void DtLineKick(volatile uint32_t* lapic);
#define KRAKEN_DT_LINE_SETUP(bsp_index, main) DtLineSetup(bsp_index, main);
#define KRAKEN_DT_TICK_WAKE(t, lapic) DtLineKick(lapic);
#else
#define KRAKEN_DT_LINE_SETUP(bsp_index, main)
#define KRAKEN_DT_TICK_WAKE(t, lapic) KRAKEN_DT_WAKE(t) SccRtUnpark(t);
#endif

// DTIME_SPLIT=1 (build.sh; with DRIVE_TIMING=1): each lookup on the drive's
// path timed by its site (drive_timing_x64.cc): DriveStops at the decision
// (site 1, set by DtDriveStart) and at a re-drive (4, DriveContinue),
// DriveStop's re-check (2) and DriveSavedPreempted's (3). KRAKEN_DT_LK
// wraps the lookup's call (site 0: the one its caller set, then cleared);
// without DTIME_SPLIT it is the call itself.
#if defined(KRAKEN_DTIME_SPLIT) && KRAKEN_DTIME_SPLIT
struct Cpu;  // x64.h
void DtLkBegin(Cpu& c);
int DtLkEnd(Cpu& c, uint32_t site, int n);
void DtSite(Cpu& c, uint32_t site);
#define KRAKEN_DT_LK(c, site, call) (DtLkBegin(c), DtLkEnd(c, site, (call)))
#define KRAKEN_DT_SITE(c, site) DtSite(c, site);
#else
#define KRAKEN_DT_LK(c, site, call) call
#define KRAKEN_DT_SITE(c, site)
#endif

// DTIME_WAKE=1 (build.sh; with DRIVE_TIMING=1 and PARK_TEST_TICKS; implied by
// DTIME_DRIVER=1): per wake of the unit's main thread, the boot CPU's ticks
// from the wake to its run, and whether the queue would switch at the
// waking interrupt's end (ThreadPreemptCheck's test, KRAKEN_DT_WOULD_SWITCH;
// without it, the test itself). DTIME_DRIVER=1 also marks main a driver at
// its first switch in (ThreadMarkDriverTcb, thread_x64.cc).
#if (defined(KRAKEN_DTIME_WAKE) && KRAKEN_DTIME_WAKE) || (defined(KRAKEN_DTIME_CAUSE) && KRAKEN_DTIME_CAUSE)
struct Cpu;  // x64.h
bool DtWouldSwitch(Cpu& c);
#define KRAKEN_DT_WOULD_SWITCH(c) DtWouldSwitch(c)
#else
#define KRAKEN_DT_WOULD_SWITCH(c) RqWouldSwitch(&c.rq)
#endif
#if defined(KRAKEN_DTIME_DRIVER) && KRAKEN_DTIME_DRIVER
struct Cpu;  // x64.h
bool ThreadMarkDriverTcb(Cpu& c, SccTcb* t);
#endif
// DTIME_CAUSE=1 (build.sh; with DRIVE_TIMING=1, not with DTIME_WAKE): each drive
// classed by what made ThreadPreemptCheck switch, kept from its switch test
// (DtWouldSwitch, above): queue (the queue would switch), forced (the phase
// round armed the CPU: ckpt_pending), other (any other forced term). Per cause
// and CPU: drives, re-driven, and the drive and re-drive-save totals
// (drive_timing_x64.cc, at its end). Empty otherwise.
#if defined(KRAKEN_DTIME_CAUSE) && KRAKEN_DTIME_CAUSE
void DtCauseNote(Cpu& c);
void DtCauseDone(Cpu& c, bool redriven, bool save, uint64_t v);
void DtCauseReport();
#define KRAKEN_DTC_DRIVE(c) DtCauseNote(c);
#define KRAKEN_DTC_DONE(c, redriven, save, v) DtCauseDone(c, redriven, save, v);
#define KRAKEN_DTC_REPORT() DtCauseReport();
#else
#define KRAKEN_DTC_DRIVE(c)
#define KRAKEN_DTC_DONE(c, redriven, save, v)
#define KRAKEN_DTC_REPORT()
#endif

// The phase handshake (phase_x64.h): KRAKEN_PHASE_DISPATCH, _START, _REPORT; empty without PHASE_HS=1 (build.sh). Last, so that
// no line above moves.
#include "phase_x64.h"

// GC_VERIFY (build.sh; gcmark_x64.cc, SccGcUnitDispatch): in Resume, a unit
// thread dispatched on a CPU other than the BSP PANICs. Empty otherwise.
#if defined(KRAKEN_GC_VERIFY) && KRAKEN_GC_VERIFY
void SccGcUnitDispatch(const struct Cpu& c, const SccTcb* t);
#define KRAKEN_GC_ONE_CPU(c, t) SccGcUnitDispatch(c, t);
#else
#define KRAKEN_GC_ONE_CPU(c, t)
#endif
// GC_VERIFY_APFIRST=1 (build.sh; gcmark_x64.cc, SccGcApFirst): in
// SmpTestJobsStart, a kernel caller on CPU 1 collects before the unit starts (GC_VERIFY_ALLCPU: every AP allocates a chain).
#if (defined(KRAKEN_GC_VERIFY_APFIRST) && KRAKEN_GC_VERIFY_APFIRST) || (defined(KRAKEN_GC_VERIFY_ALLCPU) && KRAKEN_GC_VERIFY_ALLCPU)
void SccGcApFirst();
#define KRAKEN_GC_AP_FIRST() SccGcApFirst();
#else
#define KRAKEN_GC_AP_FIRST()
#endif
// HEAL_DRILL=1 (build.sh; heal_drill_x64.cc, a test build with COLOURS=1 and no DOMAINS): the
// E11 bridge's count-mode producer. HealDrillBegin, in SmpTestJobsStart before the unit's thread
// starts, publishes a count cycle over the unit's heap, so the unit's slot-38 calls return;
// HealDrillReport, at the unit's exit, prints the cycle's counts. Empty otherwise.
#if defined(KRAKEN_HEAL_DRILL) && KRAKEN_HEAL_DRILL
void HealDrillBegin();
void HealDrillReport();
#define KRAKEN_HEAL_DRILL_BEGIN() HealDrillBegin();
#define KRAKEN_HEAL_DRILL_REPORT() HealDrillReport();
#else
#define KRAKEN_HEAL_DRILL_BEGIN()
#define KRAKEN_HEAL_DRILL_REPORT()
#endif

// DTIME_REDRIVE (build.sh; with DRIVE_TIMING; a diagnostic image):
// per drive, the kind of the stop its decision armed (a call's return
// address, morestack's ms_ret, or another block entry) and the function the
// pc was in, for the decision and for every re-drive; the re-drive chain
// lengths; per CPU the threads seen there, its drives and re-drives, and
// its APERF/MPERF; the SMI counter over the unit (dtime_redrive_x64.cc).
// DTIME_PLACE (with it): the unit's spawns placed by spawn order
// (SpawnTarget, before its scan): DtrPlace.
// Hooks appended to existing lines (thread_x64.cc DriveStart and
// DriveContinue, after their DriveStops, and ThreadPreemptCheck's every
// interrupt on a running thread; drive_timing_x64.cc DtSwitch and DtReport),
// empty without it, so no other image changes.
#if defined(KRAKEN_DRIVE_TIMING) && KRAKEN_DRIVE_TIMING && defined(KRAKEN_DTIME_REDRIVE) && KRAKEN_DTIME_REDRIVE
void DtrDecide(Cpu& c, uint64_t pc, const uint64_t* out, int n);
void DtrRedrive(Cpu& c, uint64_t pc, const uint64_t* out, int n);
void DtrChain(Cpu& c, uint64_t redrives, bool save);
void DtrSeen(Cpu& c, SccTcb* t);
void DtrTick(Cpu& c, uint64_t pc);
uint32_t DtrPlace(Cpu& c);
void DtrReport();
#define KRAKEN_DTR_DECIDE(c, pc, out, n) DtrDecide(c, pc, out, n);
#define KRAKEN_DTR_REDRIVE(c, pc, out, n) DtrRedrive(c, pc, out, n);
#define KRAKEN_DTR_CHAIN(c, k, save) DtrChain(c, k, save);
#define KRAKEN_DTR_SEEN(c, t) DtrSeen(c, t);
#define KRAKEN_DTR_TICK(c, pc) DtrTick(c, pc);
#define KRAKEN_DTR_REPORT() DtrReport();
#if defined(KRAKEN_DTIME_PLACE) && KRAKEN_DTIME_PLACE
#define KRAKEN_DTR_PLACE(c) if (const uint32_t dtr_to = DtrPlace(c); dtr_to != ~0u) return dtr_to;
#else
#define KRAKEN_DTR_PLACE(c)
#endif
#else
#define KRAKEN_DTR_DECIDE(c, pc, out, n)
#define KRAKEN_DTR_REDRIVE(c, pc, out, n)
#define KRAKEN_DTR_CHAIN(c, k, save)
#define KRAKEN_DTR_SEEN(c, t)
#define KRAKEN_DTR_TICK(c, pc)
#define KRAKEN_DTR_REPORT()
#define KRAKEN_DTR_PLACE(c)
#endif

/* scc_rt_thread_reserve's count (thread_x64.cc): kept only in the images
   whose self-tests check its return (thread, timer 3, dom 5); elsewhere 1.
   THREAD_NEG=reserve_cap (24, build.sh): the old cap's abort past 1023. */
#if (defined(KRAKEN_THREAD_SELFTEST) && KRAKEN_THREAD_SELFTEST != 0) || \
    (defined(KRAKEN_TIMER_SELFTEST) && KRAKEN_TIMER_SELFTEST == 3) || \
    (defined(KRAKEN_DOM_SELFTEST) && KRAKEN_DOM_SELFTEST == 5)
#define KRAKEN_RESERVE_COUNT_DECL uint64_t gReserved = 0;
#define KRAKEN_RESERVE_COUNT() (Xadd64(&gReserved, 1) + 1)
#else
#define KRAKEN_RESERVE_COUNT_DECL
#define KRAKEN_RESERVE_COUNT() uint64_t{1}
#endif
#if defined(KRAKEN_THREAD_NEG) && KRAKEN_THREAD_NEG == 24
#define KRAKEN_RESERVE_CAP(i) \
  if ((i) > 1023) RecordAbortCause(kCauseThreadsReserveCapTest), UnitAbort(kAbortThreads, UnitReturnAddress());
#else
#define KRAKEN_RESERVE_CAP(i)
#endif

/* DOMAINS: the unit's end, due since a reap on c took the live-thread count to 0 (Reap sets
   Cpu::end_due): acted on at c's pick, after the drain and the pick (Schedule, ScheduleIdle,
   ThreadsApIdle, DomPickOrSelf). Every reap site is one of them or ends in one (DomParkKilled
   in Schedule). A reap in an interrupt (BoundExpire, DrainWakes) on a CPU whose running thread
   stays (an uncounted kernel thread, nothing better queued) is forced to a pick by
   KRAKEN_DOM_END_FORCED in the switch tests of ThreadPreemptCheck and ThreadYieldAtReturn, beside
   KRAKEN_STOP_FORCED: the preemption (ThreadPreempted -> DomPickOrSelf) or, inside a routine,
   the reschedule flag's yield at its return. Status 0, as
   the last live thread's exit (ExitThreadIrqOff); interrupts masked, as there, and
   SccRtExitProcess moves to the kernel stack itself.
   GLIVE_NEG=reap_untested (1, build.sh; test-only): Reap never sets end_due (the old bare
   decrement), so GLIVE_ROW=b must hang again. GLIVE_NEG=end_unforced (2; test-only): end_due is
   not forced, so GLIVE_ROW=s (V's reap at a bound expiry under a detached spinner) must hang (3, no_kill_handoff: domain_x64.h, the kill's walk). */
#ifndef KRAKEN_GLIVE_NEG
#define KRAKEN_GLIVE_NEG 0
#endif
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
#define KRAKEN_DOM_END_DUE(c) \
  if ((c).end_due != 0) SccRtExitProcess(0);
#if KRAKEN_GLIVE_NEG == 2
#define KRAKEN_DOM_END_FORCED(c)
#else
#define KRAKEN_DOM_END_FORCED(c) && (c).end_due == 0
#endif
#else
#define KRAKEN_DOM_END_DUE(c)
#define KRAKEN_DOM_END_FORCED(c)
#endif

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS && defined(KRAKEN_DOM_SELFTEST) && KRAKEN_DOM_SELFTEST == 3
/* DOM_SELFTEST=3 (test only; kr3's check of record, dom_kill_selftest_x64.cc):
   a one-shot zero dead-pick cap for DomPickOrSelf's pick on one CPU. The test
   arms it (Kr3CapArm). It is consumed only where it takes effect: in
   DomPickNext's cap branch, when a doomed pick goes back with the cap at 0
   (Kr3CapFire clears the word and counts the firing). A pick of a live
   thread returns before that branch and leaves the word armed; PickNext
   (Schedule, ScheduleIdle) never reads it. Interrupts are masked in
   DomPickOrSelf, so the per-CPU "inside DomPickOrSelf" word is this CPU's
   alone. */
void Kr3CapArm(uint32_t cpu);
uint64_t Kr3CapArmed(uint32_t cpu);
uint64_t Kr3CapFired(uint32_t cpu);
uint64_t Kr3PickOrSelfCalls(uint32_t cpu);
bool Kr3CapZero(const struct Cpu& c);
void Kr3CapFire(const struct Cpu& c);
void Kr3InPickOrSelf(const struct Cpu& c, uint64_t on);
#define KRAKEN_KR3_POS(c, on) Kr3InPickOrSelf(c, on);
#define KRAKEN_KR3_CAP_DECL(c) const uint32_t kr3cap_ = Kr3CapZero(c) ? 0 : kDeadPerPick;
#define KRAKEN_KR3_CAP kr3cap_
#define KRAKEN_KR3_CAP_FIRED(c) \
  if (kr3cap_ == 0) Kr3CapFire(c);
#else
#define KRAKEN_KR3_POS(c, on)
#define KRAKEN_KR3_CAP_DECL(c)
#define KRAKEN_KR3_CAP kDeadPerPick
#define KRAKEN_KR3_CAP_FIRED(c)
#endif

#ifndef KRAKEN_HEAP_JOBS
#define KRAKEN_HEAP_JOBS()
#endif
// DTIME_NICWAKE (build.sh; drive_timing_x64.cc): the unit's line bracketed at its dispatch
// (stub_x64.cc InterruptStub) and named at its bind (line_x64.cc, the rebind).
#if defined(KRAKEN_DTIME_NICWAKE) && KRAKEN_DTIME_NICWAKE
struct LineSlot;
bool DtNicDispatch(uint64_t vector);
void DtNicBind(LineSlot* s, uint64_t code);
void DtNicReport();
#define KRAKEN_DT_NIC_DISPATCH(v) DtNicDispatch(v)
#define KRAKEN_DT_NIC_BIND(s, code) DtNicBind(s, code);
#define KRAKEN_DT_NIC_REPORT() DtNicReport();
#else
#define KRAKEN_DT_NIC_DISPATCH(v) IrqDispatch(v)
#define KRAKEN_DT_NIC_BIND(s, code)
#define KRAKEN_DT_NIC_REPORT()
#endif
/* GC_DRIVER_TEST=yield_hold (a test build; build.sh; thread_unrun_real_x64.h): the first unit thread whose
   build_exit returns a name yields at that return (SccRtDomBuildExit marks it, its CPU's reschedule flag set) and
   is held blocked there, its results in its TCB (kSavedAtYield), until reclaim's mark end unparks it; it takes that
   unpark's permit when it runs again (Resume, or Schedule's return), as a park does. Each hook is written on an
   existing line. */
#if defined(KRAKEN_GC_DRIVER_TEST) && KRAKEN_GC_DRIVER_TEST == 7
struct Cpu;
void YieldHoldMark(uint64_t name);
bool YieldHoldPark(Cpu& c);
bool YieldHoldTake(SccTcb* t);
#define KRAKEN_YIELD_HOLD_MARK(name) YieldHoldMark(name);
#define KRAKEN_YIELD_HOLD_PARK(c) if (YieldHoldPark(c)) return;
#define KRAKEN_YIELD_HOLD_TAKE(c, t, how) if ((how) == kSavedAtYield && YieldHoldTake(t)) ParkTake(c, t);
#else
#define KRAKEN_YIELD_HOLD_MARK(name)
#define KRAKEN_YIELD_HOLD_PARK(c)
#define KRAKEN_YIELD_HOLD_TAKE(c, t, how)
#endif
// The name-edge step driver (build.sh NE_STEP; ne_step_x64.h): SccRtSpawn's placement sends a unit spawn to the CPU
// its actor index names (never CPU 0, the flipper's); a kernel-code child is placed as without it.
#if defined(KRAKEN_NE_STEP) && KRAKEN_NE_STEP
#include "ne_step_x64.h"
#undef KRAKEN_SMP_SPAWN_PLACE
#define KRAKEN_SMP_SPAWN_PLACE(c, t, in, ret)                                                    \
  if (const uint32_t to_ = NeStepPlace(t, in, KRAKEN_SPAWN_TARGET(c, t)); to_ != (c).index) { \
    SpawnHandOver(c, t, to_, in);                                                              \
    return ret;                                                                                \
  }
#endif
// The drive share (DRIVE_TIMING; drive_timing_x64.cc, after DtReport): probes on existing lines.
#if defined(KRAKEN_DRIVE_TIMING) && KRAKEN_DRIVE_TIMING
void DtShOpen(Cpu& c);
void DtShSuper(Cpu& c);
void DtShClose(Cpu& c, uint64_t te, uint32_t how);
void DtDc0(Cpu& c);
void DtDc1(Cpu& c);
void DtYield(Cpu& c);
void DtStale(Cpu& c, const TimerEntry* e);
void DtStaleEnd(Cpu& c);
void DtShareReport();
struct DtStaleGuard {  // ThreadPreemptCheck's every return: a stale re-drive fire's interrupt ends here
  Cpu& c;
  ~DtStaleGuard() { DtStaleEnd(c); }
};
#define KRAKEN_DT_DC0(c) DtDc0(c);
#define KRAKEN_DT_DC1(c) DtDc1(c);
#define KRAKEN_DT_YIELD(c) DtYield(c);
#define KRAKEN_DT_STALE(c, e) DtStale(c, e);
#define KRAKEN_DT_STALE_GUARD(c) DtStaleGuard dt_stale_guard{c};
#else
#define KRAKEN_DT_DC0(c)
#define KRAKEN_DT_DC1(c)
#define KRAKEN_DT_YIELD(c)
#define KRAKEN_DT_STALE(c, e)
#define KRAKEN_DT_STALE_GUARD(c)
#endif
/* SccTcb::alloc_blk at a switch-in (Resume, thread_x64.cc): the CPU's AllocBlock. THREAD_NEG=alloc_blk_skip (29, a
   test build) stores 0 there, so the alarm self-test's n1 check must FAIL; EnterThread's store is not affected. */
#if KRAKEN_THREAD_NEG == 29
#define KRAKEN_N1_BLK(c) uint64_t{0}
#else
#define KRAKEN_N1_BLK(c) reinterpret_cast<uint64_t>((c).alloc_block)
#endif
// THREAD_NEG=drive_lookup_refused (build.sh, -lkrefused; DRIVE_POLICY=always; a test image): DriveStops takes
// every lookup as refused (kSccGcRefused), so the first drive start must stop the system with the lookup's own
// line and PANIC. The real lookup still runs first (its timing hooks see the forced code). Empty otherwise.
#if KRAKEN_THREAD_NEG == 30
#define KRAKEN_DRIVE_LOOKUP_NEG(n) n = kSccGcRefused;
#else
#define KRAKEN_DRIVE_LOOKUP_NEG(n)
#endif
#endif  // KRAKEN_EFI_THREAD_X64_H_
