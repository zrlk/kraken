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
 * run in an interrupt handler: it sets the permit and, if the thread is
 * blocked, pushes it onto this CPU's wake list (once: SccTcb::wake_pending)
 * and sets the reschedule flag (Cpu::resched). The scheduling points drain the wake list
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

/* scc's Layout.maxThreads (Scc/Config.lean): scc_rt_thread_reserve counts
   spawns and takes the `threads` abort past it, as on Linux (until
   thread_max removes reserve). */
constexpr uint64_t kSccMaxThreads = 1023;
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
/* The one-shot timer for a slice (stub_x64.cc, beside the tick): armed to
   fire at the TSC value deadline (Cpu::timer_armed set), or disarmed. Both
   do nothing in the builds whose periodic tick owns the timer
   (PARK_TEST_TICKS, LINE_SELFTEST), whose every tick ends with the check. */
void ThreadTimerArm(uint64_t deadline);
void ThreadTimerDisarm();
/* The deadline queue (timer_queue_x64.h): one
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
/* Bounded parks (PARK_BOUND_US=W, build.sh; t1_6_7_d1_design section 3.2,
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
[[noreturn]] KRAKEN_SCC_ABI void SccRtExitThread();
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
SccTcb* KernelSpawn(const void* entry, uint64_t arg);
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
void DriveResumeMid(Cpu& c, SccTcb* t);
void DriveSavedPreempted(Cpu& c, SccTcb* t);
extern "C" uint64_t DriveDbEntry;  // entry.asm: #DB, a drive's stop
// at_safe_point's word (bit 0). Every read and write of the bit goes through
// KRAKEN_AT_SP_WORD, so that moving it into another TCB word changes
// KRAKEN_AT_SP_FIELD alone. The word is drive_flags, the TCB's kernel-only
// drive word (runtime_x64.h, offset 456, past the compiler prefix).
#define KRAKEN_AT_SP_FIELD drive_flags
#define KRAKEN_AT_SP_WORD(t) ((t)->KRAKEN_AT_SP_FIELD)
// ThreadPreemptCheck's second argument: the interrupted rbp (entry.asm).
#define KRAKEN_DRIVE_RBP_PARAM , uint64_t rbp
#if KRAKEN_DRIVE_C3
/* The TF single-step (DRIVE_STEP, build.sh; thread_x64.cc, at the
   file's end): the TF single-step, the #DB that tells a step from a stop,
   the spawn child's safe point, and the TF checks at every switch. Its
   hooks replace the in-cycle ones (which each calls first). */
void DriveContinue3(Cpu& c, SccTcb* t, const uint64_t* frame, uint64_t rbp);
bool DriveStart3(Cpu& c, SccTcb* t, const uint64_t* frame, uint64_t rbp);
void DriveAssertIdle3(Cpu& c, const char* where);
void DriveEndAtSwitchOut3(Cpu& c);
void DriveReport3();
void DriveResumeMid3(Cpu& c, SccTcb* t);
void DriveSavedPreempted3(Cpu& c, SccTcb* t);
void DriveChild3(SccTcb* t);
void DriveStopDiag3(const SccTcb* t, uint64_t rip, uint64_t rbp, uint64_t rsp);
#if KRAKEN_SCHED_DRIVE
/* SCHED_DRIVE (build.sh; thread_x64.cc, "SCHED_DRIVE=1"): every
   interrupt end in a unit thread drives it (no preemption by the timer),
   every dispatch and every full routine's return into unit code arms the
   next stops. */
bool DriveSchedCheck3(Cpu& c, SccTcb* t, const uint64_t* frame, uint64_t rbp);
void DriveDispatch3(Cpu& c, SccTcb* t, int how);
void DriveYieldStays3(Cpu& c);
#define KRAKEN_DRIVE_CONTINUE(c, t, frame) \
  if (DriveSchedCheck3(c, t, frame, rbp)) return;
#define KRAKEN_DRIVE_DISPATCH(c, t, how) DriveDispatch3(c, t, how)
#define KRAKEN_DRIVE_YIELD_STAYS(c) DriveYieldStays3(c)
#else
// A live drive or step: the decision is taken, the drive runs on to its stop.
#define KRAKEN_DRIVE_CONTINUE(c, t, frame)     \
  if ((c).drive_active | (c).drive_step) {     \
    DriveContinue3(c, t, frame, rbp);          \
    return;                                    \
  }
#define KRAKEN_DRIVE_DISPATCH(c, t, how)
#define KRAKEN_DRIVE_YIELD_STAYS(c)
#endif
#define KRAKEN_DRIVE_START(c, t, frame) \
  if (DriveStart3(c, t, frame, rbp)) return;
#define KRAKEN_DRIVE_IDLE(c, where) DriveAssertIdle3(c, where)
#define KRAKEN_DRIVE_SWITCH_OUT(c) DriveEndAtSwitchOut3(c)
#define KRAKEN_DRIVE_REPORT() DriveReport3()
#define KRAKEN_DRIVE_RESUME_MID(c, t) DriveResumeMid3(c, t)
#define KRAKEN_DRIVE_SAVED_PREEMPTED(c, t) DriveSavedPreempted3(c, t)
#define KRAKEN_DRIVE_CHILD(t) DriveChild3(t)
#define KRAKEN_DRIVE_STOP_DIAG(t, rip, rbp, rsp) DriveStopDiag3(t, rip, rbp, rsp)
#else
// A live drive: the decision is taken, the drive runs on to its stop.
#define KRAKEN_DRIVE_CONTINUE(c, t, frame) \
  if ((c).drive_active) {                  \
    DriveContinue(c, t, frame, rbp);       \
    return;                                \
  }
#define KRAKEN_DRIVE_START(c, t, frame) \
  if (DriveStart(c, t, frame, rbp)) return;
#define KRAKEN_DRIVE_IDLE(c, where) DriveAssertIdle(c, where)
#define KRAKEN_DRIVE_SWITCH_OUT(c) DriveEndAtSwitchOut(c)
#define KRAKEN_DRIVE_REPORT() DriveReport()
#define KRAKEN_DRIVE_RESUME_MID(c, t) DriveResumeMid(c, t)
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
#define KRAKEN_DRIVE_RESUME_MID(c, t)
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
   the spawner's HOME for a unit spawn (SccRtSpawn; a spawn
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
#else
#define KRAKEN_DOM_HOME_ROOT(t)
#define KRAKEN_DOM_HOME_SPAWN(t, self)
#define KRAKEN_DOM_THREAD_REPORT()
#endif

/* DOMAINS K5 (domain_x64.h, "K5"; thread_x64.cc, at its end): the kill's
   thread side, through macros on existing lines of thread_x64.cc and
   stub_x64.cc, so that without DOMAINS every object stays byte for byte
   (the PANIC lines included). With DOMAINS: each dispatch publishes
   running[cpu], fences and re-checks (DomDispatch); the dispatch and queue
   sites call RunnableOrReap (lazy reaping): PickNext (DomPickNext, at most kDeadPerPick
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
#define KRAKEN_DOM_DISPATCH(c, t) DomDispatch(c, t);
#define KRAKEN_DOM_LEAVE_CURR(c, self) DomLeaveCurr(c, self)
#define KRAKEN_DOM_CAPPED_DECL bool capped = false;
#define KRAKEN_DOM_SCHED_PICK_ARGS , nullptr, &capped
// The dead-pick cap spent: the idle drain goes on in chunks, with
// interrupts let in between and no HLT; else this CPU is idle.
#define KRAKEN_DOM_IDLE(c)                               \
  if (capped) {                                          \
    __asm__ volatile("sti; nop; cli" ::: "memory");      \
    continue;                                            \
  }                                                      \
  DomIdle(c);
#define KRAKEN_DOM_PICK_OR_SELF(c, self) DomPickOrSelf(c, self)
#define KRAKEN_DOM_RUNNING(c, t) DomRunning(c, t);
#define KRAKEN_DOM_SPAWN_GUARD() DomSpawnGuard(CurrentTcb());
void DomBuildThreadExit(SccTcb* t);
#define KRAKEN_DOM_BUILD_EXIT(t) DomBuildThreadExit(t);  // K10 builds: an unbalanced build reset
#else
#define KRAKEN_DOM_PICK_PARAMS
#define KRAKEN_DOM_PICK(c)
#define KRAKEN_DOM_BOUND_REAP(c, t)
#define KRAKEN_DOM_WAKE_REAP(c, t, next)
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
#define KRAKEN_DOM_AP_HOOK() DomKillSelfTestAp()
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
#else
#define KRAKEN_DOM_MAIN_ENTRY(e) (e)
#define KRAKEN_DOM_AP_HOOK() ((void)0)
#endif
/* THREADS_SMP=1 (build.sh): the APs in the scheduler, the IPIs, CpuCall and
   CpuRound (smp_x64.cc). The hooks are empty without it. */
#if defined(KRAKEN_THREADS_SMP) && KRAKEN_THREADS_SMP
using SmpFn = void (*)(void*);
// Sends CPU cpu the wake (which 0) or the call (1) interrupt, unless one is
// pending there; returns whether it sent. Any context.
bool SendIpi(uint32_t cpu, uint32_t which);
// InterruptStub: the IPI vectors' handler (no EOI); false for other vectors.
bool SmpVector(uint64_t vector);
// fn(arg) on CPU cpu, in its handler, interrupts masked; returns once it
// ran. On this CPU it runs at once. Interrupts enabled, no spin lock held.
void CpuCall(uint32_t cpu, SmpFn fn, void* arg);
// fn(arg) once on every CPU in the scheduler, this one included; returns
// once all ran. As CpuCall. fn takes no lock, allocates nothing, never waits.
void CpuRound(SmpFn fn, void* arg);
void SmpLockDepth(int64_t delta);
[[noreturn]] void SmpApJoin(struct Cpu* self);
void SmpBspBarrier();
void SmpApTimer(volatile uint32_t* lapic);  // stub_x64.cc
void ThreadsApInit();                       // thread_x64.cc
[[noreturn]] void ThreadsApIdle();          // thread_x64.cc
#define KRAKEN_SMP_AP_JOIN(self) SmpApJoin(self);
#define KRAKEN_SMP_BARRIER() SmpBspBarrier();
#define KRAKEN_SMP_VECTOR_OR(v) SmpVector(v) ||
// In a spin lock that a thread may take with interrupts enabled: +1 once
// taken, -1 once released (SmpLockDepth; CpuCall and CpuRound PANIC while
// it is nonzero). The count is the CPU's, so a holder never leaves its CPU:
// preemption waits while it is nonzero (KRAKEN_SMP_LOCKS_HELD, the retry of
// ThreadPreemptCheck), and a switch with it nonzero (a holder that blocks)
// PANICs (KRAKEN_SMP_SWITCH_CHECK, in Resume).
#define KRAKEN_SMP_LOCK_DEPTH(d) SmpLockDepth(d);
#define KRAKEN_SMP_LOCKS_HELD(c) ((c).lock_depth != 0)
#define KRAKEN_SMP_SWITCH_CHECK(c) \
  if ((c).lock_depth != 0) PANIC("thread: a switch holding a counted spin lock");
#else
#define KRAKEN_SMP_AP_JOIN(self)
#define KRAKEN_SMP_BARRIER()
#define KRAKEN_SMP_VECTOR_OR(v)
#define KRAKEN_SMP_LOCK_DEPTH(d)
#define KRAKEN_SMP_LOCKS_HELD(c) false
#define KRAKEN_SMP_SWITCH_CHECK(c)
#endif

#endif  // KRAKEN_EFI_THREAD_X64_H_
