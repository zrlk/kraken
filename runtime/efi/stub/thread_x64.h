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
 * thread, the run queue (FIFO), the wake list, the reschedule flag and the
 * park counts. scc_rt_spawn makes a thread runnable and returns. unpark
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
 * returns. A thread that calls no routine is not switched away from until
 * preemption comes. The run queue is touched only with interrupts masked, on that one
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
 * The scheduler's state machine, run queue and wake list are written
 * with no assembly: the switch is the one hook (ThreadResumeAtCall and
 * RuntimeEnterThread), so that they can move to a file shared with AArch64.
 */
#ifndef KRAKEN_EFI_THREAD_X64_H_
#define KRAKEN_EFI_THREAD_X64_H_

#include <stdint.h>  // clang's own header

#include "runtime_x64.h"

/* scc's Layout.maxThreads (Scc/Config.lean): scc_rt_thread_reserve counts
   spawns and takes the `threads` abort past it, as on Linux (until
   thread_max removes reserve). */
constexpr uint64_t kSccMaxThreads = 1023;
/* scc's abort code for a thread that cannot be created (AbortKind.threads). */
constexpr uint64_t kAbortThreads = 5;

/* The unit's main thread, t (AllocThread): counted live. */
void ThreadsAddMain(SccTcb* t);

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

#endif  // KRAKEN_EFI_THREAD_X64_H_
