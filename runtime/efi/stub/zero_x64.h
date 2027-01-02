/*
 * Kraken EFI stub, x86-64: the zeroers (heap_x64.h, the group protocol).
 *
 * Each CPU X has one zeroer Z_X, a detached kernel thread homed on X at the
 * parameters of any thread (weight kRqW0, a request of one slice), spawned
 * once (ZeroersStartHere). Z_X turns S's free-dirty groups into zero ones
 * with interrupts on, so it is preemptible throughout, and it never
 * allocates. A refill never zeroes (heap_x64.h): the allocating thread
 * waits instead.
 *
 * - Ahead: X's share of the free-zeroed groups (HeapZeroStock) falls by one
 *   at each zero group X takes. A refill on X that leaves the share at or
 *   below kZeroLowGroups wakes Z_X (two loads below the mark; one local
 *   unpark at most once per kZeroAheadGroups - kZeroLowGroups groups taken),
 *   and Z_X zeroes until the share is kZeroAheadGroups or no dirty group is
 *   left. It competes with X's threads like any thread: no idle CPU needed.
 * - On demand (the backstop): a refill that found no zero group but a dirty
 *   one (HeapCounts.zero_short), and a run HeapAllocRun returned pending
 *   (run_pending), queue the thread's request on X's FIFO and block. Z_X
 *   serves block requests first (it zeroes one group: X's reserve if that
 *   is empty, the hand-off), then runs in order (each held group zeroed,
 *   then the run finished), one group at a time, and wakes the waiter,
 *   which retries. SccRtAlloc's waiter blocks at its call and runs
 *   SccRtAlloc whole again when woken (ZeroWaitAlloc); a kernel-code direct
 *   caller parks in place (ZeroNewBlock, ZeroRun). A caller with interrupts
 *   masked throughout cannot wait: a short refill is then refused and
 *   counted (masked refusals), a pending run is a PANIC.
 * - The constants are fixed, from the scheduler's: L = kZeroLowBytes, the
 *   most one thread that stores every byte it allocates (one 8-byte store
 *   per cycle at 3 GHz, 24 GB/s) takes in one request plus a deferred
 *   preemption ((slice + retry) x 24 GB/s, about 24 MiB), and T = 2L: after
 *   a wake Z_X replaces one worst-case dip before it parks. Neither is a
 *   reservation: zero groups stay free memory any CPU takes.
 * - Domains: Z_X is a root thread. Its zeroing is billed to no domain; what
 *   bounds it is one such thread per CPU, and bytes no more than the
 *   domains allocated (each charged to its budget at allocation).
 *
 * Holders: a group held kRegZeroing by Z_X (at most one, plus the run in
 * service) until HeapZeroFinish/HeapRunFinish; a request (one per blocked
 * thread, in its SccThreadStack) until its service, or the reap of its
 * thread (ZeroDrop: a run it held is given back, at once or by Z_X); a
 * reaped waiter's pending run on X's orphan list (no fixed size, linked
 * through the run's own first group held for zeroing) until Z_X finishes
 * and gives it back. With LOS=1 each Z_X also zeroes L's dirty frames
 * (HeapLosZeroOne), after the runs and before zeroing ahead; L's thread
 * keeps only its reap for a waiting tag (los_zero_x64.cc). Each CPU's line counts the groups held with
 * a holder (in service: Z_X's group from its take to its finish, and the
 * held groups of X's pending runs from their refill to their finish).
 * Teeth: the report's held line (groups held for zeroing beyond those in
 * service, 0), its census line, and the stalled-wait watchdog (2 s with
 * waits and no wait ending).
 */
#ifndef KRAKEN_EFI_ZERO_X64_H_
#define KRAKEN_EFI_ZERO_X64_H_

#include <stdint.h>  // clang's own header

struct SccTcb;

/* A thread's zero state, in its SccThreadStack (fresh slot pages: all 0).
   Written by the thread on its home with interrupts masked, by its home's
   zeroer (masked, home only) at a service, and by its reap (masked, home). */
struct ZeroReq {
  ZeroReq* next;    // the FIFO's link
  SccTcb* t;        // the waiter
  uint64_t base;    // 0: a block request; else the pending run it holds
  uint64_t groups;  // that run's groups
  uint64_t queued;  // on the FIFO
  uint64_t done;    // served (the run finished, or a block's group zeroed) since its last refill
  uint64_t waiting; // queued and not yet seen served by its waiter (the watchdog's count)
  uint64_t t0;      // TSC at the queue
  uint64_t held;    // a pending or finished run held for the next placement, its base
  uint64_t shorted; // the thread's last refill was zero-short and not yet waited for
  uint64_t armed;   // blocked at its call (ZeroWaitAlloc): its resume runs SccRtAlloc again
  uint64_t permit;  // 1 + the permit held at that block, or-ed at its resume with one set during the wait
  uint64_t zgroups; // held's groups held kRegZeroing at its refill (C12: its finish subtracts this, no walk)
};

// Spawns this CPU's zeroer (the BSP before the unit starts; each AP as it joins).
void ZeroersStartHere();

/* The refill's side (runtime_x64.cc HeapCpuNewBlock and HeapCpuRun,
   interrupts masked, this CPU). ZeroRefillEnter: PANICs if this thread did
   not wait for its last short refill, or holds a run (its counts before);
   ZeroRefillExit: marks a short refill or a pending run (of need bytes) on
   the thread, then the low-water trigger. */
struct ZeroMark {
  uint64_t zs, rp, takes;
};
ZeroMark ZeroRefillEnter();
void ZeroRefillExit(ZeroMark m, uint64_t run, uint64_t need);

/* The kernel-code direct callers: HeapCpuNewBlock and HeapCpuRun with the
   zero wait. Each masks, calls, restores; with interrupts back on it waits
   for a short refill and calls again, and waits for a pending run before
   it returns it. Masked throughout: a short refill is refused (counted), a
   pending run is a PANIC. */
bool ZeroNewBlock(uint64_t need);
uint64_t ZeroRun(uint64_t need);

/* SccRtAlloc's side (Place, interrupts masked). ZeroPlaceHeld: the run this
   thread holds from a wait: its base once finished (taken), 5 while it is
   pending, 0 if none. ZeroPlaceRun: run, or 5 if it is pending (held).
   ZeroPlaceShort: the last refill was short (4 for Place). ZeroWaitAlloc
   (thread_x64.cc, after SccRtAlloc's restore): blocks at the call, queued
   on this CPU's zeroer, and runs SccRtAlloc whole again when woken. */
uint64_t ZeroPlaceHeld(uint64_t need);
uint64_t ZeroPlaceRun(uint64_t run);
bool ZeroPlaceShort();
[[noreturn]] void ZeroWaitAlloc(uint64_t h, uint64_t k, uint64_t u);

/* The thread side's steps (zero_x64.cc, for thread_x64.cc). ZeroWaitCheck:
   the wait's conditions, each a PANIC. ZeroQueue: self's request on this
   CPU's FIFO and the zeroer kicked (interrupts masked; again while it is
   still queued: nothing). ZeroSeen: a parked direct waiter's test (masked):
   true once served (the wait is over), false while still queued.
   ZeroResumed: a blocked-at-call waiter's resume (masked, before its retry):
   the wait is over; a block request resumed before its service leaves the
   FIFO (the retry queues again if it must), a held run's stays. ZeroDrop:
   the reap's (masked, t's home): t's request off the FIFO and any run it
   holds given back. */
void ZeroWaitCheck(const SccTcb* self);
void ZeroQueue(SccTcb* self);
bool ZeroSeen(SccTcb* t);
void ZeroResumed(SccTcb* t);
void ZeroDrop(SccTcb* t);

/* A masked test row's run (heap_selftest, the boot CPU's exit path; never
   product code) whose held groups the row zeroed itself (HeapRunZeroStep)
   and is about to finish (HeapRunFinish, next): its held groups leave this
   CPU's in-service count, and this thread no longer holds it. */
void ZeroRunFinishedHere(uint64_t run);

// L, the low-water mark, in groups (the cross-domain self-test's N x L).
uint64_t ZeroLowGroups();

/* The unit's end, after the stop round (interrupts masked): the zeroers'
   lines. Every other CPU has acked at a point, so each line's masked steps
   are whole and its last stores are seen; a zeroer stopped inside a group
   holds it in service. */
void ZeroReport();

/* ZERO_XDOM_TEST (zero_xdom_selftest_x64.cc; thread_x64.cc SccRtSpawn, before the child is published): the
   self-test's unit main spawning worker i, whose spawn passes ((buffer, len), i) and main's id: arg the buffer, off its
   offset, nv its cells (w1, w2), then i (the stack word w[1]; len, w[0], is not passed). */
#if defined(KRAKEN_ZERO_XDOM_TEST) && KRAKEN_ZERO_XDOM_TEST
void ZeroXdomSpawned(SccTcb* t, const SccTcb* self, uint64_t arg, uint64_t off, uint64_t nv, uint64_t i);
#define KRAKEN_ZERO_XDOM_SPAWNED(t, self, arg, off, nv, i) ZeroXdomSpawned(t, self, arg, off, nv, i);
#else
#define KRAKEN_ZERO_XDOM_SPAWNED(t, self, arg, off, nv, i)
#endif

/* ZERO_ORPHAN_TEST (zero_orphan_selftest_x64.cc): ZeroHold(true), every zeroer parks at its loop's top (a kick
   ends one park); ZeroHold(false), each raised again. ZeroOrphansGiven: cpu's reaped waiters' runs given back so
   far (read from another CPU). */
#if defined(KRAKEN_ZERO_ORPHAN_TEST) && KRAKEN_ZERO_ORPHAN_TEST
void ZeroHold(bool on);
uint64_t ZeroOrphansGiven(uint32_t cpu);
#endif

#if defined(KRAKEN_LOS) && KRAKEN_LOS
/* LOS=1: ZeroLPushes, L's frames pushed ready by the zeroers (summed over the CPUs); ZeroKickL, L's kick
   (HeapLosSetZeroKick, from los_zero_x64.cc): min(dirty, N) zeroers raised, round-robin from this CPU. */
uint64_t ZeroLPushes();
void ZeroKickL();
#endif

#endif  // KRAKEN_EFI_ZERO_X64_H_
