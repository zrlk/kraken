/*
 * Kraken EFI stub, x86-64: thread stacks for raw units (see stack_x64.h).
 */
#include "stack_x64.h"

#include "debug.h"
#include "stub.h"  // memset
#include "gctab_x64.h"  // gRawUnitCode, SccGcDesc: the unit's scc_stackmap
#include "x64.h"
#include "stat_x64.h"  // the zeroing counts, per CPU
#include "page_alloc_x64.h"  // PageAllocForUnit, PagesAvailableForUnit, PageFree
#include "frame_alloc_x64.h"  // FrameCount, kFrameBytes: the pool's window count
#include "windows_x64.h"  // AllocateStackWindow, SetStackWindow, gStackWindowBase, kPoolWindowBase
#include "x64_mmu.h"
#include "ord_x64.h"  // SpinTryIrq64, SpinTry64, SpinRelease64, IrqRestore: the pool lock
#include "smp_ord_x64.h"  // Xadd64: the counts
#include "thread_x64.h"  // kStopUnit: a drain stops at a unit-end stop (TrimPages)
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
#include "domain_x64.h"  // kDomRecordAddrMask: a reservation word's name (StackDrainRec)
#endif

#ifndef KRAKEN_GROW_REPORT
#define KRAKEN_GROW_REPORT 0
#endif
#ifndef KRAKEN_STACK_NO_ZERO
#define KRAKEN_STACK_NO_ZERO 0
#endif
#ifndef KRAKEN_STACK_NO_MEM
#define KRAKEN_STACK_NO_MEM 0
#endif
#ifndef KRAKEN_STACK_TABLE_REFUSE
#define KRAKEN_STACK_TABLE_REFUSE 0
#endif
#ifndef KRAKEN_STACK_WINDOW_ONE
#define KRAKEN_STACK_WINDOW_ONE 0  // STACK_NEG=window_one, build.sh: the stack window one entry, whatever the pool's
#endif
#ifndef KRAKEN_STACK_RES_TABLE_REFUSE
// STACK_NEG=res_table_refuse, build.sh: the ring's pages past 1024 entries refused
#define KRAKEN_STACK_RES_TABLE_REFUSE 0
#endif
#ifndef KRAKEN_STACK_CACHE_NEG
#define KRAKEN_STACK_CACHE_NEG 0  // STACK_NEG=no_cas (1) or no_zero_cached (2), build.sh
#endif
#ifndef KRAKEN_STACKW_TEST
// STACKW_TEST=1, build.sh (with TLB_SELFTEST=2): the stack window's take rows (StackwTake)
#define KRAKEN_STACKW_TEST 0
#endif
#ifndef KRAKEN_STACKW_NEG
#define KRAKEN_STACKW_NEG 0  // STACKW_NEG=no_relocate (1), build.sh (with STACKW_TEST=1): a doubling moves no entry
#endif
#ifndef KRAKEN_STACK_LOCK_TEST
#define KRAKEN_STACK_LOCK_TEST 0  // STACK_LOCK_TEST=1|2, build.sh: the lock's test hooks and test mains
#endif
#ifndef KRAKEN_STACK_LOCK_NEG
#define KRAKEN_STACK_LOCK_NEG 0  // STACK_LOCK_NEG=uncached (1) or no_rehint (2), build.sh (with STACK_LOCK_TEST)
#endif

extern uint64_t gTicksPerUsec;  // stub_x64.cc
extern "C" uint32_t gCpuCount;  // stub_x64.cc: the moving slots' scan (StackFreeRec)
extern "C" KRAKEN_SCC_ABI uint64_t TlbRetire();  // ord_x64.asm (ord_cpu_x64.h): a move's unmapped excess
extern "C" KRAKEN_SCC_ABI void TlbGateSelf();    // ord_x64.asm (ord_cpu_x64.h): a take's flush wait

namespace {

constexpr uint64_t kPage = 4096;
// A tier-2 reservation: a guard page and the cap's bytes.
constexpr uint64_t kReservationBytes = kPage + kSccStackCapBytes;
// The reservations the stack window holds: gStackWindowBytes / kReservationBytes (StackPoolInit; 0 before it).
// No fixed number: the window is every upper-half entry the pool does not take (windows_x64.h).
uint64_t gResCap = 0;

// The pool: gPoolWindows PML4 entries from kPoolWindowBase (StackPoolInit),
// gPoolBytes of addresses. Its granule is kSccStackBytes: every tier-1 range
// starts at a multiple of it from the pool's base, since the bump cursor only
// moves by class sizes.
uint64_t gPoolWindows = 0, gPoolBytes = 0;  // 0 until StackPoolInit
uint64_t gPoolBase = 0;       // 0 until StackPoolInit
uint64_t gPoolCursor = 0;     // offset of the first byte never handed out
uint64_t gPoolCommitted = 0;  // offset of the first byte not committed (only grows)
// Per class k: the head of its free list (linked through each free range's
// first word; free ranges stay committed) and its length.
uint64_t gFreeHead[kStackTier1Classes];
uint64_t gFreeCount[kStackTier1Classes];
uint64_t gLiveRanges = 0;     // tier-1 ranges handed out and not given back
// Per granule: 1 + the class of the live range that starts there, else 0.
// What StackPoolRelease checks a release against. A table in the upper half,
// a byte per granule of the whole pool reserved at StackPoolInit; its first
// gLiveTop bytes are mapped (TablesCover), which covers every granule below
// gPoolCommitted, and only those granules are read.
uint8_t* gLive = nullptr;
uint64_t gLiveTop = 0;
#if KRAKEN_THREAD_SELFTEST == 4 || (defined(KRAKEN_STACKB_TEST) && KRAKEN_STACKB_TEST)
uint64_t gMapKeepFailAt = 0;  // StackMapKeep's undo and the table refusal: the page whose allocation fails, or 0
#endif
// Reservations given back at exit, a ring (counters mod gResRingCap; rule L, end): [gResHead, gResPrevMark) trimmed
// under tags <= gResPrevTag, [gResPrevMark, gResTrimEnd) trimmed under tags <= gResTrimTag, [gResTrimEnd, gResTail) free
uint64_t* gResFree = nullptr;  // with their pages kept mapped (stack_x64.h; the guard page never is), newest last
// The ring's size in entries: 0 until the first fresh take, then a power of two from kPage / 8, doubled when made
// reaches it (ResGrow), so the ring never holds more than were made; gResFreeTop: its bytes mapped. gResFree's
// addresses are reserved at StackPoolInit for the largest ring gResCap needs.
uint64_t gResRingCap = 0, gResFreeTop = 0;
uint64_t Ring(uint64_t c) { return c & (gResRingCap - 1); }
uint64_t gResHead = 0, gResPrevMark = 0, gResTrimEnd = 0, gResTail = 0, gResTrimBusy = 0, gResPrevTag = 0, gResTrimTag = 0;
uint64_t gResMade = 0, gResLive = 0, gResTrimReuses = 0, gResSelfGates = 0, gResRehints = 0;  // under the lock (rule L, end: reuses, self-gates, re-hints)
uint64_t gResWokeTag = 0;  // the newest tag a take's hint woke the laggards for (TakeHint; Xchg64, no lock)
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
/* The reservations' charge words (stack_x64.h, StackDrainRec), by reservation index (ResIndex; the stack window
   holds only reservations, AllocateStackWindow's one caller being TakeReservation): gResRec is 0 (no charge), a
   record's name (its thread's charge, gResBytes bytes, moved here at the release), that name | kResClaimed (a trim
   or a drain is on the entry) or kResDrained (a drain freed its pages and refunded the record; the entry waits on
   the free ring for TrimOne, which joins it to the trimmed range). Written under the lock; read under it, or with
   OrdLoad64 by StackResWords. Counts for the stack report: same-HOME reuses, drains and their pages. */
constexpr uint64_t kResClaimed = 1, kResDrained = 2;
// gResCap entries' addresses each, reserved at StackPoolInit; [0, gResMade) mapped (ResGrow), the tops in bytes.
uint64_t *gResRec = nullptr, *gResBytes = nullptr;
uint64_t gResRecTop = 0, gResBytesTop = 0;
/* Each record's entries whose word names it (ResSetWord): a circular doubly linked list through gResNext/gResPrev
   (an index + 1; 0 off every list), its first in the record's res_head; the unclaimed entries first, the claimed ones
   after them. So a claim is O(1) (ClaimRec) and so is whether a word names a record (StackResNames). The same
   reservation and mapping as gResRec (4 bytes an entry). */
uint32_t *gResNext = nullptr, *gResPrev = nullptr;
uint64_t gResNextTop = 0, gResPrevTop = 0;
uint64_t gResReuses = 0, gResDrains = 0, gResDrainPages = 0, gResDrainsStopped = 0, gResStoppedRec = 0, gResStoppedBytes = 0;
/* A move (TakeCharged): the record whose entry the take on that CPU popped and has not yet let go of, by CPU index (a
   unit thread is never preempted or moved inside a routine, thread_x64.h, so a CPU has at most one mover between the
   pop and the word's clear). A self-test's take (StackTestTake) runs on a kernel_code thread that a tick can switch
   out, so the rows keep at most one taking thread at a time in the whole image (the main thread, or SBS's unit-like
   mover after the main thread's last take; their other threads free or spin, never take), and the mover keeps the
   index it read in a local: a mover moved to another CPU clears its own
   slot, and no other mover can find that slot set. Written
   under the lock only; read by the move-in-flight check and the stack line. 2 KiB. */
uint64_t gResMovingRec[kMaxCpus], gResMovingN = 0;
/* The stack line's move counts: moves and their bytes, pages a move unmapped (the u path), drained tops taken (under
   the lock); flush waits, the waits a unit-end stop ended, trial charges not admitted (Xadd64); claimed tops moved
   (only STACKB_NEG=move_claimed's take moves one; the X-claim row reads it). */
uint64_t gResMoves = 0, gResMovedBytes = 0, gResMoveUnmapped = 0, gResDrainedTakes = 0, gResMovedClaimed = 0;
uint64_t gResMoveWaits = 0, gResMoveWaitsStopped = 0, gResTrialRefusals = 0;
uint64_t ResIndex(uint64_t res) { return (res - gStackWindowBase) / kReservationBytes; }
uint64_t& ResHead(uint64_t name) { return reinterpret_cast<DomRecord*>(name)->res_head; }
void ResUnlink(uint64_t name, uint64_t i) {
  const uint32_t n = gResNext[i], p = gResPrev[i];
  uint64_t& h = ResHead(name);
  if (n == i + 1) {
    h = 0;
  } else {
    gResNext[p - 1] = n;
    gResPrev[n - 1] = p;
    if (h == i + 1) h = n;
  }
  gResNext[i] = gResPrev[i] = 0;
}
void ResLink(uint64_t name, uint64_t i, bool first) {  // first: at the head, else at the tail
  uint64_t& h = ResHead(name);
  const uint32_t e = static_cast<uint32_t>(i + 1);
  if (h == 0) {
    gResNext[i] = gResPrev[i] = e;
    h = e;
    return;
  }
  const uint32_t hd = static_cast<uint32_t>(h), tl = gResPrev[hd - 1];
  gResNext[i] = hd;
  gResPrev[i] = tl;
  gResNext[tl - 1] = e;
  gResPrev[hd - 1] = e;
  if (first) h = e;
}
/* Under the lock: entry i's word to w, every word store's one path, so an entry is on name's list exactly while its
   word names name (kResDrained names none): unclaimed at the head, claimed at the tail. Cost: a load and a store;
   when the name or the claim changes, at most 8 more stores (an unlink, a link). */
void ResSetWord(uint64_t i, uint64_t w) {
  const uint64_t old = gResRec[i], on = old & kDomRecordAddrMask, nn = w & kDomRecordAddrMask;
  if (on != nn || ((old ^ w) & kResClaimed) != 0) {
    if (on != 0) ResUnlink(on, i);
    if (nn != 0) ResLink(nn, i, (w & kResClaimed) == 0);
  }
  gResRec[i] = w;
}
#define KRAKEN_DOM_RES_REFUND(r, rec, bytes) \
  if ((rec) != 0) DomResRefund(rec, bytes, &gResRec[ResIndex(r)]);
#define KRAKEN_STACK_RES_PRINT(c) StackResPrint(c);
#else
#define KRAKEN_DOM_RES_REFUND(r, rec, bytes)
#define KRAKEN_STACK_RES_PRINT(c)
#endif
#if defined(KRAKEN_STACKB_TEST) && KRAKEN_STACKB_TEST
uint64_t gStackTestStopAt = 0;  // STACKB_TEST: a drain stops after this many pages as at a unit-end stop (0: never)
// STACKB_TEST: a drain's pages so far (the stop row waits on it) and its ticks per page (max, sum, pages).
uint64_t gStackTestDrainNow = 0, gStackTestTickMax = 0, gStackTestTickSum = 0, gStackTestTickN = 0;
uint64_t gStackTestDrainCpu = ~uint64_t{0};  // the CPU of the last stop-tested drain's page (the stop row)
// The move rows (SBM, SBS): a move's ticks from the pop to its end (max, sum, count); the CPUs a flush wait found not
// flushed (TlbLaggards' wakes, summed); the CPU of the last wait a stop ended; X-recl's hold of the next move between
// its pop and its charge (armed once; it ends when a StackFreeRec pass found the record's entry claimed after the
// arming, past gStackTestHoldBase, or the reclaimer returned, gStackTestReclReturned), the reservation the last move
// popped, and StackFreeRec's passes that found an entry claimed; the most reservations live at once (P of the rows'
// M <= P + 2).
uint64_t gStackTestMoveTickMax = 0, gStackTestMoveTickSum = 0, gStackTestMoveTickN = 0, gStackTestUnflushed = 0;
#if defined(KRAKEN_STACKB_HOLD) && KRAKEN_STACKB_HOLD
uint64_t gStackTestDrainedWaiter = 0;  // the TCB of the last drained take that entered its flush wait (X-drain's hold)
#endif
uint64_t gStackTestMoverCpu = ~uint64_t{0};
uint64_t gStackTestMoveHold = 0, gStackTestMovePopped = 0, gStackTestBusyPasses = 0, gStackTestHoldBase = 0;
uint64_t gStackTestReclReturned = 0;
uint64_t gStackTestWaitsFlushed = 0;  // flush waits that ended by the flush (X-stop's precondition: 0 in its image)
uint64_t gResLivePeak = 0;
uint64_t gStackTestMovesCLeW = 0, gStackTestMovesCGtW = 0, gStackTestMovesU = 0;  // moves by kind (Conservation's line)
}  // namespace
extern Cpu gCpus[kMaxCpus];       // stub_x64.cc: the stop row's ack word (StackResPrint)
extern "C" uint32_t gCpuCount;    // stub_x64.cc
namespace {
#define KRAKEN_STACKB_PAGE_T0 const uint64_t sb_t0_ = stop_test ? rdtsc() : 0;
#define KRAKEN_STACKB_PAGE_T1                                                        \
  if (stop_test) {                                                                   \
    const uint64_t sb_dt_ = rdtsc() - sb_t0_;                                        \
    if (sb_dt_ > gStackTestTickMax) gStackTestTickMax = sb_dt_;                      \
    gStackTestTickSum += sb_dt_;                                                     \
    ++gStackTestTickN;                                                               \
    OrdStore64(&gStackTestDrainNow, n);                                              \
    OrdStore64(&gStackTestDrainCpu, ThisCpuIndex());                                 \
  }
#define KRAKEN_STACKB_TRIM_HELD || OrdLoad64(&gStackTrimHold) != 0
#define KRAKEN_STACKB_STOP_AT(n) || (gStackTestStopAt != 0 && (n) >= gStackTestStopAt)
// A stop by the freestop row's hook (StackTestStopAt), not a unit-end stop: not counted on the stack line.
#define KRAKEN_STACKB_HOOK_STOP (gStackTestStopAt != 0)
#define KRAKEN_STACKB_LIVE_PEAK if (gResLive > gResLivePeak) gResLivePeak = gResLive;
#define KRAKEN_STACKB_UNFLUSHED(n) Xadd64(&gStackTestUnflushed, n);
#define KRAKEN_STACKB_MOVER_STOPPED OrdStore64(&gStackTestMoverCpu, ThisCpuIndex());
#if KRAKEN_STACKB_TEST == 3  // SBS: the mover's wait is the row's only one; its end by the flush is said at once
#define KRAKEN_STACKB_WAIT_FLUSHED                                    \
  Xadd64(&gStackTestWaitsFlushed, 1);                                 \
  DisplayString("stackb test info: xstop: wait ended by flush\n");
#else
#define KRAKEN_STACKB_WAIT_FLUSHED Xadd64(&gStackTestWaitsFlushed, 1);
#endif
#define KRAKEN_STACKB_MOVE_T0 const uint64_t sb_m0_ = rdtsc();
#define KRAKEN_STACKB_MOVE_POPPED(r) OrdStore64(&gStackTestMovePopped, r);
#define KRAKEN_STACKB_MOVE_HOLD                                                                   \
  if (Xchg64(&gStackTestMoveHold, 0) != 0) {                                                      \
    while (OrdLoad64(&gStackTestBusyPasses) == OrdLoad64(&gStackTestHoldBase) &&                  \
           OrdLoad64(&gStackTestReclReturned) == 0)                                                \
      cpu_relax();                                                                                  \
  }
#define KRAKEN_STACKB_MOVE_T1                                                        \
  {                                                                                  \
    const uint64_t sb_dt_ = rdtsc() - sb_m0_;                                        \
    const uint64_t sb_lf_ = Lock();                                                  \
    if (sb_dt_ > gStackTestMoveTickMax) gStackTestMoveTickMax = sb_dt_;              \
    gStackTestMoveTickSum += sb_dt_;                                                 \
    ++gStackTestMoveTickN;                                                           \
    Unlock(sb_lf_);                                                                  \
  }
#define KRAKEN_STACKB_BUSY_PASS Xadd64(&gStackTestBusyPasses, 1);
uint64_t gStackTestClaimVisits = 0;  // the idx row: the entries ClaimRec examined
#define KRAKEN_STACKB_CLAIM_VISIT ++gStackTestClaimVisits;
#define KRAKEN_STACKB_MOVE_KIND(u, c, w) ++*((u) ? &gStackTestMovesU : (c) <= (w) ? &gStackTestMovesCLeW : &gStackTestMovesCGtW);
#else
#define KRAKEN_STACKB_TRIM_HELD
#define KRAKEN_STACKB_STOP_AT(n)
#define KRAKEN_STACKB_HOOK_STOP false
#define KRAKEN_STACKB_PAGE_T0
#define KRAKEN_STACKB_PAGE_T1
#define KRAKEN_STACKB_LIVE_PEAK
#define KRAKEN_STACKB_UNFLUSHED(n) (void)(n);
#define KRAKEN_STACKB_MOVER_STOPPED
#define KRAKEN_STACKB_WAIT_FLUSHED
#define KRAKEN_STACKB_MOVE_T0
#define KRAKEN_STACKB_MOVE_POPPED(r)
#define KRAKEN_STACKB_MOVE_HOLD
#define KRAKEN_STACKB_MOVE_T1
#define KRAKEN_STACKB_BUSY_PASS
#define KRAKEN_STACKB_CLAIM_VISIT
#define KRAKEN_STACKB_MOVE_KIND(u, c, w)
#endif
// The move's negative controls (test builds, build.sh STACKB_NEG): move_claimed (3) moves a claimed top too;
// move_ring_only (4) a move keeps its entry off the record's list, so StackFreeRec does not see it; drained_nowait (5)
// a drained top is used without its flush wait; no_move (6) a foreign top is never moved; trial_brakes (7,
// dom_alloc_x64.cc) the trial charge goes through ChargeTo; move_nostop (8) a flush wait has no stop test.
#if defined(KRAKEN_STACKB_NEG) && KRAKEN_STACKB_NEG == 3
#define KRAKEN_STACKB_MOVE_REFUSES 0
#else
#define KRAKEN_STACKB_MOVE_REFUSES kResClaimed
#endif
#if defined(KRAKEN_STACKB_NEG) && KRAKEN_STACKB_NEG == 6
#define KRAKEN_STACKB_MOVES false
#else
#define KRAKEN_STACKB_MOVES true
#endif
// A move's word (TakeMove): on the record's list, claimed (ResSetWord); with move_ring_only stored off the list, and
// each end of the move clears it raw first, so ResSetWord finds no name to unlink.
#if defined(KRAKEN_STACKB_NEG) && KRAKEN_STACKB_NEG == 4
#define KRAKEN_STACKB_MOVE_WORD(i, w) \
  ResSetWord(i, 0);                   \
  gResRec[i] = (w);
#define KRAKEN_STACKB_MOVE_UNWORD(i) gResRec[i] = 0;
#else
#define KRAKEN_STACKB_MOVE_WORD(i, w) ResSetWord(i, w);
#define KRAKEN_STACKB_MOVE_UNWORD(i)
#endif
// The per-CPU caches (stack_x64.h), one per class k: kStackCacheMaxOf[k] ranges per CPU at most,
// refilled kStackCacheBatchOf[k] at a time. Only the CPU that owns a block reads or writes it, with
// interrupts masked, apart from StackGetCounts' sums (OrdLoad64 of n and live, exact once the CPUs
// are quiet).
struct alignas(64) StackCache {
  uint64_t n;                  // ranges held, r[0 .. n), newest last
  uint64_t r[kStackCacheMax];  // a range's base, | 1 if it was handed out before (zeroed at its take)
  uint64_t live;               // this class's takes less releases on this CPU, mod 2^64 (only the sum counts)
};
StackCache gStackCache[kMaxCpus][kStackTier1Classes];
#if KRAKEN_STACK_LOCK_TEST == 2
uint64_t gTwinReleases[kMaxCpus][kStackTier1Classes];  // per CPU and class, the cached releases (the split's precondition)
uint64_t gTwinShort[kMaxCpus][kStackTier1Classes];     // per CPU and class, the refills that got fewer than a batch
#endif
// The pool's lock: taken with an atomic exchange, released with a release
// store, as scc's pool lock. Thread context only (the routines refuse
// handler context, KRAKEN_KABI_GUARD). The invariant: a holder runs with
// interrupts masked on its CPU (IF = 0), so it is never preempted while it
// holds the lock. Lock masks them and Unlock puts IF back as it was. Not
// being on the kernel stack is not enough: kernel-code threads (KernelSpawn's,
// the self-tests' mains, SccTcb::kernel_code) take this lock on their own
// stack, where ThreadPreemptCheck may preempt them, and a waiter on
// the same CPU (scc_rt_exit_thread spins with IF = 0) would then never let
// the holder run again. A line of its own: the words the holder writes
// (the ring's, the free lists') are on others, so a waiter's spin reads
// only the lock's line. Lock returns the RFLAGS from before it masked
// interrupts and the holder keeps them in a local for Unlock.
struct alignas(64) PoolLockLine {
  uint64_t word;
  uint64_t pad[7];
};
PoolLockLine gPoolLock = {0, {}};
static_assert(sizeof(PoolLockLine) == 64, "a line of its own");
// The lock's counts, one block per CPU (stat_x64.h), written by the taker with the lock held
// (interrupts masked, so StatAdd's one ADD on this CPU's block): Lock entries, entries whose
// first try failed, the TSC ticks those waited in all and at most.
struct alignas(64) LockStat {
  uint64_t entries, contended, spin_ticks, spin_max;
  uint64_t pad[4];
};
static_assert(sizeof(LockStat) == 64, "one line per CPU");
LockStat gLockStat[kMaxCpus];
#if KRAKEN_THREAD_SELFTEST != 0
// Lock entries from a thread's own stack with interrupts on: each one could
// have been preempted while holding the lock before Lock masked interrupts
// (the self-tests print it).
uint64_t gPoolLockThreadStackIf = 0;
#endif
// Totals over every thread, for the report: one block per CPU (stat_x64.h), each field
// bumped only with Xadd64 on the block of the CPU that names it (a thread that moves CPUs
// between naming it and the add still adds exactly once), read as a sum (SSum). held_pages
// and reused_pages: StackMapKeep's comment.
struct alignas(64) StackStat {
  uint64_t moves, tier2_moves, commits, commit_pages, res_pages, held_pages, reused_pages, spare;
};
static_assert(sizeof(StackStat) == 64, "one line per CPU");
StackStat gStackStat[kMaxCpus];
StackStat* SSt() { return &gStackStat[StatCpu()]; }
uint64_t SSum(uint64_t StackStat::*f) { return StatSum(gStackStat, f); }
// Ranges zeroed when handed out again (StackPoolTake), their bytes, the TSC
// ticks the zeroing took in all and at most once (atomic, relaxed).
// Per CPU (stat_x64.h): StackPoolTake zeroes after Unlock, in a routine, so
// its CPU is the block's one writer.
struct alignas(64) ZeroStat {
  uint64_t ranges, bytes, ticks, max_ticks;
};
ZeroStat gZero[kMaxCpus]; static_assert(__builtin_offsetof(ZeroStat, ranges) == 0 && __builtin_offsetof(ZeroStat, bytes) == 8 && __builtin_offsetof(ZeroStat, ticks) == 16 && __builtin_offsetof(ZeroStat, max_ticks) == 24 && kSccStackBytes % 8 == 0, "smp_ord_x64.asm's ZS_*");
uint64_t ZeroSum(uint64_t ZeroStat::*f) {
  uint64_t n = 0;
  for (uint32_t i = 0; i < kStatCpus; ++i) n += StatLoad(&(gZero[i].*f));
  return n;
}
uint64_t ZeroMax() {
  uint64_t m = 0;
  for (uint32_t i = 0; i < kStatCpus; ++i) {
    uint64_t v = StatLoad(&gZero[i].max_ticks);
    if (v > m) m = v;
  }
  return m;
}

// The class of a tier-1 size, or -1.
int ClassOf(uint64_t size) {
  for (unsigned k = 0; k < kStackTier1Classes; ++k) {
    if (size == kSccStackBytes << k) return static_cast<int>(k);
  }
  return -1;
}

#if KRAKEN_THREAD_SELFTEST != 0
// Whether rsp is on the stack of the thread whose TCB the FS base holds.
bool OnThreadStack() {
  uint64_t fs = rdmsr(kFsBaseMSR), sp;
  __asm__ volatile("movq %%rsp, %0" : "=r"(sp));
  if (fs == 0) return false;
  const SccTcb* t = reinterpret_cast<const SccTcb*>(fs);
  return sp >= t->stack_base && sp < t->stack_top;
}
#endif

uint64_t Lock() {
  // Interrupts masked, then one try, in one routine (ord_x64.asm). A failed
  // try leaves them masked, and the wait spins on plain loads until the word
  // reads 0, then tries again, as SpinAcquireIrq32's wait does.
  uint64_t flags, t = 0;
  const bool contended = SpinTryIrq64(&gPoolLock.word, &flags) == 0;
  if (contended) {
    const uint64_t t0 = rdtsc();
    do {
      while (OrdLoad64(&gPoolLock.word) != 0) cpu_relax();
    } while (SpinTry64(&gPoolLock.word) == 0);
    t = rdtsc() - t0;
  }
  // Interrupts are masked from the try on, so this CPU's block has one writer (StatAdd).
  LockStat* st = &gLockStat[StatCpu()];
  StatAdd(&st->entries, 1);
  if (contended) {
    StatAdd(&st->contended, 1);
    StatAdd(&st->spin_ticks, t);
    if (t > st->spin_max) OrdStore64(&st->spin_max, t);
  }
#if KRAKEN_THREAD_SELFTEST != 0
  if ((flags & kRflagsIf) != 0 && OnThreadStack()) {
    Xadd64(&gPoolLockThreadStackIf, 1);
  }
#endif
  return flags;
}
void Unlock(uint64_t flags) {
#if KRAKEN_THREAD_SELFTEST != 0
  // The invariant: nothing in the critical section turned interrupts on.
  if ((readrflags() & kRflagsIf) != 0) PANIC("the stack pool's lock is held with interrupts on");
#endif
  SpinRelease64(&gPoolLock.word);
  IrqRestore(flags);
}

uint64_t& Next(uint64_t range) { return *reinterpret_cast<uint64_t*>(range); }
uint64_t PageUp(uint64_t n) { return (n + kPage - 1) & ~(kPage - 1); }

/* Commits [lo, hi) of the stack window: StackMapKeep (the end of this file;
   no stack-window entry is ever removed). */
bool MapUnitRange(uint64_t lo, uint64_t hi) { return StackMapKeep(lo, hi); }

/* Whether the pool's tables cover granules [0, g): gLive and, with DOMAINS,
   the charge words (KRAKEN_DOM_SEG_COVER). Under the lock, before the cursor
   first hands out a granule below g. */
bool TablesCover(uint64_t g) {
  gLiveTop = StackTableCover(reinterpret_cast<uint64_t>(gLive), gLiveTop, g);
  return gLiveTop >= g && KRAKEN_DOM_SEG_COVER(g);
}

/* Up to kStackCacheBatchOf[k] class-k ranges into c, which is empty: from the class's free list,
   else fresh from the cursor, their own pages committed for the whole batch at once (one
   MapUnitRange). A batch stays within the granules the tables already cover, so it
   maps no table page; one range, as a take without the cache, covers the tables itself. If
   the batch's commit fails, one range is committed as that take would be, so a take is refused
   exactly when it would be without the cache (a batch asks for all its missing pages first,
   StackMapKeep, so it can fail where one range would not). Pages a failed batch commit mapped
   stay held, and the commits after it zero and take them (StackMapKeep). Under the lock, from
   the owner, with interrupts masked. */
void CacheRefill(StackCache* c, unsigned k, uint64_t* why) {
  uint64_t cause = kCauseStackPoolWindow;  // no room: the loop below does not run
  const uint64_t size = kSccStackBytes << k, lf = Lock();
  while (c->n < kStackCacheBatchOf[k] && gFreeCount[k] > 0) {
    const uint64_t b = gFreeHead[k];
    gFreeHead[k] = Next(b);
    --gFreeCount[k];
    Next(b) = 0;
    c->r[c->n++] = b | 1;
  }
  const uint64_t room = (gPoolBytes - gPoolCursor) / size, at = gPoolCursor / kSccStackBytes;
  const uint64_t covered = gLiveTop < KRAKEN_DOM_SEG_GRANULES ? gLiveTop : KRAKEN_DOM_SEG_GRANULES;
  uint64_t batch = covered > at ? (covered - at) >> k : 0;
  batch = batch < room ? batch : room;
  batch = batch < kStackCacheBatchOf[k] ? batch : kStackCacheBatchOf[k];
  for (uint64_t want = batch >= 2 ? batch : 1; c->n == 0 && want != 0 && room != 0; want = want == 1 ? 0 : 1) {
    const uint64_t lo = gPoolCursor, hi = gPoolCursor + want * size;
    const uint64_t c_lo = lo < gPoolCommitted ? gPoolCommitted : lo;
    const bool tables = TablesCover(hi / kSccStackBytes);
    if (tables && (c_lo >= hi || MapUnitRange(gPoolBase + c_lo, gPoolBase + hi))) {
      if (hi > gPoolCommitted) gPoolCommitted = hi;
      gPoolCursor = hi;
      for (uint64_t a = hi; a > lo;) {
        a -= size;
        c->r[c->n++] = gPoolBase + a;
      }
    } else {
      cause = tables ? kCauseStackPoolPages : kCauseStackPoolTable;
    }
  }
#if KRAKEN_STACK_LOCK_TEST == 2
  if (c->n < kStackCacheBatchOf[k]) OrdStore64(&gTwinShort[ThisCpuIndex()][k], gTwinShort[ThisCpuIndex()][k] + 1);
#endif
  Unlock(lf);
  if (c->n == 0 && why != nullptr) *why = cause;
}

/* c is full: its oldest kStackCacheMaxOf[k] - kStackCacheMaxOf[k] / 2 ranges go onto the class's
   free list (under the lock) and it keeps the newest half, so a CPU that only releases takes the
   lock once per that many releases (4, 2, 1, 1). From the owner, interrupts masked. */
void CacheSpill(StackCache* c, unsigned k) {
  const uint64_t m = kStackCacheMaxOf[k] - kStackCacheMaxOf[k] / 2;
  const uint64_t lf = Lock();
  for (uint64_t i = 0; i < m; ++i) {
    const uint64_t b = c->r[i] & ~uint64_t{1};
    Next(b) = gFreeHead[k];
    gFreeHead[k] = b;
    ++gFreeCount[k];
  }
  Unlock(lf);
  for (uint64_t i = m; i < c->n; ++i) c->r[i - m] = c->r[i];
  c->n -= m;
}

/* A class-k range from this CPU's cache, refilled when empty: its base, | 1 if it was handed
   out before (the caller zeroes it), or 0 when the pool has none left or its pages cannot be
   had. Its gLive byte (k + 1) is stored here, outside the lock: the range is this CPU's alone
   (from its cache, or from a batch it took under the lock), so that byte has one writer. */
uint64_t CacheTake(unsigned k, uint64_t* why) {
  const uint64_t f = IrqSaveCli();
  StackCache* c = &gStackCache[ThisCpuIndex()][k];
  if (c->n == 0) CacheRefill(c, k, why);
  uint64_t e = 0;
  if (c->n > 0) {
    e = c->r[--c->n];
    gLive[((e & ~uint64_t{1}) - gPoolBase) / kSccStackBytes] = static_cast<uint8_t>(k + 1);
    ++c->live;
  }
  IrqRestore(f);
  return e;
}

/* gLive[g]: k + 1 -> 0 by a locked compare-and-swap of the aligned quadword that holds it, so
   of two releases of one class-k range exactly one claims it, and a granule whose byte is not
   k + 1 (not live, or the start of another class's range) is refused, as under the lock. The other
   bytes of that quadword are other granules', written by their own owners (plain byte stores)
   or under the lock: a store between the load and the swap fails the swap, which retries. */
#if KRAKEN_STACK_CACHE_NEG == 1
/* STACK_NEG=no_cas: the claim is a plain test and a plain store. A release of the range the
   double release armed (gNoCasHold) waits between them (at most 100 ms) until a second one has
   passed its test too, so the two both claim it: THREAD_SELFTEST=4's double release must FAIL. */
uint64_t gNoCasTested = 0;  // releases of gNoCasHold's range only
bool ClaimLive(uint64_t g, unsigned k) {
  if (gLive[g] != k + 1) return false;
  const bool held = gPoolBase + g * kSccStackBytes == OrdLoad64(&gNoCasHold);
  const uint64_t until = rdtsc() + gTicksPerUsec * 100000; if (held) Xadd64(&gNoCasTested, 1);
  while (held && OrdLoad64(&gNoCasTested) < 2 && rdtsc() < until) cpu_relax();
  gLive[g] = 0;
  return true;
}
#else
bool ClaimLive(uint64_t g, unsigned k) {
  uint64_t* w = reinterpret_cast<uint64_t*>(reinterpret_cast<uint64_t>(gLive) + (g & ~uint64_t{7}));
  const uint64_t sh = (g & 7) * 8;
  for (;;) {
    const uint64_t v = OrdLoad64(w);
    if (((v >> sh) & 0xFF) != k + 1) return false;
    if (Cas64(w, v, v & ~(uint64_t{0xFF} << sh)) == v) return true;
  }
}
#endif

/* A class-k range given back: claimed (ClaimLive), its charge refunded after the claim (the
   claim makes this CPU the range's one releaser), then kept in this CPU's class-k cache, half
   the cache spilled first when it is full. A granule at or past gPoolCommitted (it only grows)
   was never handed out and is refused before gLive is read. */
bool CacheRelease(uint64_t base, uint64_t g, unsigned k) {
  if (base - gPoolBase >= OrdLoad64(&gPoolCommitted)) return false;
  const uint64_t f = IrqSaveCli();
  const bool ok = ClaimLive(g, k);
  if (ok) {
    KRAKEN_DOM_SEG_REFUND(base, kSccStackBytes << k)
    StackCache* c = &gStackCache[ThisCpuIndex()][k];
#if KRAKEN_STACK_LOCK_TEST == 2
    OrdStore64(&gTwinReleases[ThisCpuIndex()][k], gTwinReleases[ThisCpuIndex()][k] + 1);  // one writer: IF = 0
#endif
    --c->live; KRAKEN_STACK_NEG_LOSE_BEGIN
    if (c->n == kStackCacheMaxOf[k]) CacheSpill(c, k);
    c->r[c->n++] = base | 1; KRAKEN_STACK_NEG_LOSE_END
  }
  IrqRestore(f);
  return ok;
}

}  // namespace

/* STACK_NEG=table_refuse (KRAKEN_STACK_TABLE_REFUSE, build.sh; not with
   DOMAINS): every table page past a table's first is refused, so the take
   that first reaches gLive's second page (the 4097th granule) is refused: a
   unit with that many live first stacks must end in scc's stack abort, not a
   PANIC. */
uint64_t StackTableCover(uint64_t base, uint64_t top, uint64_t need) {
  while (top < need && (!KRAKEN_STACK_TABLE_REFUSE || top == 0) && StackMapKeep(base + top, base + top + kPage)) {
    top += kPage;
  }
  return top;
}

/* Under the lock, in a fresh take, before it makes reservation gResMade + 1: with DOMAINS the index tables' page
   for that index (gResRec, gResBytes), and the ring doubled when made has reached its size. False when a table page
   cannot be had: the take is refused and no reservation is made (pages already mapped stay mapped: the tables only
   grow). The doubling N -> 2N maps the ring's new pages, then moves each live entry whose counter c has c mod 2N >=
   N from c mod N to c mod 2N: the live counters span at most made = N, so their residues mod N differ and no move
   overwrites a live entry; TrimOne keeps its entry's value, not its position, so a move under it is safe. Cost:
   nothing on most takes; one page per table every kPage / 8 reservations; a doubling at most N moves, with
   interrupts masked under the lock, once per doubling (at most one move per reservation made, amortized). */
#if KRAKEN_STACKW_TEST
/* STACKW_TEST=1: each doubling of the ring (ResGrow) from a size N > 0: N, the entries it moved, its ticks (from the
   ring's new pages mapped to the last move) and the ring's span [gResHead, gResTail) then, for StackwTake's lines. */
struct SwDoubling { uint64_t n, moved, ticks, span; };
SwDoubling gSwDbl[16];
uint64_t gSwDblN = 0;
#define KRAKEN_STACKW_DOUBLING_START const uint64_t sw_t0 = rdtsc(); uint64_t sw_moved = 0;
#define KRAKEN_STACKW_MOVE(m) { if (KRAKEN_STACKW_NEG != 1) m; ++sw_moved; }
#define KRAKEN_STACKW_DOUBLING_END(n) \
  if ((n) != 0 && gSwDblN < 16) gSwDbl[gSwDblN++] = {n, sw_moved, rdtsc() - sw_t0, gResTail - gResHead};
#else
#define KRAKEN_STACKW_DOUBLING_START
#define KRAKEN_STACKW_MOVE(m) m;
#define KRAKEN_STACKW_DOUBLING_END(n)
#endif
namespace {
bool ResGrow() {
  const uint64_t i = gResMade;
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  const uint64_t need = (i + 1) * 8;
  gResRecTop = StackTableCover(reinterpret_cast<uint64_t>(gResRec), gResRecTop, need);
  gResBytesTop = StackTableCover(reinterpret_cast<uint64_t>(gResBytes), gResBytesTop, need);
  gResNextTop = StackTableCover(reinterpret_cast<uint64_t>(gResNext), gResNextTop, (i + 1) * 4);
  gResPrevTop = StackTableCover(reinterpret_cast<uint64_t>(gResPrev), gResPrevTop, (i + 1) * 4);
  if (gResRecTop < need || gResBytesTop < need || gResNextTop < (i + 1) * 4 || gResPrevTop < (i + 1) * 4) return false;
#endif
  if (i == gResRingCap) {
    const uint64_t n = gResRingCap, nn = n == 0 ? kPage / 8 : 2 * n;
    if (!(KRAKEN_STACK_RES_TABLE_REFUSE && nn > 1024)) {
      gResFreeTop = StackTableCover(reinterpret_cast<uint64_t>(gResFree), gResFreeTop, nn * 8);
    }
    if (gResFreeTop < nn * 8) return false;
    KRAKEN_STACKW_DOUBLING_START
    for (uint64_t c = gResHead; c < gResTail; ++c) {
      if ((c & (nn - 1)) >= n) KRAKEN_STACKW_MOVE(gResFree[c & (nn - 1)] = gResFree[c & (n - 1)])
    }
    KRAKEN_STACKW_DOUBLING_END(n)
    gResRingCap = nn;
  }
  return true;
}
}  // namespace

void StackPoolInit() {
  if (gPoolBase != 0) PANIC("StackPoolInit: twice");
  // One window per 512 GiB of the memory the page allocator spans, at least
  // one: more pool than memory can never be committed, so the pool's
  // addresses never bind before memory does (below 254 windows, 127 TiB).
  const uint64_t m = FrameCount() * kFrameBytes;
  uint64_t w = (m + kPoolWindowBytes - 1) / kPoolWindowBytes;
  w = w == 0 ? 1 : w > kPoolWindowsMax ? kPoolWindowsMax : w;
  // Every table below the pool's entries comes from Map4kPage once threads
  // run, as for the other windows (MirrorLowerHalf), so the firmware must
  // have left them empty.
  for (uint64_t i = 0; i < w; ++i) {
    if (!Pml4EntryEmpty(kPoolWindowBase + i * kPoolWindowBytes)) PANIC("the stack pool's PML4 entries are not empty");
  }
  gPoolWindows = w;
  gPoolBytes = w * kPoolWindowBytes;
  gPoolBase = kPoolWindowBase;  // addresses only
  // The stack window: every entry after the pool's to the end of the upper half, at least one (windows_x64.h), its
  // entries empty as the pool's are; the reservations it holds follow from its size.
  const uint64_t sw = KRAKEN_STACK_WINDOW_ONE ? 1 : kPoolWindowsMax + 1 - w;
  const uint64_t swbase = kPoolWindowBase + w * kPoolWindowBytes;
  for (uint64_t i = 0; i < sw; ++i) {
    if (!Pml4EntryEmpty(swbase + i * kPoolWindowBytes)) PANIC("the stack window's PML4 entries are not empty");
  }
  SetStackWindow(swbase, sw * kPoolWindowBytes);
  gResCap = gStackWindowBytes / kReservationBytes;
  // Its tables' addresses, committed as reservations are made (ResGrow): the ring's for the largest ring gResCap
  // needs, and with DOMAINS the charge words' for gResCap entries each (at most 16 MiB each at 254 entries, 8 MiB each for the lists' links).
  uint64_t ring = kPage / 8;
  while (ring < gResCap) ring <<= 1;
  gResFree = reinterpret_cast<uint64_t*>(AllocateUpperVirtualAddress(PageUp(ring * 8) / kPage));
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  gResRec = reinterpret_cast<uint64_t*>(AllocateUpperVirtualAddress(PageUp(gResCap * 8) / kPage));
  gResBytes = reinterpret_cast<uint64_t*>(AllocateUpperVirtualAddress(PageUp(gResCap * 8) / kPage));
  gResNext = reinterpret_cast<uint32_t*>(AllocateUpperVirtualAddress(PageUp(gResCap * 4) / kPage));
  gResPrev = reinterpret_cast<uint32_t*>(AllocateUpperVirtualAddress(PageUp(gResCap * 4) / kPage));
#endif
  // The tables' addresses come from entry 256's bump (AllocateUpperVirtualAddress, 512 GiB, shared
  // with kernel stacks and device windows): 32 MiB of gLive per window, and with DOMAINS 2 x 256 MiB
  // of charge words, so at most 254 x 544 MiB, about 135 GiB, at 254 windows.
  gLive = reinterpret_cast<uint8_t*>(AllocateUpperVirtualAddress(PageUp(gPoolBytes / kSccStackBytes) / kPage));
  KRAKEN_DOM_SEG_RESERVE(gPoolBytes / kSccStackBytes)
  DisplayString("stack pool: ");
  DisplayUint64(gPoolBase);
  DisplayString(" - ");
  DisplayUint64(gPoolBase + gPoolBytes);
  DisplayString(", windows ");
  DisplayUint64(gPoolWindows);
  DisplayString(", tier-1 classes 16 to 128 KiB, class-0 cache ");
  DisplayUint64(kStackCacheMax);
  DisplayString(" per CPU\n");
  // The negative control (STACK_NEG=no_zero) goes on: its self-test line
  // says the canary survived, for qemu_smoke.py --stack-neg to check.
  if (!StackPoolSelfTest() && !KRAKEN_STACK_NO_ZERO && KRAKEN_STACK_CACHE_NEG != 2) PANIC("the stack pool's self-test failed");
  // The stack window's line after the pool's two (qemu_smoke reads them as a pair).
  DisplayString("stack window: ");
  DisplayUint64(gStackWindowBase);
  DisplayString(", entries ");
  DisplayUint64(sw);
  DisplayString(", reservations ");
  DisplayUint64(gResCap);
  DisplayString("\n");
#if KRAKEN_STACK_LOCK_TEST == 1
  void StackLockClassRows();
  StackLockClassRows();
#endif
}

#if KRAKEN_STACK_LOCK_TEST
/* STACK_LOCK_NEG=uncached: a class 1-3 take or release takes the lock each time, from the class's
   free list or the cursor (one range), as before the per-class caches; L-twin's class-1 entries
   per request must then reach 2. */
uint64_t UncachedTake(unsigned k, uint64_t* why) {
  const uint64_t size = kSccStackBytes << k, lf = Lock();
  uint64_t base = 0, cause = kCauseStackPoolWindow;
  if (gFreeCount[k] > 0) {
    base = gFreeHead[k];
    gFreeHead[k] = Next(base);
    --gFreeCount[k];
    Next(base) = 0;
  } else if (size <= gPoolBytes - gPoolCursor) {
    const uint64_t lo = gPoolCursor, hi = gPoolCursor + size, c_lo = lo < gPoolCommitted ? gPoolCommitted : lo;
    const bool tables = TablesCover(hi / kSccStackBytes);
    if (tables && (c_lo >= hi || MapUnitRange(gPoolBase + c_lo, gPoolBase + hi))) {
      if (hi > gPoolCommitted) gPoolCommitted = hi;
      base = gPoolBase + lo;
      gPoolCursor = hi;
    } else {
      cause = tables ? kCauseStackPoolPages : kCauseStackPoolTable;
    }
  }
  if (base != 0) {
    gLive[(base - gPoolBase) / kSccStackBytes] = static_cast<uint8_t>(k + 1);
    ++gLiveRanges;
  }
  Unlock(lf);
  if (base == 0 && why != nullptr) *why = cause;
  return base;
}
bool UncachedRelease(uint64_t base, unsigned k) {
  const uint64_t g = (base - gPoolBase) / kSccStackBytes, lf = Lock();
  const bool ok = base - gPoolBase < gPoolCommitted && gLive[g] == k + 1;
  if (ok) {
    gLive[g] = 0;
    --gLiveRanges;
    Next(base) = gFreeHead[k];
    gFreeHead[k] = base;
    ++gFreeCount[k];
  }
  Unlock(lf);
  return ok;
}
#endif

/* A range given back keeps what its last thread left there until it is
   handed out again; it is zeroed then, after the lock is released (the
   range is the taker's alone by then), so that no thread, of this unit or a
   later one, reads another's stack contents, and every range handed out
   reads as zero, as a fresh one does (its pages come zeroed). Zeroing at the
   take rather than at the release costs nothing for a range never reused.
   STACK_NEG=no_zero (KRAKEN_STACK_NO_ZERO, build.sh) is the negative
   control of the pool's self-test: nothing is zeroed. */
uint64_t StackPoolTake(uint64_t size, uint64_t* why) {
  int k = ClassOf(size);
  if (k < 0) return 0;
  // STACK_NEG=no_mem (KRAKEN_STACK_NO_MEM, build.sh): every take fails, as when
  // no frame is left to commit a range's pages.
  if (gPoolBase == 0 || KRAKEN_STACK_NO_MEM) {
    if (why != nullptr) *why = gPoolBase == 0 ? kCauseStackNoPool : kCauseStackNoMemTest;
    return 0;
  }
  uint64_t base = 0;
  bool reused = false;
#if KRAKEN_STACK_LOCK_TEST
  if (KRAKEN_STACK_LOCK_NEG == 1 && k != 0) return UncachedTake(static_cast<unsigned>(k), why);  // STACK_LOCK_NEG=uncached
#endif
  {
    const uint64_t e = CacheTake(static_cast<unsigned>(k), why);
    base = e & ~uint64_t{1};
    // STACK_NEG=no_zero_cached (KRAKEN_STACK_CACHE_NEG 2): a cached range of any class handed out
    // again is not zeroed; the pool's self-test must find its canary (its release and take go
    // through the cache).
    reused = (e & 1) != 0 && KRAKEN_STACK_CACHE_NEG != 2;
  }
  if (reused && !KRAKEN_STACK_NO_ZERO) {
    // The zeroing and its counts in one routine (smp_ord_x64.asm,
    // StackZeroCount): the TSC, REP STOSQ over [base, base + size), the TSC
    // again, then this CPU's block (gZero[StatCpu()]): three ADDs with a
    // memory destination (ranges, bytes, ticks) and the maximum's compare
    // and store with interrupts masked, stat_x64.h's two rules written as
    // the routine's instructions. size is a class size, a multiple of 8.
    StackZeroCount(base, size, &gZero[StatCpu()]);
    // (One call where the zeroing, three counts and the maximum made seven.)
  }
  return base;
}

bool StackPoolRelease(uint64_t base, uint64_t size) {
  int k = ClassOf(size);
  if (k < 0 || gPoolBase == 0 || base < gPoolBase || base - gPoolBase >= gPoolBytes ||
      (base - gPoolBase) % kSccStackBytes != 0) {
    return false;
  }
#if KRAKEN_STACK_LOCK_TEST
  if (KRAKEN_STACK_LOCK_NEG == 1 && k != 0) return UncachedRelease(base, static_cast<unsigned>(k));
#endif
  return CacheRelease(base, (base - gPoolBase) / kSccStackBytes, static_cast<unsigned>(k));
}

bool StackPoolSelfTest() {
  uint64_t failures = 0;
  auto check = [&](bool ok) { failures += ok ? 0 : 1; };
  // The window StackPoolInit sized: whole consecutive entries from 257, the stack window after them.
  check(gPoolBase == kPoolWindowBase && gPoolWindows >= 1 && gPoolWindows <= kPoolWindowsMax &&
        gPoolBytes == gPoolWindows * kPoolWindowBytes);
#if KRAKEN_THREAD_SELFTEST == 4
  // The first take reaches gLive's first page. With that page refused, the
  // take returns 0 and changes nothing: cursor, committed bytes and the
  // table's mapped bytes as they were, the page still not mapped. The take
  // below then maps it.
  const uint64_t cursor0 = gPoolCursor, committed0 = gPoolCommitted, top0 = gLiveTop;
  gMapKeepFailAt = reinterpret_cast<uint64_t>(gLive);
  const bool table_refused = StackPoolTake(kSccStackBytes) == 0;
  gMapKeepFailAt = 0;
  const bool table_same = gPoolCursor == cursor0 && gPoolCommitted == committed0 && gLiveTop == top0 &&
                          !IsMapped4k(reinterpret_cast<uint64_t>(gLive));
  check(table_refused && table_same);
  // A class-0 refill whose batch commit fails (the batch's fifth page, its second range's first,
  // cannot be had) still hands out one range, as a take without the cache would. The 11 pages the
  // batch mapped above the failure (StackMapKeep maps top down) stay held, and the next refill,
  // over them, zeroes and takes them back: the held count is as before. A first take maps
  // gLive's page (one range: no table covers the cursor yet), so the refills after it batch.
  const uint64_t warm = StackPoolTake(kSccStackBytes);
  const uint64_t held0 = SSum(&StackStat::held_pages), first = gPoolBase + gPoolCursor;
  gMapKeepFailAt = first + kSccStackBytes;
  const uint64_t one = StackPoolTake(kSccStackBytes);
  gMapKeepFailAt = 0;
  const uint64_t held1 = SSum(&StackStat::held_pages);
  const uint64_t two = StackPoolTake(kSccStackBytes);
  const uint64_t held2 = SSum(&StackStat::held_pages);
  const bool batch_ok = warm != 0 && one == first && two == first + kSccStackBytes && held1 == held0 + 11 &&
                        held2 == held0;
  if (warm != 0) StackPoolRelease(warm, kSccStackBytes);
  if (one != 0) StackPoolRelease(one, kSccStackBytes);
  if (two != 0) StackPoolRelease(two, kSccStackBytes);
  check(batch_ok);
#endif
  uint64_t a = StackPoolTake(kSccStackBytes);
  uint64_t b = StackPoolTake(kSccStackBytes * 2);
  if (a == 0 || b == 0) {
    // No memory for the two test ranges (no frame left to commit their pages):
    // give back what was taken and stop before any write through a or b, so
    // that the stop says what it is.
    if (a != 0) StackPoolRelease(a, kSccStackBytes);
    if (b != 0) StackPoolRelease(b, kSccStackBytes * 2);
    DisplayString("stack pool self-test: no memory for the test ranges\n");
    return false;
  }
  // Disjoint, each inside the pool.
  check(a + kSccStackBytes <= b || b + 2 * kSccStackBytes <= a);
  check(!StackPoolRelease(a, kSccStackBytes * 2));  // the wrong size
  check(!StackPoolRelease(a + kPage, kSccStackBytes));  // not a range's base
  check(!StackPoolTake(kSccStackBytes * 3));  // not a class size
  // A canary at the bottom, the middle and the top word of a.
  const uint64_t canary[3] = {a, a + kSccStackBytes / 2, a + kSccStackBytes - 8};
  for (uint64_t w : canary) *reinterpret_cast<volatile uint64_t*>(w) = 0x5A5AC0DE00000000ull | w;
  check(StackPoolRelease(a, kSccStackBytes));
  check(!StackPoolRelease(a, kSccStackBytes));  // twice
  const uint64_t again = StackPoolTake(kSccStackBytes);
  check(again == a);  // handed out again
  // ... and zeroed: none of the canary is left (StackPoolTake).
  bool zeroed = again == a;
  if (zeroed) {
    for (uint64_t w : canary) zeroed = zeroed && *reinterpret_cast<volatile uint64_t*>(w) == 0;
  }
  check(zeroed);
  check(StackPoolRelease(a, kSccStackBytes));
  check(StackPoolRelease(b, kSccStackBytes * 2));
  // Back to the state before the test, apart from the two ranges now on
  // their free lists: take them back off and rewind the cursor. Their pages
  // stay committed (gPoolCommitted), for the next ranges the cursor hands
  // out.
  uint64_t a2 = StackPoolTake(kSccStackBytes), b2 = StackPoolTake(kSccStackBytes * 2);
  check(a2 == a && b2 == b);
  if (a2 == a && b2 == b) {  // otherwise the lists are not as the test left them: fails below
    // At boot only (StackPoolInit, no other CPU or thread holds a range): a and b came from this
    // CPU's class-0 and class-1 caches with the rest of their batches, so those caches are emptied
    // too (their ranges were never handed out but a and b, which a2's and b2's takes zeroed) and
    // the rewound cursor hands them out again, fresh.
    const uint64_t lf = Lock();
    gLive[(a - gPoolBase) / kSccStackBytes] = 0;
    gLive[(b - gPoolBase) / kSccStackBytes] = 0;
    for (unsigned k = 0; k < 2; ++k) {
#if KRAKEN_STACK_LOCK_TEST
      if (KRAKEN_STACK_LOCK_NEG == 1 && k != 0) {  // STACK_LOCK_NEG=uncached: b came from the free list, not a cache
        --gLiveRanges;
        continue;
      }
#endif
      StackCache* c = &gStackCache[ThisCpuIndex()][k];
      --c->live;
      c->n = 0;
    }
    gPoolCursor = 0;
    Unlock(lf);
  }
  check(gLiveRanges == 0 && gStackCache[ThisCpuIndex()][0].live == 0 && gStackCache[ThisCpuIndex()][0].n == 0 &&
        gStackCache[ThisCpuIndex()][1].live == 0 && gStackCache[ThisCpuIndex()][1].n == 0 &&
        gFreeCount[0] == 0 && gFreeCount[1] == 0);
  // The test's own zeroing is not the units' (StackReport).
  for (ZeroStat& z : gZero) z = ZeroStat{};
  DisplayString("stack pool self-test: reused range zeroed ");
  DisplayString(zeroed ? "yes" : "NO");
#if KRAKEN_THREAD_SELFTEST == 4
  DisplayString(", a refused table page changed nothing ");
  DisplayString(table_refused && table_same ? "yes" : "NO");
  DisplayString(", a failed batch handed out one range and its held pages back ");
  DisplayString(batch_ok ? "yes" : "NO");
#endif
  DisplayString(", failures ");
  DisplayUint64(failures);
  DisplayString("\n");
  return failures == 0;
}

KRAKEN_SCC_ABI uint64_t SccRtStackTake(uint64_t size) {
  uint64_t ret = UnitReturnAddress();
  if (ClassOf(size) < 0) UnitFault(kSccRtStackTake, ret, "not a tier-1 stack size class");
  uint64_t why = 0;
  KRAKEN_DOM_TAKE_CHARGE(size, ret) uint64_t base = StackPoolTake(size, &why);
  KRAKEN_DOM_SEG_TAKEN(base, size) if (base == 0) { RecordAbortCause(why); UnitAbort(kAbortStack, ret); }  // as scc's exhausted pool
  return base;
}

KRAKEN_SCC_ABI void SccRtStackRelease(uint64_t base, uint64_t size) {
  // (0, 0): scc_rt_morestack after a tier-2 commit, which moved nothing.
  if (base == 0 && size == 0) return;
  if (!StackPoolRelease(base, size)) {
    UnitFault(kSccRtStackRelease, UnitReturnAddress(),
              "not a range the kernel handed out with that size");
  }
}

uint64_t ThreadStackOffset() {
  static uint64_t offset = 0;
  if (offset == 0) offset = (sizeof(SccTcb) + 63) & ~uint64_t{63};
  return offset;
}

SccThreadStack* ThreadStackOf(SccTcb* tcb) {
  return reinterpret_cast<SccThreadStack*>(reinterpret_cast<uint64_t>(tcb) + ThreadStackOffset());
}

static SccTcb* CurrentTcb() {
  uint64_t self;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(self));  // SccTcb::self
  return reinterpret_cast<SccTcb*>(self);
}

// Plain: only the thread itself writes or reads its word (a migration between the two is a switch).
void RecordAbortCause(uint64_t cause) { ThreadStackOf(CurrentTcb())->abort_cause = cause; }
uint64_t ThisAbortCause() { return ThreadStackOf(CurrentTcb())->abort_cause; }

/* ----------------------------------------------------------------------
 * scc_rt_grow (slot 10): tier 1
 *
 * The kernel's twin of scc's compiled growF (Scc/Lower/Runtime.lean, "growF"
 * and its helpers; the protocol is Scc/IR/StackMap.lean, "The move"), step for
 * step, with the same entry and the same results. Entered from the unit's
 * scc_rt_morestack (Scc/Emit/X64Func.lean): fp = morestack's frame
 * record, need = the frame size that did not fit. Returns (delta, old base,
 * old bytes) in (rax, rdx, rcx); morestack then moves rbp and rsp by delta
 * and calls scc_rt_stack_release(old base, old bytes).
 *
 *   step                                         growF (Runtime.lean)
 *   1  base, top from the TCB; size = top - base   391-397
 *   2  want = (top - fp) + need + headroom + slack 398-400
 *   3  ns = the least size * 2^j >= want, j >= 1   401-407
 *   4  ns > cap: the stack abort (code 3)          408-411
 *   5  take a range of ns bytes                    412-418
 *   6  delta = new top - top                       419-420
 *   7  copy [fp, top) to [fp + delta, top + delta) 421-432
 *   8  walk the frame records from p = fp:         433-452
 *      s = [p]; stop unless base <= s < top;
 *      [p + delta] = s + delta
 *   9  the entry of ra = [p + 8] - text start,     453-484
 *      by bisection; none: go to step 11
 *  10  for each of its nStack offsets o: v =       485-515
 *      [s + o]; if base <= v < top,
 *      [s + o + delta] = v + delta
 *  11  p = s, back to step 8                       516-518
 *  12  the TCB: stack base, top, limit             519-524
 *
 * Where it is stricter than growF: the unit's tables and stack are not the
 * kernel's to trust, so a move that growF would make wrongly, or that would
 * read outside the stack, is a fault (UnitFault, slot 10) instead: fp not
 * in [base, top - 16]; at step 8 a frame record s in the old range that
 * does not rise (s <= p, not 8-aligned, or s > top - 16: a self-pointing
 * record would loop the walk); at step 9 no entry (growF goes on, leaving
 * that frame's stack addresses in the old range, which morestack then
 * releases); at step 10 a slot s + o outside [fp, top) or not 8-aligned,
 * tested before it is read.
 *
 * Reads go to the old range and writes to the new one, as in growF, so the
 * old range stays as it was until step 12, the one switch point: until then
 * the thread's TCB names the old range and the old range is whole. Between
 * step 5 and step 12 the thread's SccThreadStack::move says so (copying, old
 * range, new range, delta), for a collector that later needs to know; no
 * collection runs while a thread is in the stack routines.
 *
 * Step 5 is where the tiers part: a new size below kStackTier2Bytes takes a
 * range of the pool (tier 1); one of kStackTier2Bytes or more reserves the
 * thread's tier-2 range (a guard page and kSccStackCapBytes) and takes all
 * of it, ns = the cap, committing the pages step 7 writes; the rest is
 * the same. A thread at tier 2 has size = the cap, so a further call has
 * ns > cap and takes the stack abort at step 4, as growF does at the cap.
 * Its prologue checks fail only when a frame does not fit in the cap less
 * the headroom, as Linux's do once its range is the cap: for a recursion
 * that grows a frame at a time, the abort comes at the same depth as on
 * Linux. (For a single frame of nearly half the cap the two can differ by
 * growSlack: Linux, below the cap, may abort a frame that tier 2 still
 * fits; tier 2 never aborts one that Linux fits.)
 * -------------------------------------------------------------------- */

namespace {

// scc_stackmap's entry: ret - text start, nStack, nHeap, first
// (Scc/IR/StackMap.lean, "Table format"; entryBytes = 32).
struct StackMapEntry {
  uint64_t ret;
  uint64_t n_stack;
  uint64_t n_heap;
  uint64_t first;
};
static_assert(sizeof(StackMapEntry) == 32);
// The loader bounds a stack map's offsets by the cap (gctab_x64.cc, StackMapWhy, which keeps its own copy
// so that the trusted reader reads no untrusted header): the two must agree.
static_assert(kSccStackCapBytes == uint64_t{64} << 20, "gctab_x64.cc StackMapWhy's kStackCap");

// A descriptor word relative to its own address (gctab_x64.h).
uint64_t RelWord(const int64_t* w) {
  return reinterpret_cast<uint64_t>(w) + static_cast<uint64_t>(*w);
}

uint64_t Load(uint64_t a) { return *reinterpret_cast<const uint64_t*>(a); }
void Store(uint64_t a, uint64_t v) { *reinterpret_cast<uint64_t*>(a) = v; }

/* Commits [lo, committed_lo) of ts's reservation (unit pages, all or none,
   first) and lowers tcb's stack_limit to lo + kRawStackMargin. False,
   with nothing changed, when the pages are not there outside the
   reserve. With map false (only the negative control's) the limit moves
   and no page is mapped. */
/* why: the AbortCause of a refusal (kCauseStackT2Pages). */
bool Commit(SccTcb* tcb, SccThreadStack* ts, uint64_t lo, bool map = true, uint64_t* why = nullptr) {
  if (lo >= ts->committed_lo) return true;
  uint64_t pages = (ts->committed_lo - lo) / kPage;
  KRAKEN_TABLES_NEG_ARM() if (map && !MapUnitRange(lo, ts->committed_lo)) {
    if (why != nullptr) *why = kCauseStackT2Pages;
    return false;
  }
  ts->committed_lo = lo;
  tcb->stack_limit = lo + kRawStackMargin;
  ++ts->commits;
  ts->commit_pages += pages;
  Xadd64(&SSt()->commits, 1);
  Xadd64(&SSt()->commit_pages, pages);
  Xadd64(&SSt()->res_pages, pages);
  return true;
}

/* Tier 2's commit (grow): at least `want` bytes below top, and at least
   twice what is committed now, capped at the reservation.
   THREAD_NEG=no_commit (KRAKEN_THREAD_NEG=2, build.sh) is the negative
   control: this commit moves the limit without mapping the pages, so the
   unit's first store below the old committed pages must end the unit with
   a trap (never a hang, never a page made by the fault). */
bool Tier2Commit(SccTcb* tcb, SccThreadStack* ts, uint64_t top, uint64_t want, uint64_t* why = nullptr) {
  uint64_t c = top - ts->committed_lo;
  uint64_t nc = PageUp(want) > 2 * c ? PageUp(want) : 2 * c;
  if (nc > kSccStackCapBytes) nc = kSccStackCapBytes;
  return Commit(tcb, ts, top - nc, KRAKEN_THREAD_NEG != 2, why);
}

/* Under the lock: the newest free reservation, given back with its pages, unless it is the one the trimmer works on;
   else 0. PopTop takes it, live. */
uint64_t TopFree() { return gResTail - gResTrimEnd > gResTrimBusy ? gResFree[Ring(gResTail - 1)] : 0; }
void PopTop() {
  --gResTail;
  ++gResLive;
  KRAKEN_STACKB_LIVE_PEAK
}
/* Under the lock: a trimmed reservation (TakeTrimmed), else fresh addresses from the stack window, live; 0 when the
   window is full or a page of its reservation tables is refused (ResGrow), *why then kCauseStackWindowFull or
   kCauseStackResTable (why may be null). In a take's first section (again), when nothing trimmed may be taken yet
   but a trimmed batch waits, it makes no fresh addresses: *rehint, and 0; the caller unlocks, gates and raises once
   more (GateRaise) and runs its section again, whose TakeOther makes fresh addresses or returns 0 (TakeReservation's
   comment). */
uint64_t TakeTrimmed(); uint64_t TakeOther(bool again, bool* rehint, uint64_t* why) {  // TakeTrimmed: rule L, end
  *rehint = false;
  uint64_t res = TakeTrimmed();
  if (res != 0) ++gResTrimReuses;
  if (res == 0 && again && gResHead < gResTrimEnd && KRAKEN_STACK_LOCK_NEG != 2) {  // 2: STACK_LOCK_NEG=no_rehint
    ++gResRehints;
    *rehint = true;
    return 0;
  }
  if (res == 0 && gResMade < gResCap) {
    if (ResGrow()) {
      res = AllocateStackWindow(kReservationBytes / kPage);  // within the window: gResCap fit
      OrdStore64(&gResMade, gResMade + 1);  // after ResGrow's pages: StackResWords reads the count without the lock
    } else if (why != nullptr) {
      *why = kCauseStackResTable;
    }
  } else if (res == 0 && why != nullptr) {
    *why = kCauseStackWindowFull;
  }
  if (res != 0) {
    ++gResLive;
    KRAKEN_STACKB_LIVE_PEAK
  }
  return res;
}
/* A reservation's addresses: the newest given back with its pages (not the one the trimmer works on), else a
   trimmed one (TakeTrimmed), else fresh ones from the stack window; 0 when the window is full or a table page is
   refused, *why then the cause (TakeOther; why may be null). Before the lock,
   GateRaise if a trimmed batch waits whose tag the flushed-through word does not cover (a hint read with plain
   loads: a stale one costs a walk or misses one, never safety), the first take to see that tag waking the CPUs
   not flushed for it (TlbLaggards) between its gate and its walk: a CPU whose one thread runs with no tick takes
   no other interrupt, so without the wake it would hold every trimmed reservation back and each take would make
   fresh addresses until the window is full. If the section then finds nothing free and a
   trimmed batch it may not take yet, it does not make fresh addresses: it unlocks, gates and raises once more,
   and runs the section again; only that second section makes fresh addresses or returns 0. At most two walks and
   two sections per take. A CPU that gates between the second walk and the second section still leaves the take
   to fresh addresses (or 0 when the window is full), where a walk inside the section might have found it
   flushed: the walk's time is taken out of the lock. DOMAINS: the newest only if no charge names it (a test's
   take, or one with no HOME); a tier-2 take of a HOME's is TakeCharged, which runs the same hint and sections. */
void GateRaise(uint64_t wake = 0); uint64_t TrimmedWaitingUncovered(); void StackLockTestBetween();
void TakeHint() {
  if (const uint64_t tag = TrimmedWaitingUncovered(); tag != 0) GateRaise(tag);
#if KRAKEN_STACK_LOCK_TEST
  StackLockTestBetween();  // "T4"/"T5": a merge or a trim between the hint and the first section
#endif
}
uint64_t TakeReservation(uint64_t* why = nullptr) {  // rule L, end
  TakeHint();
  for (bool again = true;; again = false) {
    const uint64_t lf = Lock();
    uint64_t res = TopFree();
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
    if (res != 0 && gResRec[ResIndex(res)] != 0) res = 0;
    if (res != 0) gResBytes[ResIndex(res)] = 0;
#endif
    bool rehint = false;
    if (res != 0) {
      PopTop();
    } else {
      res = TakeOther(again, &rehint, why);
    }
    Unlock(lf);
    if (!rehint) return res;
    GateRaise();
  }
}

void GiveBackReservation(uint64_t res, uint64_t rec = 0, uint64_t bytes = 0) {
  const uint64_t lf = Lock(); KRAKEN_STACK_NEG_LOSE_RES  // on Lock()'s line: no __LINE__ below moves
  if (gResTail - gResHead >= gResMade) PANIC("GiveBackReservation: more than were made");
  gResFree[Ring(gResTail++)] = res;
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  ResSetWord(ResIndex(res), rec);  // the charge goes with the pages (DomT2Move: before the TCB's word is cleared)
  gResBytes[ResIndex(res)] = bytes;
#else
  (void)rec, (void)bytes;
#endif
  --gResLive;
  Unlock(lf);
}

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
void TrimFree(uint64_t pa, bool top);
/* A take's flush wait (a move's unmapped excess; a drained top's clears, under the tag that covers them): this CPU
   gated (interrupts masked for it, as TakeTrimmed's), the CPUs not flushed since g woken (TlbLaggards), then a spin,
   interrupts on, until every CPU has flushed since g. A unit-end stop pending on this CPU ends it (false), as
   TrimPages' stop test does; the caller's abort then loses the claim and acks (UnitStopClaim). The caller holds no
   lock; a unit thread's take is in a routine, so it is not switched out in the spin (a self-test's may be, which
   only lengthens its wait). Cost: TlbLaggards' walk of gCpuCount words and a wake per CPU not flushed; per pass
   gCpuCount loads; the passes bounded by one wake's delivery plus the longest masked stretch (x64.h). */
bool FlushWait(uint64_t g) {
  const uint64_t f = IrqSaveCli();
  TlbGateSelf();
  IrqRestore(f);
  Xadd64(&gResMoveWaits, 1);
  const uint32_t lag = TlbLaggards(g);
  KRAKEN_STACKB_UNFLUSHED(lag)
  while (!TlbAllFlushedSince(g)) {
#if !(defined(KRAKEN_STACKB_NEG) && KRAKEN_STACKB_NEG == 8)
    if ((readgsqword(offsetof(Cpu, stop_pending)) & kStopUnit) != 0) {
      Xadd64(&gResMoveWaitsStopped, 1);
      KRAKEN_STACKB_MOVER_STOPPED
      return false;
    }
#endif
    cpu_relax();
  }
  KRAKEN_STACKB_WAIT_FLUSHED
  return true;
}

/* Under the lock (released here): a drained top (kResDrained; its pages freed and its record refunded by a drain)
   taken with no pages and nothing to move, after a flush wait under gResTrimTag, which covers the drain's clears (tags
   only grow); then charged c, as fresh. */
uint32_t TakeDrained(uint64_t lf, uint64_t r, uint64_t i, uint64_t home, uint64_t c, uint64_t* res, uint64_t* rec) {
  ResSetWord(i, 0);
  const uint64_t t = gResTrimTag;
  PopTop();
  ++gResDrainedTakes;
  Unlock(lf);
#if !(defined(KRAKEN_STACKB_NEG) && KRAKEN_STACKB_NEG == 5)
#if defined(KRAKEN_STACKB_HOLD) && KRAKEN_STACKB_HOLD
  OrdStore64(&gStackTestDrainedWaiter, reinterpret_cast<uint64_t>(CurrentTcb()));  // X-drain's hold: this take's wait
#endif
  if (!FlushWait(t)) {
    *res = r;  // a unit-end stop: live, its word 0, nothing charged
    return kDomAdmitShortBudget;
  }
#endif
#if defined(KRAKEN_STACKB_TEST) && KRAKEN_STACKB_TEST
  if (!TlbAllFlushedSince(t)) PANIC("stack: a drained top used before its flush");
#endif
  const uint32_t why = DomT2TakeCharge(c, 0, home, rec);
  if (why != kDomAdmitOk) {
    GiveBackReservation(r, 0, 0);
    *rec = 0;
    return why;
  }
  *res = r;
  return kDomAdmitOk;
}

/* Under the lock (released here): the move of a free reservation whose word names another record F (word, unclaimed,
   w bytes charged to F) to a thread of HOME home, which asked for c. Popped, its word claimed, this CPU's moving slot
   naming F (a second mover on one CPU PANICs). Unlocked: HOME charged max(c, w), by a trial of w when w > c
   (DomT2TryCharge: no brake, no drain; not admitted, c through DomGrowCharge, the take's own charge, and the excess
   [top - w, top - c) unmapped: the u path); by c when w <= c. Refused: back on the ring with its word, the slot
   cleared. Admitted: F refunded w (the refund, then the word's clear: DomResRefund's order), then the word, its
   bytes and the slot cleared; on the u path the excess unmapped, retired and flushed (FlushWait). *reused: w on a
   plain move, c on the u path, so that the thread's charge max(c, *reused) (DomT2Charged) is what was charged. */
uint32_t TakeMove(uint64_t lf, uint64_t r, uint64_t i, uint64_t word, uint64_t w, uint64_t home, uint64_t c,
                  uint64_t* res, uint64_t* reused, uint64_t* rec) {
  KRAKEN_STACKB_MOVE_T0
  const uint64_t f = word & kDomRecordAddrMask;
  if ((word & kResClaimed) != 0) ++gResMovedClaimed;
  KRAKEN_STACKB_MOVE_WORD(i, f | kResClaimed)
  PopTop();
  const uint32_t cpu = ThisCpuIndex();
  if (gResMovingRec[cpu] != 0) PANIC("stack: a move already in flight on this CPU");
  gResMovingRec[cpu] = f;
  ++gResMovingN;
  KRAKEN_STACKB_MOVE_POPPED(r)
  Unlock(lf);
  KRAKEN_STACKB_MOVE_HOLD
  bool u = false;
  uint32_t why;
  if (w > c) {
    why = DomT2TryCharge(home, w, rec);
    if (why == kDomAdmitShortBudget) {
      Xadd64(&gResTrialRefusals, 1);
      why = DomGrowCharge(c, rec);
      u = why == kDomAdmitOk;
    }
  } else {
    why = DomGrowCharge(c, rec);
  }
  if (why != kDomAdmitOk) {
    *rec = 0;
    const uint64_t lb = Lock();
    if (gResTail - gResHead >= gResMade) PANIC("GiveBackReservation: more than were made");
    gResFree[Ring(gResTail++)] = r;
    KRAKEN_STACKB_MOVE_UNWORD(i)
    ResSetWord(i, word);
    --gResLive;
    gResMovingRec[cpu] = 0;
    --gResMovingN;
    Unlock(lb);
    return why;
  }
  DomResRefund(f, w, &gResRec[i]);
  const uint64_t ld = Lock();
  KRAKEN_STACKB_MOVE_UNWORD(i)
  ResSetWord(i, 0);
  gResBytes[i] = 0;
  gResMovingRec[cpu] = 0;
  --gResMovingN;
  ++gResMoves;
  gResMovedBytes += w;
  KRAKEN_STACKB_MOVE_KIND(u, c, w)
  Unlock(ld);
  *res = r;
  *reused = u ? c : w;
  if (u) {
    const uint64_t top = r + kReservationBytes;
    uint64_t n = 0;
    // w <= kReservationBytes - kPage (a reservation's committed bytes), so top - w > r: the guard page is never walked.
    for (uint64_t va = top - c - kPage; va >= top - w; va -= kPage) {
      if (!IsMapped4k(va)) continue;
      TrimFree(Unmap4kPage(va), false);
      Xadd64(&SSt()->held_pages, 0 - uint64_t{1});
      ++n;
    }
    Xadd64(&gResMoveUnmapped, n);
    if (!FlushWait(TlbRetire())) return kDomAdmitShortBudget;  // a unit-end stop: moved, c charged to HOME
  }
  KRAKEN_STACKB_MOVE_T1
  return kDomAdmitOk;
}

/* The tier-2 take of a thread of HOME home, charged c (GrowOnKernelStack's; StackTestTake's), by the newest free
   reservation's word (not the trimmer's entry):
   - home's own (or, with no HOME, 0): reused, charged max(0, c - w) (DomT2TakeCharge);
   - another record's, unclaimed: moved (TakeMove);
   - kResDrained: taken after its flush wait, charged c (TakeDrained);
   - else (0 with a HOME, claimed): left for the trimmer; a trimmed reservation or fresh addresses, charged c.
   kDomAdmitOk: *res the reservation (0: the window full or a table page refused, *cause why, nothing charged),
   *reused the bytes of pages it holds charged beyond c's, *rec the charge's record. Else the refusal: *res 0 and the
   entry as it was; or a unit-end stop in a flush wait: *res the reservation, left live for the caller's abort (moved:
   *rec charged c, *reused c; a drained top: nothing charged). The hint before the lock and the second section after a
   rehint are TakeReservation's (TakeHint, TakeOther). Cost per take: home's, trimmed or fresh, as TakeReservation's
   (one section, two after a rehint); a move, two sections of O(1) masked work, its charges and refund outside the lock;
   the u path and a drained top add a flush wait. */
uint32_t TakeCharged(uint64_t home, uint64_t c, uint64_t* res, uint64_t* reused, uint64_t* rec,
                     uint64_t* cause = nullptr) {
  *res = *reused = *rec = 0;
  TakeHint();
  uint64_t lf = Lock(), r = TopFree(), i = r != 0 ? ResIndex(r) : 0;
  uint64_t word = r != 0 ? gResRec[i] : 0, w = r != 0 ? gResBytes[i] : 0, f = word & kDomRecordAddrMask;
  for (bool again = true; again; again = false) {  // a second section only after a rehint (TakeOther)
    if (r != 0 && (word == home || (home != 0 && word == kResDrained) ||
                   (home != 0 && f != 0 && f != home && (word & KRAKEN_STACKB_MOVE_REFUSES) == 0 && KRAKEN_STACKB_MOVES))) {
      break;  // the top is taken below: reused, a drained top, or moved
    }
    bool rehint = false;
    const uint64_t t = TakeOther(again, &rehint, cause);
    if (rehint) {
      Unlock(lf);
      GateRaise();
      lf = Lock();
      r = TopFree();
      i = r != 0 ? ResIndex(r) : 0;
      word = r != 0 ? gResRec[i] : 0;
      w = r != 0 ? gResBytes[i] : 0;
      f = word & kDomRecordAddrMask;
      continue;  // the loop's condition ends it: the second section is the code below, with again false
    }
    Unlock(lf);
    if (t == 0) return kDomAdmitOk;
    const uint32_t why = DomT2TakeCharge(c, 0, home, rec);
    if (why != kDomAdmitOk) {
      GiveBackReservation(t, 0, 0);
      *rec = 0;
      return why;
    }
    *res = t;
    return kDomAdmitOk;
  }
  if (r != 0 && word == home) {
    ResSetWord(i, 0);
    gResBytes[i] = 0;
    if (home != 0) ++gResReuses;
    PopTop();
    Unlock(lf);
    const uint32_t why = DomT2TakeCharge(c, w, home, rec);
    if (why != kDomAdmitOk) {
      GiveBackReservation(r, w != 0 ? home : 0, w);  // with the charge it came with
      *rec = 0;
      return why;
    }
    *res = r;
    *reused = w;
    return kDomAdmitOk;
  }
  if (r != 0 && home != 0 && word == kResDrained) return TakeDrained(lf, r, i, home, c, res, rec);
  if (r != 0 && home != 0 && f != 0 && f != home && (word & KRAKEN_STACKB_MOVE_REFUSES) == 0 && KRAKEN_STACKB_MOVES) {
    return TakeMove(lf, r, i, word, w, home, c, res, reused, rec);
  }
  bool rehint = false;
  const uint64_t t = TakeOther(false, &rehint, cause);
  Unlock(lf);
  if (t == 0) return kDomAdmitOk;
  const uint32_t why = DomT2TakeCharge(c, 0, home, rec);
  if (why != kDomAdmitOk) {
    GiveBackReservation(t, 0, 0);
    *rec = 0;
    return why;
  }
  *res = t;
  return kDomAdmitOk;
}
#endif

}  // namespace

extern "C" KRAKEN_SCC_ABI void GrowOnKernelStack(uint64_t fp, uint64_t need, uint64_t* out,
                                                 uint64_t ret) {
  uint64_t t0 = rdtsc();
  SccTcb* tcb = CurrentTcb();
  SccThreadStack* ts = ThreadStackOf(tcb);
  const SccGcDesc* desc = gRawUnitCode.desc;
  // 1-2
  uint64_t base = tcb->stack_base, top = tcb->stack_top;
  uint64_t size = top - base;
  if (fp < base || fp > top - 16 || fp % 8 != 0) UnitFault(kSccRtGrow, ret, "fp is not on the thread's stack");
  out[0] = out[1] = out[2] = 0;
  if (ts->reserve_lo != 0) {
    // Tier 2: commit, never move; (0, 0, 0) tells morestack nothing moved.
    uint64_t want = (top - fp) + need + kRawStackMargin;
    if (want > kSccStackCapBytes) { RecordAbortCause(kCauseStackCap); UnitAbort(kAbortStack, ret); }
    uint64_t why = 0;
    KRAKEN_DOM_T2_GROW(tcb, ts, top, want, ret) if (!Tier2Commit(tcb, ts, top, want, &why)) KRAKEN_DOM_T2_UNDO(tcb) RecordAbortCause(why), UnitAbort(kAbortStack, ret);  // all or none: nothing changed
    return;
  }
  // A move rewrites the frames by the unit's stack map; a commit reads none.
  if (desc == nullptr || desc->stackmap == 0) {
    UnitFault(kSccRtGrow, ret, "the unit has no stack map (scc_stackmap)");
  }
  uint64_t want = (top - fp) + need + kSccTcbHeadroom + kSccGrowSlack;
  // 3
  uint64_t ns = size << 1;
  while (ns < want) ns <<= 1;
  // 4
  if (ns > kSccStackCapBytes) { RecordAbortCause(kCauseStackCap); UnitAbort(kAbortStack, ret); }
  // 5
  bool tier2 = ns >= kStackTier2Bytes;
  uint64_t nb;
  uint64_t why = 0;
  if (!tier2) {
    KRAKEN_DOM_GROW_CHARGE(ns, ret) nb = StackPoolTake(ns, &why);
    KRAKEN_DOM_SEG_TAKEN(nb, ns) if (nb == 0) { RecordAbortCause(why); UnitAbort(kAbortStack, ret); }  // as scc's exhausted pool
  } else {
    // The reservation, its top committed first (all or none, before
    // the thread's state changes): c = max(the live stack + need + margin,
    // twice the old size), whole pages, so the copy (step 7) never faults.
    ns = kSccStackCapBytes;
    uint64_t live = (top - fp) + need + kRawStackMargin;
    uint64_t c = PageUp(live) > 2 * size ? PageUp(live) : 2 * size;
    if (c > ns) c = ns;
    // The window full or a page of its tables refused (why): the unit's end, not the kernel's.
    uint64_t reused = 0, res = 0;
    why = 0;
    KRAKEN_DOM_T2_TAKE(tcb, c, res, reused, why, ret) if (res == 0) {
      RecordAbortCause(why);
      UnitAbort(kAbortStack, ret);
    }
    nb = res + kPage;  // above the guard page
    ts->committed_lo = nb + ns;
    uint64_t limit = tcb->stack_limit;
    if (!Commit(tcb, ts, nb + ns - c, true, &why)) {
      ts->committed_lo = 0;
      tcb->stack_limit = limit;
      KRAKEN_DOM_T2_GIVE_BACK(tcb, res, c)  // DOMAINS: with the charge, as a release (the pages it kept stay charged)
      RecordAbortCause(why);
      UnitAbort(kAbortStack, ret);
    }
    tcb->stack_limit = limit;  // the old range's, until the switch point
    ts->reserve_lo = res;
    ts->reserve_hi = res + kReservationBytes;
  }
  // 6
  uint64_t ntop = nb + ns;
  uint64_t delta = ntop - top;  // mod 2^64, as growF's sub
  ts->move = {kStackMoveCopying, base, top, nb, ntop, delta};
  // 7
  for (uint64_t src = fp; src < top; src += 8) Store(src + delta, Load(src));
  // 8-11
  const uint64_t* tab = reinterpret_cast<const uint64_t*>(RelWord(&desc->stackmap));
  uint64_t text_start = RelWord(&desc->text_start);
  uint64_t n = tab[0];
  const StackMapEntry* entries = reinterpret_cast<const StackMapEntry*>(tab + 1);
  const uint64_t* offs = tab + 1 + 4 * n;
  // Every word the walk uses is checked as it is loaded, and the value checked is the value used:
  // the unit's other threads share its address space and may write this stack meanwhile, so no
  // check may stand for a later load. Each refusal is a UnitFault, which does not return; a
  // returning fault must release the new range first.
  uint64_t frames = 0, rewritten = 0;
  for (uint64_t p = fp;;) {
    uint64_t s = Load(p);
    if (s < base || s >= top) break;
    if (s <= p || s % 8 != 0 || s > top - 16) {
      UnitFault(kSccRtGrow, ret, "the frame chain does not rise inside the stack");
    }
    Store(p + delta, s + delta);
    ++frames;
    uint64_t ra = Load(p + 8) - text_start;
    uint64_t lo = 0, hi = n;
    const StackMapEntry* e = nullptr;
    while (lo < hi) {
      uint64_t mid = (lo + hi) >> 1;
      if (entries[mid].ret == ra) {
        e = &entries[mid];
        break;
      }
      if (entries[mid].ret < ra) {
        lo = mid + 1;
      } else {
        hi = mid;
      }
    }
    if (e == nullptr) UnitFault(kSccRtGrow, ret, "a frame's return point has no stack map entry");
    for (uint64_t i = 0; i < e->n_stack; ++i) {
      uint64_t addr = s + offs[e->first + i];  // offsets are signed: mod 2^64
      if (addr < fp || addr >= top || addr % 8 != 0) {
        UnitFault(kSccRtGrow, ret, "a stack map slot is outside the stack");
      }
      uint64_t v = Load(addr);
      if (v >= base && v < top) {
        Store(addr + delta, v + delta);
        ++rewritten;
      }
    }
    p = s;
  }
  // 12: the switch point.
  tcb->stack_base = nb;
  tcb->stack_top = ntop;
  tcb->stack_limit = tier2 ? ts->committed_lo + kRawStackMargin : nb + kSccTcbHeadroom;
  ts->move.state = kStackMoveNone;
  ++ts->moves;
  Xadd64(&SSt()->moves, 1);
  if (tier2) Xadd64(&SSt()->tier2_moves, 1);
  out[0] = delta;
  out[1] = base;
  out[2] = size;
  uint64_t cycles = rdtsc() - t0;
  if (tier2) ++ts->tier2_moves;
  if (top - fp > ts->max_live) ts->max_live = top - fp;
  if (frames > ts->max_frames) ts->max_frames = frames;
  if (cycles > ts->max_cycles) ts->max_cycles = cycles;
  (void)rewritten;  // printed only with GROW_REPORT
#if KRAKEN_GROW_REPORT
  DisplayString(tier2 ? "stack grow (tier 2): " : "stack grow: ");
  DisplayUint64(size);
  DisplayString(" -> ");
  DisplayUint64(ns);
  DisplayString(" bytes, live ");
  DisplayUint64(top - fp);
  DisplayString(", frames ");
  DisplayUint64(frames);
  DisplayString(", slots ");
  DisplayUint64(rewritten);
  DisplayString(", tsc ");
  DisplayUint64(cycles);
  if (gTicksPerUsec != 0) {
    DisplayString(", us ");
    DisplayUint64(cycles / gTicksPerUsec);
  }
  DisplayString("\n");
#endif
}

bool ReleaseThreadStack(SccTcb* t) {
  SccThreadStack* ts = ThreadStackOf(t);
  if (ts->reserve_lo != 0) {
    uint64_t pages = (ts->reserve_hi - ts->committed_lo) / kPage;
    StackResKeep(ts->committed_lo, ts->reserve_hi);
    Xadd64(&SSt()->res_pages, 0 - pages);
    KRAKEN_DOM_T2_GIVE_BACK(t, ts->reserve_lo, ts->reserve_hi - ts->committed_lo)  // DOMAINS: the charge moves to the word
    ts->reserve_lo = ts->reserve_hi = ts->committed_lo = 0;
  } else if (!StackPoolRelease(t->stack_base, t->stack_top - t->stack_base)) {
    return false;
  }
  t->stack_base = t->stack_top = t->stack_limit = 0;
  return true;
}

const char* StackFaultWhere(uint64_t cr2) {
  const bool pool = gPoolBase != 0 && cr2 >= gPoolBase && cr2 - gPoolBase < gPoolBytes;
  if (!pool && cr2 - gStackWindowBase >= gStackWindowBytes) return nullptr;  // offset form: the window ends at 2^64
  // Whether the page is there is read from the page tables, not from the
  // kernel's records, which a broken commit would have wrong.
  bool mapped = IsMapped4k(cr2 & ~(kPage - 1));
  if (pool) {
    return mapped ? "in the stack pool, on a committed page" : "in the stack pool, on a page not committed";
  }
  // The FS base is read only when it is a TCB AllocSlot handed out
  // (IsSlotTcb: every such slot is mapped with its stack state, and slots
  // are never freed), so a fault with a stale or foreign FS base (a
  // self-test's own TCB, or a value unit code left there) does not fault
  // again in this printer; any other value says only "not the running
  // thread's stack".
  uint64_t fs = rdmsr(kFsBaseMSR);
  if (IsSlotTcb(fs)) {
    SccThreadStack* ts = ThreadStackOf(reinterpret_cast<SccTcb*>(fs));
    if (ts->reserve_lo != 0 && cr2 >= ts->reserve_lo && cr2 < ts->reserve_hi) {
      if (cr2 < ts->reserve_lo + kPage) return "on the guard page of the thread's stack reservation";
      return mapped ? "on a committed page of the thread's stack reservation"
                    : "on a page of the thread's stack reservation that is not committed";
    }
  }
  return "in the stack window, not the running thread's stack";
}

StackCounts StackGetCounts() {
  StackCounts c = {};
  const uint64_t lf = Lock();
  c.live_ranges = gLiveRanges;
  for (unsigned k = 0; k < kStackTier1Classes; ++k) {
    c.free_ranges += gFreeCount[k];
    c.pool_free_bytes += gFreeCount[k] * (kSccStackBytes << k);
  }
  // The per-CPU caches, summed: free (cached) ranges and their bytes, each CPU's takes less
  // releases per class, and the most bytes one CPU's caches hold.
  for (uint32_t i = 0; i < kMaxCpus; ++i) {
    uint64_t bytes = 0;
    for (unsigned k = 0; k < kStackTier1Classes; ++k) {
      const uint64_t n = OrdLoad64(&gStackCache[i][k].n);
      c.cached_ranges += n;
      bytes += n * (kSccStackBytes << k);
      c.live_ranges += OrdLoad64(&gStackCache[i][k].live);
    }
    c.pool_free_bytes += bytes;
    if (bytes > c.cached_bytes_cpu_max) c.cached_bytes_cpu_max = bytes;
  }
  c.free_ranges += c.cached_ranges;
  c.lock_entries = StatSum(gLockStat, &LockStat::entries);
  c.lock_contended = StatSum(gLockStat, &LockStat::contended);
  c.lock_spin_ticks = StatSum(gLockStat, &LockStat::spin_ticks);
  for (uint32_t i = 0; i < kStatCpus; ++i) {
    const uint64_t m = StatLoad(&gLockStat[i].spin_max);
    if (m > c.lock_spin_max) c.lock_spin_max = m;
  }
  c.pool_cursor = gPoolCursor;
  c.pool_committed = gPoolCommitted;
  c.reservations_live = gResLive;
  c.reservations_made = gResMade;
#if KRAKEN_THREAD_SELFTEST == 4
  c.reservations_free = gResTail - gResHead; c.exits_released = gStackExitsReleased;
#endif
#if KRAKEN_THREAD_SELFTEST != 0
  c.lock_thread_stack_if = OrdLoad64(&gPoolLockThreadStackIf);
#endif
  Unlock(lf);
  c.reservation_pages = SSum(&StackStat::res_pages); StackHeldCounts(&c);
  c.moves = SSum(&StackStat::moves);
  c.tier2_moves = SSum(&StackStat::tier2_moves);
  c.commits = SSum(&StackStat::commits);
  c.commit_pages = SSum(&StackStat::commit_pages);
  return c;
}

#if KRAKEN_THREAD_SELFTEST == 4 || KRAKEN_TLB_SELFTEST == 1
bool StackPageMapped(uint64_t va) { return IsMapped4k(va); }

uint64_t StackSelfTestTier2(SccTcb* t) {
  SccThreadStack* ts = ThreadStackOf(t);
  if (ts->reserve_lo != 0 || !StackPoolRelease(t->stack_base, t->stack_top - t->stack_base)) {
    PANIC("StackSelfTestTier2: not a fresh thread");
  }
  uint64_t res = TakeReservation();
  ts->reserve_lo = res;
  ts->reserve_hi = res + kReservationBytes;
  ts->committed_lo = ts->reserve_hi;
  if (!Commit(t, ts, ts->reserve_hi - 2 * kSccStackBytes)) PANIC("StackSelfTestTier2: no pages");
  t->stack_base = res + kPage;
  t->stack_top = ts->reserve_hi;
  return t->stack_top;
}
#endif

void StackTlbSelfTestReport(); void StackReport() {  // the first: rule L's test line (end)
  StackTlbSelfTestReport(); StackCounts n = StackGetCounts();
#if defined(KRAKEN_MSTEST) && KRAKEN_MSTEST
  SccGcMsTestReport();  // MSTEST (build.sh): test (c)'s walks, before the moves line
#endif
  if (n.moves != 0 || n.commits != 0) {
    DisplayString("stack: moves ");
    DisplayUint64(n.moves);
    DisplayString(" (tier 2 ");
    DisplayUint64(n.tier2_moves);
    DisplayString("), commits ");
    DisplayUint64(n.commits);
    DisplayString(", pages ");
    DisplayUint64(n.commit_pages);
    DisplayString(", pool committed ");
    DisplayUint64(n.pool_committed);
    DisplayString(", pool free bytes ");
    DisplayUint64(n.pool_free_bytes);
    DisplayString(", cached ranges ");
    DisplayUint64(n.cached_ranges);
    DisplayString(", reservations ");
    DisplayUint64(n.reservations_live);
    DisplayString(" live of ");
    DisplayUint64(n.reservations_made); KRAKEN_STACK_RES_PRINT(n)
    DisplayString("\n");
  }
  if (StackTrims() != 0) {  // rule L's trim (end): the churn's data (trimmed reuses vs reservations made)
    DisplayString("stack: trims ");
    DisplayUint64(StackTrims());
    DisplayString(", pages ");
    DisplayUint64(StackTrimPages());
    DisplayString(", trimmed reuses ");
    DisplayUint64(OrdLoad64(&gResTrimReuses));
    DisplayString(", self-gates ");
    DisplayUint64(OrdLoad64(&gResSelfGates));
    DisplayString(", held ");
    DisplayUint64(n.held_pages);
    DisplayString("\n");
  }
  if (n.cached_ranges != 0) {
    DisplayString("stack pool: cached bytes per CPU max ");
    DisplayUint64(n.cached_bytes_cpu_max);
    DisplayString("\n");
  }
  DisplayString("stack pool lock: entries ");
  DisplayUint64(n.lock_entries);
  DisplayString(", contended ");
  DisplayUint64(n.lock_contended);
  DisplayString(", spin cycles ");
  DisplayUint64(n.lock_spin_ticks);
  DisplayString(", max ");
  DisplayUint64(n.lock_spin_max);
  DisplayString("\n");
  uint64_t zr = ZeroSum(&ZeroStat::ranges);
  if (zr != 0) {
    DisplayString("stack: reused ranges zeroed ");
    DisplayUint64(zr);
    DisplayString(", bytes ");
    DisplayUint64(ZeroSum(&ZeroStat::bytes));
    DisplayString(", tsc ");
    DisplayUint64(ZeroSum(&ZeroStat::ticks));
    DisplayString(", most ");
    DisplayUint64(ZeroMax());
    DisplayString("\n");
  }
  SccTcb* tcb = CurrentTcb();
  if (tcb == nullptr) return;
  SccThreadStack* ts = ThreadStackOf(tcb);
  if (ts->moves == 0 && ts->commits == 0) return;
  DisplayString("stack: this thread: moves ");
  DisplayUint64(ts->moves);
  DisplayString(" (tier 2 ");
  DisplayUint64(ts->tier2_moves);
  DisplayString("), most live ");
  DisplayUint64(ts->max_live);
  DisplayString(" bytes, frames ");
  DisplayUint64(ts->max_frames);
  DisplayString(", slowest move tsc ");
  DisplayUint64(ts->max_cycles);
  if (gTicksPerUsec != 0) {
    DisplayString(", us ");
    DisplayUint64(ts->max_cycles / gTicksPerUsec);
  }
  DisplayString(", commits ");
  DisplayUint64(ts->commits);
  DisplayString(", pages ");
  DisplayUint64(ts->commit_pages);
  if (ts->reserve_lo != 0) {
    DisplayString(", reservation ");
    DisplayUint64(ts->reserve_lo);
    DisplayString(" - ");
    DisplayUint64(ts->reserve_hi);
    DisplayString(", lowest committed ");
    DisplayUint64(ts->committed_lo);
  }
  DisplayString("\n");
}

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
// DOMAINS K4 (dom_alloc_x64.h): the pool's base, for the ranges' charge records.
uint64_t DomStackPoolBase() { return gPoolBase; }
#endif

#if KRAKEN_THREAD_SELFTEST == 4
uint64_t gStackExitsReleased = 0;


bool StackSelfTestRelease(SccTcb* t) {
#if KRAKEN_THREAD_NEG == 11
  bool ok = StackNegOnce() || ReleaseThreadStack(t);
#else
  bool ok = ReleaseThreadStack(t);
#endif
  const uint64_t lf = Lock();
  ++gStackExitsReleased;
  Unlock(lf);
  return ok;
}
#endif

/* No stack-window entry goes from present to not present (stack_x64.h,
   Translations). Held pages: mapped in the window and committed by nothing; they stay taken
   from the page allocator (unit pages, outside the reserve) and charged to no domain. Counted in
   StackStat's held_pages (and reused_pages), with Xadd64 on this CPU's block and read as the sum
   over the blocks (StackMapKeep runs both under the pool's lock, from StackPoolTake, and outside
   it, from a tier-2 thread's commit). */
/* MapUnitRange: [lo, hi) mapped with unit pages, from the top down. A page
   already mapped there is held (a released reservation's, or one a failed commit kept): it is
   zeroed and taken, its translation unchanged. False when the pages missing are not there
   outside the reserve; if another CPU took a page between the check and the take, the pages
   mapped so far stay mapped and are held (never unmapped): the fresh ones become held and the
   held ones taken so far stay held (zeroed, still held), so the counts are as if nothing had
   been taken, and [lo,
   hi)'s mapped pages are still one run ending at hi. */
bool StackMapKeep(uint64_t lo, uint64_t hi) {
  uint64_t missing = 0;
  for (uint64_t va = lo; va < hi; va += kPage) missing += IsMapped4k(va) ? 0 : 1;
  if (missing != 0 ? !UnitTablesTake(lo, hi - lo, missing) : !PagesAvailableForUnit(0)) return false;
  uint64_t mapped = 0, taken = 0;  // pages mapped fresh; held pages zeroed and taken
  for (uint64_t va = hi; va > lo;) {
    va -= kPage;
    if (IsMapped4k(va)) {
#if KRAKEN_THREAD_NEG != 16
      memset(reinterpret_cast<void*>(va), 0, kPage);
#endif
      ++taken;
      continue;
    }
    uint64_t pa = PageAllocForUnit();
#if KRAKEN_THREAD_SELFTEST == 4 || (defined(KRAKEN_STACKB_TEST) && KRAKEN_STACKB_TEST)
    if (va == gMapKeepFailAt && pa != 0) {
      PageFree(pa);
      pa = 0;
    }
#endif
    if (pa == 0) {
      Xadd64(&SSt()->held_pages, mapped);
      return false;
    }
    Map4kPage(va, pa, PageType::kWriteBack);
    ++mapped;
  }
  Xadd64(&SSt()->held_pages, 0 - taken);
  Xadd64(&SSt()->reused_pages, taken);
  return true;
}

/* A released reservation's committed pages [lo, hi): held, still mapped. THREAD_NEG=keep_unmap
   (KRAKEN_THREAD_NEG=17) unmaps them instead and THREAD_NEG=keep_miscount (18) counts one page
   too few: the self-test's kept-reservation check must FAIL. */
void StackResKeep(uint64_t lo, uint64_t hi) {
#if KRAKEN_THREAD_NEG == 17
  for (uint64_t va = lo; va < hi; va += kPage) {
    uint64_t pa = Unmap4kPage(va);
    if (pa != 0) PageFree(pa);
  }
#elif KRAKEN_THREAD_NEG == 18
  Xadd64(&SSt()->held_pages, (hi - lo) / kPage - 1);
#else
  Xadd64(&SSt()->held_pages, (hi - lo) / kPage);
#endif
}

void StackHeldCounts(StackCounts* c) {
  c->held_pages = SSum(&StackStat::held_pages);
  c->reused_pages = SSum(&StackStat::reused_pages);
}

#if KRAKEN_THREAD_SELFTEST == 4
/* The held pages the free reservations have: every mapped page of each (THREAD_SELFTEST=4, at
   the end, with no reservation live). */
uint64_t StackSelfTestHeldScan() {
  const uint64_t lf = Lock();
  uint64_t n = 0;
  for (uint64_t i = gResHead; i < gResTail; ++i) {  // trimmed ones included (they must have none)
    for (uint64_t va = gResFree[Ring(i)] + kPage; va < gResFree[Ring(i)] + kReservationBytes; va += kPage) {
      n += IsMapped4k(va) ? 1 : 0;
    }
  }
  Unlock(lf);
  return n;
}

/* StackMapKeep's undo. (1) On four never-used pages at the bottom of a reservation: a commit
   whose third page cannot be had keeps the two it mapped (held, still mapped, the rest not); the
   commit again takes them back zeroed and maps the rest. (2) On four more pages whose top two are
   held (as a released reservation leaves them): a commit whose third page cannot be had leaves
   the held count as it was, the top two still mapped, the rest not; the commit again succeeds.
   Then all eight pages go back as released ones (held). */
bool StackSelfTestKeepUndo() {
  uint64_t res = TakeReservation();
  uint64_t lo = res + kPage, hi = lo + 4 * kPage;
  bool ok = true;
  for (uint64_t va = lo; va < hi; va += kPage) ok = ok && !IsMapped4k(va);
  uint64_t h0 = SSum(&StackStat::held_pages);
  gMapKeepFailAt = lo + kPage;
  ok = !StackMapKeep(lo, hi) && ok;
  gMapKeepFailAt = 0;
  ok = ok && SSum(&StackStat::held_pages) == h0 + 2 && !IsMapped4k(lo) && !IsMapped4k(lo + kPage) &&
       IsMapped4k(lo + 2 * kPage) && IsMapped4k(lo + 3 * kPage);
  if (ok) {
    Store(lo + 2 * kPage, 0x5a5a5a5a5a5a5a5a);
    Store(lo + 3 * kPage + 8, 0x5a5a5a5a5a5a5a5a);
  }
  ok = StackMapKeep(lo, hi) && ok;
  for (uint64_t va = lo; va < hi; va += kPage) ok = ok && IsMapped4k(va);
  ok = ok && SSum(&StackStat::held_pages) == h0 && Load(lo + 2 * kPage) == 0 && Load(lo + 3 * kPage + 8) == 0;
  uint64_t lo2 = hi, hi2 = lo2 + 4 * kPage;
  ok = StackMapKeep(lo2 + 2 * kPage, hi2) && ok;
  StackResKeep(lo2 + 2 * kPage, hi2);
  uint64_t h1 = SSum(&StackStat::held_pages), r1 = SSum(&StackStat::reused_pages);
  ok = ok && h1 == h0 + 2;
  gMapKeepFailAt = lo2 + kPage;
  ok = !StackMapKeep(lo2, hi2) && ok;
  gMapKeepFailAt = 0;
  ok = ok && SSum(&StackStat::held_pages) == h1 && SSum(&StackStat::reused_pages) == r1 && !IsMapped4k(lo2) &&
       !IsMapped4k(lo2 + kPage) && IsMapped4k(lo2 + 2 * kPage) && IsMapped4k(lo2 + 3 * kPage);
  ok = StackMapKeep(lo2, hi2) && ok;
  ok = ok && SSum(&StackStat::held_pages) == h0 && SSum(&StackStat::reused_pages) == r1 + 2;
  StackResKeep(lo, hi2);
  GiveBackReservation(res);
  return ok && SSum(&StackStat::held_pages) == h0 + 8;
}
#endif

/* Rule L's first user, the tier-2 trim (T = 0, no knob). A released reservation keeps its
   pages mapped (held, StackResKeep); the trimmer, a kernel thread on the boot CPU (the plan's home: the boot CPU,
   since no CPU runs a T-c driver; a T-c bind must move it or refuse that CPU), takes the oldest free reservation
   (gResTrimEnd; gResTrimBusy keeps a take from it meanwhile), and outside the lock unmaps its pages from the top
   down (Unmap4kPage: a NASM leaf clear and the local INVLPG, IF = 0 only inside it), frees each and takes it off
   the held count. Then, in one lock section, TlbRetire's tag becomes gResTrimTag (the clears are all before it,
   each Unmap4kPage call having returned) and the reservation joins the trimmed range. A take reuses a trimmed
   reservation only once gResTrimTag <= the flushed-through word (x64.h, TlbFlushedThrough; raised by walks outside
   the lock, compared in the take's own lock section, TakeReservation), which means TlbAllFlushedSince(gResTrimTag): every
   CPU has reloaded CR3 since the clears or is idle, so no CPU holds a translation of the old pages, and its
   commit maps fresh ones. One tag covers the whole trimmed range: a later trim's retire only delays reuse of the
   earlier ones (the tags only grow); a drain (DrainOne) sets the tag the same way. A reservation with no page
   mapped is not retired. Every release that adds one asks for a pass (StackTrimKick); nobody waits for it.
   DOMAINS: a released reservation's word keeps its thread's charge until the trim frees its pages and refunds
   it (TrimOne, after the frames go back), and a stack charge refused for a short budget drains that record's
   own free entries first (StackDrainRec). */
SccTcb* KernelSpawnDetached(const void* entry, uint64_t arg);  // thread_x64.cc
extern "C" KRAKEN_SCC_ABI void ThreadUnparkTcb(SccTcb* t);     // smp_ord_x64.asm
extern "C" KRAKEN_SCC_ABI uint64_t TlbRetire();               // ord_x64.asm (ord_cpu_x64.h)
extern "C" KRAKEN_SCC_ABI void TlbGateSelf();                  // ord_x64.asm (ord_cpu_x64.h)
void TrimPark() {  // park through its slot entry (gKabi), which saves what the resume loads
  reinterpret_cast<KRAKEN_SCC_ABI void (*)()>(const_cast<void*>(gKabi.routine[kSccRtPark]))();
}
namespace {
SccTcb* gTrimmer = nullptr;           // set once, before the unit's threads run
uint64_t gTrimPending = 0;            // 1 once a release asked for a pass (Xchg64); 0 at a pass's start
struct alignas(64) TrimStat { uint64_t trims, pages; }; TrimStat gTrimStat[kMaxCpus];  // reservations trimmed, their pages: per CPU (stat_x64.h; Xadd64 on the trimming CPU's block), summed

/* Under the lock: the oldest trimmed reservation if every CPU flushed since its batch's tag (rule L, end), else 0.
   Taking from the newer batch means the older one is flushed too (tags only grow): the two merge. This CPU gates
   first (TlbGateSelf, IF = 0): it runs a thread, so it is neither idle nor at a dispatch, and it may hold old
   translations of a trimmed range from a thread that ran there before (the trim's INVLPG is the trimmer's CPU's
   only); after the gate it holds none, and it is never what holds a reuse back. Precondition of every gate: the
   stack window's leaves never set G (Map4kPage, x64_mmu.cc:923), since MOV to CR3 keeps global entries. */
uint64_t TakeTrimmed() {
  if (gResHead < gResTrimEnd) { TlbGateSelf(); ++gResSelfGates; }  // this CPU first (above)
  const uint64_t w = TlbFlushedThrough();  // under the lock: a load (x64.h); the walks are GateRaise's, outside it
  if (gResHead < gResPrevMark && (KRAKEN_TLB_NEG_no_check || gResPrevTag <= w)) return gResFree[Ring(gResHead++)];
  if (gResHead == gResTrimEnd || !(KRAKEN_TLB_NEG_no_check || gResTrimTag <= w)) return 0;
  gResPrevMark = gResTrimEnd;
  gResPrevTag = gResTrimTag;
  return gResFree[Ring(gResHead++)];
}

/* Outside the lock, plain loads (a hint): the governing tag (the older batch's while it lasts, else the newer
   one's) of a trimmed reservation that waits, if it is above the flushed-through word; else 0. */
uint64_t TrimmedWaitingUncovered() {
  const uint64_t head = OrdLoad64(&gResHead);
  if (head >= OrdLoad64(&gResTrimEnd)) return 0;
  const uint64_t tag = head < OrdLoad64(&gResPrevMark) ? OrdLoad64(&gResPrevTag) : OrdLoad64(&gResTrimTag);
  return tag > TlbFlushedThrough() ? tag : 0;
}
/* Outside the lock: this CPU gates (interrupts masked, as under the lock), so it is not what holds the word
   back; with wake, a take's hint's uncovered tag, the first caller for that tag wakes the CPUs not flushed for
   it (TlbLaggards); then it raises the word (TlbFlushedRaise, a walk). Cost: the gate and the walk; with wake,
   one load of gResWokeTag, and once per tag (the exchange's winner; a racing older tag only repeats a round)
   TlbLaggards' walk of gCpuCount words and a wake per CPU not flushed. TLB_NEG=no_take_wake: no wake. */
void GateRaise(uint64_t wake) {
  const uint64_t f = IrqSaveCli();
  TlbGateSelf();
  IrqRestore(f);
  if (!KRAKEN_TLB_NEG_no_take_wake && wake > OrdLoad64(&gResWokeTag) && Xchg64(&gResWokeTag, wake) < wake) {
    TlbLaggards(wake);
  }
  TlbFlushedRaise();
}

// The oldest free reservation trimmed; false when there is none.
uint64_t gTlbKeepPa = 0, gTlbKeptPa = 0;  // TLB_SELFTEST=2's probe: keep the top page's frame out of the allocator
void TrimFree(uint64_t pa, bool top) {
  if (KRAKEN_TLB_SELFTEST == 2 && top && gTlbKeepPa != 0) {
    gTlbKeptPa = pa;
    return;
  }
  PageFree(pa);
}

/* Reservation r's pages unmapped and freed, from the top down: with span (DOMAINS, a charge word's bytes) every mapped
   page of [top - span, top), unmapped ones skipped (a drain stopped at a unit-end stop leaves an unmapped top over a
   mapped run, StackDrainRec); without, while mapped (rule L). The guard page r is never walked. With stop_test,
   a unit-end stop pending on the CPU it runs on at that page, read after the page, stops it (*stopped). The
   pages unmapped. */
uint64_t TrimPages(uint64_t r, uint64_t span, bool stop_test, bool* stopped) {
  const uint64_t top = r + kReservationBytes - kPage, lo = span != 0 && span < kReservationBytes - kPage ? top + kPage - span : r + kPage;
  uint64_t n = 0;
  for (uint64_t va = top; va > r && va >= lo; va -= kPage) {
    if (!IsMapped4k(va)) {
      if (span == 0) break;
      continue;
    }
    if (KRAKEN_TLB_NEG_trim_partial && !IsMapped4k(va - kPage)) break;  // the NEG: the lowest mapped page stays
    KRAKEN_STACKB_PAGE_T0
    TrimFree(Unmap4kPage(va), va == top);
    Xadd64(&SSt()->held_pages, KRAKEN_TLB_NEG_trim_count ? 0 : 0 - uint64_t{1});  // TLB_NEG (build.sh)
    ++n;
    KRAKEN_STACKB_PAGE_T1
    if (stop_test && ((readgsqword(offsetof(Cpu, stop_pending)) & kStopUnit) != 0 KRAKEN_STACKB_STOP_AT(n))) {
      *stopped = true;
      break;
    }
  }
  return n;
}

#if defined(KRAKEN_STACKB_TEST) && KRAKEN_STACKB_TEST
uint64_t gStackTrimHold = 0;  // STACKB_TEST: the rows hold the trimmer off while they read the words
#endif
bool TrimOne() {
  uint64_t lf = Lock();
  if (gResTail == gResTrimEnd || gResTrimBusy != 0 KRAKEN_STACKB_TRIM_HELD) {  // busy: another pass has it (the test report's drain)
    Unlock(lf);
    return false;
  }
  const uint64_t r = gResFree[Ring(gResTrimEnd)];
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  // The entry's charge word (StackDrainRec): claimed by a drain or a free, it waits for them (their end kicks);
  // else claimed here, so that a record's free waits for this trim too.
  const uint64_t i = ResIndex(r), word = gResRec[i], bytes = gResBytes[i];
  if ((word & kResClaimed) != 0) {
    Unlock(lf);
    return false;
  }
  const uint64_t rec = word & kDomRecordAddrMask;
  if (rec != 0) ResSetWord(i, word | kResClaimed);
#else
  const uint64_t rec = 0, bytes = 0;
#endif
  gResTrimBusy = 1;
  Unlock(lf);
  bool stopped = false;
  const uint64_t n = TrimPages(r, rec != 0 ? bytes : 0, false, &stopped);
  KRAKEN_DOM_RES_REFUND(r, rec, bytes)  // DOMAINS: the record's charge back once its frames are free, before the word's clear
  TlbFlushedRaise();  // the walk outside the lock; under it a load and a compare
  lf = Lock();
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  ResSetWord(i, 0);
  gResBytes[i] = 0;
#endif
  if (n != 0 && (gResPrevMark == gResHead || gResPrevTag <= TlbFlushedThrough())) {  // two batches (rule L, above)
    gResPrevMark = gResTrimEnd; gResPrevTag = gResTrimTag;
  }
  if (n != 0) gResTrimTag = TlbRetire();
  ++gResTrimEnd;
  gResTrimBusy = 0;
  Unlock(lf);
  Xadd64(&gTrimStat[StatCpu()].trims, n != 0 ? 1 : 0);
  Xadd64(&gTrimStat[StatCpu()].pages, n);
  return true;
}

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
/* One free entry of name's, unclaimed, claimed (under the lock): its index, its base in *r and bytes in *bytes;
   gResCap if none. The record's list (ResSetWord) holds its unclaimed entries first, all on the free ring (a word
   names a record only there, or claimed by a move in flight), so the head is the one to claim, and a claimed head
   means none is left unclaimed (*busy, with busy). Cost: O(1), a few loads and ResSetWord's stores. */
uint64_t ClaimRec(uint64_t name, uint64_t* r, uint64_t* bytes, bool* busy) {
#if defined(KRAKEN_STACKB_NEG) && KRAKEN_STACKB_NEG == 9  // STACKB_NEG=ring_scan (a test build): the free range walked
  for (uint64_t k = gResTrimEnd; k < gResTail; ++k) {
    const uint64_t res = gResFree[Ring(k)], i = ResIndex(res), w = gResRec[i];
    KRAKEN_STACKB_CLAIM_VISIT
    if ((w & kDomRecordAddrMask) != name || w == kResDrained) continue;
    if ((w & kResClaimed) != 0) {
      if (busy != nullptr) *busy = true;
      continue;
    }
    ResSetWord(i, w | kResClaimed);
    *r = res;
    *bytes = gResBytes[i];
    return i;
  }
  const uint64_t hd = ResHead(name);  // nothing unclaimed there: busy as the record's list says (its head claimed)
  if (busy != nullptr && hd != 0 && (gResRec[hd - 1] & kResClaimed) != 0) *busy = true;
  return gResCap;
#endif
  const uint64_t h = ResHead(name);
  if (h == 0) return gResCap;
  KRAKEN_STACKB_CLAIM_VISIT
  const uint64_t i = h - 1, w = gResRec[i];
  if ((w & kResClaimed) != 0) {
    if (busy != nullptr) *busy = true;
    return gResCap;
  }
  ResSetWord(i, w | kResClaimed);
  *r = gStackWindowBase + i * kReservationBytes;
  *bytes = gResBytes[i];
  return i;
}

/* A claimed entry of name's drained: its pages freed, then the record refunded, then (under the lock) the word
   kResDrained and a retire after the clears; its pages stay unmapped until TrimOne joins it to the trimmed range,
   whose gate (gResTrimTag, which only grows) then covers these clears. False if a unit-end stop came first (the
   word back to name, unclaimed: the entry keeps its charge and its mapped pages). */
bool DrainOne(uint64_t i, uint64_t r, uint64_t name, uint64_t bytes, bool stop_test) {
  bool stopped = false;
  const uint64_t n = TrimPages(r, bytes != 0 ? bytes : kReservationBytes - kPage, stop_test, &stopped);
  if (stopped) {
    const uint64_t lf = Lock();
    ResSetWord(i, name);
    if (!(KRAKEN_STACKB_HOOK_STOP)) {
      ++gResDrainsStopped;
      gResStoppedRec = name;  // the word as the stop kept it (the stack line; a later free may drain the entry)
      gResStoppedBytes = bytes;
    }
    Unlock(lf);
    return false;
  }
  KRAKEN_DOM_RES_REFUND(r, name, bytes)
  const uint64_t lf = Lock();
  ResSetWord(i, kResDrained);
  gResBytes[i] = 0;
  if (n != 0) gResTrimTag = TlbRetire();
  ++gResDrains;
  gResDrainPages += n;
  Unlock(lf);
  return true;
}
#endif

[[noreturn]] KRAKEN_SCC_ABI void StackTrimmerMain(uint64_t) {
  for (;;) {
    OrdStore64(&gTrimPending, 0);
    while (TrimOne()) {
    }
    TrimPark();
  }
}
}  // namespace

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
uint64_t StackDrainRec(uint64_t name, bool stop_test) {
  uint64_t drained = 0;
#if !(defined(KRAKEN_STACKB_NEG) && KRAKEN_STACKB_NEG == 2)  // STACKB_NEG=no_drain (a test build): no drain
  for (;;) {
    uint64_t r = 0, bytes = 0;
    const uint64_t lf = Lock();
    const uint64_t i = ClaimRec(name, &r, &bytes, nullptr);
    Unlock(lf);
    if (i == gResCap) break;
    if (!DrainOne(i, r, name, bytes, stop_test)) {
      StackTrimKick();
      return kStackDrainStopped;
    }
    ++drained;
  }
  if (drained != 0) StackTrimKick();
#else
  (void)name, (void)stop_test;
#endif
  return drained;
}

void StackFreeRec(uint64_t name) {
#if defined(KRAKEN_STACKB_NEG) && KRAKEN_STACKB_NEG == 1  // STACKB_NEG=no_free_drain (a test build): nothing freed
  (void)name;
  return;
#endif
  for (;;) {
    uint64_t r = 0, bytes = 0;
    bool busy = false;
    const uint64_t lf = Lock();
    const uint64_t i = ClaimRec(name, &r, &bytes, &busy);
    Unlock(lf);
    if (i != gResCap) {
      DrainOne(i, r, name, bytes, false);
    } else if (busy) {
      // A trim or a drain holds one of the record's entries: bounded by that entry's pages. A stopped
      // drain gives its entry back unclaimed (DrainOne), so no claim outlives its holder's walk. A take
      // moving one (TakeMove: its word claimed on the list too): bounded by its charge, with that charge's
      // drain, and the refund.
      KRAKEN_STACKB_BUSY_PASS
      cpu_relax();
    } else {
      break;
    }
  }
  StackTrimKick();
}

void StackResWords(void (*f)(uint64_t name)) {
  for (uint64_t i = 0, e = OrdLoad64(&gResMade); i < e; ++i) {
    const uint64_t n = OrdLoad64(&gResRec[i]) & kDomRecordAddrMask;
    if (n != 0) f(n);
  }
}

bool StackResNames(uint64_t name) {
  const uint64_t lf = Lock();
  const bool named = ResHead(name) != 0;  // O(1): the record's list (ResSetWord)
  Unlock(lf);
  return named;
}

// The stack line's tail (KRAKEN_STACK_RES_PRINT): held pages, then the charge words' reuses and drains.
void StackResPrint(const StackCounts& c) {
  DisplayString(", held pages ");
  DisplayUint64(c.held_pages);
  DisplayString("; reuses ");
  DisplayUint64(OrdLoad64(&gResReuses));
  DisplayString(", drains ");
  DisplayUint64(OrdLoad64(&gResDrains));
  DisplayString(", drained pages ");
  DisplayUint64(OrdLoad64(&gResDrainPages));
  DisplayString(", moves ");
  DisplayUint64(OrdLoad64(&gResMoves));
  DisplayString(", moved bytes ");
  DisplayUint64(OrdLoad64(&gResMovedBytes));
  DisplayString(", move unmapped pages ");
  DisplayUint64(OrdLoad64(&gResMoveUnmapped));
  DisplayString(", drained takes ");
  DisplayUint64(OrdLoad64(&gResDrainedTakes));
  DisplayString(", move waits ");
  DisplayUint64(OrdLoad64(&gResMoveWaits));
  DisplayString(", move waits stopped ");
  DisplayUint64(OrdLoad64(&gResMoveWaitsStopped));
  DisplayString(", trial refusals ");
  DisplayUint64(OrdLoad64(&gResTrialRefusals));
  if (const uint64_t s = OrdLoad64(&gResDrainsStopped); s != 0) {  // a drain a unit-end stop ended: its word kept
    DisplayString(", stopped drains ");
    DisplayUint64(s);
    DisplayString(" (word kept ");
    DisplayUint64(OrdLoad64(&gResStoppedRec));
    DisplayString(" ");
    DisplayUint64(OrdLoad64(&gResStoppedBytes));
    DisplayString(")");
  }
#if defined(KRAKEN_STACKB_TEST) && KRAKEN_STACKB_TEST
  DisplayString("; drain ticks per page max ");
  DisplayUint64(gStackTestTickMax);
  DisplayString(" mean ");
  DisplayUint64(gStackTestTickN != 0 ? gStackTestTickSum / gStackTestTickN : 0);
  if (const uint64_t cpu = OrdLoad64(&gStackTestDrainCpu); cpu < gCpuCount) {
    DisplayString("; the last drain's CPU ");
    DisplayUint64(cpu);
    DisplayString(" acked at ");
    DisplayUint64(OrdLoad64(&gCpus[cpu].stop_acked));
  }
  DisplayString("; flush-ended waits ");
  DisplayUint64(OrdLoad64(&gStackTestWaitsFlushed));
  DisplayString("; move ticks max ");
  DisplayUint64(gStackTestMoveTickMax);
  DisplayString(" mean ");
  DisplayUint64(gStackTestMoveTickN != 0 ? gStackTestMoveTickSum / gStackTestMoveTickN : 0);
  if (const uint64_t cpu = OrdLoad64(&gStackTestMoverCpu); cpu < gCpuCount) {
    DisplayString("; the last mover's CPU ");
    DisplayUint64(cpu);
    DisplayString(" acked at ");
    DisplayUint64(OrdLoad64(&gCpus[cpu].stop_acked));
  }
#endif
}
#endif

void StackTrimmerStart() {
#if KRAKEN_THREAD_SELFTEST != 4 && KRAKEN_TLB_SELFTEST != 2 && KRAKEN_TLB_SELFTEST != 3 && KRAKEN_GLIVE_ROW != 4  // test-only: these self-tests (and GLIVE_ROW=s: its bounded parks would wake a CPU's pick) run without the trimmer
  gTrimmer = KernelSpawnDetached(reinterpret_cast<const void*>(&StackTrimmerMain), 0);
#endif
}

void StackTrimKick() {
  if (KRAKEN_TLB_NEG_no_unpark || gTrimmer == nullptr || OrdLoad64(&gResTail) == OrdLoad64(&gResTrimEnd)) return;
  if (Xchg64(&gTrimPending, 1) == 0) ThreadUnparkTcb(gTrimmer);
}

uint64_t StackTrims() { return StatSum(gTrimStat, &TrimStat::trims); }
uint64_t StackTrimPages() { return StatSum(gTrimStat, &TrimStat::pages); }

/* TLB_SELFTEST=1 (tlb_selftest_x64.cc: taken before the unit's exit, printed at the stack report): one trim
   pass, and under the lock the ring's state: the trimmed ranges and their mapped pages, the free ones and theirs,
   busy, held, trimmed reuses, made, live, self-gates. */
#if KRAKEN_TLB_SELFTEST == 1
bool StackTlbTrimOne() { return TrimOne(); }
StackTlbRingState StackTlbRing() {
  const uint64_t lf = Lock();
  uint64_t trimmed_mapped = 0, free_mapped = 0;
  for (uint64_t i = gResHead; i < gResTail; ++i) {
    const uint64_t r = gResFree[Ring(i)];
    for (uint64_t va = r + kPage; va < r + kReservationBytes; va += kPage)
      (i < gResTrimEnd ? trimmed_mapped : free_mapped) += IsMapped4k(va) ? 1 : 0;
  }
  const StackTlbRingState s = {{gResTrimEnd - gResHead, trimmed_mapped, gResTail - gResTrimEnd, free_mapped,
                                gResTrimBusy, SSum(&StackStat::held_pages), gResTrimReuses, gResMade, gResLive,
                                gResSelfGates}};
  Unlock(lf);
  return s;
}
/* The drill's wait (tlb_selftest_x64.cc): TakeTrimmed's condition, read and not taken. This CPU gates and raises
   the flushed-through word first, as a taker's hint does (GateRaise, outside the lock); then, under the lock, a
   trimmed reservation waits and the word covers its batch's tag (the older batch's while it waits, else the
   newer's). The word only grows, and nothing takes or trims a trimmed one but a take, so once this holds the next
   take reuses one. */
bool StackTlbTrimmedReady() {
  GateRaise();
  const uint64_t lf = Lock();
  const uint64_t w = TlbFlushedThrough();
  const bool ready = gResHead < gResTrimEnd && (gResHead < gResPrevMark ? gResPrevTag : gResTrimTag) <= w;
  Unlock(lf);
  return ready;
}
#else
void StackTlbSelfTestReport() {}
#endif

/* TLB_SELFTEST=2 (build.sh; qemu_smoke --tlb-test 2): rule L's staleness probe, as the unit's main thread on the
   boot CPU (kernel code), with the trimmer off (StackTrimmerStart). Another CPU reads a stack-window page through
   CpuCall (its call vector, thread_x64.h). The re-bind test ("T1" lines): CPU 1 warms its TLB for va, the
   reservation is released and trimmed (its top frame kept out of the allocator and filled with kP3), re-taken once
   every CPU flushed, re-mapped (a new frame) and given kP2: CPU 1 must read kP2 (kP3: a stale translation). The
   blocked test ("T3"): CPU 1 spins in its call vector (neither idle nor dispatching, held there by a thread on
   CPU 2): a take must not reuse a reservation trimmed meanwhile. The dispatch test ("T2"): CPU 1 runs two spinning
   kernel threads (one dispatched at each slice end): a reuse must come within the bound (the dispatch gate). The
   leaf of va must not set G (a CR3 reload keeps global entries). Reads and the kP3 fill are NASM MOVs (OrdLoad64,
   OrdStore64). */
#if KRAKEN_TLB_SELFTEST == 2
#include "thread_x64.h"  // CpuCall
extern "C" uint32_t gCpuCount;
[[noreturn]] KRAKEN_SCC_ABI void SccRtExitProcess(uint64_t status);  // runtime_x64.cc
uint64_t Leaf4kForTest(uint64_t va);  // x64_mmu.cc (TLB_SELFTEST=2)
#if KRAKEN_TLB_KICK_TEST
// TLB_KICK_TEST=1 (build.sh): per CPU, the gates outside a dispatch (TlbGateSelf, IdleStiHltCli; ord_x64.asm).
extern "C" { uint64_t gTlbKickGates[kMaxCpus]; }
#endif
namespace {
constexpr uint64_t kP1 = 0x1111111111111111, kP2 = 0x2222222222222222, kP3 = 0x3333333333333333;
uint64_t gSpinGo = 0, gSpinIn = 0, gT2Go = 0, gT2Runs = 0, gT2Parked = 0, gT6Go = 0, gT6Runs = 0;
bool gProbeOk = true;

void ProbeLine(const char* what, bool ok, uint64_t v) {
  DisplayString("tlb probe: ");
  DisplayString(what);
  DisplayString(" ");
  DisplayUint64(v);
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
  gProbeOk = gProbeOk && ok;
}
void ReadFn(const uint64_t in[3], uint64_t out[3]) {
  out[0] = OrdLoad64(reinterpret_cast<const uint64_t*>(in[0]));
  out[1] = OrdLoad64(reinterpret_cast<const uint64_t*>(in[0]));
}
void SpinFn(const uint64_t in[3], uint64_t out[3]) {  // CPU 1, IF = 0, until gSpinGo or about 2 s
  OrdStore64(&gSpinIn, 1);
  const uint64_t end = rdtsc() + in[0];
  while (OrdLoad64(&gSpinGo) == 0 && rdtsc() < end) cpu_relax();
  out[0] = OrdLoad64(&gSpinGo);
}
[[noreturn]] KRAKEN_SCC_ABI void T3Holder(uint64_t ticks) {  // homed on CPU 2: holds CPU 1 in SpinFn
  uint64_t out[3];
  CpuCall(1, &SpinFn, ticks, 0, 0, out);
  for (;;) TrimPark();
}
void SpawnT3Fn(const uint64_t in[3], uint64_t out[3]) {
  out[0] = reinterpret_cast<uint64_t>(KernelSpawnDetached(reinterpret_cast<const void*>(&T3Holder), in[0]));
}
#if KRAKEN_TLB_KICK_TEST
// TLB_KICK_TEST=1: the two hand off CPU 1 strictly (each unparks the other, then parks), so CPU 1 is never idle
// and, with no kick, takes no interrupt: each switch is a dispatch, and only the dispatch gate flushes.
uint64_t gT2Pair[2] = {0, 0};
[[noreturn]] KRAKEN_SCC_ABI void T2Spinner(uint64_t i) {
  while (OrdLoad64(&gT2Pair[0]) == 0 || OrdLoad64(&gT2Pair[1]) == 0) cpu_relax();
  SccTcb* const other = reinterpret_cast<SccTcb*>(gT2Pair[1 - i]);
  if (i == 1) TrimPark();
  while (OrdLoad64(&gT2Go) == 0) {
    OrdStore64(&gT2Runs, OrdLoad64(&gT2Runs) + 1);
    SccRtUnpark(other);
    TrimPark();
  }
  SccRtUnpark(other);
  Xadd64(&gT2Parked, 1);
  for (;;) TrimPark();
}
#else
[[noreturn]] KRAKEN_SCC_ABI void T2Spinner(uint64_t) {  // homed on CPU 1, two of them: preempted at each slice end
  while (OrdLoad64(&gT2Go) == 0) OrdStore64(&gT2Runs, OrdLoad64(&gT2Runs) + 1);
  Xadd64(&gT2Parked, 1);
  for (;;) TrimPark();
}
#endif
[[noreturn]] KRAKEN_SCC_ABI void T6Spinner(uint64_t) {  // homed on CPU 1, alone there: no slice, so no tick
  while (OrdLoad64(&gT6Go) == 0) OrdStore64(&gT6Runs, OrdLoad64(&gT6Runs) + 1);
  for (;;) TrimPark();
}
void SpawnEntryFn(const uint64_t in[3], uint64_t out[3]) {  // in[1]: the thread's entry
  out[0] = reinterpret_cast<uint64_t>(KernelSpawnDetached(reinterpret_cast<const void*>(in[1]), in[0]));
}
void SpawnT2Fn(const uint64_t in[3], uint64_t out[3]) {
  out[0] = reinterpret_cast<uint64_t>(KernelSpawnDetached(reinterpret_cast<const void*>(&T2Spinner), in[0]));
#if KRAKEN_TLB_KICK_TEST
  OrdStore64(&gT2Pair[in[0]], out[0]);
#endif
}
bool FlushedWithin(uint64_t ticks) {  // this CPU gated first, as a take does
  const uint64_t end = rdtsc() + ticks;
  for (;;) {
    bool ok;
    {
      GateRaise();  // as a take's hint: the walk outside the lock, the word compared under it
      const uint64_t lf = Lock();
      TlbGateSelf();
      ok = gResTrimTag <= TlbFlushedThrough();
      Unlock(lf);
    }
    if (ok || rdtsc() > end) return ok;
    cpu_relax();
  }
}
// One reservation's top page mapped and given v; its va.
uint64_t MapTop(uint64_t r, uint64_t v) {
  const uint64_t va = r + kReservationBytes - kPage;
  if (!MapUnitRange(va, va + kPage)) return 0;  // as a tier-2 commit maps
  Store(va, v);
  return va;
}
// Released and trimmed now (the probe is the only trimmer); the top frame kept out when keep.
uint64_t ReleaseTrim(uint64_t r, bool keep) {
  const uint64_t va = r + kReservationBytes - kPage;
  StackResKeep(va, va + kPage);
  GiveBackReservation(r);
  gTlbKeepPa = keep ? 1 : 0;
  gTlbKeptPa = 0;
  while (TrimOne()) {
  }
  gTlbKeepPa = 0;
  return gTlbKeptPa;
}
// The trimmed range emptied into held (at most 64), each take after every CPU flushed, so that a later take can
// only reuse what the caller trims.
void HoldTrimmed(uint64_t ms, uint64_t* held, uint64_t& nheld) {
  while (nheld < 64) {
    const uint64_t lf = Lock();
    const bool any = gResHead < gResTrimEnd;
    Unlock(lf);
    if (!any || !FlushedWithin(200 * ms)) break;
    held[nheld++] = TakeReservation();
  }
}
}  // namespace

#if KRAKEN_STACKW_TEST
/* STACKW_TEST=1 (build.sh, with TLB_SELFTEST=2; qemu_smoke --stackw): the stack window's take rows, after the probe
   (its reservations given back), as the unit's main thread on the boot CPU with the trimmer off, so this thread is
   the only one that takes, gives back or trims. Every take is checked (nonzero, inside the window, not held
   already). A give-back first maps the reservation's top page, so its trim unmaps a page and retires a tag; a cycle
   gives one back, trims it and takes it again from the trimmed range (CPU 1 free). While CPU 1 is held in its call
   vector (as in "T3", by a thread on CPU 2), a trimmed reservation may not be reused, so every take is fresh. The
   sequence: drain the ring; (A) 0x10 held, cycled until the ring's counters sit at [0x200, 0x400) mod 0x400, given
   back and trimmed under CPU 1's hold, then fresh takes to made 0x201, whose doubling must move those 0x10, then
   released and the 0x10 taken again; (B) fresh takes to made 0x900, one cycled until the tail mod 0x2000 is in
   [0x1000, 0x2000 - L] (L: the reservations held); (C) under CPU 1's hold all L given back and trimmed, fresh takes
   to made 0x2001 (the 0x1000 doubling must move all L), released; then every reservation given back, and the ring
   [gResHead, gResTail) must be exactly the set the test gave back. Lines: "stackw start", "stackw doubling: N <n>
   relocated <R> ticks <T>" (each doubling, hex), "stackw info: ..." (the smoke's VOID clauses), "stackw hold",
   "stackw C hold: L <L> head <h>", and "stackw take: ...: ok|FAILED". */
namespace {
constexpr uint64_t kSwMax = 0x4000;  // reservation indices this test tracks (it makes 0x2001)
uint64_t gSwHeld[kSwMax], gSwHeldN = 0;
uint8_t gSwIsHeld[kSwMax], gSwGiven[kSwMax];  // by index: held by the test; given back by it and not taken again
uint64_t gSwBad = 0, gSwRingWhileHeld = 0, gSwNotFromRing = 0, gSwDblShown = 0;
bool gSwHolding = false;
uint64_t gSwGo = 0, gSwIn = 0, gSwHoldTicks = 0, gSwHoldEnd[3] = {};  // CPU 1's hold k: until gSwGo >= k

uint64_t SwIndex(uint64_t r) { return (r - gStackWindowBase) / kReservationBytes; }
// One take, checked and held; *fresh: whether it made a reservation.
uint64_t SwTake(bool* fresh) {
  const uint64_t m = OrdLoad64(&gResMade), r = TakeReservation();
  const bool f = OrdLoad64(&gResMade) != m;
  if (fresh != nullptr) *fresh = f;
  if (r == 0 || r - gStackWindowBase >= gStackWindowBytes || SwIndex(r) >= kSwMax || gSwIsHeld[SwIndex(r)] != 0) {
    ++gSwBad;
    return 0;
  }
  if (!f && gSwHolding) ++gSwRingWhileHeld;
  gSwIsHeld[SwIndex(r)] = 1;
  gSwGiven[SwIndex(r)] = 0;
  gSwHeld[gSwHeldN++] = r;
  return r;
}
// The newest held reservation given back, its top page mapped first.
void SwGiveNewest() {
  const uint64_t r = gSwHeld[--gSwHeldN];
  gSwIsHeld[SwIndex(r)] = 0;
  gSwGiven[SwIndex(r)] = 1;
  const uint64_t va = MapTop(r, kP1);
  if (va != 0) StackResKeep(va, va + kPage);
  GiveBackReservation(r);
}
bool SwTrimAll() {  // every free reservation trimmed now; whether a tag was retired
  const uint64_t t = gResTrimTag;
  while (TrimOne()) {
  }
  return gResTrimTag > t;
}
// The newest held reservation cycled (CPU 1 free): false if the take again made fresh addresses.
bool SwCycle(uint64_t ms) {
  SwGiveNewest();
  SwTrimAll();
  FlushedWithin(200 * ms);
  bool fresh = true;
  SwTake(&fresh);
  return !fresh;
}
void SwHex(const char* what, uint64_t v) {
  DisplayString(what);
  DisplayUint64(v);
}
void SwDoublings() {  // the doublings since the last call, one line each
  for (; gSwDblShown < gSwDblN; ++gSwDblShown) {
    const SwDoubling& d = gSwDbl[gSwDblShown];
    SwHex("stackw doubling: N ", d.n);
    SwHex(" relocated ", d.moved);
    SwHex(" ticks ", d.ticks);
    SwHex("\nstackw info: doubling N ", d.n);
    SwHex(" ring span ", d.span);
    DisplayString("\n");
  }
}
const SwDoubling* SwDoublingAt(uint64_t n) {
  for (uint64_t k = 0; k < gSwDblN; ++k)
    if (gSwDbl[k].n == n) return &gSwDbl[k];
  return nullptr;
}
void SwSpinFn(const uint64_t in[3], uint64_t out[3]) {  // CPU 1, IF = 0: until gSwGo >= in[1] or in[0] ticks
  OrdStore64(&gSwIn, in[1]);
  const uint64_t end = rdtsc() + in[0];
  while (OrdLoad64(&gSwGo) < in[1] && rdtsc() < end) cpu_relax();
  out[0] = OrdLoad64(&gSwGo) >= in[1] ? 1 : 2;
}
[[noreturn]] KRAKEN_SCC_ABI void SwHolder(uint64_t k) {  // homed on CPU 2: holds CPU 1 in SwSpinFn
  uint64_t out[3];
  CpuCall(1, &SwSpinFn, gSwHoldTicks, k, 0, out);
  OrdStore64(&gSwHoldEnd[k], out[0]);
  for (;;) TrimPark();
}
void SwSpawnFn(const uint64_t in[3], uint64_t out[3]) {
  out[0] = reinterpret_cast<uint64_t>(KernelSpawnDetached(reinterpret_cast<const void*>(&SwHolder), in[0]));
}
bool SwHold(uint64_t k, const char* name, uint64_t ms) {  // CPU 1 held (hold k); its line
  uint64_t out[3];
  CpuCall(2, &SwSpawnFn, k, 0, 0, out);
  const uint64_t end = rdtsc() + 500 * ms;
  while (OrdLoad64(&gSwIn) != k && rdtsc() < end) cpu_relax();
  const bool ok = OrdLoad64(&gSwIn) == k;
  DisplayString("stackw hold ");
  DisplayString(name);
  DisplayString(ok ? ": CPU 1 held: ok\n" : ": CPU 1 held: FAILED\n");
  gSwHolding = ok;
  return ok;
}
// Hold k released; its line says whether the test (not the bound) ended it.
void SwRelease(uint64_t k, const char* name, uint64_t ms) {
  gSwHolding = false;
  OrdStore64(&gSwGo, k);
  const uint64_t end = rdtsc() + 500 * ms;
  while (OrdLoad64(&gSwHoldEnd[k]) == 0 && rdtsc() < end) cpu_relax();
  DisplayString("stackw hold ");
  DisplayString(name);
  DisplayString(OrdLoad64(&gSwHoldEnd[k]) == 1 ? ": released by the test: ok\n" : ": released by the test: FAILED\n");
}
}  // namespace

void StackwTake(uint64_t ms) {
  const uint64_t t0 = rdtsc();
  gSwHoldTicks = 10000 * ms;
  SwHex("stackw start: made ", gResMade);
  SwHex(" ring ", gResTail - gResHead);
  DisplayString("\n");
  bool ok = gCpuCount >= 3, fresh = false;
  // Drain: the ring then holds only what the test gives back.
  while (!fresh && gSwHeldN < kSwMax) {
    FlushedWithin(200 * ms);
    if (SwTake(&fresh) == 0) break;
  }
  // (A)
  const uint64_t a = gSwHeldN;
  while (gSwHeldN < a + 0x10 && gResMade < 0x200) SwTake(nullptr);
  // Placement: each cycle gives one back at gResTail (GiveBackReservation) and takes it again from the ring
  // (TakeTrimmed), moving the tail by one, so the tail reaches its window within one ring modulus of cycles (0x400
  // here, 0x2000 in B): a derived bound, not a cap. A miss (or a cycle whose take made fresh addresses) is a defect:
  // the take line FAILs, and its `placed` line says why.
  uint64_t cycles = 0;
  bool placed = true, placed_all = true;
  while ((gResTail & 0x3ff) < 0x200 || (gResTail & 0x3ff) > 0x3f0) {
    if (cycles++ == 0x400 || !SwCycle(ms)) { placed = false; break; }
  }
  SwHex("stackw info: A cycles ", cycles);
  DisplayString(placed ? "\nstackw info: A placed: yes\n" : "\nstackw info: A placed: no\n");
  placed_all = placed_all && placed;
  ok = ok && gSwHeldN == a + 0x10 && SwHold(1, "A", ms);
  for (uint64_t k = 0; k < 0x10 && gSwHeldN > a; ++k) SwGiveNewest();
  const bool tag_a = SwTrimAll();
  DisplayString(tag_a ? "stackw info: A trims retired a tag: yes\n" : "stackw info: A trims retired a tag: no\n");
  SwHex("stackw info: A given back ", gResTail - gResHead);
  DisplayString("\n");
  while (gResMade < 0x201 && gSwBad == 0) SwTake(nullptr);
  SwRelease(1, "A", ms);
  SwDoublings();
  FlushedWithin(500 * ms);
  for (uint64_t k = 0; k < 0x10; ++k) {
    SwTake(&fresh);
    if (fresh) ++gSwNotFromRing;
  }
  // (B)
  while (gResMade < 0x900 && gSwBad == 0) SwTake(nullptr);
  SwDoublings();
  const uint64_t l = gSwHeldN;
  cycles = 0;
  placed = true;
  while ((gResTail & 0x1fff) < 0x1000 || (gResTail & 0x1fff) > 0x2000 - l) {
    if (cycles++ == 0x2000 || !SwCycle(ms)) { placed = false; break; }
  }
  SwHex("stackw info: B cycles ", cycles);
  DisplayString(placed ? "\nstackw info: B placed: yes" : "\nstackw info: B placed: no");
  placed_all = placed_all && placed;
  SwHex("\nstackw C hold: L ", l);
  SwHex(" head ", gResHead);
  DisplayString("\n");
  // (C)
  ok = ok && SwHold(2, "C", ms);
  while (gSwHeldN > 0) SwGiveNewest();
  const bool tag_c = SwTrimAll();
  DisplayString(tag_c ? "stackw info: C trims retired a tag: yes\n" : "stackw info: C trims retired a tag: no\n");
  SwHex("stackw info: C given back ", gResTail - gResHead);
  DisplayString("\n");
  while (gResMade < 0x1001 && gSwBad == 0) SwTake(nullptr);
  SwDoublings();
  while (gResMade < 0x2001 && gSwBad == 0) SwTake(nullptr);
  SwRelease(2, "C", ms);
  SwDoublings();
  SwHex("stackw info: ring takes while CPU 1 held ", gSwRingWhileHeld);
  SwHex("\nstackw info: wall ms ", (rdtsc() - t0) / ms);
  DisplayString("\n");
  // Every reservation given back: the ring must be exactly the set the test gave back.
  while (gSwHeldN > 0) SwGiveNewest();
  const uint64_t lf = Lock();
  uint64_t seen = 0, unknown = 0, missing = 0;
  for (uint64_t c = gResHead; c < gResTail; ++c) {
    const uint64_t r = gResFree[Ring(c)];
    if (r == 0 || r - gStackWindowBase >= gStackWindowBytes || SwIndex(r) >= kSwMax || gSwGiven[SwIndex(r)] == 0) {
      ++unknown;
    } else {
      gSwGiven[SwIndex(r)] = 0;
      ++seen;
    }
  }
  const uint64_t span = gResTail - gResHead, made = gResMade;
  Unlock(lf);
  for (uint64_t i = 0; i < kSwMax; ++i) missing += gSwGiven[i];
  const SwDoubling* d200 = SwDoublingAt(0x200);
  const SwDoubling* d1000 = SwDoublingAt(0x1000);
  ok = ok && placed_all && gSwBad == 0 && gSwNotFromRing == 0 && made == 0x2001 && unknown == 0 && missing == 0 &&
       seen == span && d200 != nullptr && d1000 != nullptr;
  SwHex("stackw take: made ", made);
  SwHex(" bad takes ", gSwBad);
  SwHex(" not from the ring ", gSwNotFromRing);
  SwHex(" ring ", span);
  SwHex(" as given ", seen);
  SwHex(" unknown ", unknown);
  SwHex(" missing ", missing);
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
}
#endif

KRAKEN_SCC_ABI void StackTlbProbeMain(SccTcb*, const SccStartBlock*) {
  const uint64_t ms = gTicksPerUsec * 1000;
  if (gCpuCount < 2) {
    DisplayString("tlb probe: skipped (1 CPU)\n");
    SccRtExitProcess(0);
  }
  // "T1": the re-bind test
  uint64_t r = TakeReservation(), va = MapTop(r, kP1), out[3] = {};
  ProbeLine("T1 leaf G bit (want 0)", va != 0 && (Leaf4kForTest(va) & 0x100) == 0, Leaf4kForTest(va));
  CpuCall(1, &ReadFn, va, 0, 0, out);
  ProbeLine("T1 CPU 1 warm read (want P1)", out[0] == kP1 && out[1] == kP1, out[1]);
  const uint64_t pa_old = ReleaseTrim(r, true);
  ProbeLine("T1 trimmed, old frame kept", pa_old != 0 && !IsMapped4k(va), pa_old);
  OrdStore64(reinterpret_cast<uint64_t*>(pa_old), kP3);
  ProbeLine("T1 every CPU flushed (CPU 1 idle)", FlushedWithin(200 * ms), gResTrimTag);
  const uint64_t r2 = TakeReservation();
  ProbeLine("T1 the trimmed reservation re-taken", r2 == r, r2);
  MapTop(r2, kP2);
  CpuCall(1, &ReadFn, va, 0, 0, out);
  ProbeLine("T1 CPU 1 read after the re-bind (want P2; P3 stale)", out[0] == kP2 && out[1] == kP2, out[0]);
  const uint64_t pa_new = ReleaseTrim(r2, true);
  ProbeLine("T1 not vacuous (new frame differs)", pa_new != 0 && pa_new != pa_old, pa_new);
  PageFree(pa_old);
  if (pa_new != 0) PageFree(pa_new);
  // Empty the trimmed range (held here) so that the blocked test's take can only reuse what that test trims.
  uint64_t held[64], nheld = 0;
  HoldTrimmed(ms, held, nheld);
  // "T3": the blocked test
  if (gCpuCount >= 3) {
    CpuCall(2, &SpawnT3Fn, 2000 * ms, 0, 0, out);
    const uint64_t end = rdtsc() + 500 * ms;
    while (OrdLoad64(&gSpinIn) == 0 && rdtsc() < end) cpu_relax();
    ProbeLine("T3 CPU 1 held in its call vector", OrdLoad64(&gSpinIn) == 1, 0);
    const uint64_t r3 = TakeReservation();
    MapTop(r3, kP1);
    ReleaseTrim(r3, false);
    const uint64_t made = gResMade, r4 = TakeReservation();
    ProbeLine("T3 blocked head: fresh addresses, not the trimmed one", r4 != r3 && gResMade == made + 1, r4);
    OrdStore64(&gSpinGo, 1);
    held[nheld++] = r4;
    ProbeLine("T3 every CPU flushed after CPU 1's release", FlushedWithin(500 * ms), gResTrimTag);
    held[nheld++] = TakeReservation();
  } else {
    DisplayString("tlb probe: T3 skipped (fewer than 3 CPUs)\n");
  }
  // "T2": the dispatch test
  CpuCall(1, &SpawnT2Fn, 0, 0, 0, out);  // two spinners, so that each slice end switches (a dispatch, its gate)
  CpuCall(1, &SpawnT2Fn, 1, 0, 0, out);
  const uint64_t end2 = rdtsc() + 500 * ms;
  while (OrdLoad64(&gT2Runs) == 0 && rdtsc() < end2) cpu_relax();
  const uint64_t r5 = TakeReservation(), va5 = MapTop(r5, kP1);
  CpuCall(1, &ReadFn, va5, 0, 0, out);
#if KRAKEN_TLB_KICK_TEST
  const uint64_t gates2 = OrdLoad64(&gTlbKickGates[1]), runs2 = OrdLoad64(&gT2Runs);
#endif
  ReleaseTrim(r5, false);
  ProbeLine("T2 CPU 1 dispatching: every CPU flushed within 200 ms", FlushedWithin(200 * ms), gResTrimTag);
#if KRAKEN_TLB_KICK_TEST
  // A gate on CPU 1 outside a dispatch in the window (an interrupt's end, a take, an idle wait), or no hand-off in
  // it (CPU 1 not dispatching): the row is VOID.
  DisplayString("tlb probe: T2 CPU 1 gates outside a dispatch in the window ");
  DisplayUint64(OrdLoad64(&gTlbKickGates[1]) - gates2);
  DisplayString(", hand-offs ");
  DisplayUint64(OrdLoad64(&gT2Runs) - runs2);
  DisplayString("\n");
#endif
  const uint64_t r6 = TakeReservation();
  ProbeLine("T2 the trimmed reservation re-taken", r6 == r5, r6);
  OrdStore64(&gT2Go, 1);
  held[nheld++] = r6;
  // "T6": a take wakes the laggards. CPU 1 runs one compute-bound thread alone (the "T2" spinners parked), so it takes
  // no interrupt and its tlb_seen stays behind a trim's tag until a take's hint wakes it (TakeHint); every take
  // meanwhile makes fresh addresses. Under TLB_NEG=no_take_wake no take wakes it: the reuse line must FAIL.
  const uint64_t end6 = rdtsc() + 500 * ms;
  while (OrdLoad64(&gT2Parked) < 2 && rdtsc() < end6) cpu_relax();
  HoldTrimmed(ms, held, nheld);
  CpuCall(1, &SpawnEntryFn, 0, reinterpret_cast<uint64_t>(&T6Spinner), 0, out);
  while (OrdLoad64(&gT6Runs) == 0 && rdtsc() < end6) cpu_relax();
  ProbeLine("T6 CPU 1 runs one compute-bound thread alone",
            out[0] != 0 && OrdLoad64(&gT6Runs) != 0 && OrdLoad64(&gT2Parked) == 2, out[0]);
  const uint64_t r7 = TakeReservation();
  MapTop(r7, kP1);
  ReleaseTrim(r7, false);
  ProbeLine("T6 tag not passed in 200 ms with no take", !FlushedWithin(200 * ms), gResTrimTag);
  const uint64_t made6 = gResMade, t6 = rdtsc();
  uint64_t r8 = 0, took = 0;
  while (r8 != r7 && nheld < 64 && took < 240 * ms) {  // a take every 5 ms
    for (const uint64_t gap = rdtsc() + (took != 0 ? 5 * ms : 0); rdtsc() < gap;) cpu_relax();
    r8 = TakeReservation();
    held[nheld++] = r8;
    took = rdtsc() - t6;
  }
  DisplayString("tlb probe: T6 fresh takes ");
  DisplayUint64(gResMade - made6);
  DisplayString("\n");
  ProbeLine("T6 the trimmed reservation re-taken within 20 ms of the first take, ticks", r8 == r7 && took <= 20 * ms,
            took);
  OrdStore64(&gT6Go, 1);
#if KRAKEN_STACK_LOCK_TEST
  void StackLockProbeMore(uint64_t ms, uint64_t* held, uint64_t& nheld);
  StackLockProbeMore(ms, held, nheld);
#endif
  for (uint64_t i = 0; i < nheld; ++i) GiveBackReservation(held[i]);
#if KRAKEN_STACKW_TEST
  StackwTake(ms);
#endif
  DisplayString(gProbeOk ? "tlb probe ok\n" : "tlb probe FAILED\n");
  SccRtExitProcess(0);
}
#endif

#if KRAKEN_TIMER_SELFTEST == 3
SccTcb* StackTrimmerTcb() { return gTrimmer; }  // stack_x64.h: TIMER_SELFTEST=3's count of its bound returns
uint64_t gTrimBoundReturns = 0, gTestBoundReturns = 0;
#endif

#if defined(KRAKEN_STACK_TIER2_TEST) && KRAKEN_STACK_TIER2_TEST  // build.sh: the tier-2 probe images only
/* K7BR_PROBE=1 (test-only; DOMAINS=1 DOM_SELFTEST=4): the probe's tier-2 driver. A fresh thread (alloc_tcb and
   thread_init done, not spawned) is moved onto a tier-2 reservation, its top 2 x 16 KiB committed and
   charged to the caller's HOME as a fresh take of GrowOnKernelStack's tier-2 step is charged (KRAKEN_DOM_T2_TAKE:
   the record in TCB 496, DomT2Charged). Its exit (or K5's reap) then refunds it through
   ReleaseThreadStack, which moves the charge to the reservation's word (DomT2Moving), refunded at its trim. Returns the new top; 0 when no reservation, no pages or no charge. */
uint64_t StackProbeTier2(SccTcb* t) {
  SccThreadStack* ts = ThreadStackOf(t);
  if (ts->reserve_lo != 0 || !StackPoolRelease(t->stack_base, t->stack_top - t->stack_base)) return 0;
  uint64_t res = TakeReservation();
  if (res == 0) return 0;
  const uint64_t c = 2 * kSccStackBytes;
  uint64_t rec = 0;
  if (DomGrowCharge(c, &rec) != kDomAdmitOk || rec == 0) {
    GiveBackReservation(res);
    return 0;
  }
  t->kernel_spare2[kDomStackWord] = rec;
  DomT2Charged(t, rec, c, 0);
  ts->reserve_lo = res;
  ts->reserve_hi = res + kReservationBytes;
  ts->committed_lo = ts->reserve_hi;
  if (!Commit(t, ts, ts->reserve_hi - c)) {  // as GrowOnKernelStack's commit failure: given back with its charge
    ts->reserve_lo = ts->reserve_hi = ts->committed_lo = 0;
    KRAKEN_DOM_T2_GIVE_BACK(t, res, c)
    return 0;
  }
  t->stack_base = res + kPage;
  t->stack_top = ts->reserve_hi;
  return t->stack_top;
}
#endif

#if KRAKEN_STACK_LOCK_TEST
/* The stack pool lock's tests (STACK_LOCK_TEST, build.sh; qemu_smoke.py --stack-lock-test).
   1: with TLB_SELFTEST=2, "T4" and "T5" after the probe's "T2" (StackLockProbeMore), through
   StackLockTestBetween, which TakeReservation calls between its hint and its first section;
   at boot after the pool's self-test, the class rows (StackLockClassRows). 2: the twin's driver
   (StackLockTwinMain) as the unit's main thread. */
namespace {
uint64_t gBetween = 0;  // StackLockTestBetween's next action: 0 none, 1 a merge, 2 one TrimOne
uint64_t LockEntriesHere() { return StatLoad(&gLockStat[StatCpu()].entries); }
uint64_t LockSum(uint64_t LockStat::*f) { return StatSum(gLockStat, f); }
void StackLockTestBetween() {
  const uint64_t a = Xchg64(&gBetween, 0);
  if (a == 1) {  // "T4": the two trimmed batches merge (as TrimOne's merge) after the hint
    const uint64_t lf = Lock();
    gResPrevMark = gResTrimEnd;
    gResPrevTag = gResTrimTag;
    Unlock(lf);
  } else if (a == 2) {  // "T5": a trim after the hint, so the first section sees a tag above the word
    TrimOne();
  }
}
void ClassLine(unsigned k, const char* what, bool ok, uint64_t v) {
  DisplayString("stack lock test: class ");
  DisplayUint64(k);
  DisplayString(what);
  DisplayString(" ");
  DisplayUint64(v);
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
}
}  // namespace

/* At boot, after the pool's self-test (StackPoolInit; no thread runs yet): per class, a canary
   at the bottom, middle and top word of a range, released, then a take on this CPU (its cache):
   "zeroed yes" if it is the same range with the three words 0, "NO" if not, " (other range)" if
   the take returned another range. Then, for classes 1-3, one warming pair and 64 pairs with
   interrupts masked throughout, so this CPU's own Lock count moves only by this window's calls:
   the delta must be 0. Last, a class-1 range released twice: the second release refused. */
void StackLockClassRows() {
  for (unsigned k = 0; k < kStackTier1Classes; ++k) {
    const uint64_t size = kSccStackBytes << k;
    const uint64_t a = StackPoolTake(size);
    if (a == 0) {
      ClassLine(k, ": no range for the test", false, 0);
      continue;
    }
    const uint64_t w[3] = {a, a + size / 2, a + size - 8};
    for (uint64_t x : w) *reinterpret_cast<volatile uint64_t*>(x) = 0x5A5AC0DE00000000ull | x;
    StackPoolRelease(a, size);
    const uint64_t b = StackPoolTake(size);
    bool zero = true;
    for (uint64_t x : w) zero = zero && *reinterpret_cast<volatile uint64_t*>(x) == 0;
    DisplayString("stack lock test: class ");
    DisplayUint64(k);
    DisplayString(" reused range zeroed ");
    DisplayString(zero ? "yes" : "NO");
    DisplayString(b == a ? "\n" : " (other range)\n");
    if (b != 0) StackPoolRelease(b, size);
    if (k == 0) continue;
    const uint64_t f = IrqSaveCli();
    const uint64_t warm = StackPoolTake(size);
    bool ok = warm != 0 && StackPoolRelease(warm, size);
    const uint64_t e0 = LockEntriesHere();
    for (int i = 0; i < 64; ++i) {
      const uint64_t r = StackPoolTake(size);
      ok = ok && r != 0 && StackPoolRelease(r, size);
    }
    const uint64_t d = LockEntriesHere() - e0;
    IrqRestore(f);
    ClassLine(k, ": 64 pairs on one CPU, lock entries delta", ok && d == 0, d);
  }
  const uint64_t r = StackPoolTake(kSccStackBytes * 2);
  const bool first = r != 0 && StackPoolRelease(r, kSccStackBytes * 2);
  const bool second = r != 0 && StackPoolRelease(r, kSccStackBytes * 2);
  ClassLine(1, " released twice: refused", first && !second, second ? 1 : 0);
}

#if KRAKEN_TLB_SELFTEST == 2
/* After the probe's "T2". "T4", with 3 CPUs or more: CPU 1 held in its call vector (non-idle, not
   gating, so the word stays below the trims' tags); two reservations trimmed, two batches; the
   hook merges them after the take's hint: the take gets fresh addresses; after CPU 1's release
   the two are re-taken. "T5": the free and trimmed reservations drained into held; one released
   with its top page; the hook trims it after the take's hint (the hint saw nothing trimmed), so
   the first section sees its tag above the word and re-hints: one re-hint, reservations made
   unchanged, the trimmed one re-taken. */
void StackLockProbeMore(uint64_t ms, uint64_t* held, uint64_t& nheld) {
  uint64_t out[3];
  if (nheld > 56) {
    DisplayString("tlb probe: T4 and T5 skipped (the held list is full)\n");
    return;
  }
  if (gCpuCount < 3) {
    DisplayString("tlb probe: T4 skipped (fewer than 3 CPUs)\n");
  } else {
    OrdStore64(&gSpinIn, 0);
    OrdStore64(&gSpinGo, 0);
    CpuCall(2, &SpawnT3Fn, 2000 * ms, 0, 0, out);
    const uint64_t end = rdtsc() + 500 * ms;
    while (OrdLoad64(&gSpinIn) == 0 && rdtsc() < end) cpu_relax();
    ProbeLine("T4 CPU 1 held in its call vector", OrdLoad64(&gSpinIn) == 1, 0);
    const uint64_t ra = TakeReservation(), rb = TakeReservation();
    MapTop(ra, kP1);
    MapTop(rb, kP1);
    ReleaseTrim(ra, false);
    ReleaseTrim(rb, false);
    const uint64_t made = gResMade;
    OrdStore64(&gBetween, 1);
    const uint64_t r4 = TakeReservation();
    ProbeLine("T4 merged batch held while CPU 1 is held: fresh addresses",
              r4 != ra && r4 != rb && gResMade == made + 1, r4);
    held[nheld++] = r4;
    OrdStore64(&gSpinGo, 1);
    const bool fl = FlushedWithin(500 * ms);
    const uint64_t x = TakeReservation(), y = TakeReservation();
    ProbeLine("T4 merged batch re-taken after every CPU flushed", fl && ((x == ra && y == rb) || (x == rb && y == ra)), x);
    held[nheld++] = x;
    held[nheld++] = y;
  }
  for (;;) {
    const uint64_t lf = Lock();
    const bool any = gResTail != gResTrimEnd || gResHead != gResTrimEnd;
    Unlock(lf);
    if (!any || nheld >= 62) break;
    FlushedWithin(200 * ms);
    held[nheld++] = TakeReservation();
  }
  const uint64_t r5 = TakeReservation();
  MapTop(r5, kP1);
  StackResKeep(r5 + kReservationBytes - kPage, r5 + kReservationBytes);
  GiveBackReservation(r5);
  const uint64_t made = gResMade, rh = gResRehints;
  OrdStore64(&gBetween, 2);
  const uint64_t r6 = TakeReservation();
  ProbeLine("T5 lost race: re-hints 1, reservations made unchanged, trimmed reservation re-taken",
            r6 == r5 && gResMade == made && gResRehints == rh + 1, gResRehints - rh);
  held[nheld++] = r6;
}
#endif

#if KRAKEN_STACK_LOCK_TEST == 2
#include "thread_x64.h"  // CpuCall
extern "C" uint32_t gCpuCount;
[[noreturn]] KRAKEN_SCC_ABI void SccRtExitProcess(uint64_t status);  // runtime_x64.cc
/* The twin (the unit's main thread, 4 CPUs or more): per class k = 1..3, kTwinRequests requests,
   each a take on CPU a and its release on CPU b != a (CpuCall; a and b rotate over CPUs 1-3);
   then the split: per class, every take on CPU 1 and every release on CPU 2, so that CPU 1 only
   refills and CPU 2 only spills. Prints per class the lock entries meanwhile (every CPU's, the
   trimmer's included), the trims meanwhile, the contended entries and their spin ticks, and the
   TSC per request, the refills that got fewer than a batch (each one more entry), the CPU
   indices (ThisCpuIndex, as measured) of the first take and release, the takes and releases
   that ran on another CPU than asked (or, in the split, than the first), and the caller's;
   a split line also the class-k
   releases CPU 1 made meanwhile (any other than 0 voids the split's lower bound). */
namespace {
constexpr uint64_t kTwinRequests = 4096;
void TwinTake(const uint64_t in[3], uint64_t out[3]) {
  out[0] = StackPoolTake(in[0]);
  out[1] = ThisCpuIndex();
}
void TwinRelease(const uint64_t in[3], uint64_t out[3]) {
  out[0] = StackPoolRelease(in[0], in[1]) ? 1 : 0;
  out[1] = ThisCpuIndex();
}
uint64_t TwinShortSum(unsigned k) {
  uint64_t n = 0;
  for (uint32_t i = 0; i < gCpuCount; ++i) n += OrdLoad64(&gTwinShort[i][k]);
  return n;
}
// One class's requests and its line; false if a take or release was refused.
bool TwinClass(unsigned k, bool split) {
  const uint64_t size = kSccStackBytes << k;
  const uint64_t e0 = LockSum(&LockStat::entries), c0 = LockSum(&LockStat::contended);
  const uint64_t s0 = LockSum(&LockStat::spin_ticks), t0 = StackTrims(), tsc0 = rdtsc();
  const uint64_t r0 = OrdLoad64(&gTwinReleases[1][k]), sh0 = TwinShortSum(k);
  uint64_t out[3];
  bool ok = true;
  // The CPUs the first take and release ran on (as measured), and the requests whose take or
  // release ran on another CPU than its first one, or than the one asked for.
  uint64_t take_cpu = ~uint64_t{0}, release_cpu = ~uint64_t{0}, elsewhere = 0;
  for (uint64_t i = 0; i < kTwinRequests && ok; ++i) {
    const uint32_t a = split ? 1 : 1 + static_cast<uint32_t>(i % 3);
    const uint32_t b = split ? 2 : 1 + static_cast<uint32_t>((i + 1) % 3);
    CpuCall(a, &TwinTake, size, 0, 0, out);
    const uint64_t r = out[0];
    if (i == 0) take_cpu = out[1];
    elsewhere += out[1] != a || (split && out[1] != take_cpu) ? 1 : 0;
    ok = r != 0;
    if (ok) {
      CpuCall(b, &TwinRelease, r, size, 0, out);
      if (i == 0) release_cpu = out[1];
      elsewhere += out[1] != b || (split && out[1] != release_cpu) ? 1 : 0;
      ok = out[0] == 1;
    }
  }
  const uint64_t tsc = rdtsc() - tsc0;
  DisplayString(split ? "stack lock: split class " : "stack lock: class ");
  DisplayUint64(k);
  DisplayString(" requests ");
  DisplayUint64(kTwinRequests);
  DisplayString(" entries ");
  DisplayUint64(LockSum(&LockStat::entries) - e0);
  DisplayString(" trims ");
  DisplayUint64(StackTrims() - t0);
  DisplayString(" contended ");
  DisplayUint64(LockSum(&LockStat::contended) - c0);
  DisplayString(" spin ");
  DisplayUint64(LockSum(&LockStat::spin_ticks) - s0);
  DisplayString(" tsc per request ");
  DisplayUint64(tsc / kTwinRequests);
  DisplayString(" short ");
  DisplayUint64(TwinShortSum(k) - sh0);
  DisplayString(" first take on cpu ");
  DisplayUint64(take_cpu);
  DisplayString(", first release on cpu ");
  DisplayUint64(release_cpu);
  DisplayString(", elsewhere ");
  DisplayUint64(elsewhere);
  DisplayString(", caller cpu ");
  DisplayUint64(ThisCpuIndex());
  if (split) {
    DisplayString(" cpu1 releases ");
    DisplayUint64(OrdLoad64(&gTwinReleases[1][k]) - r0);
  }
  DisplayString("\n");
  return ok;
}
}  // namespace
KRAKEN_SCC_ABI void StackLockTwinMain(SccTcb*, const SccStartBlock*) {
  if (gCpuCount < 4) {
    DisplayString("stack lock: twin skipped (fewer than 4 CPUs)\n");
    SccRtExitProcess(0);
  }
  bool ok = true;
  for (unsigned k = 1; k < kStackTier1Classes && ok; ++k) ok = TwinClass(k, false);
  DisplayString(ok ? "stack lock: twin done\n" : "stack lock: twin FAILED (a take or release refused)\n");
  for (unsigned k = 1; k < kStackTier1Classes && ok; ++k) ok = TwinClass(k, true);
  if (ok) DisplayString("stack lock: split done\n");
  SccRtExitProcess(0);
}
#endif
#endif

#if defined(KRAKEN_STACKB_TEST) && KRAKEN_STACKB_TEST
/* STACKB_TEST (stackb rows, dom_pub_selftest_x64.cc): a fresh thread (alloc_tcb and thread_init done, not spawned)
   moved onto a tier-2 reservation by GrowOnKernelStack's take for c bytes under the caller's HOME (TakeCharged: a
   reuse, a move, a drained top or a fresh one, with its charge) and DomT2Charged; a refusal returns 0 with *why
   (as KRAKEN_DOM_T2_TAKE before its abort; a stop in a move's wait leaves the charge named by the TCB, as there).
   The new top, or 0; *res the reservation. */
uint64_t StackTestTake(SccTcb* t, uint64_t c, uint64_t* res_out, uint32_t* why_out) {
  SccThreadStack* ts = ThreadStackOf(t);
  *res_out = 0;
  if (why_out != nullptr) *why_out = kDomAdmitOk;
  if (ts->reserve_lo != 0 || !StackPoolRelease(t->stack_base, t->stack_top - t->stack_base)) return 0;
  uint64_t res = 0, reused = 0, rec = 0;
  const uint32_t why = TakeCharged(DomGrowHome(), c, &res, &reused, &rec);
  if (why == kDomAdmitOk ? res != 0 : rec != 0) {
    t->kernel_spare2[kDomStackWord] = rec;
    DomT2Charged(t, rec, c, reused);
  }
  if (why_out != nullptr) *why_out = why;
  if (why != kDomAdmitOk || res == 0) return 0;
  ts->reserve_lo = res;
  ts->reserve_hi = res + kReservationBytes;
  ts->committed_lo = ts->reserve_hi;
  if (!Commit(t, ts, ts->reserve_hi - c)) {
    ts->reserve_lo = ts->reserve_hi = ts->committed_lo = 0;
    KRAKEN_DOM_T2_GIVE_BACK(t, res, c)
    return 0;
  }
  t->stack_base = res + kPage;
  t->stack_top = ts->reserve_hi;
  *res_out = res;
  return t->stack_top;
}
void StackTestWord(uint64_t res, uint64_t out[2]) {
  const uint64_t lf = Lock();
  out[0] = gResRec[ResIndex(res)];
  out[1] = gResBytes[ResIndex(res)];
  Unlock(lf);
}
#if KRAKEN_STACKB_TEST == 1
/* The idx row: f free entries naming other, then one naming name (the newest on the ring), each with no bytes;
   StackFreeRec(name) with ClaimRec's visits counted (*visits). True if name's entry was drained and every other one
   still names other; then other's are freed too. False, with nothing left, if a take is refused. */
uint64_t gStackTestIdxRes[kStackTestIdxMax + 1];
bool StackTestIdx(uint64_t name, uint64_t other, uint64_t f, uint64_t* visits) {
  if (f > kStackTestIdxMax) return false;
  for (uint64_t k = 0; k <= f; ++k) {
    gStackTestIdxRes[k] = TakeReservation();
    if (gStackTestIdxRes[k] == 0) {
      while (k > 0) GiveBackReservation(gStackTestIdxRes[--k]);
      return false;
    }
  }
  for (uint64_t k = 0; k < f; ++k) GiveBackReservation(gStackTestIdxRes[k], other, 0);
  GiveBackReservation(gStackTestIdxRes[f], name, 0);
  OrdStore64(&gStackTestClaimVisits, 0);
  StackFreeRec(name);
  *visits = OrdLoad64(&gStackTestClaimVisits);
  uint64_t w[2];
  StackTestWord(gStackTestIdxRes[f], w);
  bool ok = w[0] == kResDrained;
  for (uint64_t k = 0; k < f; ++k) {
    StackTestWord(gStackTestIdxRes[k], w);
    ok = ok && w[0] == other;
  }
  StackFreeRec(other);
  return ok;
}
#endif
void StackTestTrimHold(uint64_t hold) {
  OrdStore64(&gStackTrimHold, hold);
  if (hold == 0) StackTrimKick();
}
uint64_t StackTestDrains() { return OrdLoad64(&gResDrains); }
void StackTestFailAt(uint64_t va) { gMapKeepFailAt = va; }  // a commit's map fails at that page (0: none)
const SccTcb* gStackTestUnitLike = nullptr;
void StackTestUnitLike(const SccTcb* t) { OrdStore64(reinterpret_cast<uint64_t*>(&gStackTestUnitLike), reinterpret_cast<uint64_t>(t)); }
bool StackTestPointARefused(const SccTcb* t) { return t == reinterpret_cast<const SccTcb*>(OrdLoad64(reinterpret_cast<const uint64_t*>(&gStackTestUnitLike))); }
void StackTestStopAt(uint64_t pages) {
  gStackTestStopAt = pages;
  OrdStore64(&gStackTestDrainNow, 0);
}
uint64_t StackTestDrainNow() { return OrdLoad64(&gStackTestDrainNow); }
// t's tier-2 grow for want bytes below its top, as GrowOnKernelStack's (DomT2GrowCharge, Tier2Commit, DomT2Undo),
// its refusal returned instead of the abort.
uint32_t StackTestGrow(SccTcb* t, uint64_t want) {
  SccThreadStack* ts = ThreadStackOf(t);
  const uint32_t why = DomT2GrowCharge(t, ts->reserve_hi, ts->committed_lo, want);
  if (why != kDomAdmitOk) return why;
  if (!Tier2Commit(t, ts, ts->reserve_hi, want)) {
    DomT2Undo(t);
    return kDomAdmitShortBudget;
  }
  return kDomAdmitOk;
}
// A claim on res's word as a drain or a trim holds it (on), or its release (off).
void StackTestClaim(uint64_t res, bool on) {
  const uint64_t lf = Lock();
  ResSetWord(ResIndex(res), on ? gResRec[ResIndex(res)] | kResClaimed : gResRec[ResIndex(res)] & ~kResClaimed);
  Unlock(lf);
}
#if defined(KRAKEN_STACKB_HOLD) && KRAKEN_STACKB_HOLD
// STACKB_HOLD (stack_x64.h): X-drain's held-CPU reads.
uint64_t StackTestDrainedWaiter() { return OrdLoad64(&gStackTestDrainedWaiter); }
void StackTestDrainedWaiterClear() { OrdStore64(&gStackTestDrainedWaiter, 0); }
uint64_t StackTestDrainedTakes() {
  const uint64_t lf = Lock();
  const uint64_t n = gResDrainedTakes;
  Unlock(lf);
  return n;
}
uint64_t StackTestTrimTag() {
  const uint64_t lf = Lock();
  const uint64_t t = gResTrimTag;
  Unlock(lf);
  return t;
}
#endif
// The move rows' reads, under the lock (stack_x64.h, StackTestMoves).
void StackTestMoves(StackTestMoveCounts* m) {
  const uint64_t lf = Lock();
  m->moves = gResMoves;
  m->moved_bytes = gResMovedBytes;
  m->unmapped = gResMoveUnmapped;
  m->drained_takes = gResDrainedTakes;
  m->moved_claimed = gResMovedClaimed;
  m->waits = OrdLoad64(&gResMoveWaits);
  m->waits_stopped = OrdLoad64(&gResMoveWaitsStopped);
  m->trial_refusals = OrdLoad64(&gResTrialRefusals);
  m->reuses = gResReuses;
  m->made = gResMade;
  m->live = gResLive;
  m->live_peak = gResLivePeak;
  m->moving_n = gResMovingN;
  m->unflushed = OrdLoad64(&gStackTestUnflushed);
  m->busy = OrdLoad64(&gStackTestBusyPasses);
  m->free = gResTail - gResTrimEnd;
  m->plain_cle_w = gStackTestMovesCLeW;
  m->plain_cgt_w = gStackTestMovesCGtW;
  m->u_moves = gStackTestMovesU;
  m->ring = gResTail - gResHead;
  Unlock(lf);
}
void StackTestPeakFrom() {
  const uint64_t lf = Lock();
  gResLivePeak = gResLive;
  Unlock(lf);
}
// Conservation's W: the bytes of the free entries whose word names name (claimed ones too), with *held read under
// the same lock section into *h.
uint64_t StackTestFreeBytes(uint64_t name, const uint64_t* held, uint64_t* h) {
  const uint64_t lf = Lock();
  *h = OrdLoad64(held);
  uint64_t w = 0;
  for (uint64_t k = gResTrimEnd; k < gResTail; ++k) {
    const uint64_t i = ResIndex(gResFree[Ring(k)]);
    if ((gResRec[i] & kDomRecordAddrMask) == name) w += gResBytes[i];
  }
  Unlock(lf);
  return w;
}
// Whether a moving slot names name (X-recl, right after the free returns).
bool StackTestMovingNames(uint64_t name) {
  const uint64_t lf = Lock();
  bool named = false;
  for (uint32_t j = 0; j < gCpuCount; ++j) named = named || gResMovingRec[j] == name;
  Unlock(lf);
  return named;
}
void StackTestMoveHold() {
  OrdStore64(&gStackTestMovePopped, 0);
  OrdStore64(&gStackTestReclReturned, 0);
  OrdStore64(&gStackTestHoldBase, OrdLoad64(&gStackTestBusyPasses));  // only this hold's passes end it
  OrdStore64(&gStackTestMoveHold, 1);
}
void StackTestReclReturned() { OrdStore64(&gStackTestReclReturned, 1); }
uint64_t StackTestMovePopped() { return OrdLoad64(&gStackTestMovePopped); }
#endif

#if defined(KRAKEN_DOM_RECLAIM_END) && KRAKEN_DOM_RECLAIM_END == 9
bool StackTestNameRes(uint64_t name) {
  const uint64_t res = TakeReservation();
  if (res == 0) return false;
  const uint64_t top = res + kReservationBytes - kPage;
  if (!MapUnitRange(top, top + kPage)) {
    GiveBackReservation(res);
    return false;
  }
  void DomTestChargeHeld(uint64_t rec, uint64_t bytes);  // dom_alloc_x64.cc: the dead holder's charge, by hand
  DomTestChargeHeld(name, kPage);
  StackResKeep(top, top + kPage);  // held, as a release leaves a reservation's pages
  GiveBackReservation(res, name, kPage);
  return true;
}
#endif
