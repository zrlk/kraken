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
#include "windows_x64.h"  // AllocateStackWindow, kStackWindowBase
#include "x64_mmu.h"
#include "ord_x64.h"  // SpinAcquireIrq32, SpinReleaseIrq32: the pool lock

#ifndef KRAKEN_GROW_REPORT
#define KRAKEN_GROW_REPORT 0
#endif
#ifndef KRAKEN_STACK_NO_ZERO
#define KRAKEN_STACK_NO_ZERO 0
#endif

extern uint64_t gTicksPerUsec;  // stub_x64.cc

namespace {

constexpr uint64_t kPage = 4096;
// The pool's granule: every tier-1 range starts at a multiple of it from the
// pool's base, since the bump cursor only moves by class sizes.
constexpr uint64_t kGranules = kSccStackPoolBytes / kSccStackBytes;
// A tier-2 reservation: a guard page and the cap's bytes.
constexpr uint64_t kReservationBytes = kPage + kSccStackCapBytes;
// The most reservations the stack window holds beside the pool.
constexpr uint64_t kMaxReservations =
    (kStackWindowLimit - kStackWindowBase - kSccStackPoolBytes) / kReservationBytes;

uint64_t gPoolBase = 0;       // 0 until StackPoolInit
uint64_t gPoolCursor = 0;     // offset of the first byte never handed out
uint64_t gPoolCommitted = 0;  // offset of the first byte not committed (only grows)
// Per class k: the head of its free list (linked through each free range's
// first word; free ranges stay committed) and its length.
uint64_t gFreeHead[kStackTier1Classes];
uint64_t gFreeCount[kStackTier1Classes];
uint64_t gLiveRanges = 0;     // tier-1 ranges handed out and not given back
// Per granule: 1 + the class of the live range that starts there, else 0.
// What StackPoolRelease checks a release against.
uint8_t gLive[kGranules];
// Reservations given back at exit, for the next tier-2 thread (their pages
// unmapped and freed; the guard page was never mapped).
uint64_t gResFree[kMaxReservations];
uint64_t gResFreeCount = 0;
uint64_t gResMade = 0, gResLive = 0;  // under the lock
// The pool's lock: taken with an atomic exchange, released with a release
// store, as scc's pool lock. Thread context only (the routines refuse
// handler context, KRAKEN_KABI_GUARD). The invariant: a holder runs with
// interrupts masked on its CPU (IF = 0), so it is never preempted while it
// holds the lock. Lock masks them and Unlock puts IF back as it was. Not
// being on the kernel stack is not enough: kernel-code threads (KernelSpawn's,
// the self-tests' mains, SccTcb::kernel_code) take this lock on their own
// stack, where ThreadPreemptCheck may preempt them, and a waiter on
// the same CPU (scc_rt_exit_thread spins with IF = 0) would then never let
// the holder run again.
uint32_t gPoolLock = 0;
// The holder's IF before Lock masked it (read only by the holder).
uint64_t gPoolLockIf = 0;
#if KRAKEN_THREAD_SELFTEST != 0
// Lock entries from a thread's own stack with interrupts on: each one could
// have been preempted while holding the lock before Lock masked interrupts
// (the self-tests print it).
uint64_t gPoolLockThreadStackIf = 0;
#endif
// Totals over every thread, for the report (atomic, relaxed).
uint64_t gMoves = 0, gTier2Moves = 0, gCommits = 0, gCommitPages = 0, gResPages = 0;
// Ranges zeroed when handed out again (StackPoolTake), their bytes, the TSC
// ticks the zeroing took in all and at most once (atomic, relaxed).
// Per CPU (stat_x64.h): StackPoolTake zeroes after Unlock, in a routine, so
// its CPU is the block's one writer.
struct alignas(64) ZeroStat {
  uint64_t ranges, bytes, ticks, max_ticks;
};
ZeroStat gZero[kMaxCpus];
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

void Lock() {
  // Interrupts masked, then the lock, in one routine (ord_x64.asm).
  uint64_t flags = SpinAcquireIrq32(&gPoolLock);
#if KRAKEN_THREAD_SELFTEST != 0
  if ((flags & kRflagsIf) != 0 && OnThreadStack()) {
    __atomic_fetch_add(&gPoolLockThreadStackIf, 1, __ATOMIC_RELAXED);
  }
#endif
  gPoolLockIf = flags & kRflagsIf;
}
void Unlock() {
  uint64_t restore = gPoolLockIf;
#if KRAKEN_THREAD_SELFTEST != 0
  // The invariant: nothing in the critical section turned interrupts on.
  if ((readrflags() & kRflagsIf) != 0) PANIC("the stack pool's lock is held with interrupts on");
#endif
  SpinReleaseIrq32(&gPoolLock, restore);
}

uint64_t& Next(uint64_t range) { return *reinterpret_cast<uint64_t*>(range); }
uint64_t PageUp(uint64_t n) { return (n + kPage - 1) & ~(kPage - 1); }

/* Unmaps [lo, hi) of the stack window and gives each page that was mapped
   back to the page allocator. */
void UnmapRange(uint64_t lo, uint64_t hi) {
  for (uint64_t va = lo; va < hi; va += kPage) {
    uint64_t pa = Unmap4kPage(va);
    if (pa != 0) PageFree(pa);
  }
}

/* Commits [lo, hi) of the stack window with fresh zeroed unit pages, all or
   none: every page is asked for before any is mapped, and a page that
   another CPU took in between undoes the ones mapped. False, with nothing
   changed, when the pages are not there outside the reserve. A new entry
   (not present to present) needs no TLB invalidation (x64_mmu.cc). */
bool MapUnitRange(uint64_t lo, uint64_t hi) {
  if (!PagesAvailableForUnit((hi - lo) / kPage)) return false;
  for (uint64_t va = lo; va < hi; va += kPage) {
    uint64_t pa = PageAllocForUnit();
    if (pa == 0) {
      UnmapRange(lo, va);
      return false;
    }
    Map4kPage(va, pa, PageType::kWriteBack);
  }
  return true;
}

}  // namespace

void StackPoolInit() {
  if (gPoolBase != 0) PANIC("StackPoolInit: twice");
  gPoolBase = AllocateStackWindow(kSccStackPoolBytes / kPage);  // addresses only
  DisplayString("stack pool: ");
  DisplayUint64(gPoolBase);
  DisplayString(" - ");
  DisplayUint64(gPoolBase + kSccStackPoolBytes);
  DisplayString(", tier-1 classes 16 to 128 KiB\n");
  // The negative control (STACK_NEG=no_zero) goes on: its self-test line
  // says the canary survived, for qemu_smoke.py --stack-neg to check.
  if (!StackPoolSelfTest() && !KRAKEN_STACK_NO_ZERO) PANIC("the stack pool's self-test failed");
}

/* A range given back keeps what its last thread left there until it is
   handed out again; it is zeroed then, after the lock is released (the
   range is the taker's alone by then), so that no thread, of this unit or a
   later one, reads another's stack contents, and every range handed out
   reads as zero, as a fresh one does (its pages come zeroed). Zeroing at the
   take rather than at the release costs nothing for a range never reused.
   STACK_NEG=no_zero (KRAKEN_STACK_NO_ZERO, build.sh) is the negative
   control of the pool's self-test: nothing is zeroed. */
uint64_t StackPoolTake(uint64_t size) {
  int k = ClassOf(size);
  if (k < 0 || gPoolBase == 0) return 0;
  uint64_t base = 0;
  bool reused = false;
  Lock();
  if (gFreeCount[k] > 0) {
    base = gFreeHead[k];
    gFreeHead[k] = Next(base);
    --gFreeCount[k];
    Next(base) = 0;
    reused = true;
  } else if (size <= kSccStackPoolBytes - gPoolCursor) {
    // A range the cursor has not handed out before: its pages not yet
    // committed are committed now, all or none, never by a fault.
    uint64_t lo = gPoolCursor, hi = gPoolCursor + size;
    uint64_t c_lo = lo < gPoolCommitted ? gPoolCommitted : lo;
    if (c_lo >= hi || MapUnitRange(gPoolBase + c_lo, gPoolBase + hi)) {
      if (hi > gPoolCommitted) gPoolCommitted = hi;
      base = gPoolBase + lo;
      gPoolCursor = hi;
    }
  }
  if (base != 0) {
    gLive[(base - gPoolBase) / kSccStackBytes] = static_cast<uint8_t>(k + 1);
    ++gLiveRanges;
  }
  Unlock();
  if (reused && !KRAKEN_STACK_NO_ZERO) {
    uint64_t t0 = rdtsc();
    memset(reinterpret_cast<void*>(base), 0, size);
    uint64_t t = rdtsc() - t0;
    ZeroStat& z = gZero[StatCpu()];
    StatAdd(&z.ranges, 1);
    StatAdd(&z.bytes, size);
    StatAdd(&z.ticks, t);
    StatMax(&z.max_ticks, t);
  }
  return base;
}

bool StackPoolRelease(uint64_t base, uint64_t size) {
  int k = ClassOf(size);
  if (k < 0 || gPoolBase == 0 || base < gPoolBase || base - gPoolBase >= kSccStackPoolBytes ||
      (base - gPoolBase) % kSccStackBytes != 0) {
    return false;
  }
  uint64_t g = (base - gPoolBase) / kSccStackBytes;
  Lock();
  bool ok = gLive[g] == k + 1;
  if (ok) {
    gLive[g] = 0; KRAKEN_DOM_SEG_REFUND(base, size)
    --gLiveRanges;
    Next(base) = gFreeHead[k];
    gFreeHead[k] = base;
    ++gFreeCount[k];
  }
  Unlock();
  return ok;
}

bool StackPoolSelfTest() {
  uint64_t failures = 0;
  auto check = [&](bool ok) { failures += ok ? 0 : 1; };
  uint64_t a = StackPoolTake(kSccStackBytes);
  uint64_t b = StackPoolTake(kSccStackBytes * 2);
  check(a != 0 && b != 0);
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
  check(StackPoolTake(kSccStackBytes) == a);  // handed out again
  // ... and zeroed: none of the canary is left (StackPoolTake).
  bool zeroed = true;
  for (uint64_t w : canary) zeroed = zeroed && *reinterpret_cast<volatile uint64_t*>(w) == 0;
  check(zeroed);
  check(StackPoolRelease(a, kSccStackBytes));
  check(StackPoolRelease(b, kSccStackBytes * 2));
  // Back to the state before the test, apart from the two ranges now on
  // their free lists: take them back off and rewind the cursor. Their pages
  // stay committed (gPoolCommitted), for the next ranges the cursor hands
  // out.
  uint64_t a2 = StackPoolTake(kSccStackBytes), b2 = StackPoolTake(kSccStackBytes * 2);
  check(a2 == a && b2 == b);
  Lock();
  gLive[(a - gPoolBase) / kSccStackBytes] = 0;
  gLive[(b - gPoolBase) / kSccStackBytes] = 0;
  gLiveRanges -= 2;
  gPoolCursor = 0;
  Unlock();
  check(gLiveRanges == 0 && gFreeCount[0] == 0 && gFreeCount[1] == 0);
  // The test's own zeroing is not the units' (StackReport).
  for (ZeroStat& z : gZero) z = ZeroStat{};
  DisplayString("stack pool self-test: reused range zeroed ");
  DisplayString(zeroed ? "yes" : "NO");
  DisplayString(", failures ");
  DisplayUint64(failures);
  DisplayString("\n");
  return failures == 0;
}

KRAKEN_SCC_ABI uint64_t SccRtStackTake(uint64_t size) {
  uint64_t ret = UnitReturnAddress();
  if (ClassOf(size) < 0) UnitFault(kSccRtStackTake, ret, "not a tier-1 stack size class");
  KRAKEN_DOM_GROW_CHARGE(size, ret) uint64_t base = StackPoolTake(size);
  KRAKEN_DOM_SEG_TAKEN(base, size) if (base == 0) UnitAbort(kAbortStack, ret);  // as scc's exhausted pool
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

/* ----------------------------------------------------------------------
 * scc_rt_grow (slot 10): tier 1
 *
 * The kernel's twin of scc's compiled growF (Scc/Lower/Runtime.lean:382-524
 * at cd4a2024; the protocol is Scc/IR/StackMap.lean, "The move"), step for
 * step, with the same entry and the same results. Entered from the unit's
 * scc_rt_morestack (Scc/Emit/X64Func.lean:538-557): fp = morestack's frame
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
 * Reads go to the old range and writes to the new one, as in growF, so the
 * old range stays as it was until step 12, the one switch point: until then
 * the thread's TCB names the old range and the old range is whole. Between
 * step 5 and step 12 the thread's SccThreadStack::move says so (copying, old
 * range, new range, delta), for a collector that later needs to know; no
 * collection runs while a thread is in the stack routines (spec v3.6).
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

// A descriptor word relative to its own address (gctab_x64.h).
uint64_t RelWord(const int64_t* w) {
  return reinterpret_cast<uint64_t>(w) + static_cast<uint64_t>(*w);
}

uint64_t Load(uint64_t a) { return *reinterpret_cast<const uint64_t*>(a); }
void Store(uint64_t a, uint64_t v) { *reinterpret_cast<uint64_t*>(a) = v; }

/* Commits [lo, committed_lo) of ts's reservation (unit pages, all or none,
   before any is mapped) and lowers tcb's stack_limit to lo + kRawStackMargin. False,
   with nothing changed, when the pages are not there outside the
   reserve. With map false (only the negative control's) the limit moves
   and no page is mapped. */
bool Commit(SccTcb* tcb, SccThreadStack* ts, uint64_t lo, bool map = true) {
  if (lo >= ts->committed_lo) return true;
  uint64_t pages = (ts->committed_lo - lo) / kPage;
  if (map && !MapUnitRange(lo, ts->committed_lo)) return false;
  ts->committed_lo = lo;
  tcb->stack_limit = lo + kRawStackMargin;
  ++ts->commits;
  ts->commit_pages += pages;
  __atomic_fetch_add(&gCommits, 1, __ATOMIC_RELAXED);
  __atomic_fetch_add(&gCommitPages, pages, __ATOMIC_RELAXED);
  __atomic_fetch_add(&gResPages, pages, __ATOMIC_RELAXED);
  return true;
}

/* Tier 2's commit: at least `want` bytes below top, and at least
   twice what is committed now, capped at the reservation.
   THREAD_NEG=no_commit (KRAKEN_THREAD_NEG=2, build.sh) is the negative
   control: this commit moves the limit without mapping the pages, so the
   unit's first store below the old committed pages must end the unit with
   a trap (never a hang, never a page made by the fault). */
bool Tier2Commit(SccTcb* tcb, SccThreadStack* ts, uint64_t top, uint64_t want) {
  uint64_t c = top - ts->committed_lo;
  uint64_t nc = PageUp(want) > 2 * c ? PageUp(want) : 2 * c;
  if (nc > kSccStackCapBytes) nc = kSccStackCapBytes;
  return Commit(tcb, ts, top - nc, KRAKEN_THREAD_NEG != 2);
}

/* A reservation's addresses: one given back by an exited thread, else
   fresh ones from the stack window (a full window is a PANIC there). */
uint64_t TakeReservation() {
  Lock();
  uint64_t res = gResFreeCount > 0 ? gResFree[--gResFreeCount] : 0;
  if (res == 0) {
    res = AllocateStackWindow(kReservationBytes / kPage);
    ++gResMade;
  }
  ++gResLive;
  Unlock();
  return res;
}

void GiveBackReservation(uint64_t res) {
  Lock();
  if (gResFreeCount >= kMaxReservations) PANIC("GiveBackReservation: more than were made");
  gResFree[gResFreeCount++] = res;
  --gResLive;
  Unlock();
}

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
  if (fp < base || fp >= top || fp % 8 != 0) UnitFault(kSccRtGrow, ret, "fp is not on the thread's stack");
  out[0] = out[1] = out[2] = 0;
  if (ts->reserve_lo != 0) {
    // Tier 2: commit, never move; (0, 0, 0) tells morestack nothing moved.
    uint64_t want = (top - fp) + need + kRawStackMargin;
    if (want > kSccStackCapBytes) UnitAbort(kAbortStack, ret);
    KRAKEN_DOM_T2_GROW(tcb, ts, top, want, ret) if (!Tier2Commit(tcb, ts, top, want)) KRAKEN_DOM_T2_UNDO(tcb) UnitAbort(kAbortStack, ret);  // all or none: nothing changed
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
  if (ns > kSccStackCapBytes) UnitAbort(kAbortStack, ret);
  // 5
  bool tier2 = ns >= kStackTier2Bytes;
  uint64_t nb;
  if (!tier2) {
    KRAKEN_DOM_GROW_CHARGE(ns, ret) nb = StackPoolTake(ns);
    KRAKEN_DOM_SEG_TAKEN(nb, ns) if (nb == 0) UnitAbort(kAbortStack, ret);  // as scc's exhausted pool
  } else {
    // The reservation, its top committed first (all or none, before
    // the thread's state changes): c = max(the live stack + need + margin,
    // twice the old size), whole pages, so the copy (step 7) never faults.
    uint64_t res = TakeReservation();
    nb = res + kPage;  // above the guard page
    ns = kSccStackCapBytes;
    uint64_t live = (top - fp) + need + kRawStackMargin;
    uint64_t c = PageUp(live) > 2 * size ? PageUp(live) : 2 * size;
    if (c > ns) c = ns;
    ts->committed_lo = nb + ns;
    uint64_t limit = tcb->stack_limit;
    KRAKEN_DOM_T2_CHARGE(tcb, ts, c, res, ret) if (!Commit(tcb, ts, nb + ns - c)) {
      ts->committed_lo = 0; KRAKEN_DOM_T2_REFUND(tcb, c)
      tcb->stack_limit = limit;
      GiveBackReservation(res);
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
  uint64_t frames = 0, unknown = 0, rewritten = 0;
  for (uint64_t p = fp;;) {
    uint64_t s = Load(p);
    if (s < base || s >= top) break;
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
    if (e == nullptr) {
      ++unknown;
    } else {
      for (uint64_t i = 0; i < e->n_stack; ++i) {
        uint64_t addr = s + offs[e->first + i];  // offsets are signed: mod 2^64
        uint64_t v = Load(addr);
        if (v >= base && v < top) {
          Store(addr + delta, v + delta);
          ++rewritten;
        }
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
  __atomic_fetch_add(&gMoves, 1, __ATOMIC_RELAXED);
  if (tier2) __atomic_fetch_add(&gTier2Moves, 1, __ATOMIC_RELAXED);
  out[0] = delta;
  out[1] = base;
  out[2] = size;
  uint64_t cycles = rdtsc() - t0;
  if (tier2) ++ts->tier2_moves;
  if (top - fp > ts->max_live) ts->max_live = top - fp;
  if (frames > ts->max_frames) ts->max_frames = frames;
  if (cycles > ts->max_cycles) ts->max_cycles = cycles;
  ts->unlisted += unknown;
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
  DisplayString(", unlisted ");
  DisplayUint64(unknown);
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
    uint64_t pages = (ts->reserve_hi - ts->committed_lo) / kPage; KRAKEN_DOM_T2_REFUND(t, ts->reserve_hi - ts->committed_lo)
    UnmapRange(ts->committed_lo, ts->reserve_hi);
    __atomic_fetch_sub(&gResPages, pages, __ATOMIC_RELAXED);
    GiveBackReservation(ts->reserve_lo);
    ts->reserve_lo = ts->reserve_hi = ts->committed_lo = 0;
  } else if (!StackPoolRelease(t->stack_base, t->stack_top - t->stack_base)) {
    return false;
  }
  t->stack_base = t->stack_top = t->stack_limit = 0;
  return true;
}

const char* StackFaultWhere(uint64_t cr2) {
  if (cr2 < kStackWindowBase || cr2 >= kStackWindowLimit) return nullptr;
  // Whether the page is there is read from the page tables, not from the
  // kernel's records, which a broken commit would have wrong.
  bool mapped = IsMapped4k(cr2 & ~(kPage - 1));
  if (gPoolBase != 0 && cr2 >= gPoolBase && cr2 < gPoolBase + kSccStackPoolBytes) {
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
  Lock();
  c.live_ranges = gLiveRanges;
  for (unsigned k = 0; k < kStackTier1Classes; ++k) c.free_ranges += gFreeCount[k];
  c.pool_cursor = gPoolCursor;
  c.pool_committed = gPoolCommitted;
  c.reservations_live = gResLive;
  c.reservations_made = gResMade;
#if KRAKEN_THREAD_SELFTEST != 0
  c.lock_thread_stack_if = __atomic_load_n(&gPoolLockThreadStackIf, __ATOMIC_RELAXED);
#endif
  Unlock();
  c.reservation_pages = __atomic_load_n(&gResPages, __ATOMIC_RELAXED);
  c.moves = __atomic_load_n(&gMoves, __ATOMIC_RELAXED);
  c.tier2_moves = __atomic_load_n(&gTier2Moves, __ATOMIC_RELAXED);
  c.commits = __atomic_load_n(&gCommits, __ATOMIC_RELAXED);
  c.commit_pages = __atomic_load_n(&gCommitPages, __ATOMIC_RELAXED);
  return c;
}

#if KRAKEN_THREAD_SELFTEST == 4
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

void StackReport() {
  StackCounts n = StackGetCounts();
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
    DisplayString(", reservations ");
    DisplayUint64(n.reservations_live);
    DisplayString(" live of ");
    DisplayUint64(n.reservations_made);
    DisplayString("\n");
  }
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
  DisplayString(", unlisted ");
  DisplayUint64(ts->unlisted);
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
