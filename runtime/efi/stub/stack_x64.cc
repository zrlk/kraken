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
#include "windows_x64.h"  // AllocateStackWindow, kStackWindowBase, kPoolWindowBase
#include "x64_mmu.h"
#include "ord_x64.h"  // SpinAcquireIrq32, SpinReleaseIrq32: the pool lock
#include "smp_ord_x64.h"  // Xadd64: the counts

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
#ifndef KRAKEN_STACK_CACHE_NEG
#define KRAKEN_STACK_CACHE_NEG 0  // STACK_NEG=no_cas (1) or no_zero_cached (2), build.sh
#endif

extern uint64_t gTicksPerUsec;  // stub_x64.cc

namespace {

constexpr uint64_t kPage = 4096;
// A tier-2 reservation: a guard page and the cap's bytes.
constexpr uint64_t kReservationBytes = kPage + kSccStackCapBytes;
// The most reservations the stack window holds (stack_x64.h: 8191).
constexpr uint64_t kMaxReservations =
    (kStackWindowLimit - kStackWindowBase) / kReservationBytes;
static_assert(kMaxReservations == 8191);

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
#if KRAKEN_THREAD_SELFTEST == 4
uint64_t gMapKeepFailAt = 0;  // StackMapKeep's undo and the table refusal: the page whose allocation fails, or 0
#endif
// Reservations given back at exit, a ring (counters mod kMaxReservations; rule L, end): [gResHead, gResPrevMark) trimmed
// under tags <= gResPrevTag, [gResPrevMark, gResTrimEnd) trimmed under tags <= gResTrimTag, [gResTrimEnd, gResTail) free
uint64_t gResFree[kMaxReservations];  // with their pages kept mapped (stack_x64.h; the guard page never is), newest last
uint64_t gResHead = 0, gResPrevMark = 0, gResTrimEnd = 0, gResTail = 0, gResTrimBusy = 0, gResPrevTag = 0, gResTrimTag = 0;
uint64_t gResMade = 0, gResLive = 0, gResTrimReuses = 0, gResSelfGates = 0;  // under the lock (rule L, end: reuses, self-gates)
// The per-CPU class-0 cache (stack_x64.h): kStackCacheMax ranges per CPU at most, refilled
// kStackCacheBatch at a time. Only the CPU that owns a block reads or writes it, with interrupts
// masked, apart from StackGetCounts' sums (OrdLoad64 of n and live, exact once the CPUs are quiet).
struct alignas(64) StackCache {
  uint64_t n;                  // ranges held, r[0 .. n), newest last
  uint64_t r[kStackCacheMax];  // a range's base, | 1 if it was handed out before (zeroed at its take)
  uint64_t live;               // class-0 takes less releases on this CPU, mod 2^64 (only the sum counts)
};
StackCache gStackCache[kMaxCpus];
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

void Lock() {
  // Interrupts masked, then the lock, in one routine (ord_x64.asm).
  uint64_t flags = SpinAcquireIrq32(&gPoolLock);
#if KRAKEN_THREAD_SELFTEST != 0
  if ((flags & kRflagsIf) != 0 && OnThreadStack()) {
    Xadd64(&gPoolLockThreadStackIf, 1);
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

/* Up to kStackCacheBatch class-0 ranges into c, which is empty: from the class-0 free list,
   else fresh from the cursor, their own pages committed for the whole batch at once (one
   KRAKEN_POOL_MAP_RANGE). A batch stays within the granules the tables already cover, so it
   maps no table page; one range, as a take without the cache, covers the tables itself. If
   the batch's commit fails, one range is committed as that take would be, so a take is refused
   exactly when it would be without the cache (a batch asks for all its missing pages first,
   StackMapKeep, so it can fail where one range would not). Pages a failed batch commit mapped
   stay held, and the commits after it zero and take them (StackMapKeep). Under the lock, from
   the owner, with interrupts masked. */
void CacheRefill(StackCache* c) {
  Lock();
  while (c->n < kStackCacheBatch && gFreeCount[0] > 0) {
    const uint64_t b = gFreeHead[0];
    gFreeHead[0] = Next(b);
    --gFreeCount[0];
    Next(b) = 0;
    c->r[c->n++] = b | 1;
  }
  const uint64_t room = (gPoolBytes - gPoolCursor) / kSccStackBytes, at = gPoolCursor / kSccStackBytes;
  const uint64_t covered = gLiveTop < KRAKEN_DOM_SEG_GRANULES ? gLiveTop : KRAKEN_DOM_SEG_GRANULES;
  uint64_t batch = covered > at ? covered - at : 0;
  batch = batch < room ? batch : room;
  batch = batch < kStackCacheBatch ? batch : kStackCacheBatch;
  for (uint64_t want = batch >= 2 ? batch : 1; c->n == 0 && want != 0 && room != 0; want = want == 1 ? 0 : 1) {
    const uint64_t lo = gPoolCursor, hi = gPoolCursor + want * kSccStackBytes;
    const uint64_t c_lo = lo < gPoolCommitted ? gPoolCommitted : lo;
    if (TablesCover(hi / kSccStackBytes) && (c_lo >= hi || KRAKEN_POOL_MAP_RANGE(gPoolBase + c_lo, gPoolBase + hi))) {
      if (hi > gPoolCommitted) gPoolCommitted = hi;
      gPoolCursor = hi;
      for (uint64_t a = hi; a > lo;) {
        a -= kSccStackBytes;
        c->r[c->n++] = gPoolBase + a;
      }
    }
  }
  Unlock();
}

/* c is full: its oldest kStackCacheMax - kStackCacheMax / 2 ranges go onto the class-0 free
   list (under the lock) and it keeps the newest half, so a CPU that only releases takes the
   lock once per kStackCacheMax - kStackCacheMax / 2 releases. From the owner, interrupts
   masked. */
void CacheSpill(StackCache* c) {
  constexpr uint64_t m = kStackCacheMax - kStackCacheMax / 2;
  Lock();
  for (uint64_t i = 0; i < m; ++i) {
    const uint64_t b = c->r[i] & ~uint64_t{1};
    Next(b) = gFreeHead[0];
    gFreeHead[0] = b;
    ++gFreeCount[0];
  }
  Unlock();
  for (uint64_t i = m; i < c->n; ++i) c->r[i - m] = c->r[i];
  c->n -= m;
}

/* A class-0 range from this CPU's cache, refilled when empty: its base, | 1 if it was handed
   out before (the caller zeroes it), or 0 when the pool has none left or its pages cannot be
   had. Its gLive byte is stored here, outside the lock: the range is this CPU's alone (from its
   cache, or from a batch it took under the lock), so that byte has one writer. */
uint64_t CacheTake() {
  const uint64_t f = IrqSaveCli();
  StackCache* c = &gStackCache[ThisCpuIndex()];
  if (c->n == 0) CacheRefill(c);
  uint64_t e = 0;
  if (c->n > 0) {
    e = c->r[--c->n];
    gLive[((e & ~uint64_t{1}) - gPoolBase) / kSccStackBytes] = 1;
    ++c->live;
  }
  IrqRestore(f);
  return e;
}

/* gLive[g]: 1 -> 0 by a locked compare-and-swap of the aligned quadword that holds it, so of
   two releases of one class-0 range exactly one claims it, and a granule whose byte is not 1
   (not live, or the start of a larger class's range) is refused, as under the lock. The other
   bytes of that quadword are other granules', written by their own owners (plain byte stores)
   or under the lock: a store between the load and the swap fails the swap, which retries. */
#if KRAKEN_STACK_CACHE_NEG == 1
/* STACK_NEG=no_cas: the claim is a plain test and a plain store. A release of the range the
   double release armed (gNoCasHold) waits between them (at most 100 ms) until a second one has
   passed its test too, so the two both claim it: THREAD_SELFTEST=4's double release must FAIL. */
uint64_t gNoCasTested = 0;  // releases of gNoCasHold's range only
bool ClaimLive(uint64_t g) {
  if (gLive[g] != 1) return false;
  const bool held = gPoolBase + g * kSccStackBytes == OrdLoad64(&gNoCasHold);
  const uint64_t until = rdtsc() + gTicksPerUsec * 100000; if (held) Xadd64(&gNoCasTested, 1);
  while (held && OrdLoad64(&gNoCasTested) < 2 && rdtsc() < until) cpu_relax();
  gLive[g] = 0;
  return true;
}
#else
bool ClaimLive(uint64_t g) {
  uint64_t* w = reinterpret_cast<uint64_t*>(reinterpret_cast<uint64_t>(gLive) + (g & ~uint64_t{7}));
  const uint64_t sh = (g & 7) * 8;
  for (;;) {
    const uint64_t v = OrdLoad64(w);
    if (((v >> sh) & 0xFF) != 1) return false;
    if (Cas64(w, v, v & ~(uint64_t{0xFF} << sh)) == v) return true;
  }
}
#endif

/* A class-0 range given back: claimed (ClaimLive), its charge refunded after the claim (the
   claim makes this CPU the range's one releaser), then kept in this CPU's cache, half the
   cache spilled first when it is full. A granule at or past gPoolCommitted (it only grows)
   was never handed out and is refused before gLive is read. */
bool CacheRelease(uint64_t base, uint64_t g) {
  if (base - gPoolBase >= OrdLoad64(&gPoolCommitted)) return false;
  const uint64_t f = IrqSaveCli();
  const bool ok = ClaimLive(g);
  if (ok) {
    KRAKEN_DOM_SEG_REFUND(base, kSccStackBytes)
    StackCache* c = &gStackCache[ThisCpuIndex()];
    --c->live; KRAKEN_STACK_NEG_LOSE_BEGIN
    if (c->n == kStackCacheMax) CacheSpill(c);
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

void StackPoolInit() {
  if (gPoolBase != 0) PANIC("StackPoolInit: twice");
  // One window per 512 GiB of the memory the page allocator spans, at least
  // one: more pool than memory can never be committed, so the pool's
  // addresses never bind before memory does (below 251 windows, 125.5 TiB).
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
  // The tables' addresses come from entry 256's bump (AllocateUpperVirtualAddress, 512 GiB, shared
  // with kernel stacks and device windows): 32 MiB of gLive per window, and with DOMAINS 2 x 256 MiB
  // of charge words, so at most about 136 GiB at 251 windows.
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
  // STACK_NEG=no_mem (KRAKEN_STACK_NO_MEM, build.sh): every take fails, as when
  // no frame is left to commit a range's pages.
  if (k < 0 || gPoolBase == 0 || KRAKEN_STACK_NO_MEM) return 0;
  uint64_t base = 0;
  bool reused = false;
  if (k == 0) {
    const uint64_t e = CacheTake();
    base = e & ~uint64_t{1};
    // STACK_NEG=no_zero_cached (KRAKEN_STACK_CACHE_NEG 2): a cached range handed out again is not
    // zeroed; the pool's self-test must find its canary (its release and take go through the cache).
    reused = (e & 1) != 0 && KRAKEN_STACK_CACHE_NEG != 2;
  } else {
    Lock();
    if (gFreeCount[k] > 0) {
      base = gFreeHead[k];
      gFreeHead[k] = Next(base);
      --gFreeCount[k];
      Next(base) = 0;
      reused = true;
    } else if (size <= gPoolBytes - gPoolCursor) {
      // A range the cursor has not handed out before: the tables' pages for its
      // granules, then its own pages not yet committed, are committed now, all
      // or none each, never by a fault. A page of either that cannot be had
      // refuses the take; table pages committed before a refused range stay
      // (they cover the granules the cursor hands out next).
      uint64_t lo = gPoolCursor, hi = gPoolCursor + size;
      uint64_t c_lo = lo < gPoolCommitted ? gPoolCommitted : lo;
      if (TablesCover(hi / kSccStackBytes) && (c_lo >= hi || KRAKEN_POOL_MAP_RANGE(gPoolBase + c_lo, gPoolBase + hi))) {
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
  uint64_t g = (base - gPoolBase) / kSccStackBytes;
  if (k == 0) return CacheRelease(base, g);
  Lock();
  // Past gPoolCommitted no range was ever handed out, and gLive's page there
  // may not be mapped: refused without reading it.
  bool ok = base - gPoolBase < gPoolCommitted && gLive[g] == k + 1;
  if (ok) {
    gLive[g] = 0; KRAKEN_DOM_SEG_REFUND(base, size)
    --gLiveRanges; KRAKEN_STACK_NEG_LOSE_BEGIN
    Next(base) = gFreeHead[k];
    gFreeHead[k] = base;
    ++gFreeCount[k]; KRAKEN_STACK_NEG_LOSE_END
  }
  Unlock();
  return ok;
}

bool StackPoolSelfTest() {
  uint64_t failures = 0;
  auto check = [&](bool ok) { failures += ok ? 0 : 1; };
  // The window StackPoolInit sized: whole consecutive entries from 261.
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
    // At boot only (StackPoolInit, no other CPU or thread holds a range): a came from this CPU's
    // cache with the rest of its batch, so the cache is emptied too (its ranges were never handed
    // out but a, which a2's take zeroed) and the rewound cursor hands them out again, fresh.
    Lock();
    gLive[(a - gPoolBase) / kSccStackBytes] = 0;
    gLive[(b - gPoolBase) / kSccStackBytes] = 0;
    gLiveRanges -= 1;
    StackCache* c = &gStackCache[ThisCpuIndex()];
    --c->live;
    c->n = 0;
    gPoolCursor = 0;
    Unlock();
  }
  check(gLiveRanges == 0 && gStackCache[ThisCpuIndex()].live == 0 && gStackCache[ThisCpuIndex()].n == 0 &&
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
bool Commit(SccTcb* tcb, SccThreadStack* ts, uint64_t lo, bool map = true) {
  if (lo >= ts->committed_lo) return true;
  uint64_t pages = (ts->committed_lo - lo) / kPage;
  KRAKEN_BUMP_NEG_ARM() if (map && !KRAKEN_T2_MAP_RANGE(lo, ts->committed_lo)) return false;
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
bool Tier2Commit(SccTcb* tcb, SccThreadStack* ts, uint64_t top, uint64_t want) {
  uint64_t c = top - ts->committed_lo;
  uint64_t nc = PageUp(want) > 2 * c ? PageUp(want) : 2 * c;
  if (nc > kSccStackCapBytes) nc = kSccStackCapBytes;
  return Commit(tcb, ts, top - nc, KRAKEN_THREAD_NEG != 2);
}

/* A reservation's addresses: the newest given back with its pages (not the one the trimmer works on), else a
   trimmed one (TakeTrimmed), else fresh ones from the stack window; 0 when the window is full. */
uint64_t TakeTrimmed(); uint64_t TakeReservation() {  // TakeTrimmed: rule L, end
  Lock();
  uint64_t res = gResTail - gResTrimEnd > gResTrimBusy ? gResFree[--gResTail % kMaxReservations] : 0;
  if (res == 0 && (res = TakeTrimmed()) != 0) ++gResTrimReuses;
  if (res == 0 && gResMade < kMaxReservations) {
    res = AllocateStackWindow(kReservationBytes / kPage); ++gResMade;  // within the window: kMaxReservations fit
  }
  if (res != 0) ++gResLive;
  Unlock();
  return res;
}

void GiveBackReservation(uint64_t res) {
  Lock(); KRAKEN_STACK_NEG_LOSE_RES  // on Lock()'s line: no __LINE__ below moves
  if (gResTail - gResHead >= kMaxReservations) PANIC("GiveBackReservation: more than were made");
  gResFree[gResTail++ % kMaxReservations] = res;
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
  if (fp < base || fp > top - 16 || fp % 8 != 0) UnitFault(kSccRtGrow, ret, "fp is not on the thread's stack");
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
    uint64_t res = TakeReservation(); if (res == 0) UnitAbort(kAbortStack, ret);  // the window full: the unit's end, not the kernel's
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
    uint64_t pages = (ts->reserve_hi - ts->committed_lo) / kPage; KRAKEN_DOM_T2_REFUND(t, ts->reserve_hi - ts->committed_lo)
    StackResKeep(ts->committed_lo, ts->reserve_hi);
    Xadd64(&SSt()->res_pages, 0 - pages);
    GiveBackReservation(ts->reserve_lo);
    ts->reserve_lo = ts->reserve_hi = ts->committed_lo = 0;
  } else if (!StackPoolRelease(t->stack_base, t->stack_top - t->stack_base)) {
    return false;
  }
  t->stack_base = t->stack_top = t->stack_limit = 0;
  return true;
}

const char* StackFaultWhere(uint64_t cr2) {
  const bool pool = gPoolBase != 0 && cr2 >= gPoolBase && cr2 - gPoolBase < gPoolBytes;
  if (!pool && (cr2 < kStackWindowBase || cr2 >= kStackWindowLimit)) return nullptr;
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
  Lock();
  c.live_ranges = gLiveRanges;
  for (unsigned k = 0; k < kStackTier1Classes; ++k) {
    c.free_ranges += gFreeCount[k];
    c.pool_free_bytes += gFreeCount[k] * (kSccStackBytes << k);
  }
  // The per-CPU caches, summed: free (cached) ranges and each CPU's class-0 takes less releases.
  for (uint32_t i = 0; i < kMaxCpus; ++i) {
    const uint64_t n = OrdLoad64(&gStackCache[i].n);
    c.cached_ranges += n;
    c.live_ranges += OrdLoad64(&gStackCache[i].live);
  }
  c.free_ranges += c.cached_ranges;
  c.pool_free_bytes += c.cached_ranges * kSccStackBytes;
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
  Unlock();
  c.reservation_pages = SSum(&StackStat::res_pages); StackHeldCounts(&c);
  c.moves = SSum(&StackStat::moves);
  c.tier2_moves = SSum(&StackStat::tier2_moves);
  c.commits = SSum(&StackStat::commits);
  c.commit_pages = SSum(&StackStat::commit_pages);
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
    DisplayUint64(n.reservations_made); KRAKEN_T2_CAP_PRINT(n)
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
  Lock();
  ++gStackExitsReleased;
  Unlock();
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
  if (!PagesAvailableForUnit(missing) || (missing != 0 && !BumpTablesForUnit(lo, hi - lo))) return false;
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
#if KRAKEN_THREAD_SELFTEST == 4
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
  c->reused_pages = SSum(&StackStat::reused_pages); KRAKEN_T2_CAP_COUNTS(c)
}

#if KRAKEN_THREAD_SELFTEST == 4
/* The held pages the free reservations have: every mapped page of each (THREAD_SELFTEST=4, at
   the end, with no reservation live). */
uint64_t StackSelfTestHeldScan() {
  Lock();
  uint64_t n = 0;
  for (uint64_t i = gResHead; i < gResTail; ++i) {  // trimmed ones included (they must have none)
    for (uint64_t va = gResFree[i % kMaxReservations] + kPage; va < gResFree[i % kMaxReservations] + kReservationBytes; va += kPage) {
      n += IsMapped4k(va) ? 1 : 0;
    }
  }
  Unlock();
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
  ok = !KRAKEN_T2_UNDO_MAP(lo, hi) && ok;
  gMapKeepFailAt = 0;
  ok = ok && SSum(&StackStat::held_pages) == h0 + 2 && !IsMapped4k(lo) && !IsMapped4k(lo + kPage) &&
       IsMapped4k(lo + 2 * kPage) && IsMapped4k(lo + 3 * kPage);
  if (ok) {
    Store(lo + 2 * kPage, 0x5a5a5a5a5a5a5a5a);
    Store(lo + 3 * kPage + 8, 0x5a5a5a5a5a5a5a5a);
  }
  ok = KRAKEN_T2_UNDO_MAP(lo, hi) && ok;
  for (uint64_t va = lo; va < hi; va += kPage) ok = ok && IsMapped4k(va);
  ok = ok && SSum(&StackStat::held_pages) == h0 && Load(lo + 2 * kPage) == 0 && Load(lo + 3 * kPage + 8) == 0;
  uint64_t lo2 = hi, hi2 = lo2 + 4 * kPage;
  ok = KRAKEN_T2_UNDO_MAP(lo2 + 2 * kPage, hi2) && ok;
  StackResKeep(lo2 + 2 * kPage, hi2);
  uint64_t h1 = SSum(&StackStat::held_pages), r1 = SSum(&StackStat::reused_pages);
  ok = ok && h1 == h0 + 2;
  gMapKeepFailAt = lo2 + kPage;
  ok = !KRAKEN_T2_UNDO_MAP(lo2, hi2) && ok;
  gMapKeepFailAt = 0;
  ok = ok && SSum(&StackStat::held_pages) == h1 && SSum(&StackStat::reused_pages) == r1 && !IsMapped4k(lo2) &&
       !IsMapped4k(lo2 + kPage) && IsMapped4k(lo2 + 2 * kPage) && IsMapped4k(lo2 + 3 * kPage);
  ok = KRAKEN_T2_UNDO_MAP(lo2, hi2) && ok;
  ok = ok && SSum(&StackStat::held_pages) == h0 && SSum(&StackStat::reused_pages) == r1 + 2;
  StackResKeep(lo, hi2);
  GiveBackReservation(res);
  return ok && SSum(&StackStat::held_pages) == h0 + 8;
}
#endif
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
/* The held-stack cap, DOMAINS (build.sh HELD_STACK_CAP, in bytes; DomainInit reserves it in the
   root's budget, domain_x64.cc): the tier-2 stack pages mapped fresh in the stack window, each
   counted once. Only rule L's trim unmaps a window page, and it takes the page off this count as
   it takes it off held_pages (TrimOne, KRAKEN_TRIM_CAP_GIVE), so each counted page stays either
   committed in a live reservation (res_pages) or held (held_pages): t2 cap pages = reservation
   pages + held pages, provided no tier-1 pool commit failed part way (StackMapKeep keeps that
   commit's pages held, and the pool's pages are not counted here). Taking a held page does not change the count; a
   page that leaves the window must leave this count as it leaves held_pages. One global word (a
   cap: HeldCapTake compares Xadd64's result), updated with Xadd64 and read with OrdLoad64. */
namespace {
uint64_t gT2CapPages = 0;
uint64_t gT2CapSaid = 0;  // 1 once a refusal printed the cap line: read first, so only the first refusals write it

/* n more pages under the cap: Xadd64 returns the count before the add; over the cap, the add is
   undone, the first refusal prints the cap line, and the take is refused. Two takes racing near
   the cap may both be refused (each sees the other's add); neither passes it.
   THREAD_NEG=cap_no_check (KRAKEN_THREAD_NEG=21) never refuses. */
bool HeldCapTake(uint64_t n) {
  uint64_t old = Xadd64(&gT2CapPages, n);
#if KRAKEN_THREAD_NEG == 21
  (void)old;
  (void)gT2CapSaid;
#else
  if (old + n > KRAKEN_HELD_STACK_CAP / kPage) {
    Xadd64(&gT2CapPages, 0 - n);
    if (OrdLoad64(&gT2CapSaid) == 0 && Xchg64(&gT2CapSaid, 1) == 0) {
      DisplayString("stack: held-stack cap ");
      DisplayUint64(KRAKEN_HELD_STACK_CAP);
      DisplayString(" bytes reached, a tier-2 commit refused\n");
    }
    return false;
  }
#endif
  return true;
}

uint64_t MappedPages(uint64_t lo, uint64_t hi) {
  uint64_t n = 0;
  for (uint64_t va = lo; va < hi; va += kPage) n += IsMapped4k(va) ? 1 : 0;
  return n;
}
}  // namespace

/* A tier-2 commit's map (Commit; stack_x64.h, KRAKEN_T2_MAP_RANGE): the pages of [lo, hi) not
   mapped yet are taken under the cap first, then StackMapKeep maps them and takes the held ones.
   When it fails, the pages it did not map go back to the cap; those it mapped stay held, and
   counted. Only the reservation's own thread commits in it, so no other CPU maps a page of
   [lo, hi) in between. THREAD_NEG=cap_fail_keep (KRAKEN_THREAD_NEG=22) gives nothing back. */
bool StackMapKeepTier2(uint64_t lo, uint64_t hi) {
  uint64_t before = MappedPages(lo, hi);
  uint64_t missing = (hi - lo) / kPage - before;
  if (!HeldCapTake(missing)) return false;
  if (StackMapKeep(lo, hi)) return true;
#if KRAKEN_THREAD_NEG != 22
  Xadd64(&gT2CapPages, 0 - (missing - (MappedPages(lo, hi) - before)));
#endif
  return false;
}

void StackT2CapCounts(StackCounts* c) { c->t2_cap_pages = OrdLoad64(&gT2CapPages); }

/* StackReport's tail (stack_x64.h, KRAKEN_T2_CAP_PRINT): held pages, then the cap's count,
   which qemu_smoke --held-cap-equal compares once no reservation is live. */
void StackT2CapPrint(const StackCounts& c) {
  DisplayString(", held pages ");
  DisplayUint64(c.held_pages);
  DisplayString(", t2 cap pages ");
  DisplayUint64(c.t2_cap_pages);
}
#endif

/* Rule L's first user, the tier-2 trim (T = 0, no knob). A released reservation keeps its
   pages mapped (held, StackResKeep); the trimmer, a kernel thread on the boot CPU (the plan's home: the boot CPU,
   since no CPU runs a T-c driver; a T-c bind must move it or refuse that CPU), takes the oldest free reservation
   (gResTrimEnd; gResTrimBusy keeps a take from it meanwhile), and outside the lock unmaps its pages from the top
   down (Unmap4kPage: a NASM leaf clear and the local INVLPG, IF = 0 only inside it), frees each and takes it off
   the held count. Then, in one lock section, TlbRetire's tag becomes gResTrimTag (the clears are all before it,
   each Unmap4kPage call having returned) and the reservation joins the trimmed range. A take reuses a trimmed
   reservation only once TlbAllFlushedSince(gResTrimTag), read in its own lock section (TakeReservation): every
   CPU has reloaded CR3 since the clears or is idle, so no CPU holds a translation of the old pages, and its
   commit maps fresh ones. One tag covers the whole trimmed range: a later trim's retire only delays reuse of the
   earlier ones (the tags only grow). A reservation with no page mapped is not retired. Every release that adds
   one asks for a pass (StackTrimKick); nobody waits for it. A tier-2 commit that hits the held-stack cap while
   the trimmer lags is refused as before (the plan's stated limitation). */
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
  if (gResHead < gResPrevMark && (KRAKEN_TLB_NEG_no_check || TlbAllFlushedSince(gResPrevTag))) return gResFree[gResHead++ % kMaxReservations];
  if (gResHead == gResTrimEnd || !(KRAKEN_TLB_NEG_no_check || TlbAllFlushedSince(gResTrimTag))) return 0;
  gResPrevMark = gResTrimEnd;
  gResPrevTag = gResTrimTag;
  return gResFree[gResHead++ % kMaxReservations];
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

bool TrimOne() {
  Lock();
  if (gResTail == gResTrimEnd || gResTrimBusy != 0) {  // busy: another pass has it (the test report's drain)
    Unlock();
    return false;
  }
  const uint64_t r = gResFree[gResTrimEnd % kMaxReservations];
  gResTrimBusy = 1;
  Unlock();
  uint64_t n = 0;
  for (uint64_t va = r + kReservationBytes - kPage; va > r && IsMapped4k(va); va -= kPage) {
    if (KRAKEN_TLB_NEG_trim_partial && !IsMapped4k(va - kPage)) break;  // the NEG: the lowest mapped page stays
    TrimFree(Unmap4kPage(va), va == r + kReservationBytes - kPage);
    KRAKEN_TRIM_CAP_GIVE(Xadd64(&SSt()->held_pages, KRAKEN_TLB_NEG_trim_count ? 0 : 0 - uint64_t{1}));  // TLB_NEG (build.sh)
    ++n;
  }
  Lock();
  if (n != 0 && (gResPrevMark == gResHead || TlbAllFlushedSince(gResPrevTag))) {  // two batches (rule L, above)
    gResPrevMark = gResTrimEnd; gResPrevTag = gResTrimTag;
  }
  if (n != 0) gResTrimTag = TlbRetire();
  ++gResTrimEnd;
  gResTrimBusy = 0;
  Unlock();
  Xadd64(&gTrimStat[StatCpu()].trims, n != 0 ? 1 : 0);
  Xadd64(&gTrimStat[StatCpu()].pages, n);
  return true;
}

[[noreturn]] KRAKEN_SCC_ABI void StackTrimmerMain(uint64_t) {
  for (;;) {
    OrdStore64(&gTrimPending, 0);
    while (TrimOne()) {
    }
    TrimPark();
  }
}
}  // namespace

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
  Lock();
  uint64_t trimmed_mapped = 0, free_mapped = 0;
  for (uint64_t i = gResHead; i < gResTail; ++i) {
    const uint64_t r = gResFree[i % kMaxReservations];
    for (uint64_t va = r + kPage; va < r + kReservationBytes; va += kPage)
      (i < gResTrimEnd ? trimmed_mapped : free_mapped) += IsMapped4k(va) ? 1 : 0;
  }
  const StackTlbRingState s = {{gResTrimEnd - gResHead, trimmed_mapped, gResTail - gResTrimEnd, free_mapped,
                                gResTrimBusy, SSum(&StackStat::held_pages), gResTrimReuses, gResMade, gResLive,
                                gResSelfGates}};
  Unlock();
  return s;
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
namespace {
constexpr uint64_t kP1 = 0x1111111111111111, kP2 = 0x2222222222222222, kP3 = 0x3333333333333333;
uint64_t gSpinGo = 0, gSpinIn = 0, gT2Go = 0, gT2Runs = 0;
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
[[noreturn]] KRAKEN_SCC_ABI void T2Spinner(uint64_t) {  // homed on CPU 1, two of them: preempted at each slice end
  while (OrdLoad64(&gT2Go) == 0) OrdStore64(&gT2Runs, OrdLoad64(&gT2Runs) + 1);
  for (;;) TrimPark();
}
void SpawnT2Fn(const uint64_t in[3], uint64_t out[3]) {
  out[0] = reinterpret_cast<uint64_t>(KernelSpawnDetached(reinterpret_cast<const void*>(&T2Spinner), in[0]));
}
bool FlushedWithin(uint64_t ticks) {  // this CPU gated first, as a take does
  const uint64_t end = rdtsc() + ticks;
  for (;;) {
    bool ok;
    {
      Lock();
      TlbGateSelf();
      ok = TlbAllFlushedSince(gResTrimTag);
      Unlock();
    }
    if (ok || rdtsc() > end) return ok;
    cpu_relax();
  }
}
// One reservation's top page mapped and given v; its va.
uint64_t MapTop(uint64_t r, uint64_t v) {
  const uint64_t va = r + kReservationBytes - kPage;
  if (!KRAKEN_T2_MAP_RANGE(va, va + kPage)) return 0;  // as a tier-2 commit maps (DOMAINS: under the cap)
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
}  // namespace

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
  while (nheld < 64) {
    Lock();
    const bool any = gResHead < gResTrimEnd;
    Unlock();
    if (!any || !FlushedWithin(200 * ms)) break;
    held[nheld++] = TakeReservation();
  }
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
  ReleaseTrim(r5, false);
  ProbeLine("T2 CPU 1 dispatching: every CPU flushed within 200 ms", FlushedWithin(200 * ms), gResTrimTag);
  const uint64_t r6 = TakeReservation();
  ProbeLine("T2 the trimmed reservation re-taken", r6 == r5, r6);
  OrdStore64(&gT2Go, 1);
  held[nheld++] = r6;
  for (uint64_t i = 0; i < nheld; ++i) GiveBackReservation(held[i]);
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
   charged to the caller's HOME the way GrowOnKernelStack's tier-2 step charges it (KRAKEN_DOM_T2_CHARGE:
   the record in TCB 496, DomT2Charged). Its exit (or K5's reap) then refunds it through
   ReleaseThreadStack and DomT2Refund. Returns the new top; 0 when no reservation, no pages or no charge. */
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
  DomT2Charged(t, rec, c);
  ts->reserve_lo = res;
  ts->reserve_hi = res + kReservationBytes;
  ts->committed_lo = ts->reserve_hi;
  if (!Commit(t, ts, ts->reserve_hi - c)) {  // as GrowOnKernelStack's commit failure: refund, give back
    DomT2Refund(t, c);
    ts->reserve_lo = ts->reserve_hi = ts->committed_lo = 0;
    GiveBackReservation(res);
    return 0;
  }
  t->stack_base = res + kPage;
  t->stack_top = ts->reserve_hi;
  return t->stack_top;
}
#endif
