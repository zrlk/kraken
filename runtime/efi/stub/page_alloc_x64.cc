// Kraken EFI stub, x86-64: the page allocator with free (page_alloc_x64.h).

#include "page_alloc_x64.h"

#include "debug.h"
#include "stub.h"  // memset
#include "x64.h"
#include "devmem_x64.h"  // DevMemPoolRange (the self-test)
#include "windows_x64.h"  // kUnitWindowBase (the self-test)
#include "frame_alloc_x64.h"  // FrameAlloc, FrameIndexOf, FrameSetSplit
#include "x64_mmu.h"  // AllocatePages, RamBytes; Map4kPage (self-test)
#include "stat_x64.h"
#include "ord_x64.h"  // SpinAcquire32, SpinRelease32, IrqSaveCli, IrqRestore
#include "smp_ord_x64.h"  // Cas64, Xadd64, OrdStore64

static_assert(sizeof(PageAllocCounts) % 8 == 0, "PageAllocCounts is words");

namespace {

// The pages PageAlloc hands out come from 2 MiB frames it splits
// (frame_alloc_x64.h); bit i * 512 + j of gHanded is page j of frame i.
// gSplitCur is the frame being split and gSplitNext its next page (both
// under the global lock); a frame is split one page at a time, as the bump
// was taken, so a frame is taken only when the previous one is used up.
uint64_t* gHanded = nullptr;
uint64_t gReservePages = 0;
constexpr uint64_t kPagesPerFrame = kFrameBytes / 4096;
uint64_t gSplitCur = 0, gSplitNext = kPagesPerFrame;  // none yet

// The global free list (linked through each page's first word) and its lock.
uint64_t gGlobalHead = 0;
uint64_t gGlobalCount = 0;
uint32_t gGlobalLock = 0;
// Free pages on the global list and in every cache (atomic).
uint64_t gFreeListed = 0;

struct alignas(64) PageCache {  // one cache line per CPU: no false sharing
  uint64_t head;  // linked as the global list
  uint32_t count;
};
static_assert(__builtin_offsetof(PageCache, head) == 0 && __builtin_offsetof(PageCache, count) == 8 && sizeof(uint32_t) == 4 &&
              kPageBytes == 4096, "smp_ord_x64.asm's PC_HEAD, PC_COUNT and PageTakeCommit's 512 quadwords");
PageCache gCache[kMaxCpus];  // by dense index, as gCpus

// The counts, one block per CPU by dense index (one cache line or more
// each: no false sharing), summed by PageAllocGetCounts. Each block has one
// writer, its CPU: every Count runs under IrqOff (PageAlloc,
// PageAllocForUnit, PageFreeChecked), and a routine is not preempted, so no
// other code on the CPU bumps the block between the load and the store.
struct alignas(64) PageStat {
  PageAllocCounts c;
};
PageStat gStat[kMaxCpus];
void Count(uint64_t PageAllocCounts::*f) {
  uint64_t& c = gStat[StatCpu()].c.*f;
  StatAdd(&c, 1);
}

// Interrupts off on this CPU for an operation; restored as they were.
struct IrqOff {
  IrqOff() : flags(IrqSaveCli()) {}
  ~IrqOff() { IrqRestore(flags); }
  uint64_t flags;
};

void Lock() { SpinAcquire32(&gGlobalLock); }
void Unlock() { SpinRelease32(&gGlobalLock); }

PageCache& MyCache() {
  return gCache[ThisCpuIndex()];
}

uint64_t& Next(uint64_t page) { return *reinterpret_cast<uint64_t*>(page); }

// Whether pa is a page of a SPLIT frame: only those pages are PageAlloc's.
bool InBlock(uint64_t pa) {
  uint64_t f;
  return pa % kPageBytes == 0 && FrameIndexOf(pa, &f) && FrameIsSplit(f);
}
uint64_t Bit(uint64_t pa) {
  uint64_t f;
  FrameIndexOf(pa, &f);
  return f * kPagesPerFrame + (pa % kFrameBytes) / kPageBytes;
}
bool Handed(uint64_t pa) {
  return (OrdLoad64(&gHanded[Bit(pa) / 64]) >> (Bit(pa) % 64)) & 1;
}
// Sets (on) or clears pa's bit and returns whether it was set before. Other
// CPUs change other bits of the same word without the lock (PageAlloc's
// cache hit, PageFreeChecked), so the change is one atomic read-modify-write:
// no update is lost, and of two frees of one page exactly one sees the bit.
bool SetHanded(uint64_t pa, bool on) {
  uint64_t m = uint64_t{1} << (Bit(pa) % 64);
  uint64_t* w = &gHanded[Bit(pa) / 64];
#if KRAKEN_PAGE_SELFTEST == 2
  // The negative control (build.sh PAGE_SELFTEST=2): the old test, then a
  // plain read-modify-write, which the multi-CPU step must catch.
  uint64_t old = *reinterpret_cast<volatile uint64_t*>(w);
  for (int i = 0; i < 64; ++i) __asm__ volatile("pause");  // widen the window
  *reinterpret_cast<volatile uint64_t*>(w) = on ? (old | m) : (old & ~m);
#else
  uint64_t old = on ? OrdFetchOr64(w, m)
                    : OrdFetchAnd64(w, ~m);
#endif
  return (old & m) != 0;
}

// A taken page's commit: `listed` (when not null) -1 (LOCK DEC), then the
// page's bit set (LOCK BTS: true if it was already set, and then nothing is
// zeroed), then the page zeroed (REP STOSQ), in one routine (smp_ord_x64.asm,
// PageTakeCommit). PAGE_SELFTEST=2 keeps SetHanded's plain read-modify-write.
#if KRAKEN_PAGE_SELFTEST == 2
#define KRAKEN_PAGE_FREE_COMMIT(pa, c) \
  (SetHanded((pa), false) && (FreeGive(c), Next(pa) = (c).head, (c).head = (pa), ++(c).count, Xadd64(&gFreeListed, 1), true))
#define KRAKEN_PAGE_TAKE_COMMIT(p, listed) \
  (((listed) ? Xadd64((listed), ~uint64_t{0}) : 0), SetHanded((p), true) ? true : (memset(reinterpret_cast<void*>(p), 0, kPageBytes), false))
#else
#define KRAKEN_PAGE_FREE_COMMIT(pa, c) (FreeGive(c), PageFreeCommit(&gHanded[Bit(pa) / 64], Bit(pa) % 64, &(c), (pa), &gFreeListed) != 0)
#define KRAKEN_PAGE_TAKE_COMMIT(p, listed) \
  (PageTakeCommit((p), &gHanded[Bit(p) / 64], Bit(p) % 64, (listed)) != 0)
#endif
// Free pages = unsplit free frames' pages + the current frame's rest + the
// lists and caches. gSplitNext is read without the lock: a snapshot, as the
// caches' counts are.
uint64_t FreePages() {
  uint64_t rest = kPagesPerFrame - OrdLoad64(&gSplitNext);
  return FramesFree() * kPagesPerFrame + rest + OrdLoad64(&gFreeListed);
}

// Moves up to n pages from the global list to the cache (lock held by the caller).
void TakeBatch(PageCache& c, uint32_t n) {
  for (uint32_t i = 0; i < n && gGlobalHead != 0; ++i) {
    uint64_t p = gGlobalHead;
    gGlobalHead = Next(p);
    --gGlobalCount;
    Next(p) = c.head;
    c.head = p;
    ++c.count;
  }
  Count(&PageAllocCounts::global_takes);
}

// Moves n pages from the cache to the global list (lock held by the caller).
void GiveBatch(PageCache& c, uint32_t n) {
  for (uint32_t i = 0; i < n && c.head != 0; ++i) {
    uint64_t p = c.head;
    c.head = Next(p);
    --c.count;
    Next(p) = gGlobalHead;
    gGlobalHead = p;
    ++gGlobalCount;
  }
  Count(&PageAllocCounts::global_gives);
}
// A free's batch: a full cache gives kPageBatch pages to the global list
// (under the lock) before the page joins it.
void FreeGive(PageCache& c) {
  if (c.count < kPageCacheMax) return;
  Lock();
  GiveBatch(c, kPageBatch);
  Unlock();
}

}  // namespace

void PageAllocInit() {
  if (gHanded != nullptr) PANIC("PageAllocInit: twice");
  uint64_t pages = FrameCount() * kPagesPerFrame;
  if (pages == 0) PANIC("PageAllocInit: no frames");
  uint64_t bytes = (pages + 63) / 64 * 8;
  gHanded = reinterpret_cast<uint64_t*>(AllocatePages((bytes + kPageBytes - 1) / kPageBytes));
  // The reserve over all frames' bytes (was: the bump's block); frames that
  // FrameAllocForUnit hands out directly come from the same pool.
  gReservePages = ReserveBytes(FrameCount() * kFrameBytes) / kPageBytes;
}

namespace {
// One page from the cache, the global list or the frame being split;
// interrupts off by the caller; `locked`: the caller holds the global lock.
uint64_t Take(bool locked) {
  PageCache& c = MyCache();
  uint64_t p = 0;
  if (c.head == 0) {
    if (!locked) Lock();
    TakeBatch(c, kPageBatch);
    if (!locked) Unlock();
  } else {
    Count(&PageAllocCounts::cache_hits);
  }
  uint64_t* listed = nullptr;  // PageTakeCommit decrements it for a listed page
  if (c.head != 0) {
    p = c.head;
    c.head = Next(p); --c.count;
    listed = &gFreeListed;
  } else {
    // The free pages are all handed out: the next page of the frame being
    // split, or a new frame (FrameAlloc may use the frame reserve; a kernel
    // PageAlloc may use the page reserve, which counts frames too).
    if (!locked) Lock();
    if (gSplitNext == kPagesPerFrame) {
      uint64_t f = FrameAlloc();
      if (f == 0) PANIC("PageAlloc: no frame left to split");
      FrameSetSplit(f);
      gSplitCur = f;
      OrdStore64(&gSplitNext, 0);
      Count(&PageAllocCounts::frames_split);
    }
    p = gSplitCur + gSplitNext * kPageBytes;
    OrdStore64(&gSplitNext, gSplitNext + 1);
    if (!locked) Unlock();
    Count(&PageAllocCounts::from_bump);  // "from the bump": now a fresh page of a split frame
  }
  if (KRAKEN_PAGE_TAKE_COMMIT(p, listed)) PANIC("PageAlloc: a free page is marked handed out");
  // (PageTakeCommit, smp_ord_x64.asm: the listed count, the bit, the zeroing; frames are not zeroed.)
  Count(&PageAllocCounts::allocs);
  return p;
}
}  // namespace

uint64_t PageAlloc() {
  if (gHanded == nullptr) PANIC("PageAlloc: before PageAllocInit");
  IrqOff off;
  return Take(false);
}

bool PagesAvailableForUnit(uint64_t n) {
  if (gHanded == nullptr) PANIC("PageAlloc: before PageAllocInit");
  uint64_t f = FreePages();
  return f >= gReservePages && f - gReservePages >= n;
}

uint64_t PageAllocForUnit() {
  if (gHanded == nullptr) PANIC("PageAlloc: before PageAllocInit"); KRAKEN_WD_KSPIN();
  IrqOff off;
  Lock();
  if (!PagesAvailableForUnit(1)) {
    Count(&PageAllocCounts::unit_refused);
    Unlock();
    return 0;
  }
  uint64_t p = Take(true);
  Unlock();
  return p;
}

bool PageFreeChecked(uint64_t pa) {
  if (gHanded == nullptr) PANIC("PageFree: before PageAllocInit");
  IrqOff off;
  // The bit is tested and cleared in one atomic step (PageFreeCommit's LOCK
  // BTR), so of two frees of one page on two CPUs exactly one is accepted.
  PageCache& c = MyCache();
  if (!InBlock(pa) || !KRAKEN_PAGE_FREE_COMMIT(pa, c)) {
    Count(&PageAllocCounts::refused);
    return false;
  }
  // (PageFreeCommit, smp_ord_x64.asm: the bit cleared (LOCK BTR); if it was
  // set, the page pushed on this CPU's cache, then the listed count +1 (LOCK
  // INC), the order of the C++ it replaces. A full cache gives a batch to the
  // global list first, inside the macro, before the bit.)

  Count(&PageAllocCounts::frees);
  return true;
}

bool PageAllocOwns(uint64_t pa) { return InBlock(pa); }

void PageFree(uint64_t pa) {
  if (!PageFreeChecked(pa)) PANIC("PageFree: not a page PageAlloc handed out");
}

PageAllocCounts PageAllocGetCounts() {
  IrqOff off;
  Lock();
  // The sum over every CPU's block, relaxed: a count read while another CPU
  // bumps it may be one behind, as before.
  PageAllocCounts r = {};
  uint64_t* sum = reinterpret_cast<uint64_t*>(&r);
  for (uint32_t i = 0; i < kStatCpus; ++i) {
    const uint64_t* w = reinterpret_cast<const uint64_t*>(&gStat[i].c);
    for (uint64_t k = 0; k < sizeof(PageAllocCounts) / 8; ++k) sum[k] += OrdLoad64(&w[k]);
  }
  r.global_free = gGlobalCount;
  r.free_pages = FreePages();
  r.reserve_pages = gReservePages;
  Unlock();
  return r;
}

uint32_t PageCacheCount() {
  IrqOff off;
  return MyCache().count;
}

#if KRAKEN_PAGE_SELFTEST
namespace {
constexpr uint32_t kTestPages = 200;
uint64_t gTest[kTestPages];
uint64_t gFailures = 0;

void Line(const char* what, bool ok) {
  DisplayString("pages: ");
  DisplayString(what);
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
  if (!ok) ++gFailures;
}

bool AllZero(uint64_t p) {
  auto* w = reinterpret_cast<const uint64_t*>(p);
  for (uint64_t i = 0; i < kPageBytes / 8; ++i) {
    if (w[i] != 0) return false;
  }
  return true;
}

bool SameSet(const uint64_t* a, const uint64_t* b, uint32_t n) {
  for (uint32_t i = 0; i < n; ++i) {
    bool found = false;
    for (uint32_t j = 0; j < n && !found; ++j) found = a[i] == b[j];
    if (!found) return false;
  }
  return true;
}
}  // namespace

namespace {
// The multi-CPU step (6): the BSP hands the APs kRacePages pages it
// allocated; on gRaceGo every AP tries to free each of them (each must be
// accepted exactly once over all APs), then allocates, tags, checks and frees
// kChurn pages (a page handed to two CPUs at once shows the other's tag or
// is not zero when handed out).
constexpr uint32_t kRacePages = 256;
constexpr uint32_t kChurn = 3200;
uint64_t gRace[kRacePages];
uint32_t gRaceGo = 0;  // 1: run the step; 2: skipped, return
uint64_t gRaceAccepted = 0, gChurnBad = 0;
uint64_t gRaceDone = 0;
// The APs that have made their frees of the raced pages. No AP churns until
// all have: a churning AP may take a raced page back, and a later race free
// of that address would then be accepted and its own PageFree refused.
uint64_t gRaceFreed = 0;

// The mapping part of step (6): every AP maps kMapSteps pages, page k at
// gMapBase + k * 2 MiB + (its index) * 4 KiB, starting together. Each step
// k is in a page table no one has made yet, which every AP needs at once
// (and every 512th in a new page directory), so the APs race to install
// it; under the page-table lock (x64_mmu.cc, MmuLock) every mapping must
// survive. Each AP writes a tag through its mapping; the BSP then checks
// every mapping's presence, its physical page and the tag.
constexpr uint32_t kMapSteps = 1024;
constexpr uint32_t kMapCpus = 8;
uint64_t gMapBase = 0;
uint32_t gMapAps = 0;
uint64_t gMapReady = 0, gMapNext = 0;
uint64_t gMapPa[kMapCpus][kMapSteps];

uint64_t MapTag(uint32_t ap, uint32_t k) { return 0x4D4150000000ull | uint64_t{ap} << 16 | k; }

void MapRace() {
  uint32_t ap = static_cast<uint32_t>(Xadd64(&gMapNext, 1));
  Xadd64(&gMapReady, 1);
  while (OrdLoad64(&gMapReady) < gMapAps) __asm__ volatile("pause");
  if (ap >= kMapCpus) return;
  for (uint32_t k = 0; k < kMapSteps; ++k) {
    uint64_t pa = PageAlloc();
    uint64_t va = gMapBase + uint64_t{k} * 0x200000 + uint64_t{ap} * kPageBytes;
    Map4kPage(va, pa, PageType::kWriteBack);
    gMapPa[ap][k] = pa;
    *reinterpret_cast<volatile uint64_t*>(va) = MapTag(ap, k);
  }
}

void Churn(uint64_t tag) {
  for (uint32_t i = 0; i < kChurn; ++i) {
    uint64_t p = PageAlloc();
    auto* w = reinterpret_cast<volatile uint64_t*>(p);
    bool bad = !AllZero(p);
    for (uint64_t j = 0; j < kPageBytes / 8; j += 64) w[j] = tag;
    for (int k = 0; k < 16; ++k) __asm__ volatile("pause");
    for (uint64_t j = 0; j < kPageBytes / 8; j += 64) bad = bad || w[j] != tag;
    if (bad) Xadd64(&gChurnBad, 1);
    PageFree(p);
  }
}
}  // namespace

void PageSelfTestAp() {
  uint32_t go;
  while ((go = OrdLoad32(&gRaceGo)) == 0) __asm__ volatile("pause");
  if (go == 2) return;  // the step is skipped (fewer than 2 APs)
  uint64_t tag = 0xC0DE0000 + ThisCpuIndex();
  for (uint32_t i = 0; i < kRacePages; ++i) {
    if (PageFreeChecked(gRace[i])) Xadd64(&gRaceAccepted, 1);
  }
  Xadd64(&gRaceFreed, 1);
  while (OrdLoad64(&gRaceFreed) < gMapAps) __asm__ volatile("pause");
  Churn(tag);
  MapRace();
  Xadd64(&gRaceDone, 1);
}

namespace {
// Step (6) on the BSP, with aps APs waiting in PageSelfTestAp.
void MultiCpuStep(uint32_t aps) {
  if (aps < 2) {
    DisplayString("pages: multi-CPU step skipped (fewer than 2 APs)\n");
    OrdStore32(&gRaceGo, 2);  // releases a lone AP
    return;
  }
  PageAllocCounts c0 = PageAllocGetCounts();
  for (uint32_t i = 0; i < kRacePages; ++i) gRace[i] = PageAlloc();
  // Fresh upper-half addresses for the mapping part, 1 GiB aligned, so that
  // no page table or page directory under them exists yet.
  {
    constexpr uint64_t k1G = uint64_t{1} << 30;
    constexpr uint64_t span = uint64_t{kMapSteps} * 0x200000;
    uint64_t lo = AllocateUpperVirtualAddress((span + k1G) / kPageBytes);
    gMapBase = (lo + k1G - 1) & ~(k1G - 1);
    gMapAps = aps;
    DisplayString("pages: multi-CPU: mapping range ");
    DisplayUint64(gMapBase);
    DisplayString(" - ");
    DisplayUint64(gMapBase + span);
    DisplayString("\n");
  }
  OrdStore32(&gRaceGo, 1);
  uint64_t t0 = rdtsc();
  while (OrdLoad64(&gRaceDone) < aps && rdtsc() - t0 < (uint64_t{1} << 37)) {
    __asm__ volatile("pause");
  }
  uint64_t done = OrdLoad64(&gRaceDone);
  PageAllocCounts c1 = PageAllocGetCounts();
  uint64_t acc = OrdLoad64(&gRaceAccepted);
  uint64_t bad = OrdLoad64(&gChurnBad);
  DisplayString("pages: multi-CPU: APs ");
  DisplayUint64(aps);
  DisplayString(", done ");
  DisplayUint64(done);
  DisplayString(", race frees accepted ");
  DisplayUint64(acc);
  DisplayString(" of ");
  DisplayUint64(kRacePages);
  DisplayString(", refused ");
  DisplayUint64(c1.refused - c0.refused);
  DisplayString(", churn mismatches ");
  DisplayUint64(bad);
  DisplayString("\n");
  Line("multi-CPU: each raced page freed exactly once", done == aps && acc == kRacePages &&
       c1.refused - c0.refused == uint64_t{aps - 1} * kRacePages);
  uint32_t mapped = aps < kMapCpus ? aps : kMapCpus;
  Line("multi-CPU: no page handed to two CPUs at once", done == aps && bad == 0 &&
       c1.allocs - c0.allocs == kRacePages + uint64_t{aps} * kChurn + uint64_t{mapped} * kMapSteps &&
       c1.frees - c0.frees == kRacePages + uint64_t{aps} * kChurn);
  uint64_t lost = 0;
  for (uint32_t ap = 0; done == aps && ap < mapped; ++ap) {
    for (uint32_t k = 0; k < kMapSteps; ++k) {
      uint64_t va = gMapBase + uint64_t{k} * 0x200000 + uint64_t{ap} * kPageBytes;
      bool ok = IsMapped4k(va) && PhysicalAddressForVirtualAddress(va) == gMapPa[ap][k] &&
                *reinterpret_cast<volatile uint64_t*>(va) == MapTag(ap, k);
      if (!ok) ++lost;
    }
  }
  DisplayString("pages: multi-CPU: mappings ");
  DisplayUint64(uint64_t{mapped} * kMapSteps);
  DisplayString(" into fresh page tables, lost ");
  DisplayUint64(lost);
  DisplayString("\n");
  Line("multi-CPU: concurrent mappings into fresh page tables all kept", done == aps && lost == 0);
}
}  // namespace

void PageSelfTest(uint32_t aps) {
  static uint64_t first[kTestPages];
  DisplayString("pages: from split frames, frames ");
  DisplayUint64(FrameCount());
  DisplayString(", cache ");
  DisplayUint64(kPageCacheMax);
  DisplayString(", batch ");
  DisplayUint64(kPageBatch);
  DisplayString("\n");
  PageAllocCounts c0 = PageAllocGetCounts();

  // (1) Fresh pages: aligned, in the block, zeroed, distinct; then dirtied.
  bool ok = true;
  for (uint32_t i = 0; i < kTestPages; ++i) {
    uint64_t p = PageAlloc();
    ok = ok && InBlock(p) && AllZero(p);
    for (uint32_t j = 0; j < i; ++j) ok = ok && gTest[j] != p;
    gTest[i] = first[i] = p;
    memset(reinterpret_cast<void*>(p), 0xA5, kPageBytes);
  }
  Line("200 allocated, aligned, zeroed, distinct", ok);

  // (2) All freed: the cache keeps at most its maximum, the rest goes global.
  for (uint32_t i = 0; i < kTestPages; ++i) PageFree(gTest[i]);
  PageAllocCounts c1 = PageAllocGetCounts();
  Line("200 freed, cache at most its maximum, the rest on the global list",
       PageCacheCount() <= kPageCacheMax && c1.global_gives > c0.global_gives &&
           PageCacheCount() + c1.global_free >= kTestPages);

  // (3) Reallocated: the same pages, zeroed again, and none from the bump.
  ok = true;
  for (uint32_t i = 0; i < kTestPages; ++i) {
    gTest[i] = PageAlloc();
    ok = ok && AllZero(gTest[i]);
  }
  PageAllocCounts c2 = PageAllocGetCounts();
  Line("200 reallocated from free pages, zeroed again, none from the bump",
       ok && c2.from_bump == c1.from_bump && SameSet(gTest, first, kTestPages) &&
           c2.global_takes > c1.global_takes);

  // (4) Refusals: a double free, an unaligned address, an address outside the
  // block, and a page the bump handed out directly.
  uint64_t refused0 = c2.refused;
  bool r1 = PageFreeChecked(gTest[0]);
  bool r2 = PageFreeChecked(gTest[0]);
  bool r3 = PageFreeChecked(gTest[1] + 8);
  bool r4 = PageFreeChecked(0x1000);
  bool r5 = PageFreeChecked(AllocatePages(1));
  PageAllocCounts c3 = PageAllocGetCounts();
  Line("refuses a double free, an unaligned, a foreign and a bump page",
       r1 && !r2 && !r3 && !r4 && !r5 && c3.refused == refused0 + 4 && Handed(gTest[1]));

  // (4b) Memory the runtime maps into the unit or lends to devices: a page
  // behind the unit window and the device-memory pool's first page.
  uint64_t window_pa = PhysicalAddressForVirtualAddress(kUnitWindowBase);
  uint64_t pool_lo = 0, pool_hi = 0;
  DevMemPoolRange(&pool_lo, &pool_hi);
  bool r6 = PageFreeChecked(window_pa);
  bool r7 = pool_lo != 0 && PageFreeChecked(pool_lo);
  PageAllocCounts c3b = PageAllocGetCounts();
  DisplayString("pages: unit window page ");
  DisplayUint64(window_pa);
  DisplayString(", device-memory pool page ");
  DisplayUint64(pool_lo);
  DisplayString("\n");
  Line("refuses a unit window page and a device-memory pool page",
       pool_lo != 0 && !r6 && !r7 && c3b.refused == c3.refused + 2);

  // (5) The rest freed: every page PageAlloc handed out here is back.
  for (uint32_t i = 1; i < kTestPages; ++i) PageFree(gTest[i]);
  PageAllocCounts c4 = PageAllocGetCounts();
  Line("counts: allocs - frees unchanged over the test",
       c4.allocs - c4.frees == c0.allocs - c0.frees && c4.allocs - c0.allocs == 2 * kTestPages);

  // (6) The unit-page reserve. Draining the machine to the real reserve would
  // leave later boot steps without bump pages, so the test raises the
  // reserve to leave exactly kDrain unit pages, drains them, checks that the
  // next unit request is refused while a kernel request still succeeds,
  // gives everything back and puts the reserve back. Single CPU here (the
  // APs wait in PageSelfTestAp), so the counts are exact.
  {
    constexpr uint64_t kDrain = 64;
    const uint64_t real_reserve = gReservePages;
    PageAllocCounts r0 = PageAllocGetCounts();
    const uint64_t pool = FrameCount() * kFrameBytes;  // the page block is now all frames
    bool floor_ok = real_reserve == ReserveBytes(pool) / kPageBytes &&
                    real_reserve * kPageBytes >= (pool >> kReserveShift) - kPageBytes &&
                    (real_reserve * kPageBytes >= kReserveFloorBytes ||
                     real_reserve * kPageBytes == pool / 2);
    gReservePages = r0.free_pages - kDrain;
    uint64_t head = 0, n = 0;  // the drained pages, linked through word 0
    for (uint64_t p; n <= kDrain && (p = PageAllocForUnit()) != 0; ++n) {
      Next(p) = head;
      head = p;
    }
    PageAllocCounts r1 = PageAllocGetCounts();
    bool avail = PagesAvailableForUnit(1);
    uint64_t k = PageAlloc();  // a kernel request: from the reserve
    bool kernel_ok = InBlock(k);
    PageFree(k);
    while (head != 0) {
      uint64_t p = head;
      head = Next(p);
      PageFree(p);
    }
    gReservePages = real_reserve;
    PageAllocCounts r2 = PageAllocGetCounts();
    DisplayString("pages: reserve ");
    DisplayUint64(real_reserve);
    DisplayString(" pages of frames ");
    DisplayUint64(FrameCount() * kFrameBytes);
    DisplayString(" (ram ");
    DisplayUint64(RamBytes());
    DisplayString(")");
    DisplayString(", free ");
    DisplayUint64(r0.free_pages);
    DisplayString(", drained ");
    DisplayUint64(n);
    DisplayString("\n");
    Line("reserve: 1/32 of the page block, at least 2 MiB, at most half", floor_ok);
    Line("reserve: unit requests stop at it, the kernel may enter it",
         n == kDrain && r1.unit_refused == r0.unit_refused + 1 && r1.free_pages == r0.free_pages - kDrain &&
             !avail && kernel_ok);
    Line("reserve: the drained pages are back", r2.free_pages == r0.free_pages && PagesAvailableForUnit(kDrain));
  }
  MultiCpuStep(aps);
  c4 = PageAllocGetCounts();
  DisplayString("pages: allocs ");
  DisplayUint64(c4.allocs);
  DisplayString(", frees ");
  DisplayUint64(c4.frees);
  DisplayString(", refused ");
  DisplayUint64(c4.refused);
  DisplayString(", from the bump ");
  DisplayUint64(c4.from_bump);
  DisplayString(", global free ");
  DisplayUint64(c4.global_free);
  DisplayString(", cache ");
  DisplayUint64(PageCacheCount());
  DisplayString("\n");
  DisplayString(gFailures == 0 ? "pages: self-test ok\n" : "pages: self-test FAILED\n");
}
#endif
