// Kraken EFI stub, x86-64: the 2 MiB frame allocator (frame_alloc_x64.h).

#include "frame_alloc_x64.h"
#include "ord_x64.h"  // IrqSaveCli, IrqRestore
#include "smp_ord_x64.h"  // Cas64, Xadd64, OrdStore64

#include <efi.h>

#include "debug.h"
#include "page_alloc_x64.h"  // ReserveBytes, kPageBytes
#include "x64_mmu.h"  // AllocatePages, PageBlockBounds, MemoryMapEntry, IdentityMappedWriteBack
#include "stat_x64.h"


namespace {

// A block of frames: [lo, hi), both 2 MiB-aligned; its frames are numbered
// from `first` up.
struct Block {
  uint64_t lo, hi, first;
};
Block gBlocks[kMaxFrameBlocks];  // by address, ascending
uint32_t gBlockCount = 0;
uint64_t gFrames = 0;
uint64_t gReserve = 0;
uint64_t* gHanded = nullptr;  // bit f: frame f is handed out (or being taken)
uint64_t* gSplit = nullptr;   // bit f: PageAlloc split frame f (commit 3)
uint64_t* gPermanent = nullptr;  // bit f: frame f taken for good (FrameAllocPermanent)
uint64_t gWords = 0;
uint64_t gFree = 0;  // atomic, see the header's contract

// The op counts, one block per CPU by dense index (stat_x64.h), summed by
// FrameAllocGetCounts. The header lets an interrupt handler call
// FrameAlloc/FrameFreeChecked too, so the bump runs with interrupts off:
// then its CPU is the block's one writer even if a handler on that CPU
// counts in between (and a routine is not preempted).
struct alignas(64) FrameStat {
  uint64_t allocs, frees, refused, unit_refused, rescans, permanent;
};
FrameStat gStat[kMaxCpus];
void Count(uint64_t FrameStat::*f) {
  const uint64_t flags = IrqSaveCli();
  StatAdd(&(gStat[StatCpu()].*f), 1);
  IrqRestore(flags);
}

uint64_t Down2M(uint64_t a) { return a & ~(kFrameBytes - 1); }
uint64_t Up2M(uint64_t a) { return (a + kFrameBytes - 1) & ~(kFrameBytes - 1); }

// Candidates before the cap: a conventional range minus two exclusions
// gives at most three pieces.
constexpr uint32_t kMaxCandidates = 256;
Block gCand[kMaxCandidates];
uint32_t gCandCount = 0;
uint64_t gDroppedMax = 0, gDroppedNotWb = 0, gShort = 0;
uint64_t gDroppedFramesCount = 0;  // frames in dropped candidates (the self-test's coverage)

void AddCandidate(uint64_t lo, uint64_t hi) {
  lo = Up2M(lo);
  hi = Down2M(hi);
  if (hi <= lo) {
    ++gShort;
    return;
  }
  if (gCandCount == kMaxCandidates) {
    ++gDroppedMax;
    return;
  }
  gCand[gCandCount++] = Block{lo, hi, 0};
}

// [lo, hi) minus the exclusions [x0, x1) (sorted, disjoint), into candidates.
void AddMinus(uint64_t lo, uint64_t hi, const uint64_t (*x)[2], uint32_t nx) {
  for (uint32_t i = 0; i < nx && lo < hi; ++i) {
    if (x[i][1] <= lo || hi <= x[i][0]) continue;
    if (lo < x[i][0]) AddCandidate(lo, x[i][0]);
    lo = x[i][1];
  }
  if (lo < hi) AddCandidate(lo, hi);
}

// Insertion sorts (at most kMaxCandidates entries, once at boot).
void SortBySizeDescending(Block* b, uint32_t n) {
  for (uint32_t i = 1; i < n; ++i) {
    Block v = b[i];
    uint32_t j = i;
    while (j > 0 && b[j - 1].hi - b[j - 1].lo < v.hi - v.lo) {
      b[j] = b[j - 1];
      --j;
    }
    b[j] = v;
  }
}
void SortByAddress(Block* b, uint32_t n) {
  for (uint32_t i = 1; i < n; ++i) {
    Block v = b[i];
    uint32_t j = i;
    while (j > 0 && b[j - 1].lo > v.lo) {
      b[j] = b[j - 1];
      --j;
    }
    b[j] = v;
  }
}

// The frame holding pa, or ~0 if pa lies in no block.
uint64_t FrameOf(uint64_t pa) {
  uint32_t lo = 0, hi = gBlockCount;
  while (lo < hi) {
    uint32_t mid = (lo + hi) / 2;
    if (pa < gBlocks[mid].lo) {
      hi = mid;
    } else if (pa >= gBlocks[mid].hi) {
      lo = mid + 1;
    } else {
      return gBlocks[mid].first + (pa - gBlocks[mid].lo) / kFrameBytes;
    }
  }
  return ~uint64_t{0};
}

// Frame f's first byte (f < gFrames).
uint64_t AddressOf(uint64_t f) {
  uint32_t lo = 0, hi = gBlockCount;
  while (hi - lo > 1) {
    uint32_t mid = (lo + hi) / 2;
    if (f < gBlocks[mid].first) hi = mid; else lo = mid;
  }
  return gBlocks[lo].lo + (f - gBlocks[lo].first) * kFrameBytes;
}

bool TestAndSet(uint64_t* map, uint64_t f, bool on) {
  uint64_t m = uint64_t{1} << (f % 64);
  uint64_t* w = &map[f / 64];
#if KRAKEN_FRAME_SELFTEST == 2
  // The negative control (build.sh FRAME_SELFTEST=2): a plain test, a
  // widened window, then a plain write, which the multi-CPU step must catch.
  uint64_t old = *reinterpret_cast<volatile uint64_t*>(w);
  for (int i = 0; i < 256; ++i) __asm__ volatile("pause");
  *reinterpret_cast<volatile uint64_t*>(w) = on ? (old | m) : (old & ~m);
#else
  uint64_t old = on ? OrdFetchOr64(w, m)
                    : OrdFetchAnd64(w, ~m);
#endif
  return (old & m) != 0;
}

// Reserves one free frame in gFree; `floor`: what gFree must stay at or above.
bool ReserveOne(uint64_t floor) {
#if KRAKEN_FRAME_SELFTEST == 2
  // The negative control of the count: load, window, store.
  uint64_t n = *reinterpret_cast<volatile uint64_t*>(&gFree);
  if (n < floor + 1) return false;
  for (int i = 0; i < 256; ++i) __asm__ volatile("pause");
  *reinterpret_cast<volatile uint64_t*>(&gFree) = n - 1;
  return true;
#else
  uint64_t n = OrdLoad64(&gFree);
  for (;;) {
    if (n < floor + 1) return false;
    uint64_t seen = Cas64(&gFree, n, n - 1);
    if (seen == n) return true;
    n = seen;
  }
#endif
}

// Claims a clear bit, highest first, after ReserveOne succeeded.
uint64_t Claim() {
#if defined(KRAKEN_FRAME_SELFTEST) && KRAKEN_FRAME_SELFTEST
  // In the self-test builds a count that promised a frame no bitmap scan
  // finds (FRAME_SELFTEST=2's lost updates) ends in a PANIC, not a spin.
  uint64_t scans = 0;
#endif
  for (;;) {
    for (uint64_t wi = gWords; wi-- > 0;) {
      uint64_t valid = ~uint64_t{0};
      if (wi == gWords - 1 && gFrames % 64 != 0) valid = (uint64_t{1} << (gFrames % 64)) - 1;
      uint64_t clear = ~OrdLoad64(&gHanded[wi]) & valid;
      while (clear != 0) {
        unsigned b = 63 - static_cast<unsigned>(__builtin_clzll(clear));
        uint64_t f = wi * 64 + b;
        if (!TestAndSet(gHanded, f, true)) return f;
        clear &= ~(uint64_t{1} << b);
      }
    }
    Count(&FrameStat::rescans);
#if defined(KRAKEN_FRAME_SELFTEST) && KRAKEN_FRAME_SELFTEST
    if (++scans == (uint64_t{1} << 16)) PANIC("FrameAlloc: the free count promised a frame no scan finds");
#endif
  }
}

uint64_t Take(uint64_t floor, bool unit) {
  if (gHanded == nullptr) PANIC("FrameAlloc: before FrameAllocInit");
  if (!ReserveOne(floor)) {
    Count(unit ? &FrameStat::unit_refused : &FrameStat::refused);
    return 0;
  }
  uint64_t f = Claim();
  if (OrdLoad64(&gSplit[f / 64]) & (uint64_t{1} << (f % 64))) {
    PANIC("FrameAlloc: a free frame is marked split");
  }
  if (OrdLoad64(&gPermanent[f / 64]) & (uint64_t{1} << (f % 64))) {
    PANIC("FrameAlloc: a free frame is marked permanent");
  }
  Count(&FrameStat::allocs);
  return AddressOf(f);
}

}  // namespace

void FrameAllocInit() {
  if (gHanded != nullptr) PANIC("FrameAllocInit: twice");
  uint64_t blo, bhi;
  PageBlockBounds(&blo, &bhi);
  // The exclusions, sorted: the first 2 MiB (page 0, the AP bootstrap) and
  // the bump's block rounded out to 2 MiB.
  uint64_t x[KRAKEN_FRAME_EXCLUSIONS][2] = {{0, kFrameBytes}, {Down2M(blo), Up2M(bhi)}};
  if (x[1][0] < x[0][1]) x[1][0] = x[0][1];  const uint32_t nx = KRAKEN_FRAME_EXCLUDE_DSM(x);  // frame_alloc_x64.h
  uint32_t type;
  uint64_t start, pages;
  for (uint64_t i = 0; MemoryMapEntry(i, &type, &start, &pages); ++i) {
    if (type != EfiConventionalMemory || pages == 0) continue;
    AddMinus(start, start + pages * kPageBytes, x, nx);
  }
  SortBySizeDescending(gCand, gCandCount);
  for (uint32_t i = 0; i < gCandCount; ++i) {
    if (gBlockCount == kMaxFrameBlocks) {
      ++gDroppedMax;
      gDroppedFramesCount += (gCand[i].hi - gCand[i].lo) / kFrameBytes;
      continue;
    }
    if (!IdentityMappedWriteBack(gCand[i].lo, gCand[i].hi)) {
      ++gDroppedNotWb;
      gDroppedFramesCount += (gCand[i].hi - gCand[i].lo) / kFrameBytes;
      DisplayString("frames: dropped (not identity WB) ");
      DisplayUint64(gCand[i].lo);
      DisplayString("-");
      DisplayUint64(gCand[i].hi);
      DisplayString("\n");
      continue;
    }
    gBlocks[gBlockCount++] = gCand[i];
  }
  SortByAddress(gBlocks, gBlockCount);
  for (uint32_t i = 0; i < gBlockCount; ++i) {
    gBlocks[i].first = gFrames;
    gFrames += (gBlocks[i].hi - gBlocks[i].lo) / kFrameBytes;
  }
  gWords = (gFrames + 63) / 64;
  uint64_t map_pages = (gWords * 8 + kPageBytes - 1) / kPageBytes;
  if (map_pages == 0) map_pages = 1;
  gSplit = reinterpret_cast<uint64_t*>(AllocatePages(map_pages));  // zeroed
  gPermanent = reinterpret_cast<uint64_t*>(AllocatePages(map_pages));  // zeroed
  gReserve = ReserveBytes(gFrames * kFrameBytes) / kFrameBytes;
  OrdStore64(&gFree, gFrames);
  // Last: gHanded != nullptr is "initialised".
  OrdStore64(reinterpret_cast<uint64_t*>(&gHanded), AllocatePages(map_pages));
  DisplayString("frames: blocks ");
  DisplayUint64(gBlockCount);
  DisplayString(", frames ");
  DisplayUint64(gFrames);
  DisplayString(", reserve ");
  DisplayUint64(gReserve);
  DisplayString(", dropped ");
  DisplayUint64(gDroppedMax + gDroppedNotWb);
  DisplayString(" (kMax ");
  DisplayUint64(gDroppedMax);
  DisplayString(", notWB ");
  DisplayUint64(gDroppedNotWb);
  DisplayString(", short ");
  DisplayUint64(gShort);
  DisplayString("), bump ");
  DisplayUint64(blo);
  DisplayString("-");
  DisplayUint64(bhi);
  DisplayString("\n");
  for (uint32_t i = 0; i < gBlockCount; ++i) {
    DisplayString("frames: block ");
    DisplayUint64(gBlocks[i].lo);
    DisplayString("-");
    DisplayUint64(gBlocks[i].hi);
    DisplayString("\n");
  }
}

uint64_t FrameAlloc() { return Take(0, false); }

uint64_t FrameAllocForUnit() { return Take(gReserve, true); }

uint64_t FrameAllocPermanent() {
  const uint64_t pa = Take(0, false);
  if (pa != 0) {
    // Marked before the address leaves the allocator: no caller holds it yet.
    const uint64_t f = FrameOf(pa);
    OrdFetchOr64(&gPermanent[f / 64], uint64_t{1} << (f % 64));
    Count(&FrameStat::permanent);
  }
  return pa;
}

bool FrameFreeChecked(uint64_t pa) {
  if (gHanded == nullptr) PANIC("FrameFree: before FrameAllocInit");
  uint64_t f = (pa % kFrameBytes == 0) ? FrameOf(pa) : ~uint64_t{0};
  if (f == ~uint64_t{0} ||
      (OrdLoad64(&gSplit[f / 64]) & (uint64_t{1} << (f % 64))) ||
      (OrdLoad64(&gPermanent[f / 64]) & (uint64_t{1} << (f % 64))) ||
      !TestAndSet(gHanded, f, false)) {
    Count(&FrameStat::refused);
    return false;
  }
#if KRAKEN_FRAME_SELFTEST == 2
  uint64_t n = *reinterpret_cast<volatile uint64_t*>(&gFree);
  for (int i = 0; i < 256; ++i) __asm__ volatile("pause");
  *reinterpret_cast<volatile uint64_t*>(&gFree) = n + 1;
#else
  Xadd64(&gFree, 1);
#endif
  Count(&FrameStat::frees);
  return true;
}

uint64_t FrameCount() { return gFrames; }

uint64_t FramesFree() { return OrdLoad64(&gFree); }

bool FrameIndexOf(uint64_t pa, uint64_t* f) {
  if (gHanded == nullptr) return false;
  *f = FrameOf(pa);
  return *f != ~uint64_t{0};
}

bool FrameIsSplit(uint64_t f) {
  return FrameBitLoad(f, gSplit);  // one MOV load of gSplit[f / 64] (smp_ord_x64.asm), a tail jump
}

void FrameSetSplit(uint64_t pa) {
  uint64_t f = 0;
  if (pa % kFrameBytes != 0 || !FrameIndexOf(pa, &f) ||
      !((OrdLoad64(&gHanded[f / 64]) >> (f % 64)) & 1)) {
    PANIC("FrameSetSplit: not a frame FrameAlloc handed out");
  }
  OrdFetchOr64(&gSplit[f / 64], uint64_t{1} << (f % 64));
}

bool InFrameBlock(uint64_t pa) { return gHanded != nullptr && FrameOf(pa) != ~uint64_t{0}; }

FrameAllocCounts FrameAllocGetCounts() {
  FrameAllocCounts r = {};
  r.blocks = gBlockCount;
  r.frames = gFrames;
  r.reserve_frames = gReserve;
  r.free_frames = OrdLoad64(&gFree);
  r.dropped_max = gDroppedMax;
  r.dropped_not_wb = gDroppedNotWb;
  r.short_ranges = gShort;
  // The sum over every CPU's block, relaxed (a count may be one behind
  // while another CPU bumps it, as before).
  for (uint32_t i = 0; i < kStatCpus; ++i) {
    const FrameStat& b = gStat[i];
    r.allocs += OrdLoad64(&b.allocs);
    r.frees += OrdLoad64(&b.frees);
    r.refused += OrdLoad64(&b.refused);
    r.unit_refused += OrdLoad64(&b.unit_refused);
    r.rescans += OrdLoad64(&b.rescans);
    r.permanent += OrdLoad64(&b.permanent);
  }
  r.lowest = gBlockCount ? gBlocks[0].lo : 0;
  r.highest_end = gBlockCount ? gBlocks[gBlockCount - 1].hi : 0;
  return r;
}

#if defined(KRAKEN_FRAME_SELFTEST) && KRAKEN_FRAME_SELFTEST
// The frame self-test (frame_alloc_x64.h). Each step prints one line per
// check; failures are counted.
#include "devmem_x64.h"  // DevMemPoolRange
#include "x64.h"         // Cpu, readgsqword, rdtsc

extern "C" uint8_t __ImageBase;

namespace {
uint64_t gTestFailures = 0;
uint64_t gDroppedFrames() { return gDroppedFramesCount; }

void Line(const char* what, bool ok) {
  DisplayString("frames: ");
  DisplayString(what);
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
  if (!ok) ++gTestFailures;
}

// (a) alloc / free / realloc: kOwn frames, distinct and 2 MiB aligned,
// inside a frame block, written whole; freed; taken again.
constexpr uint32_t kOwn = 8;
void StepAllocFree() {
  uint64_t got[kOwn];
  FrameAllocCounts c0 = FrameAllocGetCounts();
  bool ok = true;
  for (uint32_t i = 0; i < kOwn; ++i) {
    got[i] = FrameAlloc();
    ok = ok && got[i] != 0 && got[i] % kFrameBytes == 0 && InFrameBlock(got[i]);
    for (uint32_t j = 0; ok && j < i; ++j) ok = got[j] != got[i];
    if (ok) {
      auto* w = reinterpret_cast<volatile uint64_t*>(got[i]);
      w[0] = got[i];
      w[kFrameBytes / 8 - 1] = ~got[i];
    }
  }
  Line("alloc: distinct, aligned, inside a block, writable", ok);
  FrameAllocCounts c1 = FrameAllocGetCounts();
  Line("alloc: the free count dropped by the frames taken",
       c1.free_frames + kOwn == c0.free_frames && c1.allocs - c0.allocs == kOwn);
  bool freed = true;
  for (uint32_t i = 0; i < kOwn; ++i) freed = FrameFreeChecked(got[i]) && freed;
  FrameAllocCounts c2 = FrameAllocGetCounts();
  Line("free: every frame accepted, the count restored", freed && c2.free_frames == c0.free_frames);
  bool again = true;
  for (uint32_t i = 0; i < kOwn; ++i) {
    got[i] = FrameAlloc();
    again = again && got[i] != 0;
  }
  for (uint32_t i = 0; i < kOwn; ++i) again = FrameFreeChecked(got[i]) && again;
  Line("realloc: taken and freed again", again && FrameAllocGetCounts().free_frames == c0.free_frames);
}

// (b) refusals: a double free, an unaligned address, a bump page, a devmem
// pool address, an address outside every block (page 0's frame, and the
// first non-conventional map entry), and a split frame.
void StepRefusals() {
  FrameAllocCounts c0 = FrameAllocGetCounts();
  uint64_t f = FrameAlloc();
  bool ok = f != 0 && FrameFreeChecked(f);
  Line("refuses a double free", ok && !FrameFreeChecked(f));
  // FRAME_SELFTEST=3 (build.sh, -frametest3): this take finds no free frame.
  uint64_t g = KRAKEN_FRAME_SELFTEST == 3 ? 0 : FrameAlloc();
  if (g == 0) {
    // No frame for the rest of this step (FrameSetSplit below needs one it
    // handed out): say so, count it as a failure, and stop the step here.
    DisplayString("frame self-test: no free frame\n");
    ++gTestFailures;
    return;
  }
  Line("refuses an unaligned address", !FrameFreeChecked(g + 4096));
  uint64_t blo, bhi;
  PageBlockBounds(&blo, &bhi);
  Line("refuses a bump page", !InFrameBlock(blo) && !InFrameBlock(bhi - 1) && !FrameFreeChecked(blo) &&
                                  !FrameFreeChecked(Down2M(blo)));
  uint64_t dlo = 0, dhi = 0;
  DevMemPoolRange(&dlo, &dhi);
  Line("refuses a device-memory pool address", dlo == 0 || (!InFrameBlock(dlo) && !FrameFreeChecked(Down2M(dlo))));
  uint64_t other = ~uint64_t{0};
  uint32_t type;
  uint64_t start, pages;
  for (uint64_t i = 0; MemoryMapEntry(i, &type, &start, &pages); ++i) {
    if (type != EfiConventionalMemory && pages != 0) {
      other = Up2M(start);
      if (other < start + pages * kPageBytes) break;
      other = ~uint64_t{0};
    }
  }
  Line("refuses page 0's frame and a reserved range",
       !FrameFreeChecked(0) && (other == ~uint64_t{0} || !FrameFreeChecked(other)));
  // A split frame: refused by FrameFreeChecked whoever holds it.
  FrameSetSplit(g);
  Line("refuses a split frame", !FrameFreeChecked(g));
  // g stays split and handed out (as PageAlloc's frames do); one frame less.
  FrameAllocCounts c1 = FrameAllocGetCounts();
  Line("refusals: counted, nothing freed twice",
       c1.refused - c0.refused >= 6 && c1.free_frames + 1 == c0.free_frames);
}

// (b2) a frame taken for good (FrameAllocPermanent): FrameFreeChecked refuses
// it, it stays handed out, and the take and the refusal are counted.
void StepPermanent() {
  FrameAllocCounts c0 = FrameAllocGetCounts();
  uint64_t p = FrameAllocPermanent();
  bool ok = p != 0 && p % kFrameBytes == 0 && InFrameBlock(p) && !FrameFreeChecked(p);
  FrameAllocCounts c1 = FrameAllocGetCounts();
  Line("refuses a permanent frame", ok && c1.permanent == c0.permanent + 1 && c1.refused - c0.refused >= 1 &&
                                        c1.free_frames + 1 == c0.free_frames);
}

#if KRAKEN_SIDEMAP
void StepRunPermanent();  // (b3), after FrameAllocRunPermanent below
#endif

// (c) multi-CPU race: the BSP hands the APs kRaceFrames frames; every AP
// tries to free each (each accepted exactly once over all APs); then every
// CPU takes and frees frames in a loop, tagging each, so a frame handed to
// two CPUs at once shows the other's tag.
constexpr uint32_t kRaceFrames = 64;  // at most; half the free frames on a small machine
uint32_t gRaceN = 0;
uint32_t gRaceAps = 0;
constexpr uint32_t kChurn = 400;
uint64_t gRace[kRaceFrames];
uint32_t gGo = 0;  // 1: run (c); 2: skipped; 3: run (d); 4: (d) skipped
uint64_t gDone = 0, gDone2 = 0, gRaceFreed = 0;  // gRaceFreed: APs past their race frees
uint64_t gAccepted = 0, gChurnBad = 0, gChurnTaken = 0;
uint64_t gEdgeTaken = 0, gEdgeMinFree = ~uint64_t{0};

void Churn(uint64_t tag) {
  for (uint32_t i = 0; i < kChurn; ++i) {
    uint64_t f = FrameAlloc();
    if (f == 0) continue;
    Xadd64(&gChurnTaken, 1);
    auto* w = reinterpret_cast<volatile uint64_t*>(f);
    w[1] = tag;
    for (int k = 0; k < 64; ++k) __asm__ volatile("pause");
    if (w[1] != tag) Xadd64(&gChurnBad, 1);
    if (!FrameFreeChecked(f)) Xadd64(&gChurnBad, 1);
  }
}

// (d) the reserve edge: every CPU takes FrameAllocForUnit until refused and
// records the lowest free count it saw after a take; the BSP frees them all.
constexpr uint32_t kEdgeMax = 4096;
uint64_t gEdge[kEdgeMax];
uint64_t gEdgeN = 0;
void Edge() {
  for (;;) {
    uint64_t f = FrameAllocForUnit();
    if (f == 0) break;
    uint64_t n = FramesFree();
    uint64_t m = OrdLoad64(&gEdgeMinFree);
    while (n < m) {
      uint64_t seen = Cas64(&gEdgeMinFree, m, n);
      if (seen == m) break;
      m = seen;
    }
    uint64_t i = Xadd64(&gEdgeN, 1);
    if (i < kEdgeMax) gEdge[i] = f;
    Xadd64(&gEdgeTaken, 1);
  }
}

void WaitAps(uint64_t* done, uint32_t aps) {
  uint64_t t0 = rdtsc();
  while (OrdLoad64(done) < aps && rdtsc() - t0 < (uint64_t{1} << 37)) {
    __asm__ volatile("pause");
  }
}

void StepRace(uint32_t aps) {
  if (aps < 2) {
    DisplayString("frames: multi-CPU steps skipped (fewer than 2 APs)\n");
    OrdStore32(&gGo, 2);
    return;
  }
  FrameAllocCounts c0 = FrameAllocGetCounts();
  gRaceAps = aps;
  uint64_t half = FramesFree() / 2;
  gRaceN = half < kRaceFrames ? static_cast<uint32_t>(half) : kRaceFrames;
  for (uint32_t i = 0; i < gRaceN; ++i) gRace[i] = FrameAlloc();
  OrdStore32(&gGo, 1);
  WaitAps(&gDone, aps);
  uint64_t done = OrdLoad64(&gDone);
  FrameAllocCounts c1 = FrameAllocGetCounts();
  uint64_t acc = OrdLoad64(&gAccepted);
  DisplayString("frames: multi-CPU: APs ");
  DisplayUint64(aps);
  DisplayString(", done ");
  DisplayUint64(done);
  DisplayString(", race frees accepted ");
  DisplayUint64(acc);
  DisplayString(" of ");
  DisplayUint64(gRaceN);
  DisplayString(", churn taken ");
  DisplayUint64(gChurnTaken);
  DisplayString(", mismatches ");
  DisplayUint64(gChurnBad);
  DisplayString("\n");
  Line("multi-CPU: each raced frame freed exactly once",
       gRaceN > 0 && done == aps && acc == gRaceN && c1.refused - c0.refused == uint64_t{aps - 1} * gRaceN);
  Line("multi-CPU: no frame handed to two CPUs at once",
       done == aps && gChurnBad == 0 && c1.free_frames == c0.free_frames &&
           c1.allocs - c0.allocs == gRaceN + gChurnTaken && c1.frees - c0.frees == gRaceN + gChurnTaken);
}

void StepEdge(uint32_t aps) {
  FrameAllocCounts c0 = FrameAllocGetCounts();
  if (aps >= 2) OrdStore32(&gGo, 3);
  Edge();
  if (aps >= 2) WaitAps(&gDone2, aps);
  FrameAllocCounts c1 = FrameAllocGetCounts();
  uint64_t taken = OrdLoad64(&gEdgeTaken);
  DisplayString("frames: reserve edge: taken ");
  DisplayUint64(taken);
  DisplayString(", free at the edge ");
  DisplayUint64(c1.free_frames);
  DisplayString(", lowest seen ");
  DisplayUint64(gEdgeMinFree);
  DisplayString(", reserve ");
  DisplayUint64(c1.reserve_frames);
  uint64_t highest = 0;
  for (uint32_t i = 0; i < taken && i < kEdgeMax; ++i) highest = gEdge[i] > highest ? gEdge[i] : highest;
  DisplayString(", highest frame taken ");
  DisplayUint64(highest);
  DisplayString("\n");
  Line("reserve edge: unit takes stop exactly at the reserve",
       taken <= kEdgeMax && c1.free_frames == c1.reserve_frames &&
           (taken == 0 || gEdgeMinFree >= c1.reserve_frames) && taken == c0.free_frames - c0.reserve_frames);
  uint64_t k = FrameAlloc();
  Line("reserve edge: the kernel may enter the reserve", c1.reserve_frames == 0 || k != 0);
  bool freed = k == 0 || FrameFreeChecked(k);  // the kernel's frame back, then
  // every frame the unit took:
  for (uint32_t i = 0; i < taken && i < kEdgeMax; ++i) freed = FrameFreeChecked(gEdge[i]) && freed;
  Line("reserve edge: every frame back", freed && FramesFree() == c0.free_frames);
}

// (e) coverage: every 2 MiB-aligned Conventional range outside the bump
// block and page 0's frame is a frame (re-walk of the map), and no frame
// overlaps the bump, the image, the device-memory pool, this stack or a
// page-table page reachable from cr3.
bool Overlaps(uint64_t lo, uint64_t hi, uint64_t a, uint64_t b) { return lo < b && a < hi; }

bool FrameOverlaps(uint64_t a, uint64_t b) {
  for (uint32_t i = 0; i < gBlockCount; ++i) {
    if (Overlaps(gBlocks[i].lo, gBlocks[i].hi, a, b)) return true;
  }
  return false;
}

uint64_t gPtPages = 0, gPtBad = 0;
void WalkTable(uint64_t table, int level) {
  ++gPtPages;
  if (FrameOverlaps(table, table + kPageBytes)) ++gPtBad;
  if (level == 1) return;
  auto* e = reinterpret_cast<const uint64_t*>(table);
  for (int i = 0; i < 512; ++i) {
    if (!(e[i] & 1)) continue;
    if (level < 4 && (e[i] & 0x80)) continue;  // a large page, no table below
    WalkTable(e[i] & 0x000FFFFFFFFFF000ull, level - 1);
  }
}

void StepCoverage() {
  uint64_t blo, bhi;
  PageBlockBounds(&blo, &bhi);
  uint64_t missing = 0, expected = 0;
  uint32_t type;
  uint64_t start, pages;
  for (uint64_t i = 0; MemoryMapEntry(i, &type, &start, &pages); ++i) {
    if (type != EfiConventionalMemory) continue;
    for (uint64_t f = Up2M(start); f + kFrameBytes <= start + pages * kPageBytes; f += kFrameBytes) {
      if (f < kFrameBytes || Overlaps(Down2M(blo), Up2M(bhi), f, f + kFrameBytes)) continue;
      ++expected;
      if (FrameOf(f) == ~uint64_t{0}) ++missing;
    }
  }
  DisplayString("frames: coverage: expected ");
  DisplayUint64(expected);
  DisplayString(", frames ");
  DisplayUint64(gFrames);
  DisplayString(", missing ");
  DisplayUint64(missing);
  DisplayString(" (dropped ");
  DisplayUint64(gDroppedMax + gDroppedNotWb);
  DisplayString(")\n");
  Line("coverage: every conventional 2 MiB range outside the bump is a frame",
       missing == gDroppedFrames() && expected == gFrames + gDroppedFrames());
  uint64_t img = reinterpret_cast<uint64_t>(&__ImageBase);
  uint64_t dlo = 0, dhi = 0;
  DevMemPoolRange(&dlo, &dhi);
  uint64_t sp;
  __asm__ volatile("mov %%rsp, %0" : "=r"(sp));
  gPtPages = gPtBad = 0;
  WalkTable(readcr3() & 0x000FFFFFFFFFF000ull, 4);
  DisplayString("frames: owners: page-table pages ");
  DisplayUint64(gPtPages);
  DisplayString(", inside frames ");
  DisplayUint64(gPtBad);
  DisplayString("\n");
  Line("one owner per byte: no frame overlaps the bump, the image, the pool, this stack or a page table",
       !FrameOverlaps(blo, bhi) && !FrameOverlaps(img, img + kPageBytes) &&
           (dlo == dhi || !FrameOverlaps(dlo, dhi)) && !FrameOverlaps(sp - kPageBytes, sp + kPageBytes) &&
           gPtBad == 0);
}
}  // namespace

void FrameSelfTestAp() {
  uint32_t go;
  while ((go = OrdLoad32(&gGo)) == 0) __asm__ volatile("pause");
  if (go == 2) return;
  uint64_t tag = 0xF4A30000 + ThisCpuIndex();
  for (uint32_t i = 0; i < gRaceN; ++i) {
    if (FrameFreeChecked(gRace[i])) Xadd64(&gAccepted, 1);
  }
  // Every AP is past its race frees before any churns: otherwise a churn
  // could take a raced frame that a slower AP then frees under it.
  Xadd64(&gRaceFreed, 1);
  while (OrdLoad64(&gRaceFreed) < gRaceAps) __asm__ volatile("pause");
  Churn(tag);
  Xadd64(&gDone, 1);
  while ((go = OrdLoad32(&gGo)) < 3) __asm__ volatile("pause");
  if (go == 4) return;
  Edge();
  Xadd64(&gDone2, 1);
}

void FrameSelfTest(uint32_t aps) {
  DisplayString("--- frame allocator self-test ---\n");
  StepAllocFree();
  StepRefusals();
  StepPermanent();
#if KRAKEN_SIDEMAP
  StepRunPermanent();
#endif
  StepRace(aps);
  if (gTestFailures == 0) {
    StepEdge(aps);
    StepCoverage();
  } else {
    // A failed race leaves the bitmap or the count wrong (FRAME_SELFTEST=2
    // makes it so): the later steps would not end. The APs are released.
    OrdStore32(&gGo, 4);
    DisplayString("frames: remaining steps skipped (the allocator's state is not trusted)\n");
  }
  if (gTestFailures == 0) {
    DisplayString("frames: self-test ok\n");
  } else {
    DisplayString("frames: self-test FAILED\n");
  }
}
#endif

#if KRAKEN_SIDEMAP
// The side maps' run (sidemap_x64.h): n frames, contiguous inside one block, taken as a kernel take
// (the reserve may be used), highest first, each marked permanent before the address is returned.
// The same contract as Take: n are reserved in gFree first, then claimed bit by bit; a bit another
// CPU claimed first releases this call's bits and the search goes on below it. No run: the n go back
// to gFree, nothing else changed.
namespace {
uint64_t gRuns = 0, gRunFrames = 0, gRunRefused = 0;

bool Handed(uint64_t f) { return (OrdLoad64(&gHanded[f / 64]) & (uint64_t{1} << (f % 64))) != 0; }
}  // namespace

uint64_t FrameAllocRunPermanent(uint64_t n) {
  if (gHanded == nullptr) PANIC("FrameAllocRunPermanent: before FrameAllocInit");
  if (n == 0) return 0;
  uint64_t c = OrdLoad64(&gFree);
  for (;;) {
    if (c < n) {
      Xadd64(&gRunRefused, 1);
      return 0;
    }
    const uint64_t seen = Cas64(&gFree, c, c - n);
    if (seen == c) break;
    c = seen;
  }
  for (uint32_t b = gBlockCount; b-- > 0;) {
    const uint64_t first = gBlocks[b].first, count = (gBlocks[b].hi - gBlocks[b].lo) / kFrameBytes;
    if (count < n) continue;
    uint64_t s = first + count - n;  // the window [s, s + n), from the block's top down
    for (;;) {
      uint64_t k = n;  // the highest handed-out frame in the window, as an offset; n: none
      for (uint64_t j = n; j-- > 0;) {
        if (Handed(s + j)) {
          k = j;
          break;
        }
      }
      if (k == n) {
        uint64_t got = 0;
        while (got < n && !TestAndSet(gHanded, s + got, true)) ++got;
        if (got == n) {
          for (uint64_t j = 0; j < n; ++j) OrdFetchOr64(&gPermanent[(s + j) / 64], uint64_t{1} << ((s + j) % 64));
          Xadd64(&gRuns, 1);
          Xadd64(&gRunFrames, n);
          return AddressOf(s);
        }
        for (uint64_t j = 0; j < got; ++j) TestAndSet(gHanded, s + j, false);  // lost frame s + got to another CPU
        k = got;
      }
      if (s + k < first + n) break;  // no window of n left below the handed-out frame
      s = s + k - n;
    }
  }
  Xadd64(&gFree, n);
  Xadd64(&gRunRefused, 1);
  return 0;
}

#if defined(KRAKEN_FRAME_SELFTEST) && KRAKEN_FRAME_SELFTEST
namespace {
// (b3) the side maps' run (FrameAllocRunPermanent): 3 frames, contiguous inside one block, none of
// them the frame taken just before; each refused by FrameFreeChecked and counted. A run longer than
// any block, and one past the free count, are refused with the free count unchanged.
void StepRunPermanent() {
  const uint64_t top = FrameAlloc();
  FrameAllocCounts c0 = FrameAllocGetCounts();
  const uint64_t runs0 = OrdLoad64(&gRuns), frames0 = OrdLoad64(&gRunFrames), refused0 = OrdLoad64(&gRunRefused);
  const uint64_t p = FrameAllocRunPermanent(3);
  uint64_t f0 = 0, f2 = 0;
  bool ok = top != 0 && p != 0 && p % kFrameBytes == 0 && FrameIndexOf(p, &f0) &&
            FrameIndexOf(p + 2 * kFrameBytes, &f2) && f2 == f0 + 2 && AddressOf(f2) == p + 2 * kFrameBytes;
  uint64_t longest = 0;
  bool one = false;  // some block holds the whole run
  for (uint32_t b = 0; b < gBlockCount; ++b) {
    const uint64_t c = (gBlocks[b].hi - gBlocks[b].lo) / kFrameBytes;
    longest = c > longest ? c : longest;
    one = one || (gBlocks[b].lo <= p && p + 3 * kFrameBytes <= gBlocks[b].hi);
  }
  DisplayString("frames: run: frame taken before ");
  DisplayUint64(top);
  DisplayString(", run of 3 at ");
  DisplayUint64(p);
  DisplayString(", longest block ");
  DisplayUint64(longest);
  DisplayString(" frames, free ");
  DisplayUint64(c0.free_frames);
  DisplayString("\n");
  Line("run: 3 frames, contiguous inside one block, not the frame taken before",
       ok && one && (top < p || top >= p + 3 * kFrameBytes));
  bool perm = ok;
  for (uint64_t j = 0; perm && j < 3; ++j) perm = Handed(f0 + j) && !FrameFreeChecked(p + j * kFrameBytes);
  FrameAllocCounts c1 = FrameAllocGetCounts();
  Line("run: each frame permanent (refused by a free), counted",
       perm && c1.free_frames + 3 == c0.free_frames && c1.refused - c0.refused >= 3 &&
           OrdLoad64(&gRuns) == runs0 + 1 && OrdLoad64(&gRunFrames) == frames0 + 3);
  const uint64_t q = FrameAllocRunPermanent(longest + 1);
  Line("run: one longer than any block refused, the free count unchanged",
       q == 0 && FramesFree() == c1.free_frames && OrdLoad64(&gRunRefused) == refused0 + 1 &&
           OrdLoad64(&gRuns) == runs0 + 1);
  const uint64_t r = FrameAllocRunPermanent(FramesFree() + 1);
  Line("run: one past the free count refused, the free count unchanged",
       r == 0 && FramesFree() == c1.free_frames && OrdLoad64(&gRunRefused) == refused0 + 2 &&
           OrdLoad64(&gRuns) == runs0 + 1);
  Line("run: the frame taken before freed", top != 0 && FrameFreeChecked(top) && FramesFree() == c1.free_frames + 1);
}
}  // namespace
#endif
#endif

#if defined(KRAKEN_GB_FORCE_DSM) && KRAKEN_GB_FORCE_DSM
// GB_FORCE_DSM=1 (build.sh; QEMU rows only, never a board image): the display
// function's stolen memory (DSM) is ordinary RAM in QEMU, so the frames would
// cover it, and the device's writes to the "stolen" pages would land in frames
// handed out (top-down) before the tests take them. Its range, from 00:02.0's
// GGC (50h, GMS) and BDSM (C0h/C4h) through the legacy configuration ports
// (nothing is mapped yet), rounded out to 2 MiB, becomes a third exclusion;
// x stays sorted and disjoint (merged with the bump's block on overlap).
// Placed after every PANIC in this file, so that no other line moves.
namespace {
uint32_t PciCf8Read32(uint32_t off) {
  uint32_t a = 0x80000000u | (2u << 11) | (off & 0xFCu), v;
  __asm__ volatile("outl %0, %w1" : : "a"(a), "Nd"(0xCF8) : "memory");
  __asm__ volatile("inl %w1, %0" : "=a"(v) : "Nd"(0xCFC) : "memory");
  return v;
}
}  // namespace

uint32_t FrameExcludeForcedDsm(uint64_t (*x)[2]) {
  if ((PciCf8Read32(0x00) & 0xFFFF) != 0x8086) return 2;
  uint32_t gms = (PciCf8Read32(0x50) >> 8) & 0xFF;
  uint64_t bytes = gms < 0xF0 ? uint64_t{gms} * (32ull << 20) : uint64_t{gms - 0xF0 + 1} * (4ull << 20);
  uint64_t base = (PciCf8Read32(0xC0) & ~0xFFFFFu) | uint64_t{PciCf8Read32(0xC4)} << 32;
  if (bytes == 0 || base == 0) return 2;
  uint64_t lo = Down2M(base), hi = Up2M(base + bytes);
  if (lo < x[0][1]) lo = x[0][1];
  DisplayString("frames: excluded the stolen memory (GB_FORCE_DSM) ");
  DisplayUint64(lo);
  DisplayString("-");
  DisplayUint64(hi);
  DisplayString("\n");
  {  // the firmware's map over the stolen memory, for the record
    uint32_t type;
    uint64_t start, pages;
    for (uint64_t i = 0; MemoryMapEntry(i, &type, &start, &pages); ++i) {
      if (start + pages * kPageBytes <= base || base + bytes <= start) continue;
      DisplayString("frames: stolen memory map type ");
      DisplayUint64(type);
      DisplayString(" ");
      DisplayUint64(start);
      DisplayString(" pages ");
      DisplayUint64(pages);
      DisplayString("\n");
    }
  }
  if (lo < x[1][1] && x[1][0] < hi) {  // overlaps the bump's block: one exclusion
    if (lo < x[1][0]) x[1][0] = lo;
    if (hi > x[1][1]) x[1][1] = hi;
    return 2;
  }
  if (lo < x[1][0]) {  // below the bump's block
    x[2][0] = x[1][0];
    x[2][1] = x[1][1];
    x[1][0] = lo;
    x[1][1] = hi;
  } else {
    x[2][0] = lo;
    x[2][1] = hi;
  }
  return 3;
}

bool FrameForcedDsmUnusable(uint64_t pa) {
  uint32_t type;
  uint64_t start, pages;
  for (uint64_t i = 0; MemoryMapEntry(i, &type, &start, &pages); ++i) {
    if (pa < start || pa >= start + pages * kPageBytes) continue;
    return !(type == EfiConventionalMemory || type == EfiBootServicesCode || type == EfiBootServicesData);
  }
  return true;  // in no entry: not RAM the map gives
}
#endif
