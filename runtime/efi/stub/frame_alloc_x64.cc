// Kraken EFI stub, x86-64: the 2 MiB frame allocator (frame_alloc_x64.h).

#include "frame_alloc_x64.h"

#include <efi.h>

#include "debug.h"
#include "page_alloc_x64.h"  // ReserveBytes, kPageBytes
#include "x64_mmu.h"  // AllocatePages, PageBlockBounds, MemoryMapEntry, IdentityMappedWriteBack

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
uint64_t gWords = 0;
uint64_t gFree = 0;  // atomic, see the header's contract

FrameAllocCounts gCounts = {};
void Count(uint64_t& c) { __atomic_fetch_add(&c, 1, __ATOMIC_RELAXED); }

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
  uint64_t old = on ? __atomic_fetch_or(w, m, __ATOMIC_ACQ_REL)
                    : __atomic_fetch_and(w, ~m, __ATOMIC_ACQ_REL);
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
  uint64_t n = __atomic_load_n(&gFree, __ATOMIC_RELAXED);
  do {
    if (n < floor + 1) return false;
  } while (!__atomic_compare_exchange_n(&gFree, &n, n - 1, true, __ATOMIC_ACQUIRE,
                                        __ATOMIC_RELAXED));
  return true;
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
      uint64_t clear = ~__atomic_load_n(&gHanded[wi], __ATOMIC_RELAXED) & valid;
      while (clear != 0) {
        unsigned b = 63 - static_cast<unsigned>(__builtin_clzll(clear));
        uint64_t f = wi * 64 + b;
        if (!TestAndSet(gHanded, f, true)) return f;
        clear &= ~(uint64_t{1} << b);
      }
    }
    Count(gCounts.rescans);
#if defined(KRAKEN_FRAME_SELFTEST) && KRAKEN_FRAME_SELFTEST
    if (++scans == (uint64_t{1} << 16)) PANIC("FrameAlloc: the free count promised a frame no scan finds");
#endif
  }
}

uint64_t Take(uint64_t floor, bool unit) {
  if (gHanded == nullptr) PANIC("FrameAlloc: before FrameAllocInit");
  if (!ReserveOne(floor)) {
    Count(unit ? gCounts.unit_refused : gCounts.refused);
    return 0;
  }
  uint64_t f = Claim();
  if (__atomic_load_n(&gSplit[f / 64], __ATOMIC_RELAXED) & (uint64_t{1} << (f % 64))) {
    PANIC("FrameAlloc: a free frame is marked split");
  }
  Count(gCounts.allocs);
  return AddressOf(f);
}

}  // namespace

void FrameAllocInit() {
  if (gHanded != nullptr) PANIC("FrameAllocInit: twice");
  uint64_t blo, bhi;
  PageBlockBounds(&blo, &bhi);
  // The exclusions, sorted: the first 2 MiB (page 0, the AP bootstrap) and
  // the bump's block rounded out to 2 MiB.
  uint64_t x[2][2] = {{0, kFrameBytes}, {Down2M(blo), Up2M(bhi)}};
  if (x[1][0] < x[0][1]) x[1][0] = x[0][1];
  uint32_t type;
  uint64_t start, pages;
  for (uint64_t i = 0; MemoryMapEntry(i, &type, &start, &pages); ++i) {
    if (type != EfiConventionalMemory || pages == 0) continue;
    AddMinus(start, start + pages * kPageBytes, x, 2);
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
  gReserve = ReserveBytes(gFrames * kFrameBytes) / kFrameBytes;
  __atomic_store_n(&gFree, gFrames, __ATOMIC_RELAXED);
  // Last: gHanded != nullptr is "initialised".
  __atomic_store_n(&gHanded, reinterpret_cast<uint64_t*>(AllocatePages(map_pages)),
                   __ATOMIC_RELEASE);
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

bool FrameFreeChecked(uint64_t pa) {
  if (gHanded == nullptr) PANIC("FrameFree: before FrameAllocInit");
  uint64_t f = (pa % kFrameBytes == 0) ? FrameOf(pa) : ~uint64_t{0};
  if (f == ~uint64_t{0} ||
      (__atomic_load_n(&gSplit[f / 64], __ATOMIC_ACQUIRE) & (uint64_t{1} << (f % 64))) ||
      !TestAndSet(gHanded, f, false)) {
    Count(gCounts.refused);
    return false;
  }
#if KRAKEN_FRAME_SELFTEST == 2
  uint64_t n = *reinterpret_cast<volatile uint64_t*>(&gFree);
  for (int i = 0; i < 256; ++i) __asm__ volatile("pause");
  *reinterpret_cast<volatile uint64_t*>(&gFree) = n + 1;
#else
  __atomic_fetch_add(&gFree, 1, __ATOMIC_RELEASE);
#endif
  Count(gCounts.frees);
  return true;
}

uint64_t FrameCount() { return gFrames; }

uint64_t FramesFree() { return __atomic_load_n(&gFree, __ATOMIC_RELAXED); }

bool FrameIndexOf(uint64_t pa, uint64_t* f) {
  if (gHanded == nullptr) return false;
  *f = FrameOf(pa);
  return *f != ~uint64_t{0};
}

bool FrameIsSplit(uint64_t f) {
  return (__atomic_load_n(&gSplit[f / 64], __ATOMIC_ACQUIRE) >> (f % 64)) & 1;
}

void FrameSetSplit(uint64_t pa) {
  uint64_t f = 0;
  if (pa % kFrameBytes != 0 || !FrameIndexOf(pa, &f) ||
      !((__atomic_load_n(&gHanded[f / 64], __ATOMIC_ACQUIRE) >> (f % 64)) & 1)) {
    PANIC("FrameSetSplit: not a frame FrameAlloc handed out");
  }
  __atomic_fetch_or(&gSplit[f / 64], uint64_t{1} << (f % 64), __ATOMIC_RELEASE);
}

bool InFrameBlock(uint64_t pa) { return gHanded != nullptr && FrameOf(pa) != ~uint64_t{0}; }

FrameAllocCounts FrameAllocGetCounts() {
  FrameAllocCounts r = {};
  r.blocks = gBlockCount;
  r.frames = gFrames;
  r.reserve_frames = gReserve;
  r.free_frames = __atomic_load_n(&gFree, __ATOMIC_RELAXED);
  r.dropped_max = gDroppedMax;
  r.dropped_not_wb = gDroppedNotWb;
  r.short_ranges = gShort;
  r.allocs = __atomic_load_n(&gCounts.allocs, __ATOMIC_RELAXED);
  r.frees = __atomic_load_n(&gCounts.frees, __ATOMIC_RELAXED);
  r.refused = __atomic_load_n(&gCounts.refused, __ATOMIC_RELAXED);
  r.unit_refused = __atomic_load_n(&gCounts.unit_refused, __ATOMIC_RELAXED);
  r.rescans = __atomic_load_n(&gCounts.rescans, __ATOMIC_RELAXED);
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

#if KRAKEN_FRAME_SCREEN
uint64_t gLinesOk = 0;                // for FRAME_SCREEN's summary
const char* gFirstFailed = nullptr;
uint64_t gScrHighest = 0;             // StepEdge's highest frame taken
#endif

void Line(const char* what, bool ok) {
  DisplayString("frames: ");
  DisplayString(what);
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
#if KRAKEN_FRAME_SCREEN
  if (ok) {
    ++gLinesOk;
  } else {
    ++gTestFailures;
    if (gFirstFailed == nullptr) gFirstFailed = what;
  }
#else
  if (!ok) ++gTestFailures;
#endif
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
  uint64_t g = FrameAlloc();
  Line("refuses an unaligned address", g != 0 && !FrameFreeChecked(g + 4096));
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
uint32_t gDone = 0, gDone2 = 0, gRaceFreed = 0;  // gRaceFreed: APs past their race frees
uint64_t gAccepted = 0, gChurnBad = 0, gChurnTaken = 0;
uint64_t gEdgeTaken = 0, gEdgeMinFree = ~uint64_t{0};

void Churn(uint64_t tag) {
  for (uint32_t i = 0; i < kChurn; ++i) {
    uint64_t f = FrameAlloc();
    if (f == 0) continue;
    __atomic_fetch_add(&gChurnTaken, 1, __ATOMIC_RELAXED);
    auto* w = reinterpret_cast<volatile uint64_t*>(f);
    w[1] = tag;
    for (int k = 0; k < 64; ++k) __asm__ volatile("pause");
    if (w[1] != tag) __atomic_fetch_add(&gChurnBad, 1, __ATOMIC_RELAXED);
    if (!FrameFreeChecked(f)) __atomic_fetch_add(&gChurnBad, 1, __ATOMIC_RELAXED);
  }
}

// (d) the reserve edge: every CPU takes FrameAllocForUnit until refused and
// records the lowest free count it saw after a take; the BSP frees them all.
// The taken frames form a list through their own first word, pushed with a
// compare-and-swap, so any number of them is recorded (a board with 16 GiB
// has thousands of frames above the reserve).
uint64_t gEdgeHead = 0;
void Edge() {
  for (;;) {
    uint64_t f = FrameAllocForUnit();
    if (f == 0) break;
    uint64_t n = FramesFree();
    uint64_t m = __atomic_load_n(&gEdgeMinFree, __ATOMIC_RELAXED);
    while (n < m && !__atomic_compare_exchange_n(&gEdgeMinFree, &m, n, true, __ATOMIC_RELAXED,
                                                 __ATOMIC_RELAXED)) {
    }
    auto* w = reinterpret_cast<volatile uint64_t*>(f);
    uint64_t h = __atomic_load_n(&gEdgeHead, __ATOMIC_RELAXED);
    do {
      w[0] = h;
    } while (!__atomic_compare_exchange_n(&gEdgeHead, &h, f, true, __ATOMIC_RELEASE, __ATOMIC_RELAXED));
    __atomic_fetch_add(&gEdgeTaken, 1, __ATOMIC_RELAXED);
  }
}

void WaitAps(uint32_t* done, uint32_t aps) {
  uint64_t t0 = rdtsc();
  while (__atomic_load_n(done, __ATOMIC_ACQUIRE) < aps && rdtsc() - t0 < (uint64_t{1} << 37)) {
    __asm__ volatile("pause");
  }
}

void StepRace(uint32_t aps) {
  if (aps < 2) {
    DisplayString("frames: multi-CPU steps skipped (fewer than 2 APs)\n");
    __atomic_store_n(&gGo, 2, __ATOMIC_RELEASE);
    return;
  }
  FrameAllocCounts c0 = FrameAllocGetCounts();
  gRaceAps = aps;
  uint64_t half = FramesFree() / 2;
  gRaceN = half < kRaceFrames ? static_cast<uint32_t>(half) : kRaceFrames;
  for (uint32_t i = 0; i < gRaceN; ++i) gRace[i] = FrameAlloc();
  __atomic_store_n(&gGo, 1, __ATOMIC_RELEASE);
  WaitAps(&gDone, aps);
  uint32_t done = __atomic_load_n(&gDone, __ATOMIC_ACQUIRE);
  FrameAllocCounts c1 = FrameAllocGetCounts();
  uint64_t acc = __atomic_load_n(&gAccepted, __ATOMIC_RELAXED);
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
  if (aps >= 2) __atomic_store_n(&gGo, 3, __ATOMIC_RELEASE);
  Edge();
  if (aps >= 2) WaitAps(&gDone2, aps);
  FrameAllocCounts c1 = FrameAllocGetCounts();
  uint64_t taken = __atomic_load_n(&gEdgeTaken, __ATOMIC_RELAXED);
  DisplayString("frames: reserve edge: taken ");
  DisplayUint64(taken);
  DisplayString(", free at the edge ");
  DisplayUint64(c1.free_frames);
  DisplayString(", lowest seen ");
  DisplayUint64(gEdgeMinFree);
  DisplayString(", reserve ");
  DisplayUint64(c1.reserve_frames);
  // The list, walked at most taken + 1 steps (a damaged link cannot loop).
  uint64_t highest = 0, listed = 0;
  for (uint64_t f = __atomic_load_n(&gEdgeHead, __ATOMIC_ACQUIRE); f != 0 && listed <= taken;
       f = *reinterpret_cast<volatile uint64_t*>(f)) {
    highest = f > highest ? f : highest;
    ++listed;
  }
#if KRAKEN_FRAME_SCREEN
  gScrHighest = highest;
#endif
  DisplayString(", highest frame taken ");
  DisplayUint64(highest);
  DisplayString("\n");
  Line("reserve edge: unit takes stop exactly at the reserve",
       listed == taken && c1.free_frames == c1.reserve_frames &&
           (taken == 0 || gEdgeMinFree >= c1.reserve_frames) && taken == c0.free_frames - c0.reserve_frames);
  uint64_t k = FrameAlloc();
  Line("reserve edge: the kernel may enter the reserve", c1.reserve_frames == 0 || k != 0);
  if (k != 0) FrameFreeChecked(k);
  bool freed = true;
  uint64_t f = __atomic_load_n(&gEdgeHead, __ATOMIC_ACQUIRE);
  for (uint64_t i = 0; f != 0 && i < listed; ++i) {
    uint64_t next = *reinterpret_cast<volatile uint64_t*>(f);  // before the frame is free
    freed = FrameFreeChecked(f) && freed;
    f = next;
  }
  __atomic_store_n(&gEdgeHead, 0, __ATOMIC_RELAXED);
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
  while ((go = __atomic_load_n(&gGo, __ATOMIC_ACQUIRE)) == 0) __asm__ volatile("pause");
  if (go == 2) return;
  uint64_t tag = 0xF4A30000 + readgsqword(offsetof(Cpu, lapic_id));
  for (uint32_t i = 0; i < gRaceN; ++i) {
    if (FrameFreeChecked(gRace[i])) __atomic_fetch_add(&gAccepted, 1, __ATOMIC_RELAXED);
  }
  // Every AP is past its race frees before any churns: otherwise a churn
  // could take a raced frame that a slower AP then frees under it.
  __atomic_fetch_add(&gRaceFreed, 1, __ATOMIC_ACQ_REL);
  while (__atomic_load_n(&gRaceFreed, __ATOMIC_ACQUIRE) < gRaceAps) __asm__ volatile("pause");
  Churn(tag);
  __atomic_fetch_add(&gDone, 1, __ATOMIC_RELEASE);
  while ((go = __atomic_load_n(&gGo, __ATOMIC_ACQUIRE)) < 3) __asm__ volatile("pause");
  if (go == 4) return;
  Edge();
  __atomic_fetch_add(&gDone2, 1, __ATOMIC_RELEASE);
}

#if KRAKEN_FRAME_SCREEN
#include "stub.h"  // halt_forever (here, not at the top: the file's assert line numbers stay those of FRAME_SCREEN=0)

// FRAME_SCREEN=1 (build.sh, with FRAME_SELFTEST=1): for a board without a
// serial port, one static screen after the self-test, then halt (the unit
// is not run): the screen cleared, rows of hex values each with a check
// value (value mod 97, decimal), the table check (sum of the values mod
// 9973), then PASS or "FAIL <first failed line>", so that a photograph
// can be transcribed and checked.
void ScreenRow(const char* label, uint64_t v, uint64_t* sum) {
  DisplayString(label);
  DisplayHex(v, 12);
  DisplayString("  ");
  DisplayChars(&"0123456789"[v % 97 / 10], 1);
  DisplayChars(&"0123456789"[v % 97 % 10], 1);
  DisplayString("\n");
  *sum += v;
}

[[noreturn]] void FrameScreen(uint32_t aps) {
  FrameAllocCounts c = FrameAllocGetCounts();
  DisplayClear(DisplayRows(2) >= 20 ? 2 : 1);
  DisplayString("frames self-test, hex       chk\n");
  uint64_t sum = 0;
  ScreenRow("blocks    ", c.blocks, &sum);
  ScreenRow("frames    ", c.frames, &sum);
  ScreenRow("reserve   ", c.reserve_frames, &sum);
  ScreenRow("free      ", c.free_frames, &sum);
  ScreenRow("lowest    ", c.lowest, &sum);
  ScreenRow("end       ", c.highest_end, &sum);
  ScreenRow("aps       ", aps, &sum);
  ScreenRow("raceacc   ", __atomic_load_n(&gAccepted, __ATOMIC_RELAXED), &sum);
  ScreenRow("racen     ", gRaceN, &sum);
  ScreenRow("churn     ", __atomic_load_n(&gChurnTaken, __ATOMIC_RELAXED), &sum);
  ScreenRow("mismatch  ", __atomic_load_n(&gChurnBad, __ATOMIC_RELAXED), &sum);
  ScreenRow("edge      ", __atomic_load_n(&gEdgeTaken, __ATOMIC_RELAXED), &sum);
  ScreenRow("highest   ", gScrHighest, &sum);
  ScreenRow("linesok   ", gLinesOk, &sum);
  ScreenRow("failed    ", gTestFailures, &sum);
  DisplayString("table check ");
  uint64_t tc = sum % 9973;
  char d[4] = {static_cast<char>('0' + tc / 1000), static_cast<char>('0' + tc / 100 % 10),
               static_cast<char>('0' + tc / 10 % 10), static_cast<char>('0' + tc % 10)};
  DisplayChars(d, 4);
  DisplayString("\n");
  if (gTestFailures == 0) {
    DisplayString("PASS\n");
  } else {
    DisplayString("FAIL ");
    DisplayString(gFirstFailed != nullptr ? gFirstFailed : "?");
    DisplayString("\n");
  }
  halt_forever();
}
#endif

void FrameSelfTest(uint32_t aps) {
  DisplayString("--- frame allocator self-test ---\n");
  StepAllocFree();
  StepRefusals();
  StepRace(aps);
  if (gTestFailures == 0) {
    StepEdge(aps);
    StepCoverage();
  } else {
    // A failed race leaves the bitmap or the count wrong (FRAME_SELFTEST=2
    // makes it so): the later steps would not end. The APs are released.
    __atomic_store_n(&gGo, 4, __ATOMIC_RELEASE);
    DisplayString("frames: remaining steps skipped (the allocator's state is not trusted)\n");
  }
  if (gTestFailures == 0) {
    DisplayString("frames: self-test ok\n");
  } else {
    DisplayString("frames: self-test FAILED\n");
  }
#if KRAKEN_FRAME_SCREEN
  FrameScreen(aps);
#endif
}
#endif
