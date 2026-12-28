// Kraken EFI stub, x86-64: the binman heap's spaces and region table
// (heap_x64.h).

#include "heap_x64.h"

#include "debug.h"            // PANIC; cpu_relax (the test builds' release and take waits)
#include "frame_alloc_x64.h"  // FrameAllocPermanent, FramesFree: S's frames
#include "ord_x64.h"          // Cas64, Load8, OrdLoad64, Xadd64, ZeroPages
#include "windows_x64.h"      // kColourMask, kLowerBumpStart
#include "x64.h"              // kMaxCpus, ThisCpuIndex, readrflags, kRflagsIf
#include "x64_mmu.h"          // Allocate2MVirtualAddress, AllocatePages, BumpPagesLeft, Map2MPage
#if defined(KRAKEN_LOS) && KRAKEN_LOS
#include "ord_cpu_x64.h"  // TlbRetire, TlbGateSelf: rule L for L's slots
#include "sidemap_x64.h"  // SideMapSlot, kSmLos, LosTablePagesFor, LosPdBytesFor
#endif

namespace {

uint64_t gSBase = 0, gSBytes = 0, gMapped = 0, gLBase = 0, gLBytes = 0;
uint8_t* gRegions = nullptr; uint32_t* gRunGroups = nullptr;  // (gSBytes + gLBytes) >> kRegionShift bytes; a run's groups by its head group (gGroups words)
uint64_t gRegionCount = 0;
uint64_t gMapRefused = 0;  // pages HeapMapArgsOk refused (0 unless the code above is wrong)
uint64_t gFromFrames = 0, gFromBump = 0;  // S's 2 MiB pages: frames taken, bump pages instead
uint64_t gGroups = 0;  // whole groups (blocks) in S's mapped part

// Every Release counts itself in two words, both by a locked add: gRel.begun
// before its tail moves, gRel.ended after its first byte is free. A search that
// finds no free group (HeapTakeBlock's, HeapAllocRun's) reads gRel.ended before
// it starts (e0) and gRel.begun after it ends (b1), and subtracts the Releases
// it made itself (own: HeapAllocRun's rollbacks). If b1 - own == e0, no other
// Release was in flight when e0 was read and none began after it, so every
// group the search found held was still held when b1 was read: the refusal
// holds at that read, and S had no free group (no window of free groups, for
// a run) then. Otherwise the search runs again, at most kRescanMax times in
// all; a refusal after the last is counted (rescan_capped), and is an early
// heap abort, never a late one. Each search reads gRel.ended once per pass
// (one load on a search that succeeds first time); gRel.begun only after a
// pass that found nothing. The words are read and written only through
// ord_x64's routines.
// On a line of their own: every Release writes them, and nothing a search
// reads on each iteration (gGroups, gRegions, the region table) may share it.
struct alignas(64) RelCounts {
  uint64_t begun, ended;
};
RelCounts gRel = {0, 0};
// A liveness bound, not a derived one: a pass runs again only if a Release
// began or ended during it, and other CPUs may keep releasing for ever, so
// some cap is needed. 2 + kMaxCpus lets each other CPU's Release in flight
// make a pass run again once, plus two; at 256 CPUs that is 258 full scans
// of S with interrupts off in the worst case. A refusal after it is counted
// (rescan_capped) and is an early heap abort.
constexpr uint32_t kRescanMax = 2 + kMaxCpus;

// Each CPU's own line: written by that CPU only (HeapTakeBlock and the rest
// name their CPU, which must be the caller), read by the counters' readers.
struct alignas(64) PerCpu {
  uint64_t hint;     // the group the next search starts at
  uint64_t reserve;  // 1 + the reserved group, 0 if none
  HeapCounts n;
};
static_assert(sizeof(PerCpu) % 64 == 0, "one line per CPU, at least");
PerCpu gPer[kMaxCpus];

#if defined(KRAKEN_LOS) && KRAKEN_LOS
// The large-object space (heap_x64.h). Its tables live in the side-map slot
// kSmLos (identity-mapped frames, zeroed at boot, never unmapped), in this
// order: the records, the frame shadow, the state bytes, the free stacks and
// the retired queues (each class's part of the last two at its first slot's
// index). A slot's index is global: class j's slots are LosSlotsBelow(j) ..
// LosSlotsBelow(j + 1) - 1.
LosRecord* gLosRec = nullptr;
uint64_t* gLosFrame = nullptr;  // per 2 MiB page of L: the frame mapped there, 0 if none
uint8_t* gLosState = nullptr;   // per slot: LosSlotState
uint32_t* gLosStack = nullptr;  // per class, from its first index: its free slots (top at free_top)
uint32_t* gLosQueue = nullptr;  // per class, from its first index: its retired slots, a ring in tag order
// Per class, under its lock (taken with interrupts masked; never held across
// Map2MPage, Unmap2MPage, ZeroPages or a frame call): its free stack's height,
// the slots never used yet (taken in order, so no boot-time fill), and its
// retired ring's head and tail (counts; entries at count mod the class's slots).
struct alignas(64) LosClass {
  uint32_t lock;
  uint64_t free_top, unused_from, q_head, q_tail;
};
LosClass gLosClass[kLosClasses];
HeapLosCounts gLosCounts = {};
uint64_t gLosLastTag = 0;    // the last retire's tag (the self-test reads it)
uint64_t gLosShortAfter = 0;  // LOS_SELFTEST: 1 + the frames the next take gets before a refusal, 0 if none

uint64_t LosSlotBase(uint64_t s, unsigned j) {
  return gLBase + j * kLosRegionBytes + ((s - LosSlotsBelow(j)) << (21 + j));
}
uint64_t LosFrameIndex(uint64_t va) { return (va - gLBase) >> 21; }
unsigned LosClassOf(uint64_t s) {
  unsigned j = 0;
  while (j + 1 < kLosClasses && s >= LosSlotsBelow(j + 1)) ++j;
  return j;
}
// The slot whose first byte is a (uncoloured, inside L), or kLosSlots.
uint64_t LosSlotAt(uint64_t a) {
  if (a < gLBase || a - gLBase >= gLBytes) return kLosSlots;
  const unsigned j = static_cast<unsigned>((a - gLBase) >> kLosRegionShift);
  const uint64_t off = (a - gLBase) & (kLosRegionBytes - 1);
  if ((off & ((uint64_t{1} << (21 + j)) - 1)) != 0) return kLosSlots;
  return LosSlotsBelow(j) + (off >> (21 + j));
}
// The slot whose bytes hold a (inside L), its class in *j.
uint64_t LosSlotHolding(uint64_t a, unsigned* j) {
  *j = static_cast<unsigned>((a - gLBase) >> kLosRegionShift);
  return LosSlotsBelow(*j) + (((a - gLBase) & (kLosRegionBytes - 1)) >> (21 + *j));
}
uint8_t LosState(uint64_t s) {
  const uint64_t w = OrdLoad64(reinterpret_cast<const uint64_t*>(gLosState + (s & ~uint64_t{7})));
  return static_cast<uint8_t>(w >> ((s & 7) * 8));
}
// Slot s: was -> now by CAS on the aligned 8 bytes that hold its state (as
// RegionCas); false if the byte was not `was`.
bool LosCas(uint64_t s, uint8_t was, uint8_t now) {
  uint64_t* w = reinterpret_cast<uint64_t*>(gLosState + (s & ~uint64_t{7}));
  const unsigned sh = static_cast<unsigned>(s & 7) * 8;
  for (;;) {
    const uint64_t old = OrdLoad64(w);
    if (((old >> sh) & 0xFF) != was) return false;
    const uint64_t nw = (old & ~(uint64_t{0xFF} << sh)) | uint64_t{now} << sh;
    if (Cas64(w, old, nw) == old) return true;
  }
}
void LosStep(uint64_t s, uint8_t was, uint8_t now) {
  if (!LosCas(s, was, now)) PANIC("heap: L: a slot not in the state its owner holds");
}
// Under class j's lock: a free slot (the stack, else the next never used), or kLosSlots.
uint64_t LosPop(unsigned j) {
  LosClass& c = gLosClass[j];
  if (c.free_top != 0) return gLosStack[LosSlotsBelow(j) + --c.free_top];
  if (c.unused_from < LosClassSlots(j)) return LosSlotsBelow(j) + c.unused_from++;
  return kLosSlots;
}
void LosPush(unsigned j, uint64_t s) {
  LosClass& c = gLosClass[j];
  gLosStack[LosSlotsBelow(j) + c.free_top++] = static_cast<uint32_t>(s);
}

// L's part of HeapRegionState.
HeapRegion LosRegionState(uint64_t a) {
  unsigned j = 0;
  const uint64_t s = LosSlotHolding(a, &j);
  switch (LosState(s)) {
    case kLosLive:
      return a - LosSlotBase(s, j) < OrdLoad64(&gLosRec[s].pages) * kHeapPageBytes ? kRegLosHead : kRegLosUnbound;
    case kLosHeld: case kLosRetired: case kLosReaping:
      return kRegLosRetired;
    default:
      return kRegLosUnbound;
  }
}

// HeapSetup's checks of L before its page directories are built: the
// sizers (sidemap_x64.h) against the geometry, and L below the lower bump's
// end. A PANIC with the numbers.
void LosSetupCheck(uint64_t heap_bytes) {
  if (heap_bytes != kLosBudgetBytes || LosTablePagesFor(heap_bytes) != kLosTablePages ||
      LosPdBytesFor(heap_bytes) != kLosPdBytes) {
    DisplayString("heap: L: sized for tables ");
    DisplayUint64(LosTablePagesFor(heap_bytes));
    DisplayString(" pages, PDs ");
    DisplayUint64(LosPdBytesFor(heap_bytes));
    DisplayString(" bytes; the geometry has ");
    DisplayUint64(kLosTablePages);
    DisplayString(" and ");
    DisplayUint64(kLosPdBytes);
    DisplayString("\n");
    PANIC("heap: L: the side-map slot or the bump term sized otherwise than L");
  }
  if (gLBase + gLBytes > (uint64_t{1} << 44) - 4096) {
    DisplayString("heap: L ");
    DisplayUint64(gLBase);
    DisplayString(" + ");
    DisplayUint64(gLBytes);
    DisplayString(" past the lower bump end ");
    DisplayUint64((uint64_t{1} << 44) - 4096);
    DisplayString("\n");
    PANIC("heap: L past the lower bump end");
  }
}

// HeapSetup's last step for L, once its page directories are built: the
// tables from their side-map slot, and the boot line.
void LosSetupTables() {
  const uint64_t t = SideMapSlot(kSmLos, kLosTablePages);
  gLosRec = reinterpret_cast<LosRecord*>(t);
  gLosFrame = reinterpret_cast<uint64_t*>(t + kLosSlots * sizeof(LosRecord));
  gLosState = reinterpret_cast<uint8_t*>(gLosFrame + kLosFrames);
  gLosStack = reinterpret_cast<uint32_t*>(gLosState + (kLosSlots + 7) / 8 * 8);
  gLosQueue = gLosStack + kLosSlots;
  if (!KRAKEN_HEAL_LOS_SETUP(gLBase, gLBytes, gLosState, gLosRec)) PANIC("heap: L: the heal's copy of L's words refused");
  DisplayString("heap: L ");
  DisplayUint64(gLBase);
  DisplayString(" + ");
  DisplayUint64(gLBytes);
  DisplayString(" (classes ");
  DisplayUint64(kLosClasses);
  DisplayString(" of ");
  DisplayUint64(kLosRegionBytes);
  DisplayString(", slots ");
  DisplayUint64(kLosSlots);
  DisplayString(", tables ");
  DisplayUint64(kLosTablePages);
  DisplayString(" pages, PDs prebuilt ");
  DisplayUint64(gLBytes >> 30);
  DisplayString(")\n");
}
#endif  // KRAKEN_LOS

constexpr uint64_t RoundUp(uint64_t v, uint64_t to) { return (v + to - 1) / to * to; }

// Lower-half addresses below 2^47 lose their colour; others are left as
// they are (and lie in neither space).
uint64_t Uncoloured(uint64_t a) { return a < (uint64_t{1} << 47) ? a & ~kColourMask : a; }

// Whole 1 GiB slots of the lower bump: pad the cursor to a slot boundary,
// then take `slots` slots; the cursor ends on a slot boundary too, so the
// next user of the bump starts in a slot of its own.
uint64_t ReserveSlots(uint64_t slots) {
  constexpr uint64_t kPagesPerSlot = kHeapSlotBytes / kHeapPageBytes;
  uint64_t cur = Allocate2MVirtualAddress(0);  // aligns the cursor up to 2 MiB, takes nothing
  uint64_t pad = RoundUp(cur, kHeapSlotBytes) - cur;
  if (pad != 0) Allocate2MVirtualAddress(pad / kHeapPageBytes);
  return Allocate2MVirtualAddress(slots * kPagesPerSlot);
}

// Region r: was -> now by CAS on the aligned 8 bytes that hold it; false if
// the byte was not `was`. A concurrent change to another byte of the word
// only makes the CAS retry.
bool RegionCas(uint64_t r, uint8_t was, uint8_t now) {
  uint64_t* w = reinterpret_cast<uint64_t*>(gRegions + (r & ~uint64_t{7}));
  const unsigned sh = static_cast<unsigned>(r & 7) * 8;
  for (;;) {
    const uint64_t old = OrdLoad64(w);
    if (((old >> sh) & 0xFF) != was) return false;
    const uint64_t nw = (old & ~(uint64_t{0xFF} << sh)) | uint64_t{now} << sh;
    if (Cas64(w, old, nw) == old) return true;
  }
}

uint64_t First(uint64_t g) { return g * kBlockRegions; }
uint64_t GroupBase(uint64_t g) { return gSBase + g * kBlockBytes; }

// The rest of group g's bytes, after its first: was -> now. Only the holder
// of the first byte changes them, so a refusal is a broken protocol.
void SetTail(uint64_t g, uint8_t was, uint8_t now) {
  for (uint64_t r = First(g) + 1; r < First(g) + kBlockRegions; ++r) {
    if (!RegionCas(r, was, now)) PANIC("heap: a group's later region was not in its first region's state");
  }
}

// All of group g: was -> now (the holder's own transitions).
void SetGroup(uint64_t g, uint8_t was, uint8_t now) {
  if (!RegionCas(First(g), was, now)) PANIC("heap: a held group changed under its holder");
  SetTail(g, was, now);
}

// Test builds only (HEAP_SELFTEST): a wait between Release's two steps, so
// the window is wide: HEAP_RELEASE_WAIT=1 (Release's order, which must
// survive it) and HEAP_NEG=release_head_first (the old order, which must
// not); HEAP_NEG=release_count_after_cas (the counts after the first byte,
// HEAP_RACE only) waits for the race row instead (HeapRaceReleaseWait).
void ReleaseWait() {
#if defined(KRAKEN_HEAP_RELEASE_WAIT) || defined(KRAKEN_HEAP_NEG_release_head_first)
  for (uint32_t i = 0; i < (uint32_t{1} << 16); ++i) cpu_relax();
#elif defined(KRAKEN_HEAP_NEG_release_count_after_cas)
  HeapRaceReleaseWait();  // the race row's release waits until the search it races has returned
#endif
}

// Group g, held as `was`, back to free (`now`): the tail first, the first
// byte last, so the group is free only once all of it is (a taker CASes a
// free first byte and then moves the tail from free: it must never find a
// free first byte over a held tail). Two callers return groups to free:
// HeapAllocRun's rollback and HeapReleaseGroup (a retired block's group, or a
// whole run, its tails before its head). Nothing else frees a group: no sweep
// or teardown gives S's groups back. Each Release is counted in gRel.begun
// before its tail moves and in gRel.ended after its first byte is free (above),
// so a search that overlaps it runs again.
void Release(PerCpu& p, uint64_t g, uint8_t was, uint8_t now) {
#if defined(KRAKEN_HEAP_NEG_release_head_first)
  // HEAP_NEG=release_head_first: the first byte first, then the tail; with
  // kBlockRegions > 1 the self-test's run storm must PANIC in a SetTail.
  Xadd64(&gRel.begun, 1);
  if (!RegionCas(First(g), was, now)) PANIC("heap: a held group changed under its holder");
  ReleaseWait();
  SetTail(g, was, now);
  Xadd64(&gRel.ended, 1);
#elif defined(KRAKEN_HEAP_NEG_release_count_after_cas)
  // HEAP_NEG=release_count_after_cas: both counts after the first byte is
  // free, with the wait between: a search that saw the group held and ends in
  // the wait refuses with b1 == e0; the release race row must fail.
  SetTail(g, was, now);
  if (!RegionCas(First(g), was, now)) PANIC("heap: a held group changed under its holder");
  ReleaseWait();
  Xadd64(&gRel.begun, 1);
  Xadd64(&gRel.ended, 1);
#else
  Xadd64(&gRel.begun, 1);
  SetTail(g, was, now);
  ReleaseWait();
  if (!RegionCas(First(g), was, now)) PANIC("heap: a held group changed under its holder");
  Xadd64(&gRel.ended, 1);
#endif
  ++p.n.released;
}

// A group whose first byte is `was`, taken to `now` by CAS, searched from the
// CPU's hint (wrapping once); its tail follows. The group's index + 1, or 0.
uint64_t Take(PerCpu& p, uint8_t was, uint8_t now) {
  for (uint64_t i = 0; i < gGroups; ++i) {
    uint64_t g = p.hint + i;
    if (g >= gGroups) g -= gGroups;
    const uint64_t r = First(g);
    if (Load8(gRegions + r) != was) {
      if (kHeapRace && was == kRegFreeDirty) HeapRaceHook(0);
      continue;
    }
    if (kHeapTakeWait) {
      for (uint32_t k = 0; k < (uint32_t{1} << 16); ++k) cpu_relax();
    }
    if (kHeapNegTakeStoreNotCas ? (gRegions[r] = now, false) : !RegionCas(r, was, now)) {
      ++p.n.cas_lost; ++p.n.take_cas_lost;
      continue;
    }
    SetTail(g, was, now);
    p.hint = g + 1 < gGroups ? g + 1 : 0;
    return g + 1;
  }
  return 0;
}

// Zeroes group g (held, kRegZeroing) in 4 KiB steps.
void ZeroGroup(uint64_t g) {
  const uint64_t base = GroupBase(g);
  for (uint64_t off = 0; off < (kHeapNegZeroFirstPage ? 4096 : kBlockBytes); off += 4096) ZeroPages(reinterpret_cast<void*>(base + off), 1);
}

}  // namespace

uint64_t HeapSBase() { return gSBase; }
uint64_t HeapSBytes() { return gSBytes; }
uint64_t HeapMappedBytes() { return gMapped; }
uint64_t HeapLBase() { return gLBase; }
uint64_t HeapLBytes() { return gLBytes; }
uint64_t HeapMapRefused() { return gMapRefused; }

bool HeapMapArgsOk(uint64_t va, uint64_t pa) {
  return va % kHeapPageBytes == 0 && pa % kHeapPageBytes == 0 && va >= gSBase &&
         va - gSBase < gMapped && gMapped - (va - gSBase) >= kHeapPageBytes;
}

uint64_t HeapSetup(uint64_t heap_bytes, uint32_t cpus) {
  if (cpus == 0 || cpus > kMaxCpus) PANIC("heap: the CPU count is outside 1 .. kMaxCpus");
  gMapped = HeapMappedFor(heap_bytes, cpus);
  {
    // Every page needs a free frame, or 2 MiB - 4 KiB more of the bump (below).
    const uint64_t pages = gMapped / kHeapPageBytes, frames = FramesFree();
    const uint64_t bump = BumpPagesLeft() / (kHeapPageBytes / 4096 * 2 - 1);
    if (pages > frames + bump) {
      DisplayString("heap: S needs ");
      DisplayUint64(gMapped >> 20);
      DisplayString(" MiB of frames (2 x HEAP_MB ");
      DisplayUint64(heap_bytes >> 20);
      DisplayString(", ");
      DisplayUint64(cpus);
      DisplayString(" CPUs, BLOCK_KB ");
      DisplayUint64(kBlockBytes >> 10);
      DisplayString("), only ");
      DisplayUint64((frames + bump) * (kHeapPageBytes >> 20));
      DisplayString(" MiB free; raise --mem\n");
      PANIC("heap: not enough frames for S");
    }
  }
  const uint64_t slots = RoundUp(gMapped, kHeapSlotBytes) / kHeapSlotBytes;
  gSBytes = slots * kHeapSlotBytes;
  gSBase = ReserveSlots(slots);
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  // L: its classes' regions (heap_x64.h, kLosLBytes), adjacent to S.
  gLBytes = kLosLBytes;
  gLBase = ReserveSlots(kLosLBytes / kHeapSlotBytes);
  LosSetupCheck(heap_bytes);
  PrebuildLowerTables(gLBase, gLBytes);  // its one caller: setup, before WakeupAPs
  LosSetupTables();
#else
  // L: as many slots as S (it can never hold more than the budget); not mapped yet.
  gLBytes = gSBytes;
  gLBase = ReserveSlots(slots);  // adjacent to S: S ends on a slot boundary
#endif
#if defined(KRAKEN_HEAP_SELFTEST) && KRAKEN_HEAP_SELFTEST
  HeapSelfTestPreMap(gSBase, gSBytes);
#endif
  // S's frames: one 2 MiB frame of the frame allocator per page (FrameAllocPermanent,
  // a kernel take marked permanent, so that FrameFreeChecked refuses it: S stays mapped
  // for the life of the boot; frames are any RAM, identity-mapped write-back, not
  // zeroed, so zeroed here), or, if none is free, 2 MiB of the bump, 2 MiB-aligned (at
  // most 2 MiB - 4 KiB over-taken; the bump zeroes what it hands out). The pages need
  // not be contiguous: S is contiguous in its slots, not in physical memory.
  // The one site that maps S (the writer-site gate pins it); the checks first, so that
  // Map2MPage's own refusals (which hang) stay unreachable.
  for (uint64_t off = 0; off < gMapped; off += kHeapPageBytes) {
    uint64_t pa = FrameAllocPermanent();
    if (pa != 0) {
      ZeroPages(reinterpret_cast<void*>(pa), kHeapPageBytes / 4096);
      ++gFromFrames;
    } else {
      pa = RoundUp(AllocatePages(kHeapPageBytes / 4096 * 2 - 1), kHeapPageBytes);
      ++gFromBump;
    }
    if (!HeapMapArgsOk(gSBase + off, pa)) {  // refused: not mapped, counted, on the boot line
      ++gMapRefused;
      continue;
    }
    Map2MPage(gSBase + off, pa, PageType::kWriteBack);
  }
  // The table: zeroed bump pages, so every byte starts kRegUnmapped.
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  gRegionCount = gSBytes >> kRegionShift;  // S only: L's states are its slots' (LosRegionState)
#else
  gRegionCount = (gSBytes + gLBytes) >> kRegionShift;
#endif
  gRegions = reinterpret_cast<uint8_t*>(AllocatePages(RoundUp(gRegionCount, 4096) / 4096)); if (gMapped / kBlockBytes >= uint64_t{1} << 32) PANIC("heap: S has more groups than gRunGroups' 32 bits hold"); gRunGroups = reinterpret_cast<uint32_t*>(AllocatePages(RoundUp(4 * (gMapped / kBlockBytes), 4096) / 4096));
  const uint64_t mapped = gMapped >> kRegionShift;
  const uint64_t s_regions = gSBytes >> kRegionShift;
  for (uint64_t r = 0; r < mapped; ++r) gRegions[r] = kRegFreeZeroed;
  // Whole groups only (gMapped is whole 2 MiB pages, so whole blocks). The
  // hints pack the blocks at S's low end: CPU c starts at group 2c, so its
  // first block is 2c and its reserve 2c + 1, and later refills take the
  // lowest free group above (Take). Runs are placed from the high end down
  // (HeapAllocRun), so the free groups stay one stretch between the two and
  // the largest run is bounded by the free groups, not by the CPU count.
  // (CPUs' first refills share table words: RegionCas only retries.)
  gGroups = gMapped / kBlockBytes;
  for (uint32_t c = 0; c < cpus; ++c) gPer[c].hint = kHeapSameHint ? 0 : 2 * uint64_t{c};
  for (uint64_t r = s_regions; r < gRegionCount; ++r) gRegions[r] = kRegLosUnbound;
  DisplayString("heap: S ");
  DisplayUint64(gSBase);
  DisplayString(" + ");
  DisplayUint64(gSBytes);
  DisplayString(" (mapped ");
  DisplayUint64(gMapped);
  DisplayString(" with 2 MiB pages: from frames ");
  DisplayUint64(gFromFrames);
  DisplayString(", from the bump ");
  DisplayUint64(gFromBump);
  DisplayString("), L ");
  DisplayUint64(gLBase);
  DisplayString(" + ");
  DisplayUint64(gLBytes);
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  DisplayString(" (large objects), regions ");
#else
  DisplayString(" (unmapped), regions ");
#endif
  DisplayUint64(gRegionCount);
  DisplayString(" of ");
  DisplayUint64(kRegionBytes);
  DisplayString(", refused ");
  DisplayUint64(gMapRefused);
  DisplayString("; blocks of ");
  DisplayUint64(kBlockBytes);
  DisplayString(": ");
  DisplayUint64(gGroups);
  DisplayString(" for budget ");
  DisplayUint64(heap_bytes);
  DisplayString(", cpus ");
  DisplayUint64(cpus);
  DisplayString(", reserve 1 each\n");
#if defined(KRAKEN_HEAP_SELFTEST) && KRAKEN_HEAP_SELFTEST
  HeapSelfTestSetupDone();
#endif
  return gSBase;
}

HeapRegion HeapRegionState(uint64_t a) {
  a = Uncoloured(a);
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  if (a >= gLBase && a - gLBase < gLBytes) return gLosRec != nullptr ? LosRegionState(a) : kRegLosUnbound;
#endif
  if (gRegions == nullptr || a < gSBase || a - gSBase >= gSBytes + gLBytes) return kRegUnmapped;
  return static_cast<HeapRegion>(gRegions[(a - gSBase) >> kRegionShift]);
}

bool IsHeap(uint64_t a) {
  switch (HeapRegionState(a)) {
    case kRegAllocating: case kRegAllocated: case kRegRunHead: case kRegRunTail:
    case kRegLosHead: case kRegLosTail:
      return true;
    default:
      return false;
  }
}

uint64_t HeapTakeBlock(uint32_t cpu) {
  if (cpu != ThisCpuIndex()) PANIC("heap: a block or run call names another CPU"); PerCpu& p = gPer[cpu];
  uint64_t g1 = 0;
  if (p.reserve != 0) {
    g1 = p.reserve;
    p.reserve = 0;
    SetGroup(g1 - 1, kRegReserved, kRegAllocating);
    ++p.n.from_reserve;
  } else {
    // A zero group, else a dirty one; both searches inside one count bracket
    // (gRel.ended before, gRel.begun after: own is 0, Take releases nothing),
    // so a Release that overlaps them makes both run again.
    for (uint32_t scan = 0;; ++scan) {
      const uint64_t e0 = OrdLoad64(&gRel.ended);
      if ((g1 = Take(p, kRegFreeZeroed, kRegAllocating)) != 0) break;
      // A dirty group, held privately (kRegZeroing: nobody's block) until all
      // of it is zero; only then allocating.
      if ((g1 = Take(p, kRegFreeDirty, kHeapNegDirtyAsZeroed ? kRegAllocating : kRegZeroing)) != 0) {
        if (!kHeapNegSkipZeroBlock && !kHeapNegDirtyAsZeroed) ZeroGroup(g1 - 1);
        if (!kHeapNegDirtyAsZeroed) SetGroup(g1 - 1, kRegZeroing, kRegAllocating);
        ++p.n.dirty_zeroed; ++p.n.dirty_block;
        break;
      }
      const bool clean = OrdLoad64(&gRel.begun) == e0;
      if (clean || scan + 1 == kRescanMax) {
        if (!clean) ++p.n.rescan_capped;
        ++p.n.no_group;
        return 0;
      }
      ++p.n.rescans;
    }
  }
  ++p.n.takes;
  if (const uint64_t r1 = Take(p, kRegFreeZeroed, kRegReserved)) p.reserve = r1;  // best effort: zero groups only
  KRAKEN_HEAL_MARK_TAKE(cpu, GroupBase(g1 - 1), 1, true) return GroupBase(g1 - 1);  // heal_mark_x64.h
}

void HeapRetire(uint32_t cpu, uint64_t start, uint64_t cur, uint64_t end, uint64_t need) {
  if (cpu != ThisCpuIndex()) PANIC("heap: a block or run call names another CPU"); PerCpu& p = gPer[cpu];
  if (start < gSBase || end - start != kBlockBytes || (start - gSBase) % kBlockBytes != 0 || end > gSBase + gMapped ||
      (start - gSBase) / kBlockBytes >= gGroups || cur < start || cur > end) {
    PANIC("heap: retire of something that is not a block");
  }
  if (need <= end - cur) ++p.n.early_retires;  // the invariant: only when the object does not fit
  SetGroup((start - gSBase) / kBlockBytes, kRegAllocating, kRegAllocated);
  ++p.n.retires;
}

uint64_t HeapAllocRun(uint32_t cpu, uint64_t bytes) {
  if (cpu != ThisCpuIndex()) PANIC("heap: a block or run call names another CPU"); PerCpu& p = gPer[cpu];
  const uint64_t need = (bytes + kBlockBytes - 1) / kBlockBytes;
  if (need == 0 || need > gGroups) {
    ++p.n.no_group;
    return 0;
  }
  // Claim `need` consecutive free groups: windows [g, g + need) from the high
  // end of S down (the blocks pack at the low end, HeapSetup's hints), each
  // claimed from its top down: a zero group -> RunTail, a dirty one ->
  // Zeroing (both held). A refusal at group r rolls back what was claimed
  // (RunTail -> FreeZeroed, Zeroing -> FreeDirty, by Release: tail first) and
  // the next window ends below r: every window skipped holds r. A pass that
  // places nothing is clean if no Release but its own rollbacks overlapped it
  // (the count bracket, gRel.begun and gRel.ended): then at the end of the pass
  // every window held a group that was not free, and the refusal is reported
  // (an early heap abort, never a late one: no group is handed out twice).
  // Otherwise the pass runs again, at most kRescanMax passes in all; another
  // CPU's claim that rolled back is such a Release, so a window it held is
  // seen again.
  for (uint32_t scan = 0;; ++scan) {
    const uint64_t e0 = OrdLoad64(&gRel.ended);
    uint64_t own = 0;  // this pass's rollback Releases
    for (uint64_t g = gGroups - need;;) {
      uint64_t got = 0;  // groups claimed, from g + need - 1 down
      for (; got < need; ++got) {
        const uint64_t r = First(g + need - 1 - got);
        if (RegionCas(r, kRegFreeZeroed, kRegRunTail)) {
          SetTail(g + need - 1 - got, kRegFreeZeroed, kRegRunTail);
        } else if (RegionCas(r, kRegFreeDirty, kRegZeroing)) {
          SetTail(g + need - 1 - got, kRegFreeDirty, kRegZeroing);
        } else {
          break;
        }
      }
      if (got == need) { gRunGroups[g] = static_cast<uint32_t>(need);  // before the head's CAS below (locked): a releaser that sees RunHead sees it
        for (uint64_t j = 0; j < need; ++j) {
          if (Load8(gRegions + First(g + j)) == kRegZeroing) {
            if (!kHeapNegSkipZeroRun) ZeroGroup(g + j);
            SetGroup(g + j, kRegZeroing, kRegRunTail);
            ++p.n.dirty_zeroed; ++p.n.dirty_run;
          }
        }
        if (!RegionCas(First(g), kRegRunTail, kRegRunHead)) PANIC("heap: a run's first group changed under its holder");
        ++p.n.runs;
        KRAKEN_HEAL_MARK_TAKE(cpu, GroupBase(g), need, false) return GroupBase(g);  // heal_mark_x64.h
      }
      const uint64_t refused = g + need - 1 - got;  // not free
      for (uint64_t j = refused + 1; j < g + need; ++j) {
        if (Load8(gRegions + First(j)) == kRegRunTail) {
          Release(p, j, kRegRunTail, kRegFreeZeroed); ++p.n.rollback_zeroed;
        } else {
          Release(p, j, kRegZeroing, kRegFreeDirty); ++p.n.rollback_dirty;
        }
        ++own;
      }
      ++p.n.cas_lost;
      ++p.n.run_refused;
      if (kHeapRace) HeapRaceHook(1);
      if (refused < need) break;  // no window ends below it
      g = refused - need;
    }
    if (OrdLoad64(&gRel.begun) - own == e0) break;
    if (scan + 1 == kRescanMax) {
      ++p.n.rescan_capped;
      break;
    }
    ++p.n.rescans;
  }
  ++p.n.no_group;
  return 0;
}

bool HeapBlockOk(uint64_t start, uint64_t cur, uint64_t lim, uint64_t end) {
  return start <= cur && cur <= lim && lim <= end && cur % 16 == 0;
}

HeapCounts HeapCountsOf(uint32_t cpu) { return gPer[cpu].n; }

// A retired block's group, or a whole run, back to free (heap_x64.h). Claim,
// normalise, then Release: the first byte Allocated or RunHead -> Zeroing by
// CAS (a held state no taker CASes, so a second release of the same group is
// refused, never a PANIC); a run's later groups (all RunTail, held by the run)
// then go back by Release, highest first, while its head is held, their count
// the table's (gRunGroups, cleared here); the head's tail regions (Allocated,
// or RunTail for a run's head) to Zeroing; then Release, tail first and first
// byte last (HEAP_NEG=release_head_first reaches this path too). While a group
// is normalised its first region reads Zeroing (IsHeap false) and its tail
// still Allocated or RunTail: no reader of the table may meet a group being
// released (the known-dead self-test refuses GC_VERIFY; the mark's release is
// modelled first).
uint64_t HeapReleaseGroup(uint32_t cpu, uint64_t base) {
  if (cpu != ThisCpuIndex()) PANIC("heap: a release names another CPU");
  if ((readrflags() & kRflagsIf) != 0) PANIC("heap: a release with interrupts on");
  // gRunGroups holds a run's group count as 32 bits: HeapSetup PANICs at boot
  // unless S's groups fit (gMapped / kBlockBytes < 2^32), so no run's count is
  // truncated; S itself is HeapMappedFor(HEAP_MB, cpus), no fixed slot cap.
  PerCpu& p = gPer[cpu];
  base = Uncoloured(base);
  if (gRegions == nullptr || base < gSBase || base - gSBase >= gMapped || (base - gSBase) % kBlockBytes != 0) {
    ++p.n.release_refused;
    return 0;
  }
  const uint64_t g = (base - gSBase) / kBlockBytes;
  uint8_t was = kRegAllocated;
  if (!RegionCas(First(g), kRegAllocated, kRegZeroing)) {
    if (!RegionCas(First(g), kRegRunHead, kRegZeroing)) {
      ++p.n.release_refused;
      return 0;
    }
    was = kRegRunHead;
  }
  uint64_t n = 1;
  if (was == kRegRunHead) {
    n = gRunGroups[g];
    gRunGroups[g] = 0;
    if (n == 0 || n > gGroups - g) PANIC("heap: a released run's length is not in the table");
    for (uint64_t j = g + n - 1; j > g; --j) Release(p, j, kRegRunTail, kRegFreeDirty);
  }
  SetTail(g, was == kRegRunHead ? kRegRunTail : kRegAllocated, kRegZeroing);
  Release(p, g, kRegZeroing, kRegFreeDirty);
  p.n.freed += n;
  return n;
}

#if defined(KRAKEN_LOS) && KRAKEN_LOS
namespace {

// Slot s of class j, its first k pages mapped (from = Taking: a short taker;
// Held: a release): each page unmapped, its frame checked against the shadow;
// then one TlbRetire under the class's lock, the tag recorded and the slot
// Retired at the queue's tail. Its frames stay in the shadow until its reap.
// The one site that unmaps L's pages.
void LosUnmapRetire(uint64_t s, unsigned j, uint64_t k, uint8_t from) {
  const uint64_t base = LosSlotBase(s, j), f = LosFrameIndex(base);
  for (uint64_t i = 0; i < k; ++i) {
    if (Unmap2MPage(base + i * kHeapPageBytes) != gLosFrame[f + i]) {
      PANIC("heap: L: a page unmapped was not the frame its shadow holds");
    }
  }
  const bool give_back = kHeapNegLosFreeAtUnmap || (kHeapNegLosUndoFree && from == kLosTaking);
  if (give_back) {
    for (uint64_t i = 0; i < k; ++i) {
      if (!FrameFreeChecked(gLosFrame[f + i])) PANIC("heap: L: a frame given back twice");
      gLosFrame[f + i] = 0;
    }
  }
  const uint64_t rflags = SpinAcquireIrq32(&gLosClass[j].lock);
  if (kHeapNegLosUndoFree && from == kLosTaking) {
    gLosRec[s] = LosRecord{};
    LosStep(s, kLosTaking, kLosFree);
    LosPush(j, s);
    SpinReleaseIrq32(&gLosClass[j].lock, rflags);
    return;
  }
  const uint64_t tag = TlbRetire();
  gLosRec[s].tag = tag;
  OrdStore64(&gLosLastTag, tag);
  LosStep(s, from, kLosRetired);
  LosClass& c = gLosClass[j];
  gLosQueue[LosSlotsBelow(j) + c.q_tail % LosClassSlots(j)] = static_cast<uint32_t>(s);
  ++c.q_tail;
  SpinReleaseIrq32(&gLosClass[j].lock, rflags);
  if (!give_back) Xadd64(&gLosCounts.frames_held, k);
}

// Class j's oldest retired slot, if its tag has passed (this CPU gated
// first): Retired -> Reaping and out of the queue under the lock, its frames
// given back with the lock dropped, then Free on the stack. Whether it reaped.
bool LosReapOne(unsigned j) {
  const uint64_t f = IrqSaveCli();
  TlbGateSelf();
  IrqRestore(f);
  LosClass& c = gLosClass[j];
  uint64_t rflags = SpinAcquireIrq32(&c.lock);
  if (c.q_head == c.q_tail) {
    SpinReleaseIrq32(&c.lock, rflags);
    return false;
  }
  const uint64_t s = gLosQueue[LosSlotsBelow(j) + c.q_head % LosClassSlots(j)];
  if (!kHeapNegLosReuseBeforeTag && !TlbAllFlushedSince(gLosRec[s].tag)) {
    SpinReleaseIrq32(&c.lock, rflags);
    return false;
  }
  ++c.q_head;
  LosStep(s, kLosRetired, kLosReaping);
  SpinReleaseIrq32(&c.lock, rflags);
  const uint64_t base = LosFrameIndex(LosSlotBase(s, j));
  uint64_t n = 0;
  for (uint64_t i = 0; i < gLosRec[s].pages; ++i) {
    const uint64_t pa = gLosFrame[base + i];
    if (pa == 0) continue;
    if (!FrameFreeChecked(pa)) PANIC("heap: L: a frame given back twice");
    gLosFrame[base + i] = 0;
    ++n;
  }
  rflags = SpinAcquireIrq32(&c.lock);
  gLosRec[s] = LosRecord{};
  LosStep(s, kLosReaping, kLosFree);
  LosPush(j, s);
  SpinReleaseIrq32(&c.lock, rflags);
  Xadd64(&gLosCounts.frames_held, ~n + 1);
  Xadd64(&gLosCounts.reaps, 1);
  return true;
}

// Class j's oldest retired tag, 0 if none.
uint64_t LosOldestTag(unsigned j) {
  LosClass& c = gLosClass[j];
  const uint64_t rflags = SpinAcquireIrq32(&c.lock);
  const uint64_t tag = c.q_head == c.q_tail ? 0 : gLosRec[gLosQueue[LosSlotsBelow(j) + c.q_head % LosClassSlots(j)]].tag;
  SpinReleaseIrq32(&c.lock, rflags);
  return tag;
}

}  // namespace

uint64_t HeapLosAlloc(uint64_t bytes, uint64_t* tag_wait) {
  *tag_wait = 0;
  const uint64_t p = (bytes + kHeapPageBytes - 1) / kHeapPageBytes;
  const unsigned j = LosLog2Up(p);
  if (bytes == 0 || j >= kLosClasses) {
    Xadd64(&gLosCounts.va_short, 1);
    return 0;
  }
  LosClass& c = gLosClass[j];
  uint64_t rflags = SpinAcquireIrq32(&c.lock);
  uint64_t s = LosPop(j);
  if (s == kLosSlots) {
    SpinReleaseIrq32(&c.lock, rflags);
    LosReapOne(j);
    rflags = SpinAcquireIrq32(&c.lock);
    s = LosPop(j);
  }
  if (s != kLosSlots) LosStep(s, kLosFree, kLosTaking);
  SpinReleaseIrq32(&c.lock, rflags);
  if (s == kLosSlots) {
    Xadd64(&gLosCounts.va_short, 1);
    *tag_wait = HeapLosPendingTag(j);
    return 0;
  }
  const uint64_t base = LosSlotBase(s, j), f = LosFrameIndex(base);
  gLosRec[s].pages = p;
  gLosRec[s].bytes = p * kHeapPageBytes;
  // Each frame recorded and mapped as soon as it is taken, so no frame of
  // the slot is ever unmapped and not retired.
  const uint64_t short_after = kLosSelfTestBuild ? Xchg64(&gLosShortAfter, 0) : 0;
  for (uint64_t k = 0; k < p; ++k) {
    const uint64_t pa = short_after != 0 && k + 1 >= short_after ? 0 : FrameAllocForUnit();
    if (pa == 0) {
      Xadd64(&gLosCounts.frames_short, 1);
      if (k == 0) {
        rflags = SpinAcquireIrq32(&c.lock);
        gLosRec[s] = LosRecord{};
        LosStep(s, kLosTaking, kLosFree);
        LosPush(j, s);
        SpinReleaseIrq32(&c.lock, rflags);
      } else {
        LosUnmapRetire(s, j, k, kLosTaking);
        Xadd64(&gLosCounts.undo_retired, 1);
      }
      *tag_wait = HeapLosPendingTag(j);
      return 0;
    }
    gLosFrame[f + k] = pa;
    Map2MPage(base + k * kHeapPageBytes, pa, PageType::kWriteBack, false, true);
  }
  if (!kHeapNegLosSkipZero) {
    for (uint64_t off = 0; off < p * kHeapPageBytes; off += 4096) ZeroPages(reinterpret_cast<void*>(base + off), 1);
  }
  Xadd64(&gLosCounts.allocs, 1);
  return base;
}

void HeapLosPublish(uint64_t base, uint64_t hdr) {
  const uint64_t s = LosSlotAt(Uncoloured(base));
  if (s == kLosSlots) PANIC("heap: L: a publication of no slot's base");
  OrdStore64(&gLosRec[s].hdr, hdr);
  LosStep(s, kLosTaking, kLosLive);
  KRAKEN_HEAL_MARK_LOS_PUBLISH(s);
}

uint64_t HeapLosRelease(uint64_t base) {
  const uint64_t s = LosSlotAt(Uncoloured(base));
  if (s == kLosSlots ||
      (kHeapNegLosReleaseTwice ? (gLosState[s] = kLosHeld, false) : !LosCas(s, kLosLive, kLosHeld))) {
    Xadd64(&gLosCounts.release_refused, 1);
    return 0;
  }
  OrdStore64(&gLosRec[s].hdr, 0);
  const uint64_t bytes = gLosRec[s].bytes;
  LosUnmapRetire(s, LosClassOf(s), gLosRec[s].pages, kLosHeld);
  Xadd64(&gLosCounts.releases, 1);
  HeapLosReap();
  return bytes;
}

void HeapLosReap() {
  for (unsigned j = 0; j < kLosClasses; ++j) {
    while (LosReapOne(j)) {
    }
  }
}

uint64_t HeapLosPendingTag(uint32_t j) {
  if (j < kLosClasses) {
    const uint64_t tag = LosOldestTag(j);
    if (tag != 0) return tag;
  }
  uint64_t oldest = 0;
  for (unsigned i = 0; i < kLosClasses; ++i) {
    const uint64_t tag = LosOldestTag(i);
    if (tag != 0 && (oldest == 0 || tag < oldest)) oldest = tag;
  }
  return oldest;
}

uint64_t HeapLosHeaderOf(uint64_t a) {
  a = Uncoloured(a);
  if (gLosRec == nullptr || a < gLBase || a - gLBase >= gLBytes) return 0;
  unsigned j = 0;
  const uint64_t s = LosSlotHolding(a, &j);
  return LosRegionState(a) == kRegLosHead ? OrdLoad64(&gLosRec[s].hdr) : 0;
}

HeapLosCounts HeapLosCountsOf() {
  HeapLosCounts n;
  const uint64_t* from = reinterpret_cast<const uint64_t*>(&gLosCounts);
  uint64_t* to = reinterpret_cast<uint64_t*>(&n);
  for (uint64_t i = 0; i < sizeof(HeapLosCounts) / 8; ++i) to[i] = OrdLoad64(from + i);
  return n;
}

#if defined(KRAKEN_LOS_SELFTEST) && KRAKEN_LOS_SELFTEST
void HeapLosShortAfter(uint64_t frames) { OrdStore64(&gLosShortAfter, frames + 1); }
uint64_t HeapLosLastTag() { return OrdLoad64(&gLosLastTag); }
uint8_t HeapLosStateOf(uint64_t base) {
  const uint64_t s = LosSlotAt(Uncoloured(base));
  return s == kLosSlots ? 0xFF : LosState(s);
}
uint64_t HeapLosFrameOf(uint64_t va) {
  va = Uncoloured(va);
  return va < gLBase || va - gLBase >= gLBytes ? 0 : OrdLoad64(&gLosFrame[LosFrameIndex(va)]);
}
#endif
#endif  // KRAKEN_LOS
