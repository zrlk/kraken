// Kraken EFI stub, x86-64: the binman heap's spaces and region table
// (heap_x64.h).

#include "heap_x64.h"

#include "debug.h"            // PANIC; cpu_relax (the test builds' release and take waits)
#include "frame_alloc_x64.h"  // FrameAllocPermanent, FramesFree: S's and L's frames
#include "ord_x64.h"          // Cas64, Load8, OrdLoad64, Xadd64, ZeroPages
#include "windows_x64.h"      // kColourMask, kLowerBumpStart
#include "x64.h"              // kMaxCpus, ThisCpuIndex, readrflags, kRflagsIf
#include "x64_mmu.h"          // Allocate2MVirtualAddress, AllocatePages, BumpPagesLeft, Map2MPage
#if defined(KRAKEN_LOS) && KRAKEN_LOS
#include "ord_cpu_x64.h"  // TlbRetire, TlbGateSelf: rule L for L's slots
#include "sidemap_x64.h"  // SideMapSlot, kSmLos, LosTablePagesFor, LosPdBytesFor
extern uint64_t gTicksPerUsec;  // stub_x64.cc: the boot line's rate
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

// Each CPU's zero line (heap_x64.h, the zeroers): written on that CPU only.
// stock: the CPU's share of S's free-zeroed groups, changed with interrupts
// masked, -1 at each free-zeroed group the CPU takes (a block, its reserve, a
// run's group) and +1 at each it makes free-zeroed (its zeroer's finish, a
// run's rollback). Every transition to or from kRegFreeZeroed is charged to
// the CPU that makes it, and setup seeds the shares from S's groups, so the
// shares sum to the free-zeroed groups whenever no transition is in flight.
// hint and n: the CPU's zeroer's dirty search and counts (its thread only).
struct alignas(64) ZeroCpu {
  int64_t stock;
  uint64_t hint;
  ZeroCounts n;
};
static_assert(sizeof(ZeroCpu) % 64 == 0, "one line per CPU, at least");
ZeroCpu gZero[kMaxCpus];

// Groups made free-dirty, by a locked add in Release: a zeroer that found no
// dirty group compares it before it waits for more (HeapDirtyEpoch). On a
// line of its own, as gRel.
struct alignas(64) DirtyEpoch {
  uint64_t n;
};
DirtyEpoch gDirtyEpoch = {0};

#if defined(KRAKEN_LOS) && KRAKEN_LOS
// The large-object space (heap_x64.h). Its tables live in the side-map slot
// kSmLos (identity-mapped frames, zeroed at boot, never unmapped), in this
// order: the records, the frame shadow, the state bytes, the free stacks and
// the retired queues (each class's part of the last two at its first slot's
// index), then the ready and the dirty frame stacks (P entries each). A
// slot's index is global: class j's slots are LosSlotsBelow(j) ..
// LosSlotsBelow(j + 1) - 1.
LosRecord* gLosRec = nullptr;
uint64_t* gLosFrame = nullptr;  // per 2 MiB page of L: the frame mapped there, 0 if none
uint8_t* gLosState = nullptr;   // per slot: LosSlotState
uint32_t* gLosStack = nullptr;  // per class, from its first index: its free slots (top at free_top)
uint32_t* gLosQueue = nullptr;  // per class, from its first index: its retired slots, a ring in tag order
// Per class, under its lock (taken with interrupts masked; never held across
// Map2MPage, Unmap2MPage, ZeroPages or a frame call): its free stack's height,
// the slots never used yet (taken in order, so no boot-time fill), its
// retired ring's head and tail (counts; entries at count mod the class's slots),
// and its slots in Reaping (out of the ring, not yet on the stack). A take's
// short pop reads all of them in the hold where it failed (HeapLosAlloc).
struct alignas(64) LosClass {
  uint32_t lock;
  uint64_t free_top, unused_from, q_head, q_tail, reaping;
};
LosClass gLosClass[kLosClasses];
HeapLosCounts gLosCounts = {};
uint64_t gLosLastTag = 0;    // the last retire's tag (the self-test reads it)
uint64_t gLosShortAfter = 0;  // LOS_SELFTEST: 1 + the most ready frames the next take's pop sees, 0 if none
// L's frames (heap_x64.h): the ready and the dirty stacks (tops at ready and dirty) and the
// count of each place, under gLosFrameLock (taken with interrupts masked; never held across
// Map2MPage, Unmap2MPage, ZeroPages or a class's lock).
uint64_t* gLosReady = nullptr;
uint64_t* gLosDirty = nullptr;
uint32_t gLosFrameLock = 0;
struct LosPlaces {
  uint64_t ready, mapped, held, dirty, zeroing;
};
LosPlaces gLosPlaces = {};
uint64_t gLosZeroed = 0;     // frames HeapLosZeroOne zeroed (Xadd64)
uint64_t gLosBootTicks = 0;  // the promise's zeroing at setup, in TSC ticks
void (*gLosZeroKick)() = nullptr;  // the zeroer's wake (HeapLosSetZeroKick), null until set
void (*gLosFreeWake)() = nullptr;  // L's waiters' wake after a Reaping -> Free (HeapLosSetFreeWake), null until set

// Under gLosFrameLock: pa pushed on the dirty stack (dirty) or the ready one, after the
// count check: every push finds ready + dirty + zeroing below P - mapped - held.
void LosPushFrame(bool dirty, uint64_t pa) {
  LosPlaces& n = gLosPlaces;
  if (n.ready + n.dirty + n.zeroing + n.mapped + n.held >= kLosPromise) PANIC("heap: L: the frame count is not the promise");
  if (dirty) {
    gLosDirty[n.dirty++] = pa;
  } else {
    gLosReady[n.ready++] = pa;
  }
}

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
  gLosReady = reinterpret_cast<uint64_t*>(gLosQueue + kLosSlots);
  gLosDirty = gLosReady + kLosPromise;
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

// HeapSetup's step for L once S is mapped: the promise (heap_x64.h), P frames
// taken for good after S's, each zeroed by its identity map and pushed ready,
// timed by the TSC for the boot line; a PANIC with the numbers if one is short.
void LosPromiseFrames() {
  const uint64_t t0 = rdtsc();
  for (uint64_t i = 0; i < kLosPromise; ++i) {
    const uint64_t pa = FrameAllocPermanent();
    if (pa == 0) {
      DisplayString("heap: L: the promise is ");
      DisplayUint64(kLosPromise);
      DisplayString(" frames, ");
      DisplayUint64(i);
      DisplayString(" taken; S mapped ");
      DisplayUint64(gMapped);
      DisplayString(", L ");
      DisplayUint64(gLBytes);
      DisplayString(", frames free ");
      DisplayUint64(FramesFree());
      DisplayString("; raise --mem or lower HEAP_MB\n");
      PANIC("heap: L: the promise of P frames does not fit");
    }
    ZeroPages(reinterpret_cast<void*>(pa), kHeapPageBytes / 4096);
    const uint64_t fl = SpinAcquireIrq32(&gLosFrameLock);
    LosPushFrame(false, pa);
    SpinReleaseIrq32(&gLosFrameLock, fl);
  }
  gLosBootTicks = rdtsc() - t0;
  const uint64_t usec = gTicksPerUsec != 0 ? gLosBootTicks / gTicksPerUsec : 0;
  DisplayString("los frames: promise ");
  DisplayUint64(kLosPromise);
  DisplayString(" zeroed in ");
  DisplayUint64(gLosBootTicks);
  DisplayString(" ticks (");
  DisplayUint64(usec != 0 ? kLosPromise * (kHeapPageBytes >> 20) * 1000000 / usec : 0);
  DisplayString(" MiB/s)\n");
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
  if (now == kRegFreeDirty) Xadd64(&gDirtyEpoch.n, 1);
  ++p.n.released;
}

// A group whose first byte is `was`, taken to `now` by CAS, searched from
// `hint` (wrapping once); its tail follows. The group's index + 1, or 0.
// Counts the groups it looked at (scanned) and its lost CASes (lost); a
// search for a free-zeroed group also counts the free-dirty first bytes it
// passed (dirty), which is how a refill tells "no zero group yet" from "no
// free group". HEAP_NEG=dirty_as_zeroed: that search takes a dirty one too.
uint64_t Take(uint64_t& hint, uint64_t& scanned, uint64_t& lost, uint64_t& dirty, uint8_t was, uint8_t now) {
  for (uint64_t i = 0; i < gGroups; ++i) {
    uint64_t g = hint + i;
    if (g >= gGroups) g -= gGroups;
    const uint64_t r = First(g);
    ++scanned;
    uint8_t b = Load8(gRegions + r);
    if (b != was) {
      if (was != kRegFreeZeroed || b != kRegFreeDirty) {
        if (kHeapRace && was == kRegFreeZeroed && now == kRegAllocating) HeapRaceHook(0);
        continue;
      }
      ++dirty;
      if (!kHeapNegDirtyAsZeroed || now != kRegAllocating) continue;
    }
    if (kHeapTakeWait) {
      for (uint32_t k = 0; k < (uint32_t{1} << 16); ++k) cpu_relax();
    }
    if (kHeapNegTakeStoreNotCas ? (gRegions[r] = now, false) : !RegionCas(r, b, now)) {
      ++lost;
      continue;
    }
    SetTail(g, b, now);
    hint = g + 1 < gGroups ? g + 1 : 0;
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
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  LosPromiseFrames();  // L's frames, after S's
#endif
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
  // The zero shares: every mapped group is free-zeroed, split evenly (CPU 0
  // takes the remainder); each zeroer's search starts at its own stretch.
  for (uint32_t c = 0; c < cpus; ++c) {
    gZero[c].stock = static_cast<int64_t>(gGroups / cpus + (c == 0 ? gGroups % cpus : 0));
    gZero[c].hint = gGroups * c / cpus;
  }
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
  ZeroCpu& z = gZero[cpu];
  uint64_t g1 = 0, lost = 0, dirty = 0;
  if (p.reserve != 0) {
    g1 = p.reserve;
    p.reserve = 0;
    SetGroup(g1 - 1, kRegReserved, kRegAllocating);
    ++p.n.from_reserve;
  } else {
    // A free-zeroed group only, inside one count bracket (gRel.ended before,
    // gRel.begun after: own is 0, Take releases nothing), so a Release that
    // overlaps the search makes it run again. A dirty group is never taken
    // here: if the search passed one, the refill is short of zero groups,
    // not of groups (zero_short), and its caller waits for this CPU's
    // zeroer, which zeroes one and hands it over as the reserve.
    for (uint32_t scan = 0;; ++scan) {
      const uint64_t e0 = OrdLoad64(&gRel.ended);
      g1 = Take(p.hint, p.n.scanned, lost, dirty, kRegFreeZeroed, kRegAllocating);
      p.n.cas_lost += lost; p.n.take_cas_lost += lost; lost = 0;
      if (g1 != 0) {
        --z.stock;
        break;
      }
      if (dirty != 0) {
        ++p.n.zero_short;
        return 0;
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
  // Best effort: a free-zeroed group only.
  if (const uint64_t r1 = Take(p.hint, p.n.scanned, lost, dirty, kRegFreeZeroed, kRegReserved)) {
    p.reserve = r1;
    --z.stock;
  }
  p.n.cas_lost += lost; p.n.take_cas_lost += lost;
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
  ZeroCpu& z = gZero[cpu];
  const uint64_t need = (bytes + kBlockBytes - 1) / kBlockBytes;
  if (need == 0 || need > gGroups) {
    ++p.n.no_group;
    return 0;
  }
  // Claim `need` consecutive free groups: windows [g, g + need) from the high
  // end of S down (the blocks pack at the low end, HeapSetup's hints), each
  // claimed from its top down. Pass 1 claims free-zeroed groups only
  // (-> RunTail); only if it places nothing does pass 2 claim free-dirty ones
  // too (-> Zeroing, held, not zeroed here: the run is then pending, and this
  // CPU's zeroer zeroes and finishes it, HeapRunZeroStep and HeapRunFinish).
  // A refusal at group r rolls back what was claimed (RunTail -> FreeZeroed,
  // Zeroing -> FreeDirty, by Release: tail first) and the next window ends
  // below r: every window skipped holds r. A pass that places nothing is
  // clean if no Release but its own rollbacks overlapped it (the count
  // bracket, gRel.begun and gRel.ended): then at the end of the pass every
  // window held a group that was not free (not free-zeroed, in pass 1), and
  // the refusal is reported (pass 2: an early heap abort, never a late one:
  // no group is handed out twice). Otherwise the pass runs again, at most
  // kRescanMax times; another CPU's claim that rolled back is such a Release,
  // so a window it held is seen again.
  for (uint32_t pass = 1; pass <= 2; ++pass) {
    const bool dirty_ok = pass == 2;
    for (uint32_t scan = 0;; ++scan) {
      const uint64_t e0 = OrdLoad64(&gRel.ended);
      uint64_t own = 0;  // this pass's rollback Releases
      for (uint64_t g = gGroups - need;;) {
        uint64_t got = 0, dirty = 0;  // groups claimed, from g + need - 1 down; of them dirty
        for (; got < need; ++got) {
          const uint64_t r = First(g + need - 1 - got);
          if (RegionCas(r, kRegFreeZeroed, kRegRunTail)) {
            SetTail(g + need - 1 - got, kRegFreeZeroed, kRegRunTail);
            --z.stock;
          } else if (dirty_ok && RegionCas(r, kRegFreeDirty, kRegZeroing)) {
            SetTail(g + need - 1 - got, kRegFreeDirty, kRegZeroing);
            ++dirty;
          } else {
            break;
          }
        }
        if (got == need) { gRunGroups[g] = static_cast<uint32_t>(need);  // before the head's CAS (locked): a releaser that sees RunHead sees it
          if (dirty != 0) {
            ++p.n.run_pending;  // the caller waits for HeapRunFinish before it touches the run
            return GroupBase(g);
          }
          if (!RegionCas(First(g), kRegRunTail, kRegRunHead)) PANIC("heap: a run's first group changed under its holder");
          ++p.n.runs;
          KRAKEN_HEAL_MARK_TAKE(cpu, GroupBase(g), need, false) return GroupBase(g);  // heal_mark_x64.h
        }
        const uint64_t refused = g + need - 1 - got;  // not free
        for (uint64_t j = refused + 1; j < g + need; ++j) {
          if (Load8(gRegions + First(j)) == kRegRunTail) {
            Release(p, j, kRegRunTail, kRegFreeZeroed); ++p.n.rollback_zeroed;
            ++z.stock;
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
  }
  ++p.n.no_group;
  return 0;
}

bool HeapBlockOk(uint64_t start, uint64_t cur, uint64_t lim, uint64_t end) {
  return start <= cur && cur <= lim && lim <= end && cur % 16 == 0;
}

HeapCounts HeapCountsOf(uint32_t cpu) { return gPer[cpu].n; }

uint64_t HeapZeroTake(uint32_t cpu) {
  if (cpu != ThisCpuIndex()) PANIC("heap: a zeroer call names another CPU");
  ZeroCpu& z = gZero[cpu];
  uint64_t lost = 0, dirty = 0;
  const uint64_t g1 = Take(z.hint, z.n.scanned, lost, dirty, kRegFreeDirty, kRegZeroing);
  z.n.cas_lost += lost;
  if (g1 != 0) ++z.n.takes;
  return g1;
}

void HeapZeroStep(uint64_t g1) {
  if (g1 == 0 || g1 > gGroups || Load8(gRegions + First(g1 - 1)) != kRegZeroing) PANIC("heap: a zero step on a group not held for zeroing");
  if (!kHeapNegSkipZeroBlock) ZeroGroup(g1 - 1);
}

bool HeapZeroFinish(uint32_t cpu, uint64_t g1) {
  if (cpu != ThisCpuIndex()) PANIC("heap: a zeroer call names another CPU");
  if ((readrflags() & kRflagsIf) != 0) PANIC("heap: a zero finish with interrupts on");
  if (g1 == 0 || g1 > gGroups) PANIC("heap: a zero finish of no group");
  PerCpu& p = gPer[cpu];
  ZeroCpu& z = gZero[cpu];
  ++p.n.dirty_zeroed; ++p.n.dirty_block;
  if (p.reserve == 0) {
    SetGroup(g1 - 1, kRegZeroing, kRegReserved);
    p.reserve = g1;
    ++z.n.handed;
    return true;
  }
  SetGroup(g1 - 1, kRegZeroing, kRegFreeZeroed);
  ++z.stock;
  ++z.n.ahead;
  return false;
}

namespace {
// The pending run at base (HeapAllocRun's pass 2): its group index, its
// length from the table (a PANIC unless every group is RunTail or Zeroing).
uint64_t PendingRun(uint64_t base, uint64_t* n) {
  base = Uncoloured(base);
  if (gRegions == nullptr || base < gSBase || base - gSBase >= gMapped || (base - gSBase) % kBlockBytes != 0) {
    PANIC("heap: a pending run call on no group");
  }
  const uint64_t g = (base - gSBase) / kBlockBytes;
  *n = gRunGroups[g];
  if (*n == 0 || *n > gGroups - g) PANIC("heap: a pending run's length is not in the table");
  for (uint64_t j = 0; j < *n; ++j) {
    const uint8_t b = Load8(gRegions + First(g + j));
    if (b != kRegRunTail && b != kRegZeroing) PANIC("heap: a pending run's group not held by the run");
  }
  return g;
}
}  // namespace

bool HeapRunZeroStep(uint64_t base, uint64_t j) {
  uint64_t n = 0;
  const uint64_t g = PendingRun(base, &n);
  if (j >= n || Load8(gRegions + First(g + j)) != kRegZeroing) return false;
  if (!kHeapNegSkipZeroRun) ZeroGroup(g + j);
  ++gZero[ThisCpuIndex()].n.run_groups;
  return true;
}

void HeapRunFinish(uint32_t cpu, uint64_t base) {
  if (cpu != ThisCpuIndex()) PANIC("heap: a zeroer call names another CPU");
  if ((readrflags() & kRflagsIf) != 0) PANIC("heap: a run finish with interrupts on");
  PerCpu& p = gPer[cpu];
  uint64_t n = 0;
  const uint64_t g = PendingRun(base, &n);
  for (uint64_t j = 0; j < n; ++j) {
    if (Load8(gRegions + First(g + j)) == kRegZeroing) {
      SetGroup(g + j, kRegZeroing, kRegRunTail);
      ++p.n.dirty_zeroed; ++p.n.dirty_run;
    }
  }
  if (!RegionCas(First(g), kRegRunTail, kRegRunHead)) PANIC("heap: a run's first group changed under its holder");
  ++p.n.runs;
  ++gZero[cpu].n.runs_finished;
  KRAKEN_HEAL_MARK_TAKE(cpu, GroupBase(g), n, false)
}

int64_t HeapZeroStock(uint32_t cpu) { return static_cast<int64_t>(OrdLoad64(reinterpret_cast<const uint64_t*>(&gZero[cpu].stock))); }
uint64_t HeapDirtyEpoch() { return OrdLoad64(&gDirtyEpoch.n); }
ZeroCounts HeapZeroCountsOf(uint32_t cpu) { return gZero[cpu].n; }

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

// Slot s of class j, Held, its k pages mapped (a release): each page
// unmapped, its frame checked against the shadow, the frames mapped -> held;
// then one TlbRetire under the class's lock, the tag recorded and the slot
// Retired at the queue's tail. Its frames stay in the shadow until its reap.
// The one site that unmaps L's pages.
void LosUnmapRetire(uint64_t s, unsigned j, uint64_t k) {
  const uint64_t base = LosSlotBase(s, j), f = LosFrameIndex(base);
  for (uint64_t i = 0; i < k; ++i) {
    if (Unmap2MPage(base + i * kHeapPageBytes) != gLosFrame[f + i]) {
      PANIC("heap: L: a page unmapped was not the frame its shadow holds");
    }
  }
  uint64_t rflags = SpinAcquireIrq32(&gLosFrameLock);
  gLosPlaces.mapped -= k;
  if (kHeapNegLosFreeAtUnmap) {
    for (uint64_t i = 0; i < k; ++i) {
      LosPushFrame(true, gLosFrame[f + i]);
      gLosFrame[f + i] = 0;
    }
  } else {
    gLosPlaces.held += k;
  }
  SpinReleaseIrq32(&gLosFrameLock, rflags);
  if (kHeapNegLosFreeAtUnmap && k != 0 && gLosZeroKick != nullptr) gLosZeroKick();
  rflags = SpinAcquireIrq32(&gLosClass[j].lock);
  const uint64_t tag = TlbRetire();
  gLosRec[s].tag = tag;
  OrdStore64(&gLosLastTag, tag);
  LosStep(s, kLosHeld, kLosRetired);
  LosClass& c = gLosClass[j];
  gLosQueue[LosSlotsBelow(j) + c.q_tail % LosClassSlots(j)] = static_cast<uint32_t>(s);
  ++c.q_tail;
  SpinReleaseIrq32(&gLosClass[j].lock, rflags);
  if (!kHeapNegLosFreeAtUnmap) Xadd64(&gLosCounts.frames_held, k);
}

// Class j's oldest retired slot, if its tag has passed (this CPU gated
// first): Retired -> Reaping and out of the queue under the lock, its frames
// held -> dirty with the lock dropped (the zeroer kicked), then Free on the
// stack. Whether it reaped.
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
  ++c.reaping;
  LosStep(s, kLosRetired, kLosReaping);
  SpinReleaseIrq32(&c.lock, rflags);
  const uint64_t base = LosFrameIndex(LosSlotBase(s, j));
  uint64_t n = 0;
  for (uint64_t i = 0; i < gLosRec[s].pages; ++i) n += gLosFrame[base + i] != 0 ? 1 : 0;
  rflags = SpinAcquireIrq32(&gLosFrameLock);
  gLosPlaces.held -= n;
  for (uint64_t i = 0; i < gLosRec[s].pages; ++i) {
    const uint64_t pa = gLosFrame[base + i];
    if (pa == 0) continue;
    LosPushFrame(true, pa);
    if (kHeapNegLosReadyTwice && i == 0) LosPushFrame(true, pa);
    gLosFrame[base + i] = 0;
  }
  SpinReleaseIrq32(&gLosFrameLock, rflags);
  if (n != 0 && gLosZeroKick != nullptr) gLosZeroKick();
  rflags = SpinAcquireIrq32(&c.lock);
  gLosRec[s] = LosRecord{};
  LosStep(s, kLosReaping, kLosFree);
  LosPush(j, s);
  --c.reaping;
  SpinReleaseIrq32(&c.lock, rflags);
  if (gLosFreeWake != nullptr) gLosFreeWake();  // a take that found this slot Reaping may be waiting for it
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

uint64_t HeapLosAlloc(uint64_t bytes, uint64_t* tag_wait, LosShort* why, LosShortAt* at) {
  LosShort unread = kLosTaken;
  LosShortAt unread_at;  // written only on a short take
  if (why == nullptr) why = &unread;
  if (at == nullptr) at = &unread_at;
  *tag_wait = 0;
  *why = kLosTaken;
  const uint64_t p = (bytes + kHeapPageBytes - 1) / kHeapPageBytes;
  const unsigned j = LosLog2Up(p);
  if (bytes == 0 || p > kLosPromise || j >= kLosClasses) {
    Xadd64(&gLosCounts.too_big, 1);
    *why = kLosTooBig;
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
  if (s != kLosSlots) {
    LosStep(s, kLosFree, kLosTaking);
  } else {  // the counts the caller decides by, all from this hold
    *at = LosShortAt{c.q_tail - c.q_head, c.reaping, c.free_top, c.unused_from, LosClassSlots(j), 0, 0, 0, 0, 0};
  }
  SpinReleaseIrq32(&c.lock, rflags);
  if (s == kLosSlots) {
    Xadd64(&gLosCounts.va_short, 1);
    *why = kLosShortVa;
    *tag_wait = HeapLosPendingTag(j);
    return 0;
  }
  // Its frames: all p popped from the ready stack in one section (counted
  // mapped from here, so nobody else sees them), or none and the slot Free.
  const uint64_t base = LosSlotBase(s, j), f = LosFrameIndex(base);
  const uint64_t limit = kLosSelfTestBuild ? Xchg64(&gLosShortAfter, 0) : 0;
  rflags = SpinAcquireIrq32(&gLosFrameLock);
  const uint64_t ready = limit != 0 && limit - 1 < gLosPlaces.ready ? limit - 1 : gLosPlaces.ready;
  const bool popped = p <= ready;
  if (popped) {
    gLosPlaces.ready -= p;
    gLosPlaces.mapped += p;
    for (uint64_t k = 0; k < p; ++k) gLosFrame[f + k] = gLosReady[gLosPlaces.ready + k];
  } else {  // the counts the caller decides by, all from this hold
    *at = LosShortAt{0, 0, 0, 0, 0, ready, gLosPlaces.mapped, gLosPlaces.held, gLosPlaces.dirty, gLosPlaces.zeroing};
  }
  SpinReleaseIrq32(&gLosFrameLock, rflags);
  if (!popped) {
    rflags = SpinAcquireIrq32(&c.lock);
    LosStep(s, kLosTaking, kLosFree);
    LosPush(j, s);
    SpinReleaseIrq32(&c.lock, rflags);
    Xadd64(&gLosCounts.ready_short, 1);
    *why = kLosShortReady;
    *tag_wait = HeapLosPendingTag(j);
    return 0;
  }
  gLosRec[s].pages = p;
  gLosRec[s].bytes = p * kHeapPageBytes;
  for (uint64_t k = 0; k < p; ++k) Map2MPage(base + k * kHeapPageBytes, gLosFrame[f + k], PageType::kWriteBack, false, true);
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

uint64_t HeapLosHold(uint64_t base) {
  const uint64_t s = LosSlotAt(Uncoloured(base));
  if (s == kLosSlots ||
      (kHeapNegLosReleaseTwice ? (gLosState[s] = kLosHeld, false) : !LosCas(s, kLosLive, kLosHeld))) {
    Xadd64(&gLosCounts.release_refused, 1);
    return 0;
  }
  OrdStore64(&gLosRec[s].hdr, 0);
  return gLosRec[s].bytes;
}

void HeapLosRetire(uint64_t base) {
  const uint64_t s = LosSlotAt(Uncoloured(base));
  if (s == kLosSlots || LosState(s) != kLosHeld) PANIC("heap: L: a retire of no Held slot");
  LosUnmapRetire(s, LosClassOf(s), gLosRec[s].pages);
  Xadd64(&gLosCounts.releases, 1);
  HeapLosReap();
}

uint64_t HeapLosRelease(uint64_t base) {
  const uint64_t bytes = HeapLosHold(base);
  if (bytes != 0) HeapLosRetire(base);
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

bool HeapLosZeroOne() {
  uint64_t rflags = SpinAcquireIrq32(&gLosFrameLock);
  if (gLosPlaces.dirty == 0) {
    SpinReleaseIrq32(&gLosFrameLock, rflags);
    return false;
  }
  const uint64_t pa = gLosDirty[--gLosPlaces.dirty];
  ++gLosPlaces.zeroing;
  SpinReleaseIrq32(&gLosFrameLock, rflags);
  if (!kHeapNegLosSkipZero) ZeroPages(reinterpret_cast<void*>(pa), kHeapPageBytes / 4096);
  rflags = SpinAcquireIrq32(&gLosFrameLock);
  --gLosPlaces.zeroing;
  LosPushFrame(false, pa);
  SpinReleaseIrq32(&gLosFrameLock, rflags);
  Xadd64(&gLosZeroed, 1);
  return true;
}

void HeapLosSetZeroKick(void (*kick)()) { gLosZeroKick = kick; }
void HeapLosSetFreeWake(void (*wake)()) { gLosFreeWake = wake; }

HeapLosFrames HeapLosReadyCounts() {
  const uint64_t rflags = SpinAcquireIrq32(&gLosFrameLock);
  const LosPlaces n = gLosPlaces;
  SpinReleaseIrq32(&gLosFrameLock, rflags);
  return HeapLosFrames{kLosPromise, n.ready, n.mapped, n.held, n.dirty, n.zeroing, OrdLoad64(&gLosZeroed), gLosBootTicks};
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
uint64_t HeapLosReadyAt(uint64_t i) {
  const uint64_t rflags = SpinAcquireIrq32(&gLosFrameLock);
  const uint64_t pa = i < gLosPlaces.ready ? gLosReady[i] : 0;
  SpinReleaseIrq32(&gLosFrameLock, rflags);
  return pa;
}
#endif
#endif  // KRAKEN_LOS
