// Kraken EFI stub, x86-64: the binman heap's spaces and region table
// (heap_x64.h).

#include "heap_x64.h"

#include "debug.h"
#include "frame_alloc_x64.h"  // FrameAllocPermanent: S's frames
#include "ord_x64.h"          // ZeroPages
#include "windows_x64.h"      // kColourMask, kLowerBumpStart
#include "x64_mmu.h"          // Allocate2MVirtualAddress, AllocatePages, Map2MPage

namespace {

uint64_t gSBase = 0, gSBytes = 0, gMapped = 0, gLBase = 0, gLBytes = 0;
uint8_t* gRegions = nullptr;  // (gSBytes + gLBytes) >> kRegionShift bytes
uint64_t gRegionCount = 0;
uint64_t gMapRefused = 0;  // pages HeapMapArgsOk refused (0 unless the code above is wrong)
uint64_t gFromFrames = 0, gFromBump = 0;  // S's 2 MiB pages: frames taken, bump pages instead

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

uint64_t HeapSetup(uint64_t heap_bytes) {
  gMapped = RoundUp(heap_bytes, kHeapPageBytes);
  const uint64_t slots = RoundUp(gMapped, kHeapSlotBytes) / kHeapSlotBytes;
  gSBytes = slots * kHeapSlotBytes;
  gSBase = ReserveSlots(slots);
  // L: as many slots as S (it can never hold more than the budget); not mapped yet.
  gLBytes = gSBytes;
  gLBase = ReserveSlots(slots);  // adjacent to S: S ends on a slot boundary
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
  gRegionCount = (gSBytes + gLBytes) >> kRegionShift;
  gRegions = reinterpret_cast<uint8_t*>(AllocatePages(RoundUp(gRegionCount, 4096) / 4096));
  const uint64_t used = heap_bytes >> kRegionShift, mapped = gMapped >> kRegionShift;
  const uint64_t s_regions = gSBytes >> kRegionShift;
  for (uint64_t r = 0; r < used; ++r) gRegions[r] = kRegAllocating;
  for (uint64_t r = used; r < mapped; ++r) gRegions[r] = kRegFreeZeroed;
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
  DisplayString(" (unmapped), regions ");
  DisplayUint64(gRegionCount);
  DisplayString(" of ");
  DisplayUint64(kRegionBytes);
  DisplayString(", refused ");
  DisplayUint64(gMapRefused);
  DisplayString("\n");
#if defined(KRAKEN_HEAP_SELFTEST) && KRAKEN_HEAP_SELFTEST
  HeapSelfTestSetupDone();
#endif
  return gSBase;
}

HeapRegion HeapRegionState(uint64_t a) {
  a = Uncoloured(a);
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
