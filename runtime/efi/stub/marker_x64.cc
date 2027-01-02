/*
 * Kraken EFI stub, x86-64: the marker's mark bitmap and live totals
 * (marker_x64.h; built only in the marker's test image, GC_MARKER_TEST=2).
 */
#include "marker_x64.h"

#include "debug.h"     // PANIC, DisplayString, DisplayUint64
#include "mark_x64.h"   // MarkColourInit
#include "heap_x64.h"  // HeapSBase, HeapMappedBytes, HeapRegionState, kBlockBytes
#include "ord_x64.h"   // OrdFetchOr64, OrdLoad64, Xadd64
#include "x64_mmu.h"   // AllocatePages
#if defined(KRAKEN_LOS) && KRAKEN_LOS && defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK
#include "los_geom_x64.h"  // LosSlotOfAddr: an L header's slot
#endif

namespace {

uint64_t* gMarkBits = nullptr;   // one bit per word of S's mapped part
uint64_t gMarkWords = 0;         // 64-bit words in gMarkBits
uint64_t* gMarkLive = nullptr;   // live bytes per group
uint64_t gMarkGroupCount = 0;
uint64_t gMarkBase = 0, gMarkBytes = 0;  // S's base and mapped bytes, copied at init

// Counters: shared words (Xadd64), read at the report.
uint64_t gMarked = 0, gAlready = 0, gRefOutside = 0, gRefRegion = 0, gLiveTotal = 0, gCharged = 0, gChargeUnmarked = 0;

constexpr uint64_t kPage = 4096;

bool HoldsObjects(HeapRegion r) {
  return r == kRegAllocating || r == kRegAllocated || r == kRegRunHead || r == kRegRunTail;
}

}  // namespace

void MarkBitmapInit() {
  if (KRAKEN_MARK_BITS_GUARD != nullptr) PANIC("marker: MarkBitmapInit twice");
  gMarkBase = HeapSBase();
  gMarkBytes = HeapMappedBytes();
  if (gMarkBase == 0 || gMarkBytes == 0 || gMarkBytes % kBlockBytes != 0)
    PANIC("marker: MarkBitmapInit before HeapSetup, or S not whole groups");
  gMarkWords = gMarkBytes / 8 / 64;  // S is whole 2 MiB pages, so this is exact
  gMarkGroupCount = gMarkBytes / kBlockBytes;
#if !(defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK)  // else the heal's, bound at each MarkFlip
  gMarkBits = reinterpret_cast<uint64_t*>(SideMapSlot(kSmMarkBits, (gMarkWords * 8 + kPage - 1) / kPage));
#endif
  gMarkLive = reinterpret_cast<uint64_t*>(SideMapSlot(kSmMarkLive, (gMarkGroupCount * 8 + kPage - 1) / kPage));
  DisplayString("marker: bitmap ");
  DisplayUint64(gMarkWords * 8);
  DisplayString(" bytes over S ");
  DisplayUint64(gMarkBytes >> 20);
  DisplayString(" MiB, groups ");
  DisplayUint64(gMarkGroupCount);
  DisplayString("\n");
  MarkColourInit();  // the young-group stamps (marker_colour_x64.cc)
  KRAKEN_MARK_HEAL_INIT()
}

void MarkBitmapClear() {
  // MarkFlip only, before marking is on: no MarkBit runs concurrently.
#if !(defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK)  // the heal's bitmaps: zeroed by its rollover only
  for (uint64_t i = 0; i < gMarkWords; ++i) gMarkBits[i] = 0;
#endif
  for (uint64_t g = 0; g < gMarkGroupCount; ++g) gMarkLive[g] = 0;
  gLiveTotal = 0;
}
#if defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK  // the heal's mark mode only
void MarkBitmapBind(uint64_t* bits) {
  if (bits == nullptr) PANIC("marker: no bitmap to bind");
  gMarkBits = bits;  // MarkFlip only, before marking is on
}
#if defined(KRAKEN_LOS) && KRAKEN_LOS
namespace {
uint64_t* gMarkLBits = nullptr;  // generation g's L bitmap (HealMarkLosBitsOf), bound at each MarkFlip
uint64_t gMarkedL = 0;
// The L slot holding hdr with [lo, hi) inside it, with the L bitmap bound; else kLosSlots, counted in
// gRefOutside as S's Valid counts a refusal (the reclaim gate's word), so no L refusal is silent.
uint64_t LosSlotOk(uint64_t hdr, uint64_t lo, uint64_t hi) {
  unsigned j = 0;
  uint64_t first = 0;
  const uint64_t s = LosSlotOfAddr(hdr, &j, &first);
  if (s == kLosSlots || gMarkLBits == nullptr || hdr % 8 != 0 || lo > hdr || hi <= hdr || lo < first ||
      hi - first > (uint64_t{1} << (21 + j))) {
    Xadd64(&gRefOutside, 1);
    return kLosSlots;
  }
  return s;
}
}  // namespace
void MarkLosBitmapBind(uint64_t* bits) {
  if (bits == nullptr) PANIC("marker: no L bitmap to bind");
  gMarkLBits = bits;  // MarkFlip only, before marking is on
}
uint64_t MarkLosMarked() { return OrdLoad64(&gMarkedL); }
#endif
#endif
// MarkBit's and MarkCharge's refusals (each counted).
static bool Valid(uint64_t hdr, uint64_t lo, uint64_t hi) {
  if (hdr % 8 != 0 || hdr < gMarkBase || hdr - gMarkBase >= gMarkBytes || lo > hdr || hi <= hdr ||
      lo < gMarkBase || hi - gMarkBase > gMarkBytes) {
    Xadd64(&gRefOutside, 1);
    return false;
  }
  if (!HoldsObjects(HeapRegionState(hdr))) {
    Xadd64(&gRefRegion, 1);
    return false;
  }
  return true;
}

// Adds [lo, hi)'s bytes (rounded up to 16) to the total and to each group it overlaps.
static void Charge(uint64_t lo, uint64_t hi) {
  const uint64_t end = lo + ((hi - lo + 15) & ~uint64_t{15});
  Xadd64(&gLiveTotal, end - lo);
  for (uint64_t a = lo; a < end;) {
    const uint64_t g = (a - gMarkBase) / kBlockBytes;
    const uint64_t gend = gMarkBase + (g + 1) * kBlockBytes;
    const uint64_t stop = end < gend ? end : gend;
    if (g < gMarkGroupCount) Xadd64(&gMarkLive[g], stop - a);
    a = stop;
  }
}

MarkResult MarkBit(uint64_t hdr, uint64_t lo, uint64_t hi) {
#if defined(KRAKEN_LOS) && KRAKEN_LOS && defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK
  if (LosHolds(hdr)) {  // an L header: its slot's bit (Check admitted only a Live slot's exact header)
    const uint64_t s = LosSlotOk(hdr, lo, hi);
    if (s == kLosSlots) return kMarkRefused;
    const uint64_t bit = uint64_t{1} << (s % 64);
    if (OrdFetchOr64(&gMarkLBits[s / 64], bit) & bit) {
      Xadd64(&gAlready, 1);
      return kMarkOld;
    }
    Xadd64(&gMarkedL, 1);
    return kMarkNew;
  }
#endif
  if (!Valid(hdr, lo, hi)) return kMarkRefused;
  const uint64_t i = (hdr - gMarkBase) / 8;
  const uint64_t bit = uint64_t{1} << (i % 64);
  if (OrdFetchOr64(&gMarkBits[i / 64], bit) & bit) {
    Xadd64(&gAlready, 1);
    return kMarkOld;
  }
  Xadd64(&gMarked, 1);
  Charge(lo, hi);  // the winner charges the object
  return kMarkNew;
}

MarkResult MarkCharge(uint64_t hdr, uint64_t lo, uint64_t hi) {
#if defined(KRAKEN_LOS) && KRAKEN_LOS && defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK
  if (LosHolds(hdr)) {  // an L header whose bit the heal set: charged once, no group's bytes
    const uint64_t s = LosSlotOk(hdr, lo, hi);
    if (s == kLosSlots) return kMarkRefused;
    if (((OrdLoad64(&gMarkLBits[s / 64]) >> (s % 64)) & 1) == 0) {
      Xadd64(&gChargeUnmarked, 1);
      return kMarkRefused;
    }
    Xadd64(&gCharged, 1);
    return kMarkOld;
  }
#endif
  if (!Valid(hdr, lo, hi)) return kMarkRefused;
  const uint64_t i = (hdr - gMarkBase) / 8;
  if (((OrdLoad64(&gMarkBits[i / 64]) >> (i % 64)) & 1) == 0) {
    Xadd64(&gChargeUnmarked, 1);
    return kMarkRefused;
  }
  Xadd64(&gCharged, 1);
  Charge(lo, hi);
  return kMarkOld;
}

bool MarkTest(uint64_t hdr) {
#if defined(KRAKEN_LOS) && KRAKEN_LOS && defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK
  if (LosHolds(hdr)) {
    unsigned j = 0;
    uint64_t first = 0;
    const uint64_t s = LosSlotOfAddr(hdr, &j, &first);
    return s != kLosSlots && gMarkLBits != nullptr && ((OrdLoad64(&gMarkLBits[s / 64]) >> (s % 64)) & 1) != 0;
  }
#endif
  if (gMarkBits == nullptr || hdr % 8 != 0 || hdr < gMarkBase || hdr - gMarkBase >= gMarkBytes) return false;
  const uint64_t i = (hdr - gMarkBase) / 8;
  return (OrdLoad64(&gMarkBits[i / 64]) >> (i % 64)) & 1;
}

uint64_t MarkLiveBytes(uint64_t g) { return g < gMarkGroupCount ? OrdLoad64(&gMarkLive[g]) : 0; }
#if defined(KRAKEN_GC_RECLAIM) && KRAKEN_GC_RECLAIM
uint64_t MarkLiveTotal() { return OrdLoad64(&gLiveTotal); }  // the collection driver: live bytes at the last term
#endif
uint64_t MarkGroups() { return gMarkGroupCount; }

MarkCounts MarkCountsOf() {
  return MarkCounts{OrdLoad64(&gMarked),     OrdLoad64(&gAlready), OrdLoad64(&gRefOutside),
                    OrdLoad64(&gRefRegion), OrdLoad64(&gLiveTotal), OrdLoad64(&gCharged),
                    OrdLoad64(&gChargeUnmarked)};
}

#if defined(KRAKEN_GC_VERIFY_ALLTHREADS) && KRAKEN_GC_VERIFY_ALLTHREADS == 2
// GC_VERIFY_ALLTHREADS=2 (reclaim_x64.cc, the audit's copy at a term): bitmap word i, 0 outside it.
uint64_t MarkAuditWord(uint64_t i) { return gMarkBits != nullptr && i < gMarkWords ? OrdLoad64(&gMarkBits[i]) : 0; }
#endif
