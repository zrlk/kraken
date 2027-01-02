/*
 * Kraken EFI stub, x86-64: L's slots by address, from heap_x64.h's public geometry only (LOS=1). The
 * marker, the reclaim and the census name a large object by its slot as the heal's L push does
 * (heal_x64.cc, LosSlotHolding): region j = (a - HeapLBase()) >> kLosRegionShift holds slots of
 * 2^(21 + j) bytes, numbered after the LosSlotsBelow(j) slots of the regions below. Untrusted; no call
 * into heap_x64.cc beyond HeapLBase.
 */
#ifndef KRAKEN_EFI_LOS_GEOM_X64_H_
#define KRAKEN_EFI_LOS_GEOM_X64_H_

#include "heap_x64.h"  // HeapLBase, kLosClasses, kLosRegionShift, kLosRegionBytes, LosSlotsBelow, kLosSlots

#if defined(KRAKEN_LOS) && KRAKEN_LOS
// Whether a lies in L's address range.
inline bool LosHolds(uint64_t a) {
  const uint64_t l = HeapLBase();
  return l != 0 && a >= l && a - l < kLosLBytes;
}
// The slot holding a (a in L), its class in *j and its first byte in *first; kLosSlots outside L.
inline uint64_t LosSlotOfAddr(uint64_t a, unsigned* j, uint64_t* first) {
  if (!LosHolds(a)) return kLosSlots;
  const uint64_t off = a - HeapLBase();
  const unsigned c = static_cast<unsigned>(off >> kLosRegionShift);
  if (c >= kLosClasses) return kLosSlots;
  const uint64_t in = (off & (kLosRegionBytes - 1)) >> (21 + c);
  *j = c;
  *first = HeapLBase() + c * kLosRegionBytes + (in << (21 + c));
  return LosSlotsBelow(c) + in;
}
// Slot s's first byte and class (s < kLosSlots).
inline uint64_t LosFirstOfSlot(uint64_t s, unsigned* j) {
  unsigned c = 0;
  while (c + 1 < kLosClasses && s >= LosSlotsBelow(c + 1)) ++c;
  *j = c;
  return HeapLBase() + c * kLosRegionBytes + ((s - LosSlotsBelow(c)) << (21 + c));
}
#endif

#endif  // KRAKEN_EFI_LOS_GEOM_X64_H_
