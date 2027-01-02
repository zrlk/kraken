/*
 * Kraken EFI stub, x86-64: the marker's mark bitmap and live totals (the
 * marker's test image only, GC_MARKER_TEST=2). Untrusted, test-image code.
 *
 * The bitmap covers S's mapped part (heap_x64.h, HeapMappedBytes) with one
 * bit per 8-byte word: bit i stands for the object whose HEADER is the word
 * at S's base + 8i, as GC_VERIFY's bitmaps are keyed (gcmark_x64.cc): an
 * object with no scalar words has its base one past its last word, so the
 * header, not the base, names it. At HEAP_MB 64 and 4 CPUs S maps 132 MiB,
 * so the bitmap is 2.06 MiB (132 MiB / 64).
 *
 * The marker READS the heap's state only: HeapSBase, HeapMappedBytes and
 * HeapRegionState. It never writes the region table or an object. A word is
 * marked only if its region holds objects (kRegAllocating, kRegAllocated,
 * kRegRunHead, kRegRunTail); anything else is refused and counted.
 *
 * Live bytes are kept per group (kBlockBytes, BLOCK_KB): an object's bytes
 * [lo, hi) are added to every group they overlap, so a run's groups each get
 * their share. A collector that frees whole dead groups reads these: a
 * group with 0 live bytes after a complete mark holds no live object. Live
 * bytes cover objects allocated BEFORE MarkFlip only: an object bumped after
 * it is never marked (the allocation colour is the caller's rule), so a
 * group still kRegAllocating at the flip reads too low. A collector takes
 * its candidates only from a snapshot taken at the flip.
 *
 * Concurrency: MarkBit sets a bit with OrdFetchOr64, a lock-free LOCK CMPXCHG
 * loop (ord_x64.asm) that retries while a racing OR changes the word, so
 * exactly one caller wins each object; only the winner adds its bytes
 * (Xadd64) and queues its trace words. MarkBitmapClear runs only in
 * MarkFlip, before marking is published on (no marker runs then).
 */
#ifndef KRAKEN_EFI_MARKER_X64_H_
#define KRAKEN_EFI_MARKER_X64_H_

#include <stdint.h>  // clang's own header

// Once, on the BSP, after HeapSetup (S's size is known) and before WakeupAPs:
// takes the bitmap's and the live table's pages from the bump (AllocatePages,
// zeroed) and prints its boot line,
// "marker: bitmap <bytes> bytes over S <MiB> MiB, groups <n>".
void MarkBitmapInit();
// MarkFlip only: every bit and every live total back to 0.
void MarkBitmapClear();
#if defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK  // the marker reads and sets generation g's trusted bitmap (HealMarkBitsOf),
void MarkBitmapBind(uint64_t* bits);  // bound at each MarkFlip after the rollover; MarkBitmapClear clears only the live table
#if defined(KRAKEN_LOS) && KRAKEN_LOS
// LOS=1: generation g's L bitmap (HealMarkLosBitsOf: one bit per slot), bound with the S bitmap. MarkBit,
// MarkCharge and MarkTest on a header in L test or set the bit of the slot holding it (los_geom_x64.h),
// after the slot's own checks: [lo, hi) inside the slot's 2^(21 + j) bytes. No group's live bytes move.
void MarkLosBitmapBind(uint64_t* bits);
uint64_t MarkLosMarked();  // L bits this boot's MarkBit calls set
#endif
#endif

enum MarkResult : uint8_t {
  kMarkNew = 0,      // this call set the bit: the caller owns the object's trace
  kMarkOld = 1,      // already marked in this generation
  kMarkRefused = 2,  // the header word is outside S's mapped part or its region holds no objects
};
// Marks the object whose header word is at hdr (a colour-stripped, 8-aligned
// address); lo/hi are the object's first and one-past-last byte as the header
// gives them (gcmark's Scan: lo = base - 8 - 8 * trace, hi = base + 8 * len * n).
// Only on kMarkNew are hi - lo bytes (rounded up to 16) added to the live
// totals of the groups that [lo, hi) overlaps.
MarkResult MarkBit(uint64_t hdr, uint64_t lo, uint64_t hi);
// Charges an object whose bit another writer set (the barrier's heal marks
// without charging; the drain of its log charges here, once per entry), with
// MarkBit's refusals: kMarkOld when charged, kMarkRefused when refused or
// when the bit is clear (counted: charge_unmarked).
MarkResult MarkCharge(uint64_t hdr, uint64_t lo, uint64_t hi);
// Whether the object whose header is at hdr is marked (false outside S).
bool MarkTest(uint64_t hdr);
// Group g's live bytes (0 for g past S's groups), and the group count.
uint64_t MarkLiveBytes(uint64_t g);
uint64_t MarkGroups();

struct MarkCounts {
  uint64_t marked, already, refused_outside, refused_region, live_bytes, charged, charge_unmarked;
};
MarkCounts MarkCountsOf();

#endif  // KRAKEN_EFI_MARKER_X64_H_
