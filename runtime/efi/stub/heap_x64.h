/*
 * Kraken EFI stub, x86-64: the binman heap's spaces and its region table
 * (the collector's heap: spaces, regions, region table).
 *
 * Two spaces, each a run of whole 1 GiB slots of the lower-half bump
 * (x64_mmu.h, AllocateVirtualAddress), so each owns its page directories and
 * PDPT entries outright:
 * - S, the small-object heap: its first HeapMappedBytes() are mapped once,
 *   at setup, with 2 MiB pages from one call site (HeapSetup, before
 *   WakeupAPs), and never again (the entries stay as written). The rest
 *   of its last slot stays unmapped and belongs to nothing.
 * - L, the large-object space: reserved here (addresses only, nothing
 *   mapped); its map/unmap site and rule L's reuse come later.
 * The allocator is today's: the BSP's slab is [S's base, + HEAP_MB MiB),
 * so scc_rt_alloc, the heap budget and the collector's bitmaps see the same
 * range as before, now at S's base.
 *
 * The region table: one byte per kRegionBytes of S and L, indexed by
 * (a - S's base) >> kRegionShift, giving a region's state (HeapRegion). The
 * table's pages come from the bump (AllocatePages, zeroed: every byte starts
 * kRegUnmapped). Setup writes it before any other CPU runs; the per-CPU
 * blocks will change it by CAS.
 *
 * Both spaces are lower-half shared memory, so a reference to them may carry
 * a colour (bits 46:44, windows_x64.h): the lookups strip it.
 */
#ifndef KRAKEN_EFI_HEAP_X64_H_
#define KRAKEN_EFI_HEAP_X64_H_

#include <stdint.h>  // clang's own header

constexpr uint64_t kHeapSlotBytes = uint64_t{1} << 30;  // a PDPT entry's reach
constexpr uint64_t kHeapPageBytes = uint64_t{1} << 21;  // S's pages
constexpr unsigned kRegionShift = 18;                    // REGION_KB 256 (BD4 c)
constexpr uint64_t kRegionBytes = uint64_t{1} << kRegionShift;  // divides 2 MiB, 1 GiB and 1 MiB (HEAP_MB)

/* A region's state, the table's byte. 0 is what a zeroed table page says. */
enum HeapRegion : uint8_t {
  kRegUnmapped = 0,    // S: past the mapped part (no translation)
  kRegFreeZeroed = 1,  // S: mapped, zero, nobody's
  kRegFreeDirty = 2,   // S: mapped, not known zero (for a zeroer)
  kRegZeroing = 3,     // S: held privately while zeroed (by a refill)
  kRegAllocating = 4,  // S: a CPU allocates in it (now: the BSP's slab)
  kRegAllocated = 5,   // S: full of objects
  kRegRunHead = 6,     // S: medium object, first region
  kRegRunTail = 7,     // S: medium object, later regions
  kRegLosUnbound = 8,  // L: no frame bound
  kRegLosHead = 9,     // L: large object, first region
  kRegLosTail = 10,    // L: large object, later regions
  kRegLosRetired = 11, // L: unmapped, waiting for rule L's tag
};

/* Once, on the BSP, from SetupStacksAndTables before WakeupAPs (G-O9b), after
   MirrorLowerHalf: reserves S (enough whole slots for `heap_bytes` rounded up
   to 2 MiB) and L (the same number of slots), takes S's 2 MiB pages from the
   frame allocator (FrameAlloc, any RAM; the bump, 2 MiB-aligned, only if no
   frame is free), zeroes and maps them, builds the table, marks [S's base,
   + heap_bytes) kRegAllocating and the rest of the mapped part
   kRegFreeZeroed, and prints the boot line "heap: ..." with how many pages
   came from each. After FrameAllocInit (Handoff). Returns S's base. */
uint64_t HeapSetup(uint64_t heap_bytes);  // heap_bytes: HEAP_MB MiB, so whole regions, > 0

uint64_t HeapSBase();
uint64_t HeapSBytes();       // whole slots
uint64_t HeapMappedBytes();  // round-up-2 MiB of heap_bytes
uint64_t HeapLBase();
uint64_t HeapLBytes();       // whole slots
uint64_t HeapMapRefused();   // S pages not mapped because HeapMapArgsOk refused them

/* The region's state for any address (colour stripped); kRegUnmapped outside
   S and L. Any CPU, after setup. */
HeapRegion HeapRegionState(uint64_t a);
/* Whether a (colour stripped) lies in a region that holds objects: S's
   allocating, allocated or run regions, or L's large-object regions. */
bool IsHeap(uint64_t a);

/* The checks HeapSetup makes before it calls Map2MPage (whose own refusals
   hang: x64_mmu.cc; a refusal is counted, never a PANIC): both addresses 2 MiB-aligned, the page inside S's
   mapped part. Exposed for the self-test's refusal row. */
bool HeapMapArgsOk(uint64_t va, uint64_t pa);

#if defined(KRAKEN_HEAP_SELFTEST) && KRAKEN_HEAP_SELFTEST
/* HEAP_SELFTEST=1 (heap_selftest_x64.cc): the hooks. */
void HeapSelfTestPreMap(uint64_t s_base, uint64_t s_bytes);
void HeapSelfTestSetupDone();
void HeapSelfTestAfterWakeup();
void HeapSelfTestEnd();
#define KRAKEN_HEAP_AFTER_WAKEUP() HeapSelfTestAfterWakeup();
#define KRAKEN_HEAP_END() HeapSelfTestEnd();
#else
#define KRAKEN_HEAP_AFTER_WAKEUP()
#define KRAKEN_HEAP_END()
#endif

#endif  // KRAKEN_EFI_HEAP_X64_H_
