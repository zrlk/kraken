/*
 * Kraken EFI stub, x86-64: the collector's side maps, taken from 2 MiB frames.
 *
 * Every collector table that is sized by S (bitmaps of one bit per word of S,
 * per-group tables, the heal's logs, reclaim's candidate tables) comes from
 * one pool of physically contiguous frames inside one block of the frame
 * allocator (FrameAllocRunPermanent), used at its identity address (every
 * block is identity-mapped write-back, frame_alloc_x64.cc). No page table is
 * written. The bump (AllocatePages) no longer holds any of them, so it no
 * longer grows with the heap, and the heap is not bounded by the largest
 * block below 4 GiB.
 *
 * SideMapInit runs once, on the BSP, in SetupHeap right before HeapSetup, so
 * that the pool's run is taken while the blocks are whole (S needs no
 * contiguity and takes its frames afterwards). It sizes one slot per site
 * this image compiles, from HeapMappedFor(heap_bytes, cpus), the S HeapSetup
 * maps, and the CPUs SetupApLapics took; it carves and zeroes them all.
 * Nothing is carved after boot: a site takes its slot (SideMapSlot) and is
 * refused if it asks for another size, or takes it twice. The heal's maps
 * share one slot, carved in order by HealMarkSetup (SideMapHeal). A refusal
 * is a PANIC with the numbers: no run of the pool's frames, a slot asked for
 * the wrong size, or the heal slot overrun. SideMapCheck (right after
 * HeapSetup) refuses an S other than the one the pool was sized for.
 * SideMapReport prints each slot, taken or untaken, at a unit's end.
 *
 * LOS=1 (build.sh, KRAKEN_LOS) makes every image a side-map image: the
 * large-object space's tables (heap_x64.h, HeapLosAlloc and the rest) are
 * one slot, kSmLos. LosTablePagesFor and LosPdBytesFor below only size that
 * slot and the bump's share for L's page directories; heap_x64.h's own
 * constexprs are L's geometry, and HeapSetup refuses (a PANIC with both
 * numbers) a slot or a bump term sized otherwise.
 */
#ifndef KRAKEN_EFI_SIDEMAP_X64_H_
#define KRAKEN_EFI_SIDEMAP_X64_H_

#include <stdint.h>  // clang's own header

#if (defined(KRAKEN_GC_VERIFY) && KRAKEN_GC_VERIFY) || (defined(KRAKEN_MARKER) && KRAKEN_MARKER) || \
    (defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK) || (defined(KRAKEN_LOS) && KRAKEN_LOS)
#define KRAKEN_SIDEMAP 1
#else
#define KRAKEN_SIDEMAP 0
#endif

// Slots kSmMarkQ (markq_pool_x64.cc, the mark queue's chunk pool: kMarkReserveChunks (2) chunks of
// kMarkChunkBytes (64 KiB) per CPU, markq_x64.h; MarkPoolReservePages asks the same) and kSmMarkQWork
// (markq_x64.cc: each CPU's deque ring and the backstop's words, MarkqWorkPages), in every marker image.
#if defined(KRAKEN_MARKER) && KRAKEN_MARKER
uint64_t MarkqWorkPages(uint64_t s, uint32_t cpus);  // markq_x64.cc
#define KRAKEN_SIDEMAP_MARKQ_ID kSmMarkQ, kSmMarkQWork,
#define KRAKEN_SIDEMAP_MARKQ_NAME "markq", "markq work",
#define KRAKEN_SIDEMAP_MARKQ_BYTES_PER_CPU (2 * 65536)  // markq_pool_x64.cc asserts it is the pool's reserve
#define KRAKEN_SIDEMAP_MARKQ_PAGES(s, cpus)                                                  \
  gPagesOf[kSmMarkQ] = (uint64_t{cpus} * KRAKEN_SIDEMAP_MARKQ_BYTES_PER_CPU + 4095) / 4096; \
  gPagesOf[kSmMarkQWork] = MarkqWorkPages(s, cpus);
#else
#define KRAKEN_SIDEMAP_MARKQ_ID
#define KRAKEN_SIDEMAP_MARKQ_NAME
#define KRAKEN_SIDEMAP_MARKQ_PAGES(s, cpus)
#endif
#if KRAKEN_SIDEMAP
// One slot per site; a slot the image does not compile has 0 pages.
enum SideMapId : uint32_t {
  kSmGcBases,     // gcmark_x64.cc gBases (GC_VERIFY)
  kSmGcMarks,     // gcmark_x64.cc gMarks (GC_VERIFY)
  kSmGcStrict,    // gcmark_x64.cc gStrict (GC_VERIFY_ALLTHREADS)
  kSmHeal,        // heal_mark_x64.cc: ythr, both sets' grey, logs and marks (HEAL_MARK, with or without the marker)
  kSmGreyDone,    // marker_heal_x64.cc gGreyDone (HEAL_MARK)
  kSmMarkBits,    // marker_x64.cc gMarkBits (KRAKEN_MARKER without HEAL_MARK)
  kSmMarkLive,    // marker_x64.cc gMarkLive (KRAKEN_MARKER)
  kSmGroupGen,    // marker_colour_x64.cc gGroupGen (KRAKEN_MARKER)
  kSmTermMarks,   // reclaim_x64.cc gTermMarks (GC_RECLAIM_TEST with GC_VERIFY_ALLTHREADS=2)
  kSmReclaim,     // reclaim_x64.cc: three dead lists' first and len, and gCand (GC_RECLAIM or GC_RECLAIM_TEST)
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  kSmLos,         // heap_x64.cc: the large-object space's slot tables (LOS)
#endif
  KRAKEN_SIDEMAP_MARKQ_ID  // markq_pool_x64.cc, markq_x64.cc: the pool's reserve, the deques and the backstop
  kSmCount
};
void SideMapInit(uint64_t heap_bytes, uint32_t cpus);
void SideMapCheck();
// Slot id's first byte; PANIC if pages is not the slot's size or the slot was taken.
uint64_t SideMapSlot(SideMapId id, uint64_t pages);
// The heal slot's next `pages` (zeroed), in order; PANIC past the slot. HealMarkSetup only (BSP, once).
uint64_t SideMapHeal(uint64_t pages);
void SideMapReport();
// n physically contiguous frames inside one block, marked permanent (frame_alloc_x64.cc), or 0.
uint64_t FrameAllocRunPermanent(uint64_t n);
#define KRAKEN_SIDEMAP_INIT(heap_bytes, cpus) SideMapInit(heap_bytes, cpus)
#define KRAKEN_SIDEMAP_CHECK() SideMapCheck()
#define KRAKEN_SIDEMAP_REPORT() SideMapReport();
#if defined(KRAKEN_LOS) && KRAKEN_LOS
// The large-object space's geometry, as heap_x64.h has it, for sizing only: 2 MiB pages n for the
// budget, classes j = 0 .. ceil(log2 n) of slots of 2^j pages, each class a region of R bytes (the power
// of two at least 4 x the budget and at least 1 GiB). The slot tables: per slot a 32-byte record, a
// stack entry, a queue entry and a state byte; per 2 MiB page of L's addresses its frame (8 bytes).
constexpr uint64_t LosSizeLog2Up(uint64_t v) { return v <= 1 ? 0 : 64 - static_cast<uint64_t>(__builtin_clzll(v - 1)); }
constexpr uint64_t LosSizeClassesFor(uint64_t heap_bytes) { return LosSizeLog2Up((heap_bytes + (uint64_t{1} << 21) - 1) >> 21) + 1; }
constexpr uint64_t LosSizeRegionFor(uint64_t heap_bytes) {
  return uint64_t{1} << LosSizeLog2Up(4 * heap_bytes > (uint64_t{1} << 30) ? 4 * heap_bytes : uint64_t{1} << 30);
}
constexpr uint64_t LosTablePagesFor(uint64_t heap_bytes) {
  uint64_t slots = 0;
  for (uint64_t j = 0; j < LosSizeClassesFor(heap_bytes); ++j) slots += LosSizeRegionFor(heap_bytes) >> (21 + j);
  const uint64_t frames = LosSizeClassesFor(heap_bytes) * (LosSizeRegionFor(heap_bytes) >> 21);
  const uint64_t promise = (heap_bytes + (uint64_t{1} << 21) - 1) >> 21;  // the ready and the dirty stacks
  return (slots * (32 + 4 + 4) + frames * 8 + (slots + 7) / 8 * 8 + 2 * promise * 8 + 4095) / 4096;
}
// One page directory per 1 GiB of L, from the bump (x64_mmu.h, PrebuildLowerTables).
constexpr uint64_t LosPdBytesFor(uint64_t heap_bytes) { return LosSizeClassesFor(heap_bytes) * LosSizeRegionFor(heap_bytes) / (uint64_t{1} << 30) * 4096; }
// The bump's heap term: L's page directories; the side maps are not in the bump (x64_mmu.cc InitMMU).
#define KRAKEN_BUMP_HEAP_TERM(mib) LosPdBytesFor(uint64_t{KRAKEN_HEAP_MB} << 20)
#else
// The bump's heap term: none, the side maps are not in the bump (x64_mmu.cc InitMMU).
#define KRAKEN_BUMP_HEAP_TERM(mib) uint64_t{0}
#endif
#else
#define KRAKEN_SIDEMAP_INIT(heap_bytes, cpus) ((void)0)
#define KRAKEN_SIDEMAP_CHECK() ((void)0)
#define KRAKEN_SIDEMAP_REPORT()
#define KRAKEN_BUMP_HEAP_TERM(mib) uint64_t{KRAKEN_HEAP_MB} * mib / 32
#endif

#endif  // KRAKEN_EFI_SIDEMAP_X64_H_
