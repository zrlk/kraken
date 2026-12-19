/*
 * Kraken EFI stub, x86-64: the page allocator with free.
 *
 * One page at a time: PageAlloc hands out a zeroed 4 KiB page of the block
 * InitMMU chose (x64_mmu.cc), identity-mapped, so its address is both its
 * physical and its virtual address; PageFree gives it back for reuse.
 *
 * Structure:
 * - a per-CPU cache of at most kPageCacheMax free pages, indexed by the CPU's
 *   lapic id (read through %gs: only after CpuEntryPoint has set the GS base);
 *   a miss takes kPageBatch pages from the global list, and a full cache gives
 *   kPageBatch back;
 * - a global free list, linked through each free page's first word, under a
 *   spinlock taken only with interrupts off; when it is empty
 *   it grows by one page from AllocatePages, the boot-time bump;
 * - a bitmap of the pages PageAlloc has handed out, one bit per page of the
 *   block, so that PageFree refuses a page it did not hand out, a page already
 *   free, and an unaligned address.
 * Several CPUs may use it at once: the bitmap's bits are set and cleared by
 * atomic read-modify-writes that return the old bit (a free tests and clears
 * in one step, so of two frees of one page exactly one is accepted), the
 * counts are atomic, and AllocatePages moves its cursor by compare-and-swap.
 * Every operation runs with interrupts off on its CPU, and none takes longer
 * than zeroing one page (a bounded step).
 *
 * AllocatePages (x64_mmu.h) stays for multi-page and early boot users; a
 * page it hands out is never given to PageFree.
 *
 * The reserve: a boot fraction of the page block, the
 * memory this allocator hands out (kReserveShift: 1/32, at least
 * kReserveFloorBytes, at most half the block: ReserveBytes) that unit
 * requests never get, so that the kernel (and later the collector) can
 * still work when units have taken all they may. A unit request
 * (PageAllocForUnit: a thread's slot, stack pages, a kernel structure made
 * for a unit's spawn) is refused, with nothing changed, when it would leave
 * fewer free pages than the reserve; the kernel's own requests (PageAlloc)
 * may use the reserve and PANIC only when no page is left. Free pages = the
 * bump's rest + the global list + every cache. PagesAvailableForUnit is a
 * check, not a reservation: a caller that needs several pages checks for
 * all of them first and then takes them (check before change), and another CPU's cache hit
 * may take a page in between, so the reserve can be entered by at most a
 * few pages per CPU. A thread's slot is a unit request when a unit asks
 * for it (runtime_x64.h, AllocSlot). The twin of the AArch64 allocator's
 * reserve (page_a64.h).
 *
 * Lent and mapped memory: this allocator does not track mappings or DMA.
 * A page it hands out must never be lent to a device. Two mappings are made
 * of its pages: a thread's slot (AllocSlot), whose pages are mapped a
 * second time, in the slot window, and are never given back (slots are not
 * reused), so PageFree never sees them; and thread stacks (stack_x64.cc:
 * the pool's ranges, committed when first taken and kept, and tier-2
 * reservations' pages, unmapped before PageFree gets them at the thread's
 * exit). Every other page the runtime maps or lends (the unit window's
 * pages, the device-memory pool, page tables) comes from AllocatePages, so
 * it is not marked in the bitmap and PageFree refuses it; the self-test
 * checks this for a page behind the unit window and for the device-memory
 * pool.
 */
#ifndef KRAKEN_EFI_PAGE_ALLOC_X64_H_
#define KRAKEN_EFI_PAGE_ALLOC_X64_H_

#include <stdint.h>  // clang's own header

constexpr uint64_t kPageBytes = 4096;
constexpr uint32_t kPageCacheMax = 64;
constexpr uint32_t kPageBatch = 32;
static_assert(kPageBatch <= kPageCacheMax);
constexpr unsigned kReserveShift = 5;                       // 1/32 of the page block
constexpr uint64_t kReserveFloorBytes = uint64_t{2} << 20;  // 2 MiB
/* The reserve for a page block of block_bytes: from the block,
   not from all the RAM the memory map describes, since every page this
   allocator hands out comes from the block; a block small next to the RAM
   (a fragmented map) would otherwise lose most or all of itself to the
   reserve. The floor is capped at half the block, so units can always get
   half of it. */
constexpr uint64_t ReserveBytes(uint64_t block_bytes) {
  uint64_t r = block_bytes >> kReserveShift;
  if (r < kReserveFloorBytes) r = kReserveFloorBytes;
  if (r > block_bytes / 2) r = block_bytes / 2;
  return r;
}
static_assert(ReserveBytes(uint64_t{16} << 30) == (uint64_t{512} << 20));
static_assert(ReserveBytes(uint64_t{32} << 20) == kReserveFloorBytes);
static_assert(ReserveBytes(uint64_t{2} << 20) == (uint64_t{1} << 20));

/* Sets up the bitmap over the block AllocatePages takes from. Once, on the
   BSP, after InitMMU and before any PageAlloc. */
void PageAllocInit();

/* One zeroed 4 KiB page for the kernel; may use the reserve (PANIC when
   memory is exhausted). */
uint64_t PageAlloc();

/* One zeroed 4 KiB page for a unit's request, or 0 (nothing changed) when
   taking it would leave fewer than the reserve's pages free. */
uint64_t PageAllocForUnit();

/* SCHED_WD_KSPIN=1|2 (build.sh, with SCHED_DRIVE=1 only; a test image): at
   its first call from a unit thread with a drive live (2: after 8 spawns), PageAllocForUnit
   first spins 250 ms with interrupts on (SchedWdKspin, thread_x64.cc), so
   that at least one watchdog mark falls in kernel code. Elsewhere the hook
   is empty. */
#if defined(KRAKEN_SCHED_WD_KSPIN)
void SchedWdKspin();
#define KRAKEN_WD_KSPIN() SchedWdKspin()
#else
#define KRAKEN_WD_KSPIN()
#endif

/* Whether n unit pages could be taken now without entering the reserve
   (the check a routine makes before it changes anything). */
bool PagesAvailableForUnit(uint64_t n);

/* Gives back a page PageAlloc handed out: false (and nothing changes) if pa
   is not page-aligned, not in the block, or not handed out (already free). */
bool PageFreeChecked(uint64_t pa);

/* Whether pa is a page this allocator may hand out: a page of a frame it
   split (not a page of the bump's block). O(log blocks). */
bool PageAllocOwns(uint64_t pa);

/* PageFreeChecked, with a PANIC on refusal. */
void PageFree(uint64_t pa);

struct PageAllocCounts {
  // from_bump: pages taken fresh from a split frame (the name is older:
  // they once came from the bump).
  uint64_t allocs, frees, refused, from_bump, cache_hits, global_takes, global_gives;
  uint64_t global_free;  // pages on the global list now
  uint64_t unit_refused;  // PageAllocForUnit refusals (the reserve)
  uint64_t free_pages;    // the bump's rest + the global list + the caches
  uint64_t reserve_pages;
  uint64_t frames_split;  // frames split into pages
};
PageAllocCounts PageAllocGetCounts();
/* Free pages in the current CPU's cache. */
uint32_t PageCacheCount();

#if KRAKEN_PAGE_SELFTEST
/* The self-test (build.sh PAGE_SELFTEST=1): runs on the BSP before the unit's
   thread, prints "pages: …" lines and "pages: self-test ok" or a failure. */
/* aps: the APs that run PageSelfTestAp (the multi-CPU step needs 2). */
void PageSelfTest(uint32_t aps);
/* Each AP's part of the self-test's multi-CPU step (stub_x64.cc,
   CpuEntryPoint): waits for the BSP's step, then frees the raced pages and
   churns, then maps pages into fresh page tables all at once.
   PAGE_SELFTEST=2 is the negative control of the bitmap: it is changed by
   the old plain test-then-write, which that step must catch. PAGE_SELFTEST=3
   is the negative control of the page-table lock (x64_mmu.cc, MmuLock): the
   lock excludes nothing, and the mapping check must catch a lost table. */
void PageSelfTestAp();
#endif

#endif  // KRAKEN_EFI_PAGE_ALLOC_X64_H_
