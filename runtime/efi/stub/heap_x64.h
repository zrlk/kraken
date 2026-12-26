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
 *
 * Every CPU allocates from a block (the per-CPU blocks): one group of S, a
 * run of kBlockRegions aligned regions, that the CPU holds (state
 * kRegAllocating). The CPU's cursor is its AllocBlock {cur, lim}
 * (stub_x64.cc, gAllocBlocks), which runtime code bumps; the block's bounds
 * are the kernel's (Cpu). Here is the group protocol only:
 * - a group is taken by CAS on its FIRST region byte (free -> allocating,
 *   zeroing, reserved or a run's); its other bytes then follow, each by CAS
 *   (RegionCas: the byte's aligned 8-byte word, which other groups' bytes
 *   share, so a neighbour's change only makes it retry), before the block is
 *   published. Every taker takes whole aligned groups (blocks and runs
 *   alike), and only the holder of a group's first byte changes its other
 *   bytes, so CPUs contend only on a free first byte;
 * - a group goes back to free only in HeapAllocRun's rollback and in
 *   HeapReleaseGroup, each tail first and first byte last (Release), so no
 *   taker ever finds a free first byte over a held tail;
 * - each CPU searches from its own hint (one line per CPU; CPU c's starts at
 *   group 2c, so the blocks pack at S's low end) and holds at most one more
 *   group in reserve (kRegReserved), which its next refill takes without a
 *   CAS;
 * - a block is retired only when an object of at most kRunThreshold bytes
 *   does not fit (HeapRetire counts any other retire): its tail stays zero,
 *   and its group's bytes become kRegAllocated;
 * - an object above kRunThreshold takes whole groups of its own (a run),
 *   placed from S's high end down, so the free groups start as one stretch
 *   between the blocks and the runs (released groups later leave holes);
 * - nothing else goes back to free (rule L comes later).
 * Not modelled (Binman CRBlk has one block per CPU): CPUs race by CAS on free
 * first bytes (above), and a release's CAS on an Allocated/RunHead one races Take.
 *
 * The region table: one byte per kRegionBytes of S and L, indexed by
 * (a - S's base) >> kRegionShift, giving a region's state (HeapRegion). The
 * table's pages come from the bump (AllocatePages, zeroed: every byte starts
 * kRegUnmapped). Setup writes it before any other CPU runs; the per-CPU
 * blocks change it by CAS (above).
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

#ifndef KRAKEN_BLOCK_KB
#define KRAKEN_BLOCK_KB 256  // build.sh BLOCK_KB
#endif
/* A CPU's block: a group of whole regions, a power of two from one region
   to one 2 MiB page (BLOCK_KB; 1e: the block size is a build knob). */
constexpr uint64_t kBlockBytes = uint64_t{KRAKEN_BLOCK_KB} << 10;
constexpr uint64_t kBlockRegions = kBlockBytes >> kRegionShift;
static_assert(kBlockBytes >= kRegionBytes && kBlockBytes <= kHeapPageBytes && (kBlockBytes & (kBlockBytes - 1)) == 0,
              "BLOCK_KB: a power of two from REGION_KB (256) to 2048");
/* The largest object bumped in a block; a larger one takes a run of whole
   groups. B/2: a retired block is then more than half objects, and a run of
   b bytes takes less than b + B < 3b. */
constexpr uint64_t kRunThreshold = kBlockBytes / 2;

/* A region's state, the table's byte. 0 is what a zeroed table page says. */
enum HeapRegion : uint8_t {
  kRegUnmapped = 0,    // S: past the mapped part (no translation)
  kRegFreeZeroed = 1,  // S: mapped, zero, nobody's
  kRegFreeDirty = 2,   // S: mapped, not known zero (for a zeroer)
  kRegZeroing = 3,     // S: held privately while zeroed (by a refill)
  kRegAllocating = 4,  // S: a CPU allocates in it (that CPU's open block)
  kRegAllocated = 5,   // S: full of objects
  kRegRunHead = 6,     // S: medium object, first region
  kRegRunTail = 7,     // S: medium object, later regions
  kRegLosUnbound = 8,  // L: no frame bound
  kRegLosHead = 9,     // L: large object, first region
  kRegLosTail = 10,    // L: large object, later regions
  kRegLosRetired = 11, // L: unmapped, waiting for rule L's tag
  kRegReserved = 12,   // S: zero, held by a CPU for its next refill
};

/* Once, on the BSP, after the MADT walk has counted the CPUs and before
   WakeupAPs (G-O9b), after MirrorLowerHalf and FrameAllocInit (Handoff):
   refuses a mapped part the free frames cannot cover (a PANIC with the numbers), then reserves S (enough whole
   slots for HeapMappedFor(heap_bytes, cpus): 2 x HEAP_MB and the blocks) and L (the same number of
   slots), takes S's 2 MiB pages from the frame allocator (FrameAllocPermanent,
   any RAM; the bump, 2 MiB-aligned, only if no frame is free), zeroes and
   maps them, builds the table, marks the mapped part kRegFreeZeroed, seeds
   each CPU's hint, and prints the boot line "heap: ...". Returns S's base;
   no CPU holds a block yet (each takes its first at its first allocation). */
uint64_t HeapSetup(uint64_t heap_bytes, uint32_t cpus);  // heap_bytes: HEAP_MB MiB, so whole regions, > 0

/* S's mapped bytes for a budget of heap_bytes and `cpus` CPUs: twice the
   budget's objects, one open block and one reserve per CPU, and one more
   block, rounded up to 2 MiB. The budget itself is not S: it is the per-CPU
   allowances (heap_budget_x64.h, untrusted), which refuse before HEAP_MB is
   crossed, never after it. The factor 2 covers block tails and run
   rounding, which are not charged to the budget: a block is retired only
   when its next object (at most kRunThreshold, half a group) does not fit,
   so it holds more than half a group charged; a run of b > kRunThreshold
   bytes takes ceil(b / group) groups, fewer than 2 b bytes; a failed take
   is refunded. So the groups taken stay below 2 x the bytes charged plus
   the (2 cpus + 1) groups the CPUs hold (open blocks, reserves, one in
   flight), and a refill or run finds no free group (HeapTakeBlock,
   HeapAllocRun: 0, an early heap abort) only past what the budget refuses.
   That needs every S consumer outside HEAP_SELFTEST to take the budget
   first (runtime_x64.cc HeapCpuNewBlock and HeapCpuRun do). Without the
   factor (S = HEAP_MB plus the blocks), objects just above kRunThreshold
   (a whole group each) aborted at about HEAP_MB/2 charged: measured 33.0
   MiB of HEAP_MB 64 at 4 CPUs, BLOCK_KB 256. The largest run is the free groups'
   one stretch (the blocks take its low end, the runs its high end), less
   whatever another CPU holds of it while its claim is in flight. */
constexpr uint64_t HeapMappedFor(uint64_t heap_bytes, uint64_t cpus) {
  return (2 * heap_bytes + (2 * cpus + 1) * kBlockBytes + kHeapPageBytes - 1) / kHeapPageBytes * kHeapPageBytes;
}

/* The group protocol (above). Any CPU, after setup, interrupts as the caller
   has them (each touches only `cpu`'s hint and reserve, so `cpu` must be the
   calling CPU (HeapTakeBlock, HeapRetire, HeapAllocRun: PANIC otherwise) and the call not reentered from a handler on it).
   HeapTakeBlock: a zero group for cpu's next block, its base (the reserve
   first; else a free-zeroed group by CAS from the hint; else a free-dirty
   one, held kRegZeroing while it is zeroed in 4 KiB steps), its bytes all
   kRegAllocating; 0 when S has no free group left. Then refills the reserve
   (best effort).
   HeapRetire: closes the block [start, end) whose cursor is cur, for an
   object of `need` bytes that does not fit: its group's bytes become
   kRegAllocated (the tail [cur, end) stays zero). A retire with room for
   `need` is counted (HeapCountsOf: early_retires), never refused.
   HeapAllocRun: an object above kRunThreshold: the base of whole zero groups
   (RunHead, then RunTail) holding `bytes`, the highest such window in S (two
   passes, the second for a window another CPU's claim held), or 0.
   HeapBlockOk: the block's words against its kernel bounds: start <= cur <=
   lim <= end (lim is the end of the CPU's allowance, at most the block's end),
   cur 16-aligned (the words are unit-writable later: read once). */
uint64_t HeapTakeBlock(uint32_t cpu);
void HeapRetire(uint32_t cpu, uint64_t start, uint64_t cur, uint64_t end, uint64_t need);
uint64_t HeapAllocRun(uint32_t cpu, uint64_t bytes);
bool HeapBlockOk(uint64_t start, uint64_t cur, uint64_t lim, uint64_t end);

/* The counters (HEAP_SELFTEST and the boot line read them). */
struct HeapCounts {
  uint64_t takes, from_reserve, dirty_zeroed, cas_lost, retires, early_retires, runs, no_group;
  uint64_t released, freed, release_refused;  // groups given back to free (Release: rollbacks and HeapReleaseGroup); those by HeapReleaseGroup; its refusals
  // The split (the dirty path): dirty_zeroed = dirty_block (HeapTakeBlock) + dirty_run (HeapAllocRun, per group);
  // cas_lost = take_cas_lost (Take's lost CAS) + run_refused (a run window refused); a run window's rollback, per group.
  uint64_t dirty_block, dirty_run, take_cas_lost, run_refused, rollback_zeroed, rollback_dirty;
};
HeapCounts HeapCountsOf(uint32_t cpu);

uint64_t HeapSBase();
uint64_t HeapSBytes();       // whole slots
uint64_t HeapMappedBytes();  // HeapMappedFor(heap_bytes, cpus)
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

/* The heal's mark mode (KRAKEN_HEAL_MARK, build.sh: GC_MARKER_TEST=2 with COLOURS=1, DOMAINS=0):
   HeapTakeBlock's (is_block) and HeapAllocRun's hook on their return lines, HealMarkTake (trusted)
   recording the CPU's block (HeapTakeBlock's only) and stamping the taken groups young. Defined
   here, in a trusted file, because it expands in trusted code; empty in every other image. */
#if defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK
void HealMarkTake(uint32_t cpu, uint64_t base, uint64_t groups, bool is_block);
#define KRAKEN_HEAL_MARK_TAKE(cpu, base, groups, is_block) HealMarkTake(cpu, base, groups, is_block);
#else
#define KRAKEN_HEAL_MARK_TAKE(cpu, base, groups, is_block)
#endif

/* A retired block's group, or a whole run, by its base, back to free
   (kRegFreeDirty), from any CPU, interrupts masked, cpu == ThisCpuIndex()
   (a PANIC otherwise), for groups the caller knows nothing refers to and
   that are no CPU's block: the groups freed, or 0, refused and counted (not
   a retired block's or a run head's base, or already being released). A
   run's length is the table's (HeapAllocRun's), never the caller's. Not
   zeroed here: a released group stays dirty, its old bytes readable, until
   its next taker zeroes it (HeapTakeBlock, HeapAllocRun), so nothing may
   scan a free-dirty group as objects. Defined at the end of heap_x64.cc.
   Interrupts on is a PANIC too (the counters are this CPU's plain
   increments). A release racing a take on the region table is
   not modelled yet (above), and no self-test row runs one. */
uint64_t HeapReleaseGroup(uint32_t cpu, uint64_t base);

// Test builds only (HEAP_SELFTEST=1; build.sh refuses each knob otherwise):
// heap_x64.cc's test switches, as constants, so each sits on a line of the
// code it changes (no line of heap_x64.cc moves) and every image without
// the knob compiles it away. HEAP_TAKE_WAIT=1: a wait between Take's state
// read and its CAS; HEAP_SAME_HINT=1: every CPU's search starts at group 0
// (both widen Take's race). The HEAP_NEG ones each break one step, for the
// self-test to catch: skip_zero_block, skip_zero_run (a dirty group handed
// out unzeroed by a block, by a run), zero_first_page (only a group's first
// 4 KiB zeroed), dirty_as_zeroed (a dirty group taken straight to
// allocating) and take_store_not_cas (Take's CAS a plain store).
#if defined(KRAKEN_HEAP_TAKE_WAIT)
constexpr bool kHeapTakeWait = true;
#else
constexpr bool kHeapTakeWait = false;
#endif
#if defined(KRAKEN_HEAP_SAME_HINT)
constexpr bool kHeapSameHint = true;
#else
constexpr bool kHeapSameHint = false;
#endif
#if defined(KRAKEN_HEAP_NEG_skip_zero_block)
constexpr bool kHeapNegSkipZeroBlock = true;
#else
constexpr bool kHeapNegSkipZeroBlock = false;
#endif
#if defined(KRAKEN_HEAP_NEG_skip_zero_run)
constexpr bool kHeapNegSkipZeroRun = true;
#else
constexpr bool kHeapNegSkipZeroRun = false;
#endif
#if defined(KRAKEN_HEAP_NEG_zero_first_page)
constexpr bool kHeapNegZeroFirstPage = true;
#else
constexpr bool kHeapNegZeroFirstPage = false;
#endif
#if defined(KRAKEN_HEAP_NEG_dirty_as_zeroed)
constexpr bool kHeapNegDirtyAsZeroed = true;
#else
constexpr bool kHeapNegDirtyAsZeroed = false;
#endif
#if defined(KRAKEN_HEAP_NEG_take_store_not_cas)
constexpr bool kHeapNegTakeStoreNotCas = true;
#else
constexpr bool kHeapNegTakeStoreNotCas = false;
#endif
#if defined(KRAKEN_HEAP_SELFTEST) && KRAKEN_HEAP_SELFTEST
constexpr bool kHeapSelfTestBuild = true;
#else
constexpr bool kHeapSelfTestBuild = false;
#endif
static_assert(kHeapSelfTestBuild || !(kHeapTakeWait || kHeapSameHint || kHeapNegSkipZeroBlock || kHeapNegSkipZeroRun ||
                                      kHeapNegZeroFirstPage || kHeapNegDirtyAsZeroed || kHeapNegTakeStoreNotCas),
              "heap test switches only in HEAP_SELFTEST builds");

#endif  // KRAKEN_EFI_HEAP_X64_H_
