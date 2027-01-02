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
 * - L, the large-object space: reserved here. Without LOS (build.sh) only
 *   its addresses, nothing mapped. With LOS=1 its classes of slots (below,
 *   HeapLosAlloc): a slot's 2 MiB pages are mapped when it is taken and
 *   unmapped when it is released, and the slot and its frames are reused
 *   only after rule L's tag (TlbRetire, TlbAllFlushedSince).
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
 * - nothing else frees an S group (L's slots: below, HeapLosAlloc);
 * - a block or a run's group is free-zeroed when taken: a refill never
 *   zeroes. A released group is free-dirty until a zeroer (one kernel
 *   thread per CPU, zero_x64.cc) takes it (kRegZeroing), zeroes it with
 *   interrupts on and finishes it: as its CPU's reserve when that is empty
 *   (the hand-off to a refill waiting there), else free-zeroed. Each CPU's
 *   share of the free-zeroed groups (HeapZeroStock) is what wakes its zeroer.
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
  kRegZeroing = 3,     // S: held privately while its CPU's zeroer zeroes it (alone, or in a pending run)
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
   WakeupAPs, after MirrorLowerHalf and FrameAllocInit (Handoff):
   refuses a mapped part the free frames cannot cover (a PANIC with the numbers), then reserves S (enough whole
   slots for HeapMappedFor(heap_bytes, cpus): 2 x HEAP_MB and the blocks) and L (the same number of
   slots; with LOS=1 kLosLBytes, its page directories prebuilt and its tables taken from the side-map
   slot kSmLos), takes S's 2 MiB pages from the frame allocator (FrameAllocPermanent,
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
   first; else a free-zeroed group by CAS from the hint), its bytes all
   kRegAllocating; 0 when it found none: counted zero_short if the search
   passed a free-dirty group (the caller waits for cpu's zeroer and calls
   again), else no_group (S has no free group left). Then refills the
   reserve (best effort, free-zeroed only). Never zeroes.
   HeapRetire: closes the block [start, end) whose cursor is cur, for an
   object of `need` bytes that does not fit: its group's bytes become
   kRegAllocated (the tail [cur, end) stays zero). A retire with room for
   `need` is counted (HeapCountsOf: early_retires), never refused.
   HeapAllocRun: an object above kRunThreshold: the base of whole groups
   holding `bytes`, the highest such window in S, or 0 (searched again while
   another CPU's Release overlapped the search, at most 2 + kMaxCpus times:
   heap_x64.cc, gRel.begun and gRel.ended). A window of free-zeroed groups
   first: the run is done (RunHead, then RunTail). Only if there is none, a
   window of free groups of either kind: its dirty groups are held kRegZeroing
   and the run is pending (counted run_pending); the caller must not touch it
   until cpu's zeroer has zeroed them (HeapRunZeroStep) and finished it
   (HeapRunFinish). Never zeroes.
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
  // A search for a free group (HeapTakeBlock) or window (HeapAllocRun) run again because a Release
  // overlapped it; a refusal after the last such search while Releases still overlapped (no_group counts it too).
  uint64_t rescans, rescan_capped;
  // The zeroers: groups HeapTakeBlock's searches looked at (scanned); its refusals that passed a free-dirty
  // group (zero_short, not in no_group); runs returned pending (run_pending). dirty_zeroed/dirty_block/
  // dirty_run above now count cpu's zeroer's finishes (HeapZeroFinish; HeapRunFinish, per group).
  uint64_t scanned, zero_short, run_pending;
};
HeapCounts HeapCountsOf(uint32_t cpu);

/* The zeroer's calls (zero_x64.cc; cpu its own CPU, a PANIC otherwise):
   HeapZeroTake: a free-dirty group, held kRegZeroing, by CAS from cpu's zero
   hint; its index + 1, or 0 if none (interrupts as the caller has them).
   HeapZeroStep: zeroes that held group in 4 KiB steps (interrupts on: the
   zeroer is preemptible throughout); a PANIC unless it is kRegZeroing.
   HeapZeroFinish: interrupts masked: the group to cpu's reserve if that is
   empty (kRegReserved: true, the hand-off), else free-zeroed and cpu's share
   + 1 (false).
   HeapRunZeroStep: zeroes group j of the pending run at base if it is held
   kRegZeroing (true), else nothing (false); interrupts on.
   HeapRunFinish: interrupts masked, after every held group was zeroed: each
   kRegZeroing group -> RunTail, then the head RunHead: the run is done.
   HeapZeroStock: cpu's share of the free-zeroed groups (signed: a CPU may take
   more than its zeroer made). HeapDirtyEpoch: groups made free-dirty so far.
   HeapZeroCountsOf: cpu's zeroer's counts. */
struct ZeroCounts {
  uint64_t takes, scanned, cas_lost, ahead, handed, run_groups, runs_finished;
};
uint64_t HeapZeroTake(uint32_t cpu);
void HeapZeroStep(uint64_t g1);
bool HeapZeroFinish(uint32_t cpu, uint64_t g1);
bool HeapRunZeroStep(uint64_t base, uint64_t j);
void HeapRunFinish(uint32_t cpu, uint64_t base);
int64_t HeapZeroStock(uint32_t cpu);
uint64_t HeapDirtyEpoch();
ZeroCounts HeapZeroCountsOf(uint32_t cpu);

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

#if defined(KRAKEN_LOS) && KRAKEN_LOS
/* The large-object space (LOS=1, build.sh). L is kLosClasses regions of
   kLosRegionBytes each, right after S: region j holds slots of 2^j 2 MiB
   pages (2^(21 + j) bytes, aligned), so an address's class and slot are
   shifts. The budget is n pages (HEAP_MB rounded up to 2 MiB); classes run
   to the first 2^j >= n; each region is the power of two at least 4 x the
   budget and at least 1 GiB, so every class has at least two slots. These
   constexprs are L's geometry: sidemap_x64.h's LosTablePagesFor and
   LosPdBytesFor only size its side-map slot and the bump's share, and
   HeapSetup refuses (a PANIC with both numbers) either sized otherwise.

   A slot's state is one byte (LosSlotState), changed only by CAS on the
   aligned word that holds it (as RegionCas does the region table's):
   Free -> Taking (HeapLosAlloc) -> Live (HeapLosPublish) -> Held
   (HeapLosRelease) -> Retired (its pages unmapped, TlbRetire's tag kept)
   -> Reaping -> Free (HeapLosReap, once TlbAllFlushedSince(tag)). A slot's
   frames stay its own, recorded in a shadow beside the tables (never in the
   frames themselves), from its take until its reap.

   L's frames are a promise made at setup: P = kLosPromise frames (the budget
   in 2 MiB pages), taken for good (FrameAllocPermanent) after S's, zeroed and
   pushed on the ready stack; a promise that does not fit is a PANIC there.
   They never go back to the frame allocator. Each is in exactly one place,
   under gLosFrameLock: ready (zeroed), mapped (popped by a taker, until its
   release unmaps it), held (a retired slot's, until its reap), dirty (reaped,
   not zeroed yet) or zeroing (HeapLosZeroOne's), and ready + mapped + held +
   dirty + zeroing == P. A take pops all its frames or none; a reap pushes its
   slot's frames on the dirty stack and kicks the zeroer, which zeroes them by
   their identity map and pushes them back on the ready stack. Every push
   checks the count first (a PANIC if it would exceed P). */
constexpr unsigned LosLog2Up(uint64_t v) { return v <= 1 ? 0 : 64 - static_cast<unsigned>(__builtin_clzll(v - 1)); }
constexpr uint64_t kLosBudgetBytes = uint64_t{KRAKEN_HEAP_MB} << 20;
constexpr unsigned kLosClasses = LosLog2Up((kLosBudgetBytes + kHeapPageBytes - 1) / kHeapPageBytes) + 1;
constexpr unsigned kLosRegionShift = LosLog2Up(4 * kLosBudgetBytes > kHeapSlotBytes ? 4 * kLosBudgetBytes : kHeapSlotBytes);
constexpr uint64_t kLosRegionBytes = uint64_t{1} << kLosRegionShift;
constexpr uint64_t kLosLBytes = kLosClasses * kLosRegionBytes;
constexpr uint64_t LosClassSlots(unsigned j) { return kLosRegionBytes >> (21 + j); }
constexpr uint64_t LosSlotsBelow(unsigned j) { return j == 0 ? 0 : LosSlotsBelow(j - 1) + LosClassSlots(j - 1); }
constexpr uint64_t kLosSlots = LosSlotsBelow(kLosClasses);
constexpr uint64_t kLosFrames = kLosLBytes / kHeapPageBytes;  // shadow entries: one per 2 MiB page of L
constexpr uint64_t kLosPromise = (kLosBudgetBytes + kHeapPageBytes - 1) / kHeapPageBytes;  // P: L's frames
// The tables: per slot a 32-byte record, a free-stack entry, a retired-queue entry (4 bytes each) and
// a state byte (rounded to whole words); per 2 MiB page of L its frame (8 bytes); the ready and the
// dirty stacks (P entries of 8 bytes each).
constexpr uint64_t kLosTablePages =
    (kLosSlots * (32 + 4 + 4) + kLosFrames * 8 + (kLosSlots + 7) / 8 * 8 + 2 * kLosPromise * 8 + 4095) / 4096;
constexpr uint64_t kLosPdBytes = kLosLBytes / kHeapSlotBytes * 4096;  // PrebuildLowerTables: a directory per 1 GiB
static_assert(kLosRegionBytes >= kHeapSlotBytes && kLosLBytes % kHeapSlotBytes == 0, "L: whole 1 GiB slots");
static_assert(kLosClasses <= 16 && kLosSlots < (uint64_t{1} << 32), "L: HEAP_MB at most 32768 (build.sh)");

enum LosSlotState : uint8_t {
  kLosFree = 0,     // nobody's, nothing mapped (a zeroed table says Free)
  kLosTaking = 1,   // a taker's: its frames popped, being mapped
  kLosLive = 2,     // published: an object, its header at the record's hdr
  kLosHeld = 3,     // being released: unmapping
  kLosRetired = 4,  // unmapped, frames held, waiting for its tag
  kLosReaping = 5,  // its tag passed: frames going back
};

/* A slot's record, one per slot in L's tables (heap_x64.cc); the heal's leaf reads hdr and pages
   (heal_x64.cc, its copy of the table's address from HealLosSetup). */
struct LosRecord {
  uint64_t hdr;    // the object's header address, 0 unless Live
  uint64_t tag;    // TlbRetire's tag, while Retired
  uint64_t bytes;  // charged: pages x 2 MiB
  uint64_t pages;  // the slot's pages taken for it (its shadow entries to give back)
};
static_assert(sizeof(LosRecord) == 32, "the record's size is the table's");

// Why HeapLosAlloc returned 0.
enum LosShort : uint32_t {
  kLosTaken = 0,       // not short: a slot was taken
  kLosShortReady = 1,  // fewer ready frames than its pages (<= P): a zeroer pass, a reap or a release covers it
  kLosShortVa = 2,     // no free slot of its class, after one reap
  kLosTooBig = 3,      // more pages than P (or 0 bytes): never coverable
};
// A short take's counts, each read in the one hold where its pop failed: the class's
// lock for kLosShortVa (retired, reaping, free_top, unused_from, slots), L's frame
// lock for kLosShortReady (ready as the pop saw it, mapped, held, dirty, zeroing).
// The fields of the other kind are 0.
struct LosShortAt {
  uint64_t retired, reaping, free_top, unused_from, slots;
  uint64_t ready, mapped, held, dirty, zeroing;
};

/* Any CPU, after setup, interrupts as the caller has them (each lock masks
   them itself).
   HeapLosAlloc: a zeroed slot of the smallest class holding `bytes`, its
   pages mapped from ready frames popped all at once, its base; the caller
   writes the object's header there and then publishes it (HeapLosPublish).
   0 when no slot of the class is free (after one reap), when fewer frames
   are ready than its pages (the slot stays Free, nothing popped) or when it
   needs more than P; then *why says which (if why is not null), *at holds
   the counts of the failed hold for kLosShortVa and kLosShortReady (if at
   is not null; LosShortAt; untouched otherwise), and
   *tag_wait is HeapLosPendingTag(class) (0: none pending; 0 for kLosTooBig),
   read after that hold: it chooses what to wait for, never whether.
   HeapLosPublish: Taking -> Live, hdr recorded first (a PANIC unless base is
   a Taking slot's).
   HeapLosRelease: HeapLosHold, then (if it won) HeapLosRetire; the bytes.
   HeapLosHold: Live -> Held (else refused and counted: 0), the header
   cleared; the bytes charged at the allocation (pages x 2 MiB). While the
   slot is Held nobody else can take it, so its owner's words (the caller's,
   by the slot) are the winner's alone until HeapLosRetire.
   HeapLosRetire (a PANIC unless the slot is Held): the Held slot's pages
   unmapped (each checked against the shadow, a PANIC otherwise), one
   TlbRetire, Retired with that tag, its frames kept; then HeapLosReap. From
   here the slot may be reaped and taken again by any CPU.
   HeapLosReap: every class's retired slots whose tags have passed
   (TlbAllFlushedSince, after this CPU's own gate), oldest first: frames
   pushed on the dirty stack (the zeroer kicked), the slot Free, then the
   free wake (no lock held).
   HeapLosPendingTag: class j's oldest retired tag, else any class's oldest,
   else 0.
   HeapLosHeaderOf: the recorded header of the Live slot whose mapped pages
   hold a (colour stripped), else 0.
   HeapLosZeroOne: one dirty frame zeroed and pushed ready; false if none
   was dirty. The zeroer's (los_zero_x64.cc), on any CPU.
   HeapLosSetZeroKick: the zeroer's wake, called (no lock held) after every
   push on the dirty stack; set once, before the unit's threads run.
   HeapLosSetFreeWake: L's waiters' wake, called (no lock held, interrupts
   as the reaper has them) after every Reaping -> Free; set once, before the
   unit's threads run. */
uint64_t HeapLosAlloc(uint64_t bytes, uint64_t* tag_wait, LosShort* why = nullptr, LosShortAt* at = nullptr);
void HeapLosPublish(uint64_t base, uint64_t hdr);
uint64_t HeapLosRelease(uint64_t base);
uint64_t HeapLosHold(uint64_t base);
void HeapLosRetire(uint64_t base);
void HeapLosReap();
uint64_t HeapLosPendingTag(uint32_t j);
uint64_t HeapLosHeaderOf(uint64_t a);
bool HeapLosZeroOne();
void HeapLosSetZeroKick(void (*kick)());
void HeapLosSetFreeWake(void (*wake)());

/* The counters (any CPU, locked adds; read with OrdLoad64). frames_held: frames
   of retired slots not yet reaped (HeapLosReadyCounts' held). */
struct HeapLosCounts {
  uint64_t allocs, releases, release_refused, reaps, frames_held, va_short, ready_short, too_big;
};
HeapLosCounts HeapLosCountsOf();
/* The promise's frames by place, read under gLosFrameLock (so they sum to promise),
   with the frames HeapLosZeroOne zeroed so far and the boot zeroing's TSC ticks. */
struct HeapLosFrames {
  uint64_t promise, ready, mapped, held, dirty, zeroing, zeroed, boot_ticks;
};
HeapLosFrames HeapLosReadyCounts();

#if defined(KRAKEN_LOS_SELFTEST) && KRAKEN_LOS_SELFTEST
/* LOS_SELFTEST=1 (los_selftest_x64.cc): HeapLosShortAfter(k): the next
   HeapLosAlloc's ready pop finds at most k frames ready (once), so a take of
   more than k pages is kLosShortReady.
   HeapLosLastTag: the tag of the last retire. HeapLosStateOf: the state of
   the slot whose first byte is base (0xFF if none). HeapLosFrameOf: the
   frame the shadow holds for the 2 MiB page at va in L (0 if none).
   HeapLosReadyAt(i): the i-th frame of the ready stack from the bottom (0 if
   i is not below the ready count), read under gLosFrameLock. */
void HeapLosShortAfter(uint64_t frames);
uint64_t HeapLosLastTag();
uint8_t HeapLosStateOf(uint64_t base);
uint64_t HeapLosFrameOf(uint64_t va);
uint64_t HeapLosReadyAt(uint64_t i);
constexpr bool kLosSelfTestBuild = true;
#else
constexpr bool kLosSelfTestBuild = false;
#endif
// LOS_NEG (with LOS_SELFTEST=1): each breaks one step for the self-test to catch.
// reuse_before_tag: a reap without the tag test; free_at_unmap: a release's frames
// pushed dirty at its unmap; skip_zero: HeapLosZeroOne pushes a frame ready without
// zeroing it; release_twice: Live -> Held a plain store; ready_twice: a reap pushes
// its first frame twice (the push's count check's PANIC).
#if defined(KRAKEN_LOS_NEG_reuse_before_tag)
constexpr bool kHeapNegLosReuseBeforeTag = true;
#else
constexpr bool kHeapNegLosReuseBeforeTag = false;
#endif
#if defined(KRAKEN_LOS_NEG_free_at_unmap)
constexpr bool kHeapNegLosFreeAtUnmap = true;
#else
constexpr bool kHeapNegLosFreeAtUnmap = false;
#endif
#if defined(KRAKEN_LOS_NEG_skip_zero)
constexpr bool kHeapNegLosSkipZero = true;
#else
constexpr bool kHeapNegLosSkipZero = false;
#endif
#if defined(KRAKEN_LOS_NEG_release_twice)
constexpr bool kHeapNegLosReleaseTwice = true;
#else
constexpr bool kHeapNegLosReleaseTwice = false;
#endif
#if defined(KRAKEN_LOS_NEG_ready_twice)
constexpr bool kHeapNegLosReadyTwice = true;
#else
constexpr bool kHeapNegLosReadyTwice = false;
#endif
static_assert(kLosSelfTestBuild || !(kHeapNegLosReuseBeforeTag || kHeapNegLosFreeAtUnmap || kHeapNegLosSkipZero ||
                                     kHeapNegLosReleaseTwice || kHeapNegLosReadyTwice),
              "LOS_NEG only in LOS_SELFTEST builds");
#endif  // KRAKEN_LOS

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

/* The heal's mark mode (KRAKEN_HEAL_MARK, build.sh: the marker, GC_MARKER=1 or GC_MARKER_TEST=2, with COLOURS=1):
   HeapTakeBlock's (is_block) and HeapAllocRun's hook on their return lines, HealMarkTake (trusted)
   recording the CPU's block (HeapTakeBlock's only) and stamping the taken groups young. Defined
   here, in a trusted file, because it expands in trusted code; empty in every other image. */
#if defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK
void HealMarkTake(uint32_t cpu, uint64_t base, uint64_t groups, bool is_block);
#define KRAKEN_HEAL_MARK_TAKE(cpu, base, groups, is_block) HealMarkTake(cpu, base, groups, is_block);
#else
#define KRAKEN_HEAL_MARK_TAKE(cpu, base, groups, is_block)
#endif

#if defined(KRAKEN_LOS) && KRAKEN_LOS
/* L's words for the heal (COLOURS=1: heal_x64 is linked; LOS=1 refuses DOMAINS): LosSetupTables
   hands the heal its own copy of L's base, size, state bytes and records once, before the APs run
   (HealLosSetup stores them and calls nothing; false if already set or an argument is 0, and the
   caller PANICs). Every other image: nothing to hand over. */
#if defined(KRAKEN_COLOURS) && KRAKEN_COLOURS
bool HealLosSetup(uint64_t lbase, uint64_t lbytes, const uint8_t* state, const LosRecord* rec);
#define KRAKEN_HEAL_LOS_SETUP(lbase, lbytes, state, rec) HealLosSetup(lbase, lbytes, state, rec)
#else
#define KRAKEN_HEAL_LOS_SETUP(lbase, lbytes, state, rec) true
#endif
/* The heal's mark mode: HeapLosPublish's hook, on its own line after the slot is Live, stamping
   the slot young for the published set's generation once its TAMS records are armed
   (HealMarkLosPublish, trusted). Empty in every other image. */
#if defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK
void HealMarkLosPublish(uint64_t s);
#define KRAKEN_HEAL_MARK_LOS_PUBLISH(s) HealMarkLosPublish(s)
#else
#define KRAKEN_HEAL_MARK_LOS_PUBLISH(s) ((void)(s))
#endif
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
   increments). A release racing a take on the region table has no formal
   model (above); a search that finds nothing while a release overlaps it
   runs again (heap_x64.cc, gRel.begun and gRel.ended), and the self-test's
   release race row runs one. */
uint64_t HeapReleaseGroup(uint32_t cpu, uint64_t base);

// Test builds only (HEAP_SELFTEST=1; build.sh refuses each knob otherwise):
// heap_x64.cc's test switches, as constants, so every image without the
// knob compiles it away. HEAP_TAKE_WAIT=1: a wait between Take's state
// read and its CAS; HEAP_SAME_HINT=1: every CPU's search starts at group 0
// (both widen Take's race). The HEAP_NEG ones each break one step, for the
// self-test to catch: skip_zero_block, skip_zero_run (a zeroer finishes a
// group, a pending run's group, unzeroed), zero_first_page (only a group's
// first 4 KiB zeroed), dirty_as_zeroed (a block's search takes a dirty group
// as if zeroed) and take_store_not_cas (Take's CAS a plain store). The first
// four are also admitted in ZERO_CHECK=1 images (the zero check's rows).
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
#if defined(KRAKEN_HEAP_NEG_release_count_after_cas)
constexpr bool kHeapNegReleaseCountAfterCas = true;
#else
constexpr bool kHeapNegReleaseCountAfterCas = false;
#endif
// HEAP_RACE=1 (the release race row, heap_selftest_x64.cc RaceRow): Take, in
// a block's search for a zero group, after a group it reads held (site 0), and
// HeapAllocRun after a window it refuses (site 1) call the row's hook, which
// takes the one free group and has another CPU release a group the search has
// passed. HEAP_NEG=release_count_after_cas (with it): Release counts itself
// only after its first byte is free, and waits there (HeapRaceReleaseWait)
// until the search it races has returned. Both are defined only in the row's
// image; the calls compile away in every other image.
#if defined(KRAKEN_HEAP_RACE)
constexpr bool kHeapRace = true;
#else
constexpr bool kHeapRace = false;
#endif
void HeapRaceHook(int site);
void HeapRaceReleaseWait();
#if defined(KRAKEN_HEAP_SELFTEST) && KRAKEN_HEAP_SELFTEST
constexpr bool kHeapSelfTestBuild = true;
#else
constexpr bool kHeapSelfTestBuild = false;
#endif
#if defined(KRAKEN_ZERO_CHECK) && KRAKEN_ZERO_CHECK
constexpr bool kZeroCheckBuild = true;
#else
constexpr bool kZeroCheckBuild = false;
#endif
static_assert(kHeapSelfTestBuild || !(kHeapTakeWait || kHeapSameHint || kHeapNegTakeStoreNotCas ||
                                      kHeapNegReleaseCountAfterCas || kHeapRace),
              "heap test switches only in HEAP_SELFTEST builds");
static_assert(kHeapSelfTestBuild || kZeroCheckBuild ||
                  !(kHeapNegSkipZeroBlock || kHeapNegSkipZeroRun || kHeapNegZeroFirstPage || kHeapNegDirtyAsZeroed),
              "the zero NEGs only in HEAP_SELFTEST or ZERO_CHECK builds");

#endif  // KRAKEN_EFI_HEAP_X64_H_
