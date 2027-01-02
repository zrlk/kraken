/*
 * Kraken EFI stub, x86-64: HEAP_SELFTEST=1 (build.sh), the heap's self-test
 * (heap_x64.h), for qemu_smoke.py --heap-test.
 * A test build only; not trusted.
 *
 * - Entries: before S is mapped, S's PDPT entries (all of S's slots) must be 0
 *   (so Map2MPage never meets a 1 GiB leaf there); then
 *   a hash H of S's PD leaves (the 2 MiB entries of the mapped part, and the
 *   zero entries after them in S's last slot), S's PDPT entries and the PML4
 *   entry of S's slot in all 8 colour copies, taken at setup, again after
 *   WakeupAPs and again at the unit's end: all three equal (the accessed and
 *   dirty bits, which the processor sets, masked).
 * - Region row (at the unit's end, after it allocated): every space
 *   classified (each whole group of S's mapped part in one state of the group
 *   protocol: free, reserved, allocating, allocated, or a run's head and
 *   tails; the unmapped tail unmapped, L unbound, outside both unmapped); at
 *   most one allocating and one reserved group per CPU; IsHeap true exactly on
 *   blocks and runs; a coloured address classified as its uncoloured one; L
 *   and S each whole slots, S's mapped part HeapMappedFor(HEAP_MB, cpus); the
 *   next bump address past L; no block retired with room for its object
 *   (HeapCountsOf, early_retires 0), and the counters printed.
 * - Stress (every CPU): each other CPU, on a test thread (TestThreadOn)
 *   right after the join, and then the boot CPU at the unit's end, makes
 *   kStressObjs objects as SccRtAlloc places them (its block's bump; a new
 *   block, HeapCpuNewBlock, when the block cannot hold one; every 64th a
 *   run, HeapAllocRun, unless S is small for the CPU count), checks each is
 *   zero and stamps it with its CPU and number. At the end every stamp must
 *   be intact (no two objects overlap, none outside a block or run), and
 *   each CPU's block is one group of its own, allocating, with its
 *   AllocBlock inside its kernel bounds.
 * - Refusal row: HeapMapArgsOk refuses a misaligned VA, a misaligned PA, a VA
 *   below S, and a VA past the mapped part, before any Map2MPage call.
 * - HEAP_RUN_STORM=1: the storm's objects are also, every 8th, a run of two
 *   or three groups, so run claims meet held groups and roll back (Release);
 *   the budget line's "released" (groups given back to free, the whole
 *   unit) must then be at least 4 (qemu_smoke
 *   --heap-run-storm). HEAP_NEG=release_head_first (with it, BLOCK_KB > 256):
 *   the rollback frees the first byte before the tail; the storm must PANIC.
 *   HEAP_RELEASE_WAIT=1: the same wait in the fixed order; the storm passes.
 * - HEAP_MAXRUN=1 (instead of the stress and the storm): every CPU makes one
 *   16-byte object; then, at the unit's end, the placement row: each CPU's
 *   block and reserve at groups 2c and 2c + 1 (the packed hints), the free
 *   groups one stretch of gGroups - 2 cpus from group 2 cpus, a run of the
 *   budget's whole room (HEAP_MB less what the CPUs hold) placed at S's high
 *   end, and one more group's run then refused by the budget, not by S
 *   (qemu_smoke --heap-maxrun). HEAP_MAXRUN=2, the fill: the same block and
 *   stretch checks, then runs of kRunThreshold + 16 bytes (a whole group
 *   each) until one is refused, by the budget, not by S, with less than one
 *   run's room left (qemu_smoke --heap-fill).
 * - HEAP_RELEASE_SELFTEST=1 (instead of the stress and the storm; ReleaseRow
 *   at the end): the known-dead release rows. kRelCycles (8) cycles; in each, the
 *   APs (the boot CPU alone at smp 1) make objects of 16 B .. 4 KiB and, every
 *   32nd, a run of one or two groups, until the budget refuses (or S has no
 *   group). Nothing is published (each object's first word is checked zero and
 *   stamped; its address is not kept), so every block retired in the fill and
 *   every run is dead by construction; a block open when the first fill
 *   started holds older objects and is never listed. Then the boot CPU gives
 *   each listed group back by HeapReclaimGroup (runtime_x64.h: release, then
 *   the credit to the owner's word, another CPU's at smp > 1). Rows: every
 *   reclaim frees exactly the listed groups, each region then free-dirty; each
 *   credit is the group's charge (a run: its bytes; a block: more than a group
 *   less 4 KiB); each CPU's word drops by exactly what was credited to it, and
 *   the sum likewise; refused: the boot CPU's open block, a group already
 *   released, a misaligned base and one below S, each counted; every fill after
 *   the first makes at least half of the first's bytes (no credit: ~0); a
 *   later fill takes released (dirty) groups and every object it makes reads
 *   zero; no list overflow. Also the largest free window before and after, and
 *   after the cycles a run of the budget's whole room (HEAP_MB less what the
 *   CPUs hold) must still be placed (the free groups' holes never bound the
 *   largest object below the budget at 2 x HEAP_MB of S), then reclaimed.
 *   HEAP_NEG=credit_twice: one group credited a second time: the PANIC.
 *   HEAP_DIRTY_CHECK=1 (with it): every object a fill makes is checked zero
 *   in every word (a run: all of its groups) and then written whole with a
 *   pattern of its cycle, so a group reused without a full zeroing shows
 *   nonzero words; the heap's dirty-path counters are printed, their sums
 *   checked (dirty_zeroed = dirty_block + dirty_run, cas_lost = take_cas_lost
 *   + run_refused), both dirty paths must have run, and the cycle at which
 *   the zeroed groups first ran out is reported (qemu_smoke --heap-dirty-check).
 *   Its NEGs (heap_x64.h): skip_zero_block, skip_zero_run, zero_first_page,
 *   dirty_as_zeroed must each fail that whole-object check.
 * - HEAP_TAKE_WAIT=1 [HEAP_SAME_HINT=1]: also Take's CAS lost at least
 *   once; HEAP_NEG=take_store_not_cas (with both) must break the stress.
 * - HEAP_NEG=cpu_oob / cpu_other: after the wakeup, a block call naming
 *   another CPU: the PANIC.
 * - HEAP_NEG=heap_remap: after the setup hash, remap S's first 2 MiB page to
 *   another frame (a second Map2MPage site, as an errant writer would be):
 *   the entries check must FAIL (and the writer-site gate must refuse the tree).
 */
#include "heap_x64.h"

#include "debug.h"
#include "ord_x64.h"      // OrdLoad64, OrdStore64
#include "heap_budget_x64.h"  // HeapBudgetSum, HeapBudgetCountsOf
#include "runtime_x64.h"  // HeapCpuNewBlock, HeapCpuRun
#include "thread_x64.h"   // TestThreadOn
#include "windows_x64.h"  // kColourShift
#include "x64.h"          // readcr3, kMaxCpus, Cpu, AllocBlock
#include "x64_mmu.h"      // pt4e, pt3e, pt2e, GetRootPageTable, AllocateVirtualAddress
#include "zero_x64.h"  // ZeroNewBlock, ZeroRun: the refills with the zero wait
#if defined(KRAKEN_HEAP_NEG_heap_remap)
#include "x64_mmu.h"  // Map2MPage, AllocatePages (the errant remap)
#endif

extern uint32_t gCpuCount;  // stub_x64.cc
extern Cpu gCpus[kMaxCpus];  // stub_x64.cc

namespace {

uint64_t gPdptNonZeroBefore = ~uint64_t{0};
uint64_t gHashSetup = 0, gHashWake = 0;
bool gWakeTaken = false;

// The accessed (5) and dirty (6) bits are the processor's to set on any use
// (SDM 4.8); a remap changes the address or the flags, never only these.
constexpr uint64_t kHwBits = (uint64_t{1} << 5) | (uint64_t{1} << 6);
constexpr uint64_t kFnvOffset = 0xcbf29ce484222325ULL, kFnvPrime = 0x100000001b3ULL;
uint64_t Mix(uint64_t h, uint64_t v) {
  v &= ~kHwBits;
  for (int i = 0; i < 8; ++i) h = (h ^ ((v >> (8 * i)) & 0xff)) * kFnvPrime;
  return h;
}

// The tables walked from CR3 through the identity map (InitMMU), without
// allocating anything.
pt3e* PdptOf(uint64_t va) {
  pt4e* pt4 = GetRootPageTable();
  uint64_t e = pt4[(va >> 39) & 0x1ff].raw;
  return (e & 1) ? reinterpret_cast<pt3e*>(pt4[(va >> 39) & 0x1ff].ptr_shr_12 << 12) : nullptr;
}

uint64_t HashS() {
  uint64_t h = kFnvOffset;
  const uint64_t base = HeapSBase(), bytes = HeapSBytes();
  pt4e* pt4 = GetRootPageTable();
  for (uint64_t c = 0; c < kColours; ++c) h = Mix(h, pt4[((base >> 39) & 0x1f) + 32 * c].raw);
  pt3e* pt3 = PdptOf(base);
  if (pt3 == nullptr) return Mix(h, 0xdead);
  for (uint64_t va = base; va < base + bytes; va += kHeapSlotBytes) {
    uint64_t e3 = pt3[(va >> 30) & 0x1ff].raw;
    h = Mix(h, e3);
    if ((e3 & 1) == 0 || (e3 & (1ULL << 7)) != 0) continue;
    const uint64_t* pd = reinterpret_cast<const uint64_t*>(pt3[(va >> 30) & 0x1ff].ptr_shr_12 << 12);
    for (uint64_t i = 0; i < 512; ++i) h = Mix(h, pd[i]);
  }
  return h;
}

void Line(const char* what, bool ok) {
  DisplayString("heap test: ");
  DisplayString(what);
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
}

// Every CPU's searches run again because a release overlapped them, and the refusals after the last (a report).
void RescanLine() {
  uint64_t rescans = 0, capped = 0;
  for (uint32_t c = 0; c < gCpuCount; ++c) {
    rescans += HeapCountsOf(c).rescans;
    capped += HeapCountsOf(c).rescan_capped;
  }
  DisplayString("heap test: searches run again ");
  DisplayUint64(rescans);
  DisplayString(", refused after the last ");
  DisplayUint64(capped);
  DisplayString("\n");
}


// The allocation stress: per CPU, the objects it made (address, bytes).
constexpr uint64_t kStressObjs = 192;
struct alignas(64) Stress {
  uint64_t addr[kStressObjs], bytes[kStressObjs];
  uint64_t made, nonzero, refused, done;
};
Stress gStress[kMaxCpus];

// The budget storm (HeapSelfTestEnd): per CPU, the bytes and objects it made.
struct alignas(64) Storm {
  uint64_t bytes, objs, done;
};
Storm gStorm[kMaxCpus];
uint64_t gStormCap = 0;  // each CPU's runaway bound (S is only so big)
uint64_t gStormGo = 0;   // set by the boot CPU at the unit's end: the APs storm
uint64_t Make(uint64_t b);  // below
void ReleaseJob();  // HEAP_RELEASE_SELFTEST, at the end
void ReleaseRow();
void RaceJob();  // HEAP_RACE, at the end
void RaceRow();

// Objects of 16 B .. 4 KiB until the heap abort (or no group, or the bound).
void StormJob() {
  const uint32_t cpu = ThisCpuIndex();
  Storm& st = gStorm[cpu];
  for (uint64_t x = 0x2545F4914F6CDD1DULL * (cpu + 1);;) {
    x = x * 6364136223846793005ULL + 1442695040888963407ULL;
    uint64_t b = 16 * (1 + ((x >> 33) % 256));
#if defined(KRAKEN_HEAP_RUN_STORM)
    if ((x >> 20) % 8 == 7) b = kBlockBytes + 16 * (1 + ((x >> 40) % (kBlockBytes / 8)));  // two or three groups
#endif
    if (Make(b) == 0) break;
    st.bytes += b;
    ++st.objs;
    if (st.bytes > gStormCap) break;
  }
  OrdStore64(&st.done, 1);
}

// A run for a caller masked throughout (the boot CPU's exit path, the release race's masked jobs), which cannot
// wait for a zeroer: a run returned pending has its held groups zeroed and finished here (test code; no product
// path).
uint64_t RowRun(uint64_t need) {
  const uint64_t fl = IrqSaveCli();
  const uint64_t run = HeapCpuRun(need);
  if (run != 0 && HeapRegionState(run) != kRegRunHead) {
    for (uint64_t j = 0; j < (need + kBlockBytes - 1) / kBlockBytes; ++j) HeapRunZeroStep(run, j);
    ZeroRunFinishedHere(run);
    HeapRunFinish(ThisCpuIndex(), run);
  }
  if (run == 0) (void)ZeroPlaceShort();  // a short refusal: this caller cannot wait, so it is refused here
  IrqRestore(fl);
  return run;
}

// A run for a fill: with the zero wait when interrupts are on, else as RowRun.
uint64_t FillRun(uint64_t need) { return (readrflags() & kRflagsIf) != 0 ? ZeroRun(need) : RowRun(need); }

#if defined(KRAKEN_HEAP_RUN_STORM) && (defined(KRAKEN_HEAP_RELEASE_WAIT) || defined(KRAKEN_HEAP_NEG_release_head_first))
// The release race (the run storm's images whose Release waits between its two
// steps; smp >= 2), before the storm: the boot CPU takes a one-group run (at
// S's high end) and gives it back by HeapReclaimGroup, kReleaseRaceRounds times,
// while CPU 1 takes and gives back one-group runs without pause, so that its
// claim, which scans from the high end too, meets the boot CPU's group while
// that group is between Release's two steps. Release's order survives it
// (HEAP_RELEASE_WAIT=1); the old order (HEAP_NEG=release_head_first) frees the
// first byte over a held tail, and a claim's SetTail PANICs. The groups given
// back are free-dirty and both CPUs are masked (no zeroer runs), so CPU 1
// claims as a zeroer claims too: before each run, one free-dirty group taken
// (HeapZeroTake, a CAS on its first byte, then its tail, as a run's claim),
// zeroed and finished; a run returned pending is finished by its taker.
constexpr uint32_t kReleaseRaceRounds = 64;
uint64_t gRelRaceGo = 0, gRelRaceStop = 0, gRelRaceBase = 0, gRelRaceRuns = 0, gRelRaceTook = 0, gRelRaceZero = 0;

// A one-group run (Make would bump-place it in an open block with room).
uint64_t ReleaseRaceRun() { return RowRun(kRunThreshold + 16); }

// CPU 1, after its stress: dirty groups zeroed and runs taken and given back until the boot CPU's rounds end.
void ReleaseRaceClaimer() {
  while (OrdLoad64(&gRelRaceGo) == 0) cpu_relax();
  while (OrdLoad64(&gRelRaceStop) == 0) {
    if (const uint64_t g = HeapZeroTake(1); g != 0) {
      HeapZeroStep(g);
      const uint64_t fl = IrqSaveCli();
      HeapZeroFinish(1, g);
      IrqRestore(fl);
      OrdStore64(&gRelRaceZero, gRelRaceZero + 1);
    }
    const uint64_t a = ReleaseRaceRun();
    if (a == 0) continue;
    if (a == OrdLoad64(&gRelRaceBase)) OrdStore64(&gRelRaceTook, gRelRaceTook + 1);
    OrdStore64(&gRelRaceRuns, gRelRaceRuns + 1);
    HeapReclaimGroup(a);
  }
}

// The boot CPU's rounds, then the line: rounds, CPU 1's runs, and how many of
// them were the group the boot CPU had just given back.
void ReleaseRaceRow() {
  uint32_t rounds = 0;
  if (gCpuCount >= 2) {
    OrdStore64(&gRelRaceGo, 1);
    for (; rounds < kReleaseRaceRounds; ++rounds) {
      const uint64_t a = ReleaseRaceRun();
      if (a == 0) break;
      OrdStore64(&gRelRaceBase, a);
      // CPU 1 claiming around it: two of its runs begun since this one (bounded).
      const uint64_t r0 = OrdLoad64(&gRelRaceRuns);
      for (uint64_t spin = 0; OrdLoad64(&gRelRaceRuns) < r0 + 2 && spin < (uint64_t{1} << 32); ++spin) cpu_relax();
      HeapReclaimGroup(a);
    }
    OrdStore64(&gRelRaceStop, 1);
  }
  DisplayString("heap test: release race rounds ");
  DisplayUint64(rounds);
  DisplayString(" of ");
  DisplayUint64(gCpuCount >= 2 ? kReleaseRaceRounds : 0);
  DisplayString(", CPU 1's runs ");
  DisplayUint64(OrdLoad64(&gRelRaceRuns));
  DisplayString(", of them the group just given back ");
  DisplayUint64(OrdLoad64(&gRelRaceTook));
  DisplayString(", zero takes ");
  DisplayUint64(OrdLoad64(&gRelRaceZero));
  DisplayString("\n");
}
#endif

uint64_t Stamp(uint32_t cpu, uint64_t i, uint64_t w) {
  return uint64_t{0xC0DE} << 48 | uint64_t{cpu} << 32 | i << 16 | (w & 0xFFFF);
}

// One object of b bytes (a multiple of 16), placed as SccRtAlloc places it,
// interrupts masked from the place to the bump (the callers are kernel-code
// threads, preemptible anywhere: the give-back at a switch must not meet a
// bump in flight, heap_budget_x64.h). The refill runs outside that mask, so
// a caller with interrupts on waits there for its zeroer (zero_x64.h); a
// switch after it gives the new allowance back, and the place is tried again.
uint64_t Make(uint64_t b) {
  AllocBlock* blk = reinterpret_cast<AllocBlock*>(readgsqword(offsetof(Cpu, alloc_block)));
  for (;;) {
    const uint64_t fl = IrqSaveCli();
    if (b <= AllocLimHeap(blk) - OrdLoad64(&blk->cur)) {
      const uint64_t a = OrdLoad64(&blk->cur);
      OrdStore64(&blk->cur, a + b);
      IrqRestore(fl);
      return a;
    }
    IrqRestore(fl);
    if (b > kRunThreshold) return FillRun(b);
    if (!ZeroNewBlock(b)) return 0;
  }
}

void StressJob() {
  const uint32_t cpu = ThisCpuIndex();
  Stress& st = gStress[cpu];
#if defined(KRAKEN_HEAP_RELEASE)
  (void)st;
  ReleaseJob();
  return;
#endif
#if defined(KRAKEN_HEAP_RACE)
  (void)st;
  RaceJob();
  return;
#endif
#if defined(KRAKEN_HEAP_MAXRUN)
  st.made = Make(16) != 0 ? 1 : 0;  // HEAP_MAXRUN: one object, the CPU's first block
  OrdStore64(&st.done, 1);
  return;
#endif
  // The stress takes at most about a quarter of HEAP_MB in all, so that the
  // unit still runs after it: objects up to 16 KiB, smaller with many CPUs,
  // and runs (each a whole group) only while every CPU's share holds 16 groups.
  const uint64_t share = (uint64_t{KRAKEN_HEAP_MB} << 20) / gCpuCount;
  const bool runs = share >= 16 * kBlockBytes;
  uint64_t cells = share / (4 * kStressObjs) / 16;  // mean object about half the largest
  cells = cells < 1 ? 1 : cells > 1024 ? 1024 : cells;
  uint64_t x = 0x9E3779B97F4A7C15ULL * (cpu + 1);
  for (uint64_t i = 0; i < kStressObjs; ++i) {
    x = x * 6364136223846793005ULL + 1442695040888963407ULL;
    uint64_t b = 16 * (1 + ((x >> 33) % cells));  // 16 B .. 16 KiB
    if (runs && i % 64 == 63) b = kRunThreshold + 16 * (1 + ((x >> 40) % 64));  // just above B/2: one group
    const uint64_t a = Make(b);
    if (a == 0) {
      ++st.refused;
      break;
    }
    uint64_t* w = reinterpret_cast<uint64_t*>(a);
    for (uint64_t j = 0; j < b / 8; ++j) {
      if (w[j] != 0) ++st.nonzero;
      w[j] = Stamp(cpu, i, j);
    }
    st.addr[i] = a;
    st.bytes[i] = b;
    st.made = i + 1;
  }
  OrdStore64(&st.done, 1);
  if (cpu == 0) return;
  // An AP's stress thread then waits (masked, as the stress ran) for the
  // boot CPU's storm at the unit's end (HeapSelfTestEnd), and storms with it:
  // a test thread asked for at the end is never started (the boot CPU ends
  // the unit masked).
#if defined(KRAKEN_HEAP_RUN_STORM) && (defined(KRAKEN_HEAP_RELEASE_WAIT) || defined(KRAKEN_HEAP_NEG_release_head_first))
  if (cpu == 1) ReleaseRaceClaimer();
#endif
  while (OrdLoad64(&gStormGo) == 0) cpu_relax();
  StormJob();
}

// Every other CPU's stress done (bounded: the jobs ran right after the join).
bool StressDone() {
  for (uint64_t spin = 0; spin < (uint64_t{1} << 32); ++spin) {
    bool all = true;
    for (uint32_t c = 1; c < gCpuCount; ++c) all = all && OrdLoad64(&gStress[c].done) == 1;
    if (all) return true;
    cpu_relax();
  }
  return false;
}

}  // namespace

void HeapSelfTestPreMap(uint64_t s_base, uint64_t s_bytes) {
  gPdptNonZeroBefore = 0;
  pt3e* pt3 = PdptOf(s_base);
  if (pt3 == nullptr) return;  // no PDPT yet: every entry is (implicitly) 0
  for (uint64_t va = s_base; va < s_base + s_bytes; va += kHeapSlotBytes) {
    if (pt3[(va >> 30) & 0x1ff].raw != 0) ++gPdptNonZeroBefore;
  }
}

void HeapSelfTestSetupDone() {
  gHashSetup = HashS();
#if defined(KRAKEN_HEAP_NEG_heap_remap)
  // The errant writer: S's first page to a fresh frame, after the hash.
  uint64_t pa = (AllocatePages(1023) + (kHeapPageBytes - 1)) & ~(kHeapPageBytes - 1);
  Map2MPage(HeapSBase(), pa, PageType::kWriteBack, /*remap_ok=*/true);
#endif
}

void HeapSelfTestJobs() {
  for (uint32_t c = 1; c < gCpuCount; ++c) TestThreadOn(c, &StressJob);
}

void HeapSelfTestAfterWakeup() {
  gHashWake = HashS();
  gWakeTaken = true;
#if defined(KRAKEN_HEAP_NEG_cpu_oob) || defined(KRAKEN_HEAP_NEG_cpu_other)
  // HEAP_NEG=cpu_oob / cpu_other: a block call naming CPU kMaxCpus (outside
  // gPer) / the next CPU (smp >= 2); HeapTakeBlock must PANIC first.
  DisplayString("heap test: a block call naming another CPU\n");
#if defined(KRAKEN_HEAP_NEG_cpu_oob)
  (void)HeapTakeBlock(kMaxCpus);
#else
  (void)HeapTakeBlock((ThisCpuIndex() + 1) % gCpuCount);
#endif
  DisplayString("heap test: the block call returned (no PANIC)\n");
#endif
}

#if defined(KRAKEN_HEAP_MAXRUN)
// The placement rows' first figures: S's groups, the CPUs, the free
// stretch and the budget's room.
void ShowStretch(const char* row, uint64_t groups, uint64_t cpus, uint64_t nfree, uint64_t lo, uint64_t hi,
                 uint64_t held, uint64_t room) {
  DisplayString("heap test: ");
  DisplayString(row);
  DisplayString(" groups ");
  DisplayUint64(groups);
  DisplayString(", cpus ");
  DisplayUint64(cpus);
  DisplayString(", free ");
  DisplayUint64(nfree);
  DisplayString(" from ");
  DisplayUint64(lo);
  DisplayString(" to ");
  DisplayUint64(hi);
  DisplayString(", budget held ");
  DisplayUint64(held);
  DisplayString(", room ");
  DisplayUint64(room);
}

// HEAP_MAXRUN=1: the placement row; 2: the fill row (the header comment above).
void MaxRunRow() {
  const bool first = Make(16) != 0;  // the boot CPU's own first object
  const bool done = StressDone();
  const uint64_t s = HeapSBase(), groups = HeapMappedBytes() / kBlockBytes, cpus = gCpuCount;
  bool packed = first && done;
  for (uint32_t c = 0; c < gCpuCount; ++c) {
    const uint64_t bs = reinterpret_cast<uint64_t>(gCpus[c].block_start);
    packed = packed && gStress[c].made == (c == 0 ? 0 : 1) && bs == s + 2 * uint64_t{c} * kBlockBytes &&
             HeapRegionState(bs) == kRegAllocating && HeapRegionState(bs + kBlockBytes) == kRegReserved;
  }
  uint64_t nfree = 0, lo = groups, hi = 0;
  for (uint64_t g = 0; g < groups; ++g) {
    const HeapRegion st = HeapRegionState(s + g * kBlockBytes);
    if (st == kRegFreeZeroed || st == kRegFreeDirty) {
      ++nfree;
      lo = g < lo ? g : lo;
      hi = g + 1;
    }
  }
  const uint64_t used = uint64_t{KRAKEN_HEAP_MB} << 20, held = HeapBudgetSum();
  const uint64_t room = used > held ? used - held : 0;
  const uint64_t ng0 = HeapCountsOf(0).no_group, rf0 = HeapBudgetCountsOf(0).refusals;
#if KRAKEN_HEAP_MAXRUN == 2
  const uint64_t need = kRunThreshold + 16;
  uint64_t n = 0;
  while (ZeroRun(need) != 0) ++n;
  const uint64_t sum_after = HeapBudgetSum();
  const uint64_t ng1 = HeapCountsOf(0).no_group, rf1 = HeapBudgetCountsOf(0).refusals;
  ShowStretch("fill", groups, cpus, nfree, lo, hi, held, room);
  DisplayString(", runs ");
  DisplayUint64(n);
  DisplayString(", charged after ");
  DisplayUint64(sum_after);
  DisplayString(", no group ");
  DisplayUint64(ng1 - ng0);
  DisplayString(", refusals ");
  DisplayUint64(rf1 - rf0);
  DisplayString("\n");
#else
  const uint64_t run = ZeroRun(room);
  const uint64_t run_groups = (room + kBlockBytes - 1) / kBlockBytes;
  const uint64_t sum_after = HeapBudgetSum();
  const uint64_t more = ZeroRun(kRunThreshold + 16);
  const uint64_t ng1 = HeapCountsOf(0).no_group, rf1 = HeapBudgetCountsOf(0).refusals;
  ShowStretch("maxrun", groups, cpus, nfree, lo, hi, held, room);
  DisplayString(", run at ");
  DisplayUint64(run == 0 ? 0 : (run - s) / kBlockBytes);
  DisplayString(" of ");
  DisplayUint64(run_groups);
  DisplayString(", charged after ");
  DisplayUint64(sum_after);
  DisplayString("; one more: ");
  DisplayUint64(more);
  DisplayString(", no group ");
  DisplayUint64(ng1 - ng0);
  DisplayString(", refusals ");
  DisplayUint64(rf1 - rf0);
  DisplayString("\n");
#endif
  Line("each CPU's first block and reserve at groups 2c and 2c + 1", packed);
  Line("the free groups one stretch of all but 2 per CPU, above the blocks",
       nfree == groups - 2 * cpus && lo == 2 * cpus && hi == groups);
#if KRAKEN_HEAP_MAXRUN == 2
  Line("runs of a group each until the budget refuses one, not S, less than one run's room left",
       n != 0 && rf1 - rf0 == 1 && ng1 - ng0 == 0 && sum_after <= used && sum_after + need > used);
#else
  Line("a run of the budget's whole room placed at S's high end",
       run != 0 && run == s + (groups - run_groups) * kBlockBytes && sum_after == used);
  Line("one more group's run then refused by the budget, not by S", more == 0 && rf1 - rf0 == 1 && ng1 - ng0 == 0);
#endif
  RescanLine();
}
#endif

void HeapSelfTestEnd() {
#if defined(KRAKEN_HEAP_MAXRUN)
  MaxRunRow();
  return;
#endif
#if defined(KRAKEN_HEAP_RELEASE)
  ReleaseRow();
  return;
#endif
#if defined(KRAKEN_HEAP_RACE)
  RaceRow();
  return;
#endif
  const uint64_t hash_end = HashS();
  const uint64_t s = HeapSBase(), sb = HeapSBytes(), m = HeapMappedBytes(), l = HeapLBase(), lb = HeapLBytes();
  const uint64_t used = uint64_t{KRAKEN_HEAP_MB} << 20;
  DisplayString("heap test: S ");
  DisplayUint64(s);
  DisplayString(" + ");
  DisplayUint64(sb);
  DisplayString(", mapped ");
  DisplayUint64(m);
  DisplayString(", L ");
  DisplayUint64(l);
  DisplayString(" + ");
  DisplayUint64(lb);
  DisplayString(", hashes ");
  DisplayUint64(gHashSetup);
  DisplayString(" ");
  DisplayUint64(gHashWake);
  DisplayString(" ");
  DisplayUint64(hash_end);
  DisplayString("\n");
  Line("S's PDPT entries 0 before setup", gPdptNonZeroBefore == 0);
  Line("no page refused at setup", HeapMapRefused() == 0);
  Line("S's entries unchanged after WakeupAPs", gWakeTaken && gHashWake == gHashSetup);
  Line("S's entries unchanged at the unit's end", hash_end == gHashSetup);
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  const uint64_t l_bytes = kLosLBytes;  // L's classes (heap_x64.h)
#else
  const uint64_t l_bytes = sb;  // L: as many slots as S
#endif
  Line("S and L whole 1 GiB slots, adjacent",
       s % kHeapSlotBytes == 0 && sb % kHeapSlotBytes == 0 && lb == l_bytes && l == s + sb && m <= sb &&
           m == HeapMappedFor(used, gCpuCount) && m % kBlockBytes == 0);
  Line("the next bump address past L", AllocateVirtualAddress(0) >= l + lb);
  // The other CPUs' stress first (done after the join): the census below reads
  // each group's state and then IsHeap on it, so no other CPU may still take
  // or give back groups (an AP's run claim rolling back between the two reads
  // was a false "IsHeap" FAIL under HEAP_RELEASE_WAIT). The APs then wait for
  // the storm (gStormGo), claiming nothing.
  const bool done = StressDone();
  // Each whole group: all its regions in one state (a run: its head group's
  // first region RunHead, every other region of the run RunTail).
  bool groups = true, isheap = true;
  uint64_t allocating = 0, reserved = 0, runs = 0, freed = 0;
  for (uint64_t g = s; g < s + m; g += kBlockBytes) {
    const HeapRegion first = HeapRegionState(g);
    for (uint64_t r = g + kRegionBytes; r < g + kBlockBytes; r += kRegionBytes) {
      const HeapRegion st = HeapRegionState(r);
      groups = groups && (st == first || (first == kRegRunHead && st == kRegRunTail));
    }
    switch (first) {
      case kRegFreeZeroed: case kRegFreeDirty: ++freed; break;
      case kRegReserved: ++reserved; break;
      case kRegAllocating: ++allocating; break;
      case kRegAllocated: case kRegRunTail: break;
      case kRegRunHead: ++runs; break;
      default: groups = false; break;
    }
    const bool heap = first == kRegAllocating || first == kRegAllocated || first == kRegRunHead || first == kRegRunTail;
    isheap = isheap && IsHeap(g) == heap && IsHeap(g + kBlockBytes - 1) == (heap && HeapRegionState(g + kBlockBytes - 1) != kRegFreeZeroed);
  }
  bool cls = groups && allocating <= gCpuCount && reserved <= gCpuCount &&
             HeapRegionState(s + m) == kRegUnmapped && HeapRegionState(s + sb - 1) == kRegUnmapped &&
             HeapRegionState(l) == kRegLosUnbound && HeapRegionState(l + lb - 1) == kRegLosUnbound &&
             HeapRegionState(s - 1) == kRegUnmapped && HeapRegionState(l + lb) == kRegUnmapped;
  // A census taken without the join (StressDone timed out) may have raced the
  // APs: its two lines fail then, not only the stress line.
  cls = cls && done;
  isheap = isheap && done;
  // The stress: the other CPUs' (waited for above), then this CPU's, now.
  StressJob();
  uint64_t made = 0, nonzero = 0, refused = 0, broken = 0;
  for (uint32_t c = 0; c < gCpuCount; ++c) {
    const Stress& st = gStress[c];
    made += st.made;
    nonzero += st.nonzero;
    refused += st.refused;
    for (uint64_t i = 0; i < st.made; ++i) {
      const uint64_t* w = reinterpret_cast<const uint64_t*>(st.addr[i]);
      for (uint64_t j = 0; j < st.bytes[i] / 8; ++j) broken += w[j] != Stamp(c, i, j);
      broken += !IsHeap(st.addr[i]) || !IsHeap(st.addr[i] + st.bytes[i] - 1);
    }
  }
  bool blocks = true;
  for (uint32_t c = 0; c < gCpuCount; ++c) {
    const uint64_t bs = reinterpret_cast<uint64_t>(gCpus[c].block_start), be = reinterpret_cast<uint64_t>(gCpus[c].block_end);
    const AllocBlock* ab = gCpus[c].alloc_block;
    if (bs == 0) {
      blocks = blocks && be == 0 && ab->cur == 0 && ab->lim == 0;
      continue;
    }
    blocks = blocks && (bs - s) % kBlockBytes == 0 && be == bs + kBlockBytes && HeapRegionState(bs) == kRegAllocating &&
             HeapBlockOk(bs, ab->cur, AllocLimHeapOf(c, ab), be);  // the heap side's limit: Make bumps uncharged
    for (uint32_t d = 0; d < c; ++d) blocks = blocks && reinterpret_cast<uint64_t>(gCpus[d].block_start) != bs;
  }
  DisplayString("heap test: stress cpus ");
  DisplayUint64(gCpuCount);
  DisplayString(", objects ");
  DisplayUint64(made);
  DisplayString(", nonzero words ");
  DisplayUint64(nonzero);
  DisplayString(", refused ");
  DisplayUint64(refused);
  DisplayString(", broken ");
  DisplayUint64(broken);
  DisplayString("\n");
  HeapCounts t = {};
  for (uint32_t c = 0; c < gCpuCount; ++c) {
    const HeapCounts n = HeapCountsOf(c);
    t.takes += n.takes; t.from_reserve += n.from_reserve; t.dirty_zeroed += n.dirty_zeroed; t.cas_lost += n.cas_lost;
    t.retires += n.retires; t.early_retires += n.early_retires; t.runs += n.runs; t.no_group += n.no_group;
  }
  DisplayString("heap test: groups ");
  DisplayUint64(m / kBlockBytes);
  DisplayString(" of ");
  DisplayUint64(kBlockBytes);
  DisplayString(": free ");
  DisplayUint64(freed);
  DisplayString(", reserved ");
  DisplayUint64(reserved);
  DisplayString(", allocating ");
  DisplayUint64(allocating);
  DisplayString(", runs ");
  DisplayUint64(runs);
  DisplayString("; takes ");
  DisplayUint64(t.takes);
  DisplayString(" (reserve ");
  DisplayUint64(t.from_reserve);
  DisplayString(", zeroed dirty ");
  DisplayUint64(t.dirty_zeroed);
  DisplayString("), cas lost ");
  DisplayUint64(t.cas_lost);
  DisplayString(", retires ");
  DisplayUint64(t.retires);
  DisplayString(" (early ");
  DisplayUint64(t.early_retires);
  DisplayString("), runs ");
  DisplayUint64(t.runs);
  DisplayString(", no group ");
  DisplayUint64(t.no_group);
  DisplayString("\n");
  // The budget (heap_budget_x64.h): this CPU alone allocates to half of
  // HEAP_MB, the other CPUs idle (their allowances given back at the switch),
  // then every CPU at once to the heap abort.
  // The test's own count of bytes made (the stress's and this storm's)
  // never passes HEAP_MB; HEAP_NEG=budget_no_backout must fail exactly that.
  uint64_t stress_bytes = 0;
  for (uint32_t c = 0; c < gCpuCount; ++c) {
    for (uint64_t i = 0; i < gStress[c].made; ++i) stress_bytes += gStress[c].bytes[i];
  }
  const uint64_t ng0 = t.no_group;
  // One CPU (this one) to half of HEAP_MB, the others waiting; then every
  // CPU (the APs on their stress threads) at once to the heap abort (the
  // refills contend).
#if defined(KRAKEN_HEAP_RUN_STORM) && (defined(KRAKEN_HEAP_RELEASE_WAIT) || defined(KRAKEN_HEAP_NEG_release_head_first))
  ReleaseRaceRow();
#endif
  gStormCap = 2 * used + HeapMappedBytes();
  for (uint64_t x = 0x2545F4914F6CDD1DULL; stress_bytes + gStorm[0].bytes < used / 2;) {
    x = x * 6364136223846793005ULL + 1442695040888963407ULL;
    const uint64_t b = 16 * (1 + ((x >> 33) % 256));  // 16 B .. 4 KiB
    if (Make(b) == 0) break;
    gStorm[0].bytes += b;
    ++gStorm[0].objs;
  }
  const uint64_t half = gStorm[0].bytes;
  OrdStore64(&gStormGo, 1);
  StormJob();
  bool storm_done = true;
  for (uint32_t c = 1; c < gCpuCount; ++c) {
    uint64_t spin = 0;
    while (OrdLoad64(&gStorm[c].done) == 0 && spin < (uint64_t{1} << 32)) {
      cpu_relax();
      ++spin;
    }
    storm_done = storm_done && OrdLoad64(&gStorm[c].done) == 1;
  }
  uint64_t storm = 0, storm_objs = 0, refusing = 0;
  for (uint32_t c = 0; c < gCpuCount; ++c) {
    storm += gStorm[c].bytes;
    storm_objs += gStorm[c].objs;
  }
  const uint64_t charged = HeapBudgetSum();
  HeapBudgetCounts bt = {};
  uint64_t ng1 = 0, released = 0;
  for (uint32_t c = 0; c < gCpuCount; ++c) {
    const HeapBudgetCounts n = HeapBudgetCountsOf(c);
    bt.takes += n.takes; bt.refusals += n.refusals; bt.backouts += n.backouts; bt.contended += n.contended;
    bt.cycles += n.cycles; bt.gives += n.gives; bt.given += n.given;
    if (n.max_rounds > bt.max_rounds) bt.max_rounds = n.max_rounds;
    if (n.max_wait > bt.max_wait) bt.max_wait = n.max_wait;
    bt.overtakes += n.overtakes;
    if (n.max_cycles > bt.max_cycles) bt.max_cycles = n.max_cycles;
    if (n.refusal_rounds > bt.refusal_rounds) bt.refusal_rounds = n.refusal_rounds;
    refusing += n.refusals != 0;
    ng1 += HeapCountsOf(c).no_group;
    released += HeapCountsOf(c).released;
  }
  DisplayString("heap test: budget ");
  DisplayUint64(used);
  DisplayString(", made ");
  DisplayUint64(stress_bytes + storm);
  DisplayString(" (storm ");
  DisplayUint64(storm);
  DisplayString(" in ");
  DisplayUint64(storm_objs);
  DisplayString(", one CPU's first ");
  DisplayUint64(half);
  DisplayString("), charged ");
  DisplayUint64(charged);
  DisplayString(", early ");
  DisplayUint64(used > charged ? used - charged : 0);
  DisplayString("; refills ");
  DisplayUint64(bt.takes);
  DisplayString(", refusals ");
  DisplayUint64(bt.refusals);
  DisplayString(", back-outs ");
  DisplayUint64(bt.backouts);
  DisplayString(", contended ");
  DisplayUint64(bt.contended);
  DisplayString(", max rounds ");
  DisplayUint64(bt.max_rounds);
  DisplayString(", longest queue wait ");
  DisplayUint64(bt.max_wait);
  DisplayString(", overtakes ");
  DisplayUint64(bt.overtakes); KRAKEN_HEAP_BUDGET_MIX_REPORT()
  DisplayString(", refusing CPUs ");
  DisplayUint64(refusing);
  DisplayString(" (most rounds before a refusal ");
  DisplayUint64(bt.refusal_rounds);
  DisplayString("), cycles per refill ");
  DisplayUint64(bt.takes != 0 ? bt.cycles / bt.takes : 0);
  DisplayString(" (max ");
  DisplayUint64(bt.max_cycles);
  DisplayString("), give-backs ");
  DisplayUint64(bt.gives);
  DisplayString(" (bytes ");
  DisplayUint64(bt.given);
  DisplayString("), no group in the storm ");
  DisplayUint64(ng1 - ng0);
  DisplayString(", released ");
  DisplayUint64(released);
  DisplayString("\n");
  Line("every space classified", cls);
  Line("IsHeap exactly on blocks and runs", isheap && !IsHeap(s - 1) && !IsHeap(l) && !IsHeap(l + lb - 1));
  Line("a coloured address classified as its uncoloured one",
       HeapRegionState(s | (uint64_t{5} << kColourShift)) == HeapRegionState(s) &&
           HeapRegionState(l | (uint64_t{7} << kColourShift)) == kRegLosUnbound);
  Line("no block retired with room for its object", t.early_retires == 0 && t.takes >= 1);
  Line("every CPU's objects zero, disjoint, in blocks or runs",
       done && made == uint64_t{gCpuCount} * kStressObjs && nonzero == 0 && refused == 0 && broken == 0);
  Line("each CPU's block one group of its own, allocating, its words within its bounds", blocks);
  Line("map checks refuse misaligned, below S and past the mapped part",
       HeapMapArgsOk(s, kHeapPageBytes) && !HeapMapArgsOk(s + 4096, kHeapPageBytes) &&
           !HeapMapArgsOk(s, kHeapPageBytes + 4096) && !HeapMapArgsOk(s - kHeapPageBytes, kHeapPageBytes) &&
           !HeapMapArgsOk(s + m, kHeapPageBytes));
  Line("bytes made never pass HEAP_MB (one CPU storms to half, then every CPU to the heap abort)",
       storm_done && storm_objs != 0 && stress_bytes + storm <= used);
  Line("no optimistic refill went ahead of a queued one", bt.overtakes == 0);
#if defined(KRAKEN_HEAP_TAKE_WAIT)
  // HEAP_TAKE_WAIT: Take's CAS retry seen (the stress's and the storm's takes).
  uint64_t tcl = 0;
  for (uint32_t c = 0; c < gCpuCount; ++c) tcl += HeapCountsOf(c).take_cas_lost;
  DisplayString("heap test: take cas lost ");
  DisplayUint64(tcl);
  DisplayString("\n");
  Line("the take's CAS lost to another CPU at least once", tcl != 0);
#endif
  RescanLine();
}

#if defined(KRAKEN_HEAP_RELEASE)
namespace {

constexpr uint32_t kRelCycles = 8;
constexpr uint64_t kRelMax = uint64_t{1} << 14;
struct RelEntry {
  uint64_t base, groups, run_bytes, owner;  // run_bytes 0 for a block
};
RelEntry gRel[kRelMax];  // outside S (static), so no release frees the list
uint64_t gRelN = 0;      // entries taken (Xadd64), reset by the boot CPU per cycle
uint64_t gRelGo = 0;     // the cycle the APs fill for
struct alignas(64) RelCpu {
  uint64_t done, made, objs, nonzero, overflow, first_block, taken;  // taken: groups its fills took
  uint64_t short_cycle, short_dirty;  // its fill that ended short with dirty groups left (FillShortLine)
};
RelCpu gRelCpu[kMaxCpus];
#if defined(KRAKEN_HEAP_DIRTY_CHECK)
struct alignas(64) DzCpu {
  uint64_t words, nonzero;  // words checked, nonzero among them
};
DzCpu gDzCpu[kMaxCpus];
#endif

void RelPush(uint64_t base, uint64_t groups, uint64_t run_bytes) {
  const uint32_t cpu = ThisCpuIndex();
  const uint64_t i = Xadd64(&gRelN, 1);
  if (i >= kRelMax) {
    ++gRelCpu[cpu].overflow;
    return;
  }
  gRel[i] = RelEntry{base, groups, run_bytes, cpu};
}

uint64_t BlockStart() { return readgsqword(offsetof(Cpu, block_start)); }

// S's groups whose first region is free-dirty now.
uint64_t DirtyGroups() {
  const uint64_t s = HeapSBase();
  uint64_t d = 0;
  for (uint64_t g = 0; g < HeapMappedBytes() / kBlockBytes; ++g) d += HeapRegionState(s + g * kBlockBytes) == kRegFreeDirty;
  return d;
}

// A fill that ended with dirty groups left: the take refused while the zeroer had groups to zero. Noted on
// the filling CPU, printed by the boot CPU after the cycle's join (ShortLines), so no two CPUs print at once.
void FillShortLine(uint32_t cpu, uint32_t cycle) {
  const uint64_t d = DirtyGroups();
  if (d == 0) return;
  gRelCpu[cpu].short_dirty = d;
  gRelCpu[cpu].short_cycle = cycle;
}

void ShortLines(uint32_t cycle) {
  for (uint32_t c = 0; c < gCpuCount; ++c) {
    const RelCpu& rc = gRelCpu[c];
    if (OrdLoad64(&rc.short_cycle) != cycle) continue;
    DisplayString("heap test: release fill ended short on CPU ");
    DisplayUint64(c);
    DisplayString(", cycle ");
    DisplayUint64(cycle);
    DisplayString(", dirty groups ");
    DisplayUint64(rc.short_dirty);
    DisplayString("\n");
  }
}

// ZERO_NEG=masked_fill (zero_x64.cc's knob, the K image): the AP fills keep TestThreadEntry's mask.
#if defined(KRAKEN_ZERO_NEG) && (KRAKEN_ZERO_NEG & 16)
constexpr bool kMaskedFill = true;
#else
constexpr bool kMaskedFill = false;
#endif

// One fill (this CPU): objects until the budget refuses, none kept.
void RelFill(uint32_t cycle) {
  const uint32_t cpu = ThisCpuIndex();
  RelCpu& rc = gRelCpu[cpu];
  if (cycle == 1) rc.first_block = BlockStart();
  uint64_t made = 0, objs = 0, nonzero = 0;
  for (uint64_t x = 0x51ED2701A5F0C3B5ULL * (cpu + 1) + cycle;;) {
    x = x * 6364136223846793005ULL + 1442695040888963407ULL;
    uint64_t a = 0, b = 0;
#if defined(KRAKEN_HEAP_DIRTY_CHECK)
    bool run = false;
#endif
    if ((x >> 20) % 32 == 31) {
#if defined(KRAKEN_HEAP_DIRTY_CHECK)
      run = true;
#endif
      b = (x >> 40) % 2 == 0 ? kRunThreshold + 16 : kBlockBytes + 16;  // a run of one group, or of two
      a = FillRun(b);
      if (a != 0) RelPush(a, (b + kBlockBytes - 1) / kBlockBytes, b);
      if (a != 0) rc.taken += (b + kBlockBytes - 1) / kBlockBytes;
    } else {
      b = 16 * (1 + ((x >> 33) % 256));
      const uint64_t before = BlockStart();
      a = Make(b);
      if (before != 0 && BlockStart() != before && before != rc.first_block) RelPush(before, 1, 0);  // retired here
      if (BlockStart() != before && BlockStart() != 0) ++rc.taken;
    }
    if (a == 0) {
      FillShortLine(cpu, cycle);
      break;
    }
    uint64_t* w = reinterpret_cast<uint64_t*>(a);
#if defined(KRAKEN_HEAP_DIRTY_CHECK)
    // A run is whole groups: its every byte, not only the b asked for.
    const uint64_t span = run ? (b + kBlockBytes - 1) / kBlockBytes * kBlockBytes : b;
    uint64_t nz = 0;
    for (uint64_t j = 0; j < span / 8; ++j) nz += w[j] != 0;
    gDzCpu[cpu].words += span / 8;
    gDzCpu[cpu].nonzero += nz;
#endif
    if (w[0] != 0) ++nonzero;
    w[0] = Stamp(cpu, objs & 0xFFFF, 0);
#if defined(KRAKEN_HEAP_DIRTY_CHECK)
    for (uint64_t j = 1; j < span / 8; ++j) w[j] = 0xA5A5A5A5A5A5A5A5ULL ^ cycle;
#endif
    made += b;
    ++objs;
  }
  const uint64_t fl = IrqSaveCli();
  HeapBudgetGiveBack();  // the allowance left back now, so no later switch changes this CPU's word mid-row
  IrqRestore(fl);
  rc.made = made;
  rc.objs = objs;
  rc.nonzero += nonzero;
  OrdStore64(&rc.done, cycle);
}

// An AP's fills, with interrupts on (preemptible: a short refill waits for this CPU's zeroer), and the mask
// back for TestThreadEntry.
void ReleaseJob() {
  if (!kMaskedFill) IrqEnable();
  for (uint32_t k = 1; k <= kRelCycles; ++k) {
    while (OrdLoad64(&gRelGo) < k) cpu_relax();
    RelFill(k);
  }
  IrqDisable();
}

bool RelAllDone(uint32_t k) {
  for (uint64_t spin = 0; spin < (uint64_t{1} << 34); ++spin) {
    bool all = true;
    for (uint32_t c = 1; c < gCpuCount; ++c) all = all && OrdLoad64(&gRelCpu[c].done) == k;
    if (all) return true;
    cpu_relax();
  }
  return false;
}

// The longest stretch of free groups (zeroed or dirty), in groups.
uint64_t LargestFree() {
  const uint64_t s = HeapSBase(), groups = HeapMappedBytes() / kBlockBytes;
  uint64_t best = 0, run = 0;
  for (uint64_t g = 0; g < groups; ++g) {
    const HeapRegion st = HeapRegionState(s + g * kBlockBytes);
    run = st == kRegFreeZeroed || st == kRegFreeDirty ? run + 1 : 0;
    best = run > best ? run : best;
  }
  return best;
}

uint64_t gRelExpect[kMaxCpus], gRelWord0[kMaxCpus];


void ReleaseRow() {
  const uint32_t me = ThisCpuIndex();
  const uint64_t s = HeapSBase(), win0 = LargestFree();
  bool all_done = true, exact = true, states = true, charges = true, words = true, sums = true, refill = true;
  bool refusals = true;
  uint64_t made1 = 0, groups_all = 0, entries_all = 0, credited_all = 0, overflow = 0;
#if defined(KRAKEN_HEAP_DIRTY_CHECK)
  uint64_t dz_cycle = 0, dz_zeroed = 0;  // the first cycle whose fill took a dirty block; free zeroed groups then
#endif
  for (uint32_t k = 1; k <= kRelCycles; ++k) {
    OrdStore64(&gRelN, 0);
    OrdStore64(&gRelGo, k);
    if (gCpuCount == 1) {
      RelFill(k);
    } else {
      all_done = RelAllDone(k) && all_done;
    }
    ShortLines(k);
    uint64_t made = 0;
    for (uint32_t c = 0; c < gCpuCount; ++c) {
      if (gCpuCount == 1 || c != 0) made += gRelCpu[c].made;
      gRelExpect[c] = 0;
      gRelWord0[c] = HeapBudgetChargeOf(c);
    }
    if (k == 1) made1 = made; else refill = refill && 2 * made >= made1;
#if defined(KRAKEN_HEAP_DIRTY_CHECK)
    if (dz_cycle == 0) {
      uint64_t db = 0;
      for (uint32_t c = 0; c < gCpuCount; ++c) db += HeapCountsOf(c).dirty_block;
      if (db != 0) {
        dz_cycle = k;
        for (uint64_t g = 0; g < HeapMappedBytes() / kBlockBytes; ++g) dz_zeroed += HeapRegionState(s + g * kBlockBytes) == kRegFreeZeroed;
      }
    }
#endif
    const uint64_t taken = OrdLoad64(&gRelN), n = taken < kRelMax ? taken : kRelMax;
    const uint64_t sum0 = HeapBudgetSum();
    uint64_t groups = 0, credited = 0;
    for (uint64_t i = 0; i < n; ++i) {
      const RelEntry e = gRel[i];
      const uint64_t c0 = HeapBudgetCountsOf(me).credited;
      const uint64_t got = HeapReclaimGroup(e.base);
#if defined(KRAKEN_HEAP_NEG_credit_twice)
      if (i == 0) HeapBudgetCreditGroup(e.base);  // HEAP_NEG=credit_twice: its record is gone: the PANIC
#endif
      const uint64_t bytes = HeapBudgetCountsOf(me).credited - c0;
      exact = exact && got == e.groups;
      charges = charges && (e.run_bytes != 0 ? bytes == e.run_bytes : bytes > kBlockBytes - 4096 && bytes <= kBlockBytes);
      for (uint64_t r = 0; r < e.groups * kBlockRegions; ++r) {
        // Free or being zeroed: an AP's zeroer may take the group between its release and this read.
        const HeapRegion st = HeapRegionState(e.base + r * kRegionBytes);
        states = states && (st == kRegFreeDirty || st == kRegZeroing || st == kRegFreeZeroed);
      }
      if (e.owner < gCpuCount) gRelExpect[e.owner] += bytes; else words = false;
      groups += got;
      credited += bytes;
    }
    for (uint32_t c = 0; c < gCpuCount; ++c) words = words && gRelWord0[c] - HeapBudgetChargeOf(c) == gRelExpect[c];
    sums = sums && sum0 - HeapBudgetSum() == credited;
    if (k == 1 && n != 0) {
      // Refusals, each counted: the open block, a group just released, a misaligned base, one below S.
      const uint64_t r0 = HeapCountsOf(me).release_refused, own = BlockStart();
      uint64_t tries = 3;
      bool none = HeapReclaimGroup(gRel[0].base) == 0 && HeapReclaimGroup(gRel[0].base + 16) == 0 &&
                  HeapReclaimGroup(s - kBlockBytes) == 0;
      if (own != 0) {
        none = none && HeapReclaimGroup(own) == 0;
        ++tries;
      }
      refusals = none && HeapCountsOf(me).release_refused - r0 == tries;
    }
    groups_all += groups;
    entries_all += n;
    credited_all += credited;
    DisplayString("heap test: release cycle ");
    DisplayUint64(k);
    DisplayString(": made ");
    DisplayUint64(made);
    DisplayString(", listed ");
    DisplayUint64(taken);
    DisplayString(", groups freed ");
    DisplayUint64(groups);
    DisplayString(", credited ");
    DisplayUint64(credited);
    DisplayString(", sum ");
    DisplayUint64(sum0);
    DisplayString(" -> ");
    DisplayUint64(HeapBudgetSum());
    DisplayString(", largest free window ");
    DisplayUint64(LargestFree());
    DisplayString(" groups\n");
  }
  // The largest object after the cycles: a run of the budget's whole room.
  const uint64_t used = uint64_t{KRAKEN_HEAP_MB} << 20, held = HeapBudgetSum();
  const uint64_t room = used > held ? (used - held) / 16 * 16 : 0, win1 = LargestFree();
  const uint64_t big = room > kRunThreshold ? RowRun(room) : 0;
  const uint64_t big_groups = big != 0 ? HeapReclaimGroup(big) : 0;
  DisplayString("heap test: release: largest object after the cycles: room ");
  DisplayUint64(room);
  DisplayString(", run at group ");
  DisplayUint64(big == 0 ? 0 : (big - s) / kBlockBytes);
  DisplayString(" of ");
  DisplayUint64(big_groups);
  DisplayString(" groups (largest free window ");
  DisplayUint64(win1);
  DisplayString(")\n");
  uint64_t dirty = 0, nonzero = 0, freed = 0;
  for (uint32_t c = 0; c < gCpuCount; ++c) {
    dirty += HeapCountsOf(c).dirty_zeroed;
    freed += HeapCountsOf(c).freed;
    nonzero += gRelCpu[c].nonzero;
    overflow += gRelCpu[c].overflow;
  }
  DisplayString("heap test: release: groups freed ");
  DisplayUint64(groups_all);
  DisplayString(" plus the whole-room run (counted ");
  DisplayUint64(freed);
  DisplayString(") in ");
  DisplayUint64(entries_all);
  DisplayString(" reclaims, credited ");
  DisplayUint64(credited_all);
  DisplayString(", dirty groups zeroed ");
  DisplayUint64(dirty);
  DisplayString(", nonzero first words ");
  DisplayUint64(nonzero);
  DisplayString(", largest free window before ");
  DisplayUint64(win0);
  DisplayString(" after ");
  DisplayUint64(LargestFree());
  DisplayString(" groups of ");
  DisplayUint64(kBlockBytes);
  DisplayString("\n");
  uint64_t taken_all = 0;
  for (uint32_t c = 0; c < gCpuCount; ++c) taken_all += gRelCpu[c].taken;
  DisplayString("heap test: release: groups taken ");
  DisplayUint64(taken_all);
  DisplayString(" of ");
  DisplayUint64(HeapMappedBytes() / kBlockBytes);
  DisplayString("\n");
  Line("every fill done and listed in full", all_done && overflow == 0 && entries_all != 0);
  Line("the reclaim freed exactly the listed groups, each region free or being zeroed",
       exact && states && freed == groups_all + big_groups);
  Line("each credit is its group's charge", charges);
  Line("each CPU's word and the sum drop by exactly what was credited", words && sums);
  Line("an open block, a released group, a misaligned base and one below S refused, counted", refusals);
  Line("every fill after the first makes at least half the first's bytes", refill && made1 != 0);
  Line("released groups taken again, every object made zero", dirty != 0 && nonzero == 0);
  Line("a run of the budget's whole room still placed after the cycles",
       big != 0 && big_groups == (room + kBlockBytes - 1) / kBlockBytes);
#if defined(KRAKEN_HEAP_DIRTY_CHECK)
  HeapCounts t = {};
  uint64_t dz_words = 0, nzw = 0;
  for (uint32_t c = 0; c < gCpuCount; ++c) {
    const HeapCounts n = HeapCountsOf(c);
    t.dirty_zeroed += n.dirty_zeroed; t.dirty_block += n.dirty_block; t.dirty_run += n.dirty_run;
    t.cas_lost += n.cas_lost; t.take_cas_lost += n.take_cas_lost; t.run_refused += n.run_refused;
    t.rollback_zeroed += n.rollback_zeroed; t.rollback_dirty += n.rollback_dirty;
    dz_words += gDzCpu[c].words;
    nzw += gDzCpu[c].nonzero;
  }
  const uint64_t v[] = {dz_words, nzw, t.dirty_block, t.dirty_run, t.dirty_zeroed, t.take_cas_lost, t.run_refused, t.cas_lost,
                        t.rollback_zeroed, t.rollback_dirty, dz_cycle, dz_zeroed};
  const char* const name[] = {"heap test: dirty check: words checked ", ", nonzero ", ", dirty block ", ", dirty run ",
                              " (zeroed ", "), take cas lost ", ", run refused ", " (cas lost ", "), rollback zeroed ",
                              ", rollback dirty ", ", zeroed exhausted at cycle ", " (free zeroed groups then "};
  for (uint32_t i = 0; i < 12; ++i) { DisplayString(name[i]); DisplayUint64(v[i]); }
  DisplayString(")\n");
  Line("every object made zero in every word, its groups whole for a run", dz_words != 0 && nzw == 0);
  Line("the dirty and lost-CAS splits add up to their sums",
       t.dirty_zeroed == t.dirty_block + t.dirty_run && t.cas_lost == t.take_cas_lost + t.run_refused);
  Line("released groups zeroed by the zeroers and taken again, by a block and by a run", t.dirty_block != 0 && dz_cycle != 0);
#endif
  RescanLine();
}

}  // namespace
#endif

#if defined(KRAKEN_HEAP_RACE)
// HEAP_RACE=1: the release race row (instead of the stress and the storm, at
// the unit's end; smp >= 3). The boot CPU fills S with runs of one group, so
// that no group is free, then gives one group A back: A is the only free
// group. CPU 1 searches (the take arm: HeapTakeBlock, whose dirty search
// starts at its first group, 2; the run arm: HeapAllocRun, from S's top). The
// heap's hook (heap_x64.h, kHeapRace) runs once in that search, after it has
// passed a held group B (the take arm: B is group 2; the run arm: B is the top
// group): CPU 1 takes A itself, then CPU 2 releases B, and the hook returns
// once B's first byte is free. When the search ends, the only free group is
// B, behind it. The search must find B by running again (the release
// overlapped it), and no refusal is counted: B is released free-dirty, so
// the take arm's search ends zero-short (its caller would wait for the
// zeroer) and the run arm's run is B, held for zeroing (pending). No zeroer
// runs here (every CPU is masked), so the row finishes the pending runs
// itself (HeapRunZeroStep, HeapRunFinish: test code). HEAP_NEG=
// release_count_after_cas: B's release counts itself only after CPU 1's
// search returns, so the search refuses: both "by a search run again"
// lines FAIL, with no PANIC.
namespace {

constexpr uint64_t kRaceSpins = uint64_t{1} << 34;
constexpr uint64_t kRaceRunBytes = kRunThreshold + 16;  // a run of one group
uint64_t gRaceArm = 0;   // 1: take, 2: run; the hook clears it when it runs
uint64_t gRaceGo = 0;    // the arm CPU 1 searches for
uint64_t gRaceRel = 0;   // the arm whose B CPU 2 releases
uint64_t gRaceDone = 0;  // the arm CPU 1's search has returned for
uint64_t gRaceFreed = 0; // the arm whose B CPU 2 has released
uint64_t gRaceA = 0, gRaceB = 0, gRaceGot[3], gRaceRes[3], gRaceFreedN[3], gRaceHookOk[3];

bool RaceWait(const uint64_t* w, uint64_t v) {
  for (uint64_t spin = 0; spin < kRaceSpins; ++spin) {
    if (OrdLoad64(w) >= v) return true;
    cpu_relax();
  }
  return false;
}

uint64_t RaceFree() {
  const uint64_t s = HeapSBase(), groups = HeapMappedBytes() / kBlockBytes;
  uint64_t n = 0;
  for (uint64_t g = 0; g < groups; ++g) {
    const HeapRegion st = HeapRegionState(s + g * kBlockBytes);
    if (st == kRegFreeZeroed || st == kRegFreeDirty) ++n;
  }
  return n;
}

void RaceJob() {
  const uint32_t cpu = ThisCpuIndex();
  for (uint64_t arm = 1; arm <= 2; ++arm) {
    if (cpu == 1) {
      if (!RaceWait(&gRaceGo, arm)) return;
      const uint64_t fl = IrqSaveCli();
      gRaceRes[arm] = arm == 1 ? HeapTakeBlock(1) : HeapAllocRun(1, kRaceRunBytes);
      IrqRestore(fl);
      OrdStore64(&gRaceDone, arm);
    } else if (cpu == 2) {
      if (!RaceWait(&gRaceRel, arm)) return;
      const uint64_t fl = IrqSaveCli();
      gRaceFreedN[arm] = HeapReleaseGroup(2, gRaceB);
      IrqRestore(fl);
      OrdStore64(&gRaceFreed, arm);
    } else {
      return;
    }
  }
}

// A pending run (its first group not yet RunHead) zeroed and finished by the boot CPU.
void RaceFinish(uint64_t base) {
  if (base == 0 || HeapRegionState(base) == kRegRunHead) return;
  const uint64_t fl = IrqSaveCli();
  HeapRunZeroStep(base, 0);
  HeapRunFinish(0, base);
  IrqRestore(fl);
}

// S's groups held for zeroing now.
uint64_t RaceHeld() {
  const uint64_t s = HeapSBase(), groups = HeapMappedBytes() / kBlockBytes;
  uint64_t n = 0;
  for (uint64_t g = 0; g < groups; ++g) n += HeapRegionState(s + g * kBlockBytes) == kRegZeroing;
  return n;
}

// The boot CPU's one-group runs until S has no free group, each one a run held for zeroing finished.
void RaceFill() {
  for (;;) {
    const uint64_t fl = IrqSaveCli();
    const uint64_t run = HeapAllocRun(0, kRaceRunBytes);
    IrqRestore(fl);
    if (run == 0) return;
    RaceFinish(run);
  }
}

// Group g, a run of the boot CPU's fill, back to free by the boot CPU.
bool RaceGiveBack(uint64_t base) {
  const uint64_t fl = IrqSaveCli();
  const uint64_t n = HeapReleaseGroup(0, base);
  IrqRestore(fl);
  return n == 1;
}

void RaceCounts(const char* arm, const HeapCounts& a, const HeapCounts& b) {
  DisplayString("heap test: race ");
  DisplayString(arm);
  DisplayString(": rescans ");
  DisplayUint64(b.rescans - a.rescans);
  DisplayString(", rescans capped ");
  DisplayUint64(b.rescan_capped - a.rescan_capped);
  DisplayString(", refused ");
  DisplayUint64(b.no_group - a.no_group);
  DisplayString(", zero short ");
  DisplayUint64(b.zero_short - a.zero_short);
  DisplayString("\n");
}

}  // namespace

void HeapRaceHook(int site) {
  if (ThisCpuIndex() != 1) return;
  const uint64_t arm = OrdLoad64(&gRaceArm);
  if (arm == 0 || (arm == 1) != (site == 0)) return;
  OrdStore64(&gRaceArm, 0);
  // A, the only free group (free-dirty), taken by CPU 1 as a run held for
  // zeroing (gRaceArm is clear, so the hook does not run again in it), then
  // B released by CPU 2 behind the search.
  gRaceGot[arm] = HeapAllocRun(1, kRaceRunBytes);
  OrdStore64(&gRaceRel, arm);
  bool freed = false;
  for (uint64_t spin = 0; spin < kRaceSpins && !freed; ++spin) {
    freed = HeapRegionState(gRaceB) == kRegFreeDirty;
    if (!freed) cpu_relax();
  }
  gRaceHookOk[arm] = gRaceGot[arm] == gRaceA && freed ? 1 : 0;
}

void HeapRaceReleaseWait() {
  if (ThisCpuIndex() != 2) return;
  const uint64_t arm = OrdLoad64(&gRaceRel);
  if (arm != 0) (void)RaceWait(&gRaceDone, arm);
}

namespace {

void RaceRow() {
  const uint64_t s = HeapSBase(), groups = HeapMappedBytes() / kBlockBytes, top = groups - 1;
  const bool cpus = gCpuCount >= 3 && groups > 8;
  // The take arm: S full, then A (the top group) given back; B is group 2,
  // where CPU 1's first search starts. CPU 1 must have taken nothing yet (no
  // block, so no reserve, and no run): otherwise its search starts elsewhere
  // or is served from its reserve, and the row fails at its setup line.
  const HeapCounts cpu1 = HeapCountsOf(1);
  const bool fresh1 = cpu1.takes == 0 && cpu1.runs == 0;
  RaceFill();
  const uint64_t b1 = s + 2 * kBlockBytes, a1 = s + top * kBlockBytes;
  const bool full1 = RaceFree() == 0 && HeapRegionState(b1) == kRegRunHead;
  const bool set1 = cpus && fresh1 && full1 && RaceGiveBack(a1) && RaceFree() == 1;
  gRaceA = a1;
  gRaceB = b1;
  const HeapCounts c0 = HeapCountsOf(1);
  OrdStore64(&gRaceArm, 1);
  OrdStore64(&gRaceGo, 1);
  const bool done1 = set1 && RaceWait(&gRaceDone, 1) && RaceWait(&gRaceFreed, 1);
  const HeapCounts c1 = HeapCountsOf(1);
  if (done1) RaceFinish(gRaceGot[1]);
  // The run arm: S full again; B is the top group (CPU 1's run A from the
  // take arm), A the group below it given back by the boot CPU.
  RaceFill();
  const uint64_t b2 = s + top * kBlockBytes, a2 = s + (top - 1) * kBlockBytes;
  const bool full2 = RaceFree() == 0 && HeapRegionState(b2) == kRegRunHead;
  const bool set2 = done1 && full2 && RaceGiveBack(a2) && RaceFree() == 1;
  gRaceA = a2;
  gRaceB = b2;
  OrdStore64(&gRaceArm, set2 ? 2 : 0);
  OrdStore64(&gRaceGo, 2);
  const bool done2 = set2 && RaceWait(&gRaceDone, 2) && RaceWait(&gRaceFreed, 2);
  const HeapCounts c2 = HeapCountsOf(1);
  if (done2) {
    RaceFinish(gRaceGot[2]);
    RaceFinish(gRaceRes[2]);
  }
  const uint64_t held = RaceHeld();
  RaceCounts("take", c0, c1);
  RaceCounts("run", c1, c2);
  Line("race take: CPU 1 fresh, S full but A (the top group); B (group 2) held by a run", set1);
  Line("race take: A taken and B freed behind the search, in the search",
       done1 && gRaceHookOk[1] == 1 && gRaceFreedN[1] == 1);
  Line("race take: B found by a search run again (zero short, not refused)",
       done1 && gRaceRes[1] == 0 && c1.zero_short == c0.zero_short + 1 && c1.rescans > c0.rescans &&
           c1.rescan_capped == c0.rescan_capped && c1.no_group == c0.no_group);
  Line("race run: S full but A (below the top group); B (the top group) held by a run", set2);
  Line("race run: A taken and B freed behind the search, in the search",
       done2 && gRaceHookOk[2] == 1 && gRaceFreedN[2] == 1);
  Line("race run: the run is B, placed by a search run again",
       done2 && gRaceRes[2] == b2 && c2.rescans > c1.rescans && c2.rescan_capped == c1.rescan_capped &&
           c2.no_group == c1.no_group);
  DisplayString("heap test: race: groups held for zeroing at the end ");
  DisplayUint64(held);
  DisplayString("\n");
  Line("race: every group held for zeroing finished, held 0", done2 && held == 0);
}

}  // namespace
#endif
