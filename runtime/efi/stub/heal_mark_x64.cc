/*
 * Kraken EFI stub, x86-64: the mark-mode heal's non-leaf part (heal_mark_x64.h): the setup of the words the
 * mark-mode leaf reads, the cycle's begin, the TAMS records, the late counter's arm and its sums.
 * Built only in the marker's test image with the E11 bridge (GC_MARKER_TEST=2, COLOURS=1,
 * DOMAINS=0; build.sh KRAKEN_HEAL_MARK). Trusted: every pointer and threshold the leaf uses is
 * written here, from heap_x64's words and this CPU's own block bounds, never from a caller.
 */
#include "heal_x64.h"  // includes heal_mark_x64.h at its end (KRAKEN_HEAL_MARK); HealCycleBegin, HealRoundNop

#include "debug.h"        // PANIC, DisplayString, DisplayUint64
#include "heap_x64.h"     // HeapSBase, HeapMappedBytes, kBlockBytes
#include "runtime_x64.h"  // gGcPhase
#include "thread_x64.h"   // KRAKEN_SMP_ROUNDS, CpuRound
#include "windows_x64.h"  // kColourMask
#include "x64.h"          // AllocBlock, Cpu, readgsqword, ThisCpuIndex
#include "x64_mmu.h"      // AllocatePages

HealMarkWords gHealMark;
HealMarkCpu gHealMarkCpu[kHealCpus];

namespace {

uint64_t gFirstGen;   // the first generation HealMarkBegin took (tags stay distinct while gen - it < 0xFFFF)
uint32_t gSetupCpus;  // the CPUs HealMarkSetup gave a log

// bytes of zeroed pages (AllocatePages zeroes them).
template <typename T>
T* Pages(uint64_t bytes) {
  return reinterpret_cast<T*>(AllocatePages((bytes + 4095) / 4096));
}

// Sum of field f over every CPU's row, each by one load (exact once no body runs).
uint64_t SumRows(uint64_t HealMarkCpu::*f) {
  uint64_t s = 0;
  for (uint64_t c = 0; c < kHealCpus; ++c) s += HealLoad64(&(gHealMarkCpu[c].*f));
  return s;
}

}  // namespace

void HealMarkSetup(uint32_t cpus) {
  if (gHealMark.marks != nullptr) PANIC("heal mark: HealMarkSetup twice");
  const uint64_t sbase = HeapSBase(), mapped = HeapMappedBytes();
  if (sbase == 0 || mapped == 0 || sbase % kBlockBytes != 0 || mapped % kBlockBytes != 0 ||
      ((sbase + mapped) & ~kHealMarkThrMask) != 0) {
    PANIC("heal mark: HealMarkSetup before HeapSetup, or S not whole groups below 2^48");
  }
  const uint64_t words = (mapped / 8 + 63) / 64;  // one bit per word of S
  gHealMark.sbase = sbase;
  gHealMark.mapped = mapped;
  gHealMark.groups = mapped / kBlockBytes;
  gHealMark.grey = Pages<uint64_t>(words * 8);
  gHealMark.ythr = Pages<uint64_t>(gHealMark.groups * 8);
  gSetupCpus = cpus < kHealCpus ? cpus : kHealCpus;
  for (uint32_t c = 0; c < gSetupCpus; ++c) gHealMark.logs[c] = Pages<HealLogEntry>(kHealLogEntries * sizeof(HealLogEntry));
  gHealMark.marks = Pages<uint64_t>(words * 8);  // last: HealMarkAdmit needs it
  DisplayString("heal mark: bitmaps ");
  DisplayUint64(words * 8);
  DisplayString(" bytes each over S ");
  DisplayUint64(mapped >> 20);
  DisplayString(" MiB, groups ");
  DisplayUint64(gHealMark.groups);
  DisplayString(", logs ");
  DisplayUint64(gSetupCpus);
  DisplayString("\n");
}

uint64_t* HealMarkBits() { return gHealMark.marks; }
uint64_t* HealMarkGrey() { return gHealMark.grey; }

const HealLogEntry* HealMarkLog(uint64_t c, uint64_t* n) {
  *n = c < kHealCpus ? HealLoad64(&gHealMarkCpu[c].logn) : 0;
  return c < kHealCpus ? gHealMark.logs[c] : nullptr;
}

bool HealMarkBegin(uint64_t gen) {
  if (gHealMark.marks == nullptr) PANIC("heal mark: HealMarkBegin before HealMarkSetup");
  if (gen == 0 || gen <= gHealMark.gen || (gFirstGen != 0 && gen - gFirstGen >= 0xFFFF)) {
    PANIC("heal mark: a generation not past the last, or 0xFFFF past the first (the young tags would repeat)");
  }
  if (gFirstGen == 0) gFirstGen = gen;
  // HealCycleBegin PANICs unless the last cycle ended and a round followed: no body runs, so the
  // rows and words below are this thread's alone until the open bit is set.
  HealStore64(&gHealMark.tams, 0);
  HealStore64(&gHealMark.arm, 0);
  gHealMark.gen = gen;
  for (uint64_t c = 0; c < kHealCpus; ++c) {
    gHealMarkCpu[c].late_pre = 0;
    gHealMarkCpu[c].late_dup = 0;
    gHealMarkCpu[c].young = 0;
    gHealMarkCpu[c].logn = 0;
  }
  HealCycleDesc d;
  d.lo = gHealMark.sbase;
  d.hi = gHealMark.sbase + gHealMark.mapped;
  d.bases = nullptr;
  d.marks = gHealMark.marks;
  d.grey = gHealMark.grey;
  d.start = gen;
  d.good = HealLoad64(&gGcPhase) & kColourMask;
  d.push = kHealPushMark;
  d.cap = kHealLogEntries;
  d.logs = gHealMark.logs;
  return HealCycleBegin(d);
}

void HealMarkTams(uint64_t gen) {
  if (gen == 0 || gen != gHealMark.gen) PANIC("heal mark: HealMarkTams for a generation that is not the cycle's");
  HealStore64(&gHealMark.tams, gen);
}

void HealMarkTake(uint32_t cpu, uint64_t base, uint64_t groups) {
  // heap_x64's takes, after the group or run is the caller's: the trusted record of the CPU's
  // block, and the young stamp of every group taken once the TAMS records are armed (an object in
  // it is allocated after h1c, so young from the group's start).
  const uint64_t sbase = gHealMark.sbase;
  if (gHealMark.marks == nullptr) return;  // before HealMarkSetup: no cycle yet, nothing young
  if (base < sbase || base - sbase >= gHealMark.mapped ||
      (base - sbase) % kBlockBytes != 0 || groups > gHealMark.groups - (base - sbase) / kBlockBytes) {
    PANIC("heal mark: a take that is not whole groups of S");
  }
  if (groups == 1 && cpu < kHealCpus) HealStore64(&gHealMarkCpu[cpu].block, base);
  const uint64_t tams = HealLoad64(&gHealMark.tams);
  if (tams == 0) return;
  const uint64_t tag = HealMarkTag(tams);
  for (uint64_t g = (base - sbase) / kBlockBytes, k = 0; k < groups; ++k) {
    uint64_t* const y = &gHealMark.ythr[g + k];
    if ((HealLoad64(y) >> 48) != tag) HealStore64(y, tag << 48 | (sbase + (g + k) * kBlockBytes));
  }
}

void HealMarkPlace() {
  const uint64_t tams = HealLoad64(&gHealMark.tams), c = ThisCpuIndex();
  if (tams == 0 || c >= kHealCpus) return;
  HealMarkCpu& row = gHealMarkCpu[c];
  if (row.tams_gen == tams) return;
  // The first Place since HealMarkTams (or the marker's round handler): this CPU's TAMS is its
  // cursor in the block heap_x64 last gave it (HealMarkTake's record, not the unit-visible bounds).
  // No block: nothing to record. A group already stamped for tams was taken after h1c: young
  // from its start, kept.
  row.tams_gen = tams;
  const uint64_t start = HealLoad64(&row.block);
  if (start == 0) return;
  uint64_t* const y = &gHealMark.ythr[(start - gHealMark.sbase) / kBlockBytes];
  if ((HealLoad64(y) >> 48) == HealMarkTag(tams)) return;
  const AllocBlock* b = reinterpret_cast<const AllocBlock*>(readgsqword(offsetof(Cpu, alloc_block)));
  const uint64_t cur = HealLoad64(&b->cur);
  // A cursor outside the block gives the block's end: nothing in it young (the FAIL direction).
  // A cursor inside it but below the true one is not detected here: the cursor word is the only
  // record of it (heap_x64.h, AllocBlock); HeapBlockOk bounds it, nothing orders it.
  HealStore64(y, HealMarkTag(tams) << 48 | (cur >= start && cur <= start + kBlockBytes ? cur : start + kBlockBytes));
}

void HealMarkArm(uint64_t gen) {
  if (gen == 0 || gen != gHealMark.gen) PANIC("heal mark: HealMarkArm for a generation that is not the cycle's");
  HealStore64(&gHealMark.arm, gen);
#if KRAKEN_SMP_ROUNDS
  // Bodies run with interrupts masked: after the round none that read the old arm word runs.
  CpuRound(&HealRoundNop, nullptr);
#elif !(defined(KRAKEN_HEAL_SELFTEST) && KRAKEN_HEAL_SELFTEST)
  // Without rounds only the heal self-test, whose one thread is the only healer, may arm: anywhere
  // else a body on another CPU could still hold the old arm word (the marker's images have rounds).
  if (gSetupCpus > 1) PANIC("heal mark: HealMarkArm with more than one CPU and no rounds (KRAKEN_SMP_ROUNDS)");
#endif
}

void HealMarkDisarm() { HealStore64(&gHealMark.arm, 0); }

uint64_t HealMarkLate() { return SumRows(&HealMarkCpu::late_pre) - SumRows(&HealMarkCpu::late_dup); }

uint64_t HealMarkYoungCount() { return SumRows(&HealMarkCpu::young); }
