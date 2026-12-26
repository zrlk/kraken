/*
 * Kraken EFI stub, x86-64: the mark-mode heal's non-leaf part (heal_mark_x64.h): the setup of the words the
 * mark-mode leaf reads, the cycle's begin, the rollover to the next generation, the TAMS records,
 * the late counter's arm and its sums.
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
uint64_t gWords;      // the bitmaps' length in words

// bytes of zeroed pages (AllocatePages zeroes them).
template <typename T>
T* Pages(uint64_t bytes) {
  return reinterpret_cast<T*>(AllocatePages((bytes + 4095) / 4096));
}

// Sum of field f over every CPU's row of set s, each by one load (exact once no body runs).
uint64_t SumRows(const HealMarkSet& s, uint64_t HealMarkRow::*f) {
  uint64_t t = 0;
  for (uint64_t c = 0; c < kHealCpus; ++c) t += HealLoad64(&(s.rows[c].*f));
  return t;
}

void NoSetCheck() {
  if (HealLoad64(&gHealMark.noset) != 0) PANIC("heal mark: a heal under a colour with no set");
}

// The set serving the phase word's colour now, PANIC if none (the trusted entries' view).
HealMarkSet& Published() {
  NoSetCheck();
  HealMarkSet* const s = HealMarkSetOfColour(HealLoad64(&gGcPhase) & kColourMask);
  if (s == nullptr) {
    PANIC("heal mark: no set serves the phase colour (a publish without a rollover)");
    for (;;) {
    }
  }
  return *s;
}

// Generation gen's set, PANIC if neither set holds it.
HealMarkSet& OfGen(uint64_t gen) {
  NoSetCheck();
  for (HealMarkSet& s : gHealMark.sets) {
    if (gen != 0 && HealLoad64(&s.colour) != 0 && HealLoad64(&s.gen) == gen) return s;
  }
  PANIC("heal mark: a generation neither set holds");
  for (;;) {
  }
}

// A round: no body that loaded an older word still runs (bodies are masked). Without rounds only
// the heal self-test, whose one thread is the only healer, may go on with more than one CPU:
// false otherwise (the caller PANICs).
bool Round() {
#if KRAKEN_SMP_ROUNDS
  CpuRound(&HealRoundNop, nullptr);
  return true;
#elif !(defined(KRAKEN_HEAL_SELFTEST) && KRAKEN_HEAL_SELFTEST)
  return gSetupCpus <= 1;
#else
  return true;
#endif
}

}  // namespace

void HealMarkSetup(uint32_t cpus) {
  if (gHealMark.sets[0].marks != nullptr) PANIC("heal mark: HealMarkSetup twice");
  const uint64_t sbase = HeapSBase(), mapped = HeapMappedBytes();
  if (sbase == 0 || mapped == 0 || sbase % kBlockBytes != 0 || mapped % kBlockBytes != 0 ||
      ((sbase + mapped) & ~kHealMarkThrMask) != 0) {
    PANIC("heal mark: HealMarkSetup before HeapSetup, or S not whole groups below 2^48");
  }
  gWords = (mapped / 8 + 63) / 64;  // one bit per word of S
  gHealMark.sbase = sbase;
  gHealMark.mapped = mapped;
  gHealMark.groups = mapped / kBlockBytes;
  gHealMark.ythr = Pages<uint64_t>(gHealMark.groups * 8);
  gSetupCpus = cpus < kHealCpus ? cpus : kHealCpus;
  for (HealMarkSet& s : gHealMark.sets) {
    s.grey = Pages<uint64_t>(gWords * 8);
    for (uint32_t c = 0; c < gSetupCpus; ++c) s.logs[c] = Pages<HealLogEntry>(kHealLogEntries * sizeof(HealLogEntry));
  }
  gHealMark.sets[1].marks = Pages<uint64_t>(gWords * 8);
  gHealMark.sets[0].marks = Pages<uint64_t>(gWords * 8);  // last: HealMarkAdmit and the setup test need it
  DisplayString("heal mark: bitmaps ");
  DisplayUint64(gWords * 8);
  DisplayString(" bytes each over S ");
  DisplayUint64(mapped >> 20);
  DisplayString(" MiB, groups ");
  DisplayUint64(gHealMark.groups);
  DisplayString(", logs ");
  DisplayUint64(gSetupCpus);
  DisplayString(", sets 2\n");
}

uint64_t* HealMarkBitsOf(uint64_t gen) { return OfGen(gen).marks; }
uint64_t* HealMarkGreyOf(uint64_t gen) { return OfGen(gen).grey; }

const HealLogEntry* HealMarkLogOf(uint64_t gen, uint64_t c, uint64_t* n) {
  HealMarkSet& s = OfGen(gen);
  *n = c < kHealCpus ? HealLoad64(&s.rows[c].logn) : 0;
  return c < kHealCpus ? s.logs[c] : nullptr;
}

uint64_t HealMarkLateOf(uint64_t gen) {
  HealMarkSet& s = OfGen(gen);
  return SumRows(s, &HealMarkRow::late_pre) - SumRows(s, &HealMarkRow::late_dup);
}

uint64_t HealMarkYoungCountOf(uint64_t gen) { return SumRows(OfGen(gen), &HealMarkRow::young); }

uint64_t* HealMarkBits() { return Published().marks; }
uint64_t* HealMarkGrey() { return Published().grey; }
const HealLogEntry* HealMarkLog(uint64_t c, uint64_t* n) { return HealMarkLogOf(Published().gen, c, n); }
uint64_t HealMarkLate() { return HealMarkLateOf(Published().gen); }
uint64_t HealMarkYoungCount() { return HealMarkYoungCountOf(Published().gen); }

bool HealMarkBegin(uint64_t gen) {
  HealMarkSet& s = gHealMark.sets[0];
  if (s.marks == nullptr) PANIC("heal mark: HealMarkBegin before HealMarkSetup");
  if (gFirstGen != 0) PANIC("heal mark: HealMarkBegin twice (the mark cycle never ends; HealMarkRollover)");
  if (gen == 0) PANIC("heal mark: HealMarkBegin for generation 0");
  // HealCycleBegin PANICs unless the last cycle ended and a round followed: no body runs, so set 0
  // is this thread's alone until the open bit is set.
  const uint64_t colour = HealLoad64(&gGcPhase) & kColourMask;
  s.gen = gen;
  s.tams = 0;
  s.arm = 0;
  HealStore64(&s.colour, colour);
  HealCycleDesc d;
  d.lo = gHealMark.sbase;
  d.hi = gHealMark.sbase + gHealMark.mapped;
  d.bases = nullptr;
  d.marks = s.marks;
  d.grey = s.grey;
  d.start = gen;
  d.good = colour;
  d.push = kHealPushMark;
  d.cap = kHealLogEntries;
  d.logs = s.logs;
  gHealMark.begin_gen = gen;
  const bool begun = HealCycleBegin(d);
  gHealMark.begin_gen = 0;
  if (!begun) {
    HealStore64(&s.colour, 0);
    s.gen = 0;
    return false;
  }
  gFirstGen = gen;
  return true;
}

void HealMarkRollover(uint64_t gen, uint64_t colour, uint64_t drained_logn, uint64_t drained_greyn) {
  if (gFirstGen == 0) PANIC("heal mark: HealMarkRollover before HealMarkBegin");
  HealMarkSet& cur = Published();
  if (gen != HealLoad64(&cur.gen) + 1 || gen - gFirstGen >= 0xFFFF) {
    PANIC("heal mark: a rollover not to the next generation, or 0xFFFF past the first (the young tags would repeat)");
  }
  const uint64_t phase_colour = HealLoad64(&gGcPhase) & kColourMask;
  if (colour == 0 || (colour & ~kColourMask) != 0 || (colour & (colour - 1)) != 0 || colour == phase_colour ||
      colour == HealLoad64(&cur.colour)) {
    PANIC("heal mark: a rollover colour that is not one fresh colour bit");
  }
  // 0. The published set's pushes are exactly the ones the marker drained.
  if (SumRows(cur, &HealMarkRow::logn) != drained_logn || SumRows(cur, &HealMarkRow::greyn) != drained_greyn) {
    PANIC("heal mark: the drained count is not the set's pushes (a termination miss)");
  }
  cur.final_logn = drained_logn;
  cur.final_greyn = drained_greyn;
  // 1. No body that chose the idle set (by a colour two flips old) still runs.
  if (!Round()) PANIC("heal mark: HealMarkRollover with more than one CPU and no rounds (KRAKEN_SMP_ROUNDS)");
  // 2. The idle set: its late appends checked, then zeroed and given the generation, its colour last.
  HealMarkSet& idle = &cur == &gHealMark.sets[0] ? gHealMark.sets[1] : gHealMark.sets[0];
  if (HealLoad64(&idle.colour) != 0 &&
      (SumRows(idle, &HealMarkRow::logn) != idle.final_logn || SumRows(idle, &HealMarkRow::greyn) != idle.final_greyn)) {
    PANIC("heal mark: a push into a set after its generation was drained (a termination miss)");
  }
  for (uint64_t w = 0; w < gWords; ++w) {
    HealStore64(&idle.marks[w], 0);
    HealStore64(&idle.grey[w], 0);
  }
  for (uint64_t c = 0; c < kHealCpus; ++c) idle.rows[c] = HealMarkRow{};
  idle.final_logn = 0;
  idle.final_greyn = 0;
  idle.tams = 0;
  idle.arm = 0;
  idle.gen = gen;
  HealStore64(&idle.colour, colour);  // last: a body that loads the published colour finds the set prepared
}

void HealMarkTams(uint64_t gen) {
  HealMarkSet& s = Published();
  if (gen == 0 || gen != HealLoad64(&s.gen)) PANIC("heal mark: HealMarkTams for a generation that is not the published colour's set's");
  HealStore64(&s.tams, gen);
}

void HealMarkTake(uint32_t cpu, uint64_t base, uint64_t groups, bool is_block) {
  // heap_x64's takes, after the group or run is the caller's: HeapTakeBlock's (is_block) is the
  // trusted record of the CPU's block (a run, even of one group, is not); every group taken once the
  // published set's TAMS records are armed is stamped young (allocated after h1c, young from its start).
  const uint64_t sbase = gHealMark.sbase;
  if (gHealMark.sets[0].marks == nullptr) return;  // before HealMarkSetup: no cycle yet, nothing young
  if (base < sbase || base - sbase >= gHealMark.mapped ||
      (base - sbase) % kBlockBytes != 0 || groups > gHealMark.groups - (base - sbase) / kBlockBytes) {
    PANIC("heal mark: a take that is not whole groups of S");
  }
  if (is_block && groups == 1 && cpu < kHealCpus) HealStore64(&gHealMarkCpu[cpu].block, base);
  if (gFirstGen == 0) return;  // before HealMarkBegin: no set is published yet
  const uint64_t colour = HealLoad64(&gGcPhase) & kColourMask;
  const HealMarkSet* const s = HealMarkSetOfColour(colour);
  if (s == nullptr) {  // as the push: nothing stamped, recorded, every later trusted entry PANICs
    HealStore64(&gHealMark.noset, colour | 1);
    return;
  }
  const uint64_t tams = HealLoad64(&s->tams);
  if (tams == 0) return;
  const uint64_t tag = HealMarkTag(tams);
  for (uint64_t g = (base - sbase) / kBlockBytes, k = 0; k < groups; ++k) {
    uint64_t* const y = &gHealMark.ythr[g + k];
    if ((HealLoad64(y) >> 48) != tag) HealStore64(y, tag << 48 | (sbase + (g + k) * kBlockBytes));
  }
}

void HealMarkPlace() {
  const uint64_t c = ThisCpuIndex();
  if (gFirstGen == 0 || c >= kHealCpus) return;
  const uint64_t colour = HealLoad64(&gGcPhase) & kColourMask;
  const HealMarkSet* const s = HealMarkSetOfColour(colour);
  if (s == nullptr) {
    HealStore64(&gHealMark.noset, colour | 1);
    return;
  }
  const uint64_t tams = HealLoad64(&s->tams);
  if (tams == 0) return;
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
  HealMarkSet& s = Published();
  if (gen == 0 || gen != HealLoad64(&s.gen)) PANIC("heal mark: HealMarkArm for a generation that is not the published colour's set's");
  HealStore64(&s.arm, gen);
  // Bodies run with interrupts masked: after the round none that read the old arm word runs.
  if (!Round()) PANIC("heal mark: HealMarkArm with more than one CPU and no rounds (KRAKEN_SMP_ROUNDS)");
}

void HealMarkDisarm() {
  for (HealMarkSet& s : gHealMark.sets) HealStore64(&s.arm, 0);
}
