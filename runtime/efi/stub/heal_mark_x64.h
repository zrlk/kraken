/*
 * Kraken EFI stub, x86-64: slot 38's mark-mode push without DOMAINS, the young table and the
 * late-mark counter (built only in the marker's test image, GC_MARKER_TEST=2 with
 * COLOURS=1 and DOMAINS=0). Included only at the end of heal_x64.h.
 *
 * Trusted, because the leaf LOCK-BTSes through the bitmaps named here: this file owns them.
 * HealMarkSetup (heal_mark_x64.cc, once after HeapSetup) allocates the mark and grey bitmaps, the
 * young table and the per-CPU logs itself, so no untrusted caller supplies a pointer the leaf
 * writes through. HealCycleBegin admits a mark descriptor without DOMAINS only when every word of
 * it is this file's (HealMarkAdmit, KRAKEN_HEAL_MARK_ADMIT on its refusal line), which is what
 * HealMarkBegin builds. heal_x64.cc's Push calls HealMarkPush through KRAKEN_HEAL_MARK_PUSH on its
 * count line; every other image expands that macro to the count itself.
 *
 * The push of a (a header h = a - 8 in S's mapped part):
 *   1. h outside [sbase, sbase + mapped) or misaligned: the outside count, nothing else.
 *   2. h young (HealMarkIsYoung: allocated this generation after its CPU's TAMS): the young count,
 *      no late test, no bit (the write-back still recolours).
 *   3. armed (arm == gen): a plain load of h's mark bit; clear -> late_pre += 1, BEFORE the LOCK
 *      BTS (the increment is globally visible before the bit: a locked instruction drains the
 *      store buffer, SDM Vol 3A §9.2.3; heal_ord_x64.asm).
 *   4. LOCK BTS of h's mark bit. Old 1: dups (and late_dup += 1 if step 3 counted: the bit was set
 *      between the load and the BTS, so it was no late mark). Won: {a, 0} appended to this CPU's
 *      log if it has room, else h's grey bit and the overflow count.
 * late = sum(late_pre) - sum(late_dup) (HealMarkLate), exact once no body runs (after a round).
 * Generations: HealMarkBegin takes them strictly increasing and PANICs once one is 0xFFFF or more
 * past the first, so no two cycles of a boot share a young tag (HealMarkTag).
 */
#ifndef KRAKEN_EFI_HEAL_MARK_X64_H_
#define KRAKEN_EFI_HEAL_MARK_X64_H_

#include <stddef.h>  // offsetof
#include <stdint.h>  // clang's own header

#include "heal_ord_x64.h"  // HealLoad64, HealIncLocal64, HealBts64
#include "heap_x64.h"      // kBlockBytes
#include "x64.h"           // Cpu, readgsdword

/* The words the leaf reads; written only by heal_mark_x64.cc (setup, begin, arm, TAMS). */
struct HealMarkWords {
  uint64_t sbase, mapped;  // S's mapped part, from heap_x64 at setup
  uint64_t* marks;         // one bit per word of [sbase, sbase + mapped)
  uint64_t* grey;          // the same shape: a won bit no log had room for
  uint64_t* ythr;          // one word per group of S: HealMarkTag(gen) << 48 | thr
  uint64_t groups;         // mapped / kBlockBytes
  uint64_t gen;            // HealMarkBegin's generation (the cycle's start word), nonzero
  uint64_t tams;           // the generation whose TAMS records Place takes (HealMarkTams), 0 none
  uint64_t arm;            // the generation the check armed (HealMarkArm), 0 disarmed
  HealLogEntry* logs[kHealCpus];  // kHealLogEntries entries each, for the CPUs setup saw; else null
};
/* One row per CPU by the dense index, each on its own line; only its own CPU writes it. */
struct alignas(64) HealMarkCpu {
  uint64_t late_pre, late_dup, young, logn;
  uint64_t tams_gen;  // the generation whose TAMS this CPU recorded (HealMarkPlace)
  uint64_t block;     // the group heap_x64 last gave this CPU as its block (HealMarkTake), 0 none
};
extern HealMarkWords gHealMark;
extern HealMarkCpu gHealMarkCpu[kHealCpus];

constexpr uint64_t kHealMarkThrMask = (uint64_t{1} << 48) - 1;  // S addresses fit in 48 bits
/* gen's 16-bit tag, never 0 (a zeroed ythr word is young for no generation). */
constexpr uint64_t HealMarkTag(uint64_t gen) { return gen % 0xFFFF + 1; }

/* young(h) for generation gen: h's group was stamped this generation and h is at or past its
   threshold (the CPU's TAMS, or the group's start for a group taken after it). h in S. */
__attribute__((always_inline)) inline bool HealMarkIsYoung(uint64_t h, uint64_t gen) {
  const uint64_t y = HealLoad64(&gHealMark.ythr[(h - gHealMark.sbase) / kBlockBytes]);
  return (y >> 48) == HealMarkTag(gen) && h >= (y & kHealMarkThrMask);
}

/* Push's count field for a under push mode `push`: `count` in count mode; in mark mode the mark
   path above, and the field to count (nullptr: counted here, young). Interrupts masked (the leaf). */
__attribute__((always_inline)) inline uint64_t HealCounts::*HealMarkPush(uint64_t a, uint64_t push,
                                                                         uint64_t HealCounts::*count) {
  if (push != kHealPushMark) return count;
  const uint64_t h = a - 8, sbase = gHealMark.sbase;
  if ((h & 7) != 0 || h < sbase || h - sbase >= gHealMark.mapped) return &HealCounts::outside;
  const uint64_t gen = gHealMark.gen;
  const uint64_t c = readgsdword(offsetof(Cpu, index));
  HealMarkCpu* row = c < kHealCpus ? &gHealMarkCpu[c] : nullptr;  // none past: the MADT walk
  if (HealMarkIsYoung(h, gen)) {
    if (row != nullptr) HealIncLocal64(&row->young);
    return nullptr;
  }
  const uint64_t k = (h - sbase) / 8;
  const bool pre = row != nullptr && HealLoad64(&gHealMark.arm) == gen &&
                   (HealLoad64(&gHealMark.marks[k / 64]) >> (k % 64) & 1) == 0;
  if (pre) HealIncLocal64(&row->late_pre);  // before the BTS (step 3)
  if (HealBts64(gHealMark.marks, k) != 0) {
    if (pre) HealIncLocal64(&row->late_dup);
    return &HealCounts::dups;
  }
  HealLogEntry* log = row != nullptr ? gHealMark.logs[c] : nullptr;
  const uint64_t i = row != nullptr ? row->logn : 0;
  if (log != nullptr && i < kHealLogEntries) {
    log[i].a = a;
    log[i].rec = 0;
    row->logn = i + 1;
    return &HealCounts::pushes;
  }
  HealBts64(gHealMark.grey, k);
  return &HealCounts::overflow;
}

/* HealCycleBegin's admission of a mark descriptor without DOMAINS: HealMarkBegin's words only. */
inline bool HealMarkAdmit(const HealCycleDesc& d) {
  return d.push == kHealPushMark && gHealMark.marks != nullptr && d.start != 0 && d.start == gHealMark.gen &&
         d.lo == gHealMark.sbase && d.hi == gHealMark.sbase + gHealMark.mapped && d.bases == nullptr &&
         d.marks == gHealMark.marks && d.grey == gHealMark.grey && d.logs == gHealMark.logs;
}

/* Once on the BSP after HeapSetup, before the APs run (debug.h KRAKEN_HEAL_MARK_INIT); PANICs if
   called twice or before HeapSetup. cpus: the CPUs that get a log. */
void HealMarkSetup(uint32_t cpus);
/* The mark and grey bitmaps (the marker's bitmap reader and the independent check read the bits through these). */
uint64_t* HealMarkBits();
uint64_t* HealMarkGrey();
/* CPU c's log this cycle and its entries (*n). The marker drains them (and the grey bits): it
   charges and scans each entry's object without re-testing its bit (a won bit is the heal's push).
   HealCountsNow().pushes + .overflow counts every push since HealMarkBegin (for termination). */
const HealLogEntry* HealMarkLog(uint64_t c, uint64_t* n);
/* Publishes a mark-mode cycle for generation gen (nonzero, past the last; see above) with
   HealCycleBegin: the colour is the phase word's, every pointer this file's; the TAMS records and
   the late counter start disarmed, the rows at 0. The bitmaps are the marker's to clear before.
   False if HealCycleBegin refused. Thread context, under HealCycleBegin's rules (its PANICs). */
bool HealMarkBegin(uint64_t gen);
/* From now on the first Place on each CPU records its TAMS for gen (the marker calls it once h1c
   is complete: the values are trusted, the timing is not). */
void HealMarkTams(uint64_t gen);
/* heap_x64's hook in HeapTakeBlock (groups 1) and HeapAllocRun (the run's groups), after the take:
   the CPU's block record, and once HealMarkTams armed the records, every taken group young from its
   start. PANICs on a range that is not whole groups of S. */
void HealMarkTake(uint32_t cpu, uint64_t base, uint64_t groups);
/* Place's hook (runtime_x64.cc, interrupts masked): this CPU's TAMS record in the block of its
   HealMarkTake record. No write while the CPU has no block. Also callable from the marker's
   round handler (masked, on its own CPU): it records a pending TAMS (a CPU with no Place since
   HealMarkTams), first writer wins; a bump in flight under it lands at or past that TAMS. */
void HealMarkPlace();
/* The late counter: armed for gen (a release store, then a round, so no body that read the old
   arm word still runs; without rounds it PANICs with more than one CPU, but in the heal self-test,
   whose one thread is the only healer), disarmed (also by the next HealMarkBegin),
   and its sum (exact after a round). */
void HealMarkArm(uint64_t gen);
void HealMarkDisarm();
uint64_t HealMarkLate();
uint64_t HealMarkYoungCount();

/* heal_x64.cc's hooks, on its existing lines (heal_x64.h defines them for every other image): Push's
   count line (f in count mode; the mark path in mark mode, nothing more counted for a young one) and
   HealCycleBegin's refusal of mark mode without DOMAINS. */
#define KRAKEN_HEAL_MARK_PUSH(a, push, f)                                \
  do {                                                                   \
    uint64_t HealCounts::*const heal_mark_f = HealMarkPush(a, push, f);  \
    if (heal_mark_f != nullptr) Bump(heal_mark_f);                       \
  } while (0)
#define KRAKEN_HEAL_MARK_ADMIT(d) HealMarkAdmit(d)

#endif  // KRAKEN_EFI_HEAL_MARK_X64_H_
