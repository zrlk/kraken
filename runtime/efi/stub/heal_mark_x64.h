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
 * Generations: HealMarkBegin takes the first; each HealMarkRollover the next (exactly +1), and both
 * PANIC once one is 0xFFFF or more past the first, so no two generations of a boot share a young tag.
 *
 * Across generations (the rollover): the heal cycle HealMarkBegin opened never ends. Two sets of the
 * per-generation words (HealMarkSet: colour, gen, tams, arm, bitmaps, logs, rows) are keyed by colour.
 * The push picks the set whose colour is the phase word's colour, from its own load of the phase word,
 * later in program order than the load HealBody took its colour from (heal_x64.cc), so the set is
 * never older than the colour the body heals to. No set has that colour: no set is written, the
 * sticky word noset records it, and every later trusted entry PANICs (fail-closed: no cycle can end
 * and no reclaim can read a bitmap). HealMarkRollover prepares the idle set (round, zero, new colour)
 * before the caller publishes the colour, and resets nothing after it.
 */
#ifndef KRAKEN_EFI_HEAL_MARK_X64_H_
#define KRAKEN_EFI_HEAL_MARK_X64_H_

#include <stddef.h>  // offsetof
#include <stdint.h>  // clang's own header

#include "heal_ord_x64.h"  // HealLoad64, HealStore64, HealIncLocal64, HealBts64
#include "heap_x64.h"      // kBlockBytes
#include "runtime_x64.h"   // gGcPhase (the phase word, already read by the leaf: heal_x64.cc)
#include "windows_x64.h"   // kColourMask
#include "x64.h"           // Cpu, readgsdword

/* One CPU's counts for one set, on its own line; only its own CPU writes it (its bodies, masked). */
struct alignas(64) HealMarkRow {
  uint64_t late_pre, late_dup, young, logn;
  uint64_t greyn;  // won BTSes that set a grey bit (the log full): a grey bit is set at most once per object per set
};
/* One generation's words. The pointers are HealMarkSetup's, fixed for the boot; colour, gen, tams,
   arm and the rows are rewritten only by HealMarkBegin (set 0) and HealMarkRollover (the idle set),
   before the colour is published, and tams/arm by HealMarkTams/HealMarkArm for the published set. */
struct HealMarkSet {
  uint64_t colour;  // the phase colour this set serves (one bit of kColourMask), 0 never used
  uint64_t gen;     // its generation
  uint64_t tams;    // the generation whose TAMS records Place takes (HealMarkTams), 0 none
  uint64_t arm;     // the generation the late check armed (HealMarkArm), 0 disarmed
  uint64_t* marks;  // one bit per word of [sbase, sbase + mapped)
  uint64_t* grey;   // the same shape: a won bit no log had room for
  uint64_t final_logn, final_greyn;  // the totals the marker declared drained (HealMarkRollover step 0)
  HealLogEntry* logs[kHealCpus];     // kHealLogEntries entries each, for the CPUs setup saw; else null
  HealMarkRow rows[kHealCpus];
};
/* The words the leaf reads; written only by heal_mark_x64.cc. */
struct HealMarkWords {
  uint64_t sbase, mapped;  // S's mapped part, from heap_x64 at setup
  uint64_t* ythr;          // one word per group of S: HealMarkTag(gen) << 48 | thr
  uint64_t groups;         // mapped / kBlockBytes
  uint64_t noset;          // sticky: nonzero once a push or take found no set for the phase colour
  uint64_t begin_gen;      // nonzero only inside HealMarkBegin: the generation HealMarkAdmit admits
  HealMarkSet sets[2];
};
/* One row per CPU by the dense index (shared by both sets); only its own CPU writes it. */
struct alignas(64) HealMarkCpu {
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

/* The set serving the phase colour c (an exact match), or nullptr: never a default. */
__attribute__((always_inline)) inline HealMarkSet* HealMarkSetOfColour(uint64_t c) {
  if (c != 0 && HealLoad64(&gHealMark.sets[0].colour) == c) return &gHealMark.sets[0];
  if (c != 0 && HealLoad64(&gHealMark.sets[1].colour) == c) return &gHealMark.sets[1];
  return nullptr;
}

/* Push's count field for a under push mode `push`: `count` in count mode; in mark mode the mark
   path above, and the field to count (nullptr: counted here, young). Interrupts masked (the leaf). */
__attribute__((always_inline)) inline uint64_t HealCounts::*HealMarkPush(uint64_t a, uint64_t push,
                                                                         uint64_t HealCounts::*count) {
  if (push != kHealPushMark) return count;
  const uint64_t h = a - 8, sbase = gHealMark.sbase;
  if ((h & 7) != 0 || h < sbase || h - sbase >= gHealMark.mapped) return &HealCounts::outside;
  // The set: from this load of the phase word, after HealBody's (the colour healed to), so never older.
  const uint64_t colour = HealLoad64(&gGcPhase) & kColourMask;
  HealMarkSet* const s = HealMarkSetOfColour(colour);
  if (s == nullptr) {  // a colour no set serves: nothing marked, recorded; every later trusted entry PANICs
    HealStore64(&gHealMark.noset, colour | 1);
    return &HealCounts::outside;
  }
  const uint64_t gen = HealLoad64(&s->gen);
  const uint64_t c = readgsdword(offsetof(Cpu, index));
  HealMarkRow* row = c < kHealCpus ? &s->rows[c] : nullptr;  // none past: the MADT walk
  if (HealMarkIsYoung(h, gen)) {
    if (row != nullptr) HealIncLocal64(&row->young);
    return nullptr;
  }
  uint64_t* const marks = s->marks;
  const uint64_t k = (h - sbase) / 8;
  const bool pre = row != nullptr && HealLoad64(&s->arm) == gen &&
                   (HealLoad64(&marks[k / 64]) >> (k % 64) & 1) == 0;
  if (pre) HealIncLocal64(&row->late_pre);  // before the BTS (step 3)
  if (HealBts64(marks, k) != 0) {
    if (pre) HealIncLocal64(&row->late_dup);
    return &HealCounts::dups;
  }
  HealLogEntry* log = row != nullptr ? s->logs[c] : nullptr;
  const uint64_t i = row != nullptr ? row->logn : 0;
  if (log != nullptr && i < kHealLogEntries) {
    log[i].a = a;
    log[i].rec = 0;
    row->logn = i + 1;
    return &HealCounts::pushes;
  }
  HealBts64(s->grey, k);
  if (row != nullptr) HealIncLocal64(&row->greyn);
  return &HealCounts::overflow;
}

/* HealCycleBegin's admission of a mark descriptor without DOMAINS: HealMarkBegin's words only, and
   only while HealMarkBegin runs (begin_gen): set 0, its colour the descriptor's. */
inline bool HealMarkAdmit(const HealCycleDesc& d) {
  const HealMarkSet& s = gHealMark.sets[0];
  return d.push == kHealPushMark && s.marks != nullptr && gHealMark.begin_gen != 0 && d.start == gHealMark.begin_gen &&
         d.start == s.gen && d.good == s.colour && d.lo == gHealMark.sbase &&
         d.hi == gHealMark.sbase + gHealMark.mapped && d.bases == nullptr && d.marks == s.marks &&
         d.grey == s.grey && d.logs == s.logs;
}

/* Once on the BSP after HeapSetup, before the APs run (debug.h KRAKEN_HEAL_MARK_INIT); PANICs if
   called twice or before HeapSetup. cpus: the CPUs that get a log (in each set). */
void HealMarkSetup(uint32_t cpus);
/* Publishes the mark-mode cycle for the boot's first generation gen (nonzero) with HealCycleBegin,
   on set 0: its colour is the phase word's, every pointer this file's, the TAMS records and the late
   counter disarmed, the rows at 0. The cycle never ends after it (HealMarkRollover moves to the
   next generation); a second HealMarkBegin PANICs. False if HealCycleBegin refused (nothing kept).
   Thread context, under HealCycleBegin's rules (its PANICs). */
bool HealMarkBegin(uint64_t gen);
/* The next generation gen (the published set's + 1) under colour (one bit of kColourMask, neither
   the phase word's nor the published set's), for the flipper, before it publishes colour:
     0. PANIC unless the published set's sum of logn and of greyn are drained_logn and drained_greyn
        (every push the marker drained: an undrained append is a termination miss, never a race);
        records them as that set's final totals;
     1. a round (no body that chose the idle set by an older colour still runs; without rounds it
        PANICs with more than one CPU, but in the heal self-test);
     2. PANIC unless the idle set's totals still equal its final totals (an append after its step 0,
        before the next publish, is the same miss); zero its bitmaps and rows, set its gen, tams 0,
        arm 0, and last its colour.
   Nothing is reset after the caller's publish. PANICs while noset, and as HealMarkBegin past 0xFFFF. */
void HealMarkRollover(uint64_t gen, uint64_t colour, uint64_t drained_logn, uint64_t drained_greyn);
/* Generation gen's set's words (gen one of the two sets'); each PANICs otherwise or while noset.
   The marker binds its bitmap reader to HealMarkBitsOf(gen) per generation and drains only the
   published generation's logs and grey bits. */
uint64_t* HealMarkBitsOf(uint64_t gen);
uint64_t* HealMarkGreyOf(uint64_t gen);
/* CPU c's log in generation gen's set and its entries (*n). The marker charges and scans each
   entry's object without re-testing its bit (a won bit is the heal's push). */
const HealLogEntry* HealMarkLogOf(uint64_t gen, uint64_t c, uint64_t* n);
uint64_t HealMarkLateOf(uint64_t gen);
uint64_t HealMarkYoungCountOf(uint64_t gen);
/* The same for the published colour's set (PANIC if none). */
uint64_t* HealMarkBits();
uint64_t* HealMarkGrey();
const HealLogEntry* HealMarkLog(uint64_t c, uint64_t* n);
uint64_t HealMarkLate();
uint64_t HealMarkYoungCount();
/* From now on the first Place on each CPU records its TAMS for gen, which must be the published
   colour's set's generation (a publish without a rollover is caught here), else PANIC. */
void HealMarkTams(uint64_t gen);
/* heap_x64's hook in HeapTakeBlock (groups 1, is_block) and HeapAllocRun (the run's groups, not a
   block): the CPU's block record (is_block only), and once HealMarkTams armed the published set's
   records, every taken group young from its start. PANICs on a range that is not whole groups of S.
   No set for the phase colour after HealMarkBegin: noset, nothing stamped. */
void HealMarkTake(uint32_t cpu, uint64_t base, uint64_t groups, bool is_block);
/* Place's hook (runtime_x64.cc, interrupts masked): this CPU's TAMS record in the block of its
   HealMarkTake record, for the published set. No write while the CPU has no block. Also callable
   from the marker's round handler (masked, on its own CPU): it records a pending TAMS (a CPU with
   no Place since HealMarkTams), first writer wins; a bump in flight under it lands at or past that TAMS. */
void HealMarkPlace();
/* The late counter of the published set: armed for gen (its generation; a release store, then a
   round, so no body that read the old arm word still runs; without rounds it PANICs with more than
   one CPU, but in the heal self-test), and disarmed. HealMarkLateOf: exact after a round. */
void HealMarkArm(uint64_t gen);
void HealMarkDisarm();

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
