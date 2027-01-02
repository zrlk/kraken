/*
 * Kraken EFI stub, x86-64: slot 38's mark-mode push, the young table and the
 * late-mark counter (built only in the marker's images with COLOURS=1: GC_MARKER=1, with DOMAINS,
 * or GC_MARKER_TEST=2, without). Included only at the end of heal_x64.h.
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
 * Generations: HealMarkBegin takes the first; each HealMarkRollover the next (exactly +1). Young tags
 * repeat every kHealTagPeriod generations; each rollover clears its generation's tag from ythr before the
 * generation is published, so no group reads young for a generation it was not stamped in.
 *
 * Across generations (the rollover): the heal cycle HealMarkBegin opened never ends. Two sets of the
 * per-generation words (HealMarkSet: colour, gen, tams, arm, bitmaps, logs, rows) are keyed by colour.
 * The push picks the set whose colour is the phase word's colour, from its own load of the phase word,
 * later in program order than the load HealBody took its colour from (heal_x64.cc), so the set is
 * never older than the colour the body heals to. No set has that colour: no set is written, the
 * sticky word noset records it, and every later trusted entry PANICs (fail-closed: no cycle can end
 * and no reclaim can read a bitmap). HealMarkRollover prepares the idle set (round, zero, new colour)
 * before the caller publishes the colour, and resets nothing after it.
 *
 * With DOMAINS this is the leaf's only mark mode. Each set also carries the domain cycle-start count
 * of its generation (cstart), which HealMarkBegin and HealMarkRollover read from DomCycleStarts
 * themselves and PANIC unless it is nonzero and greater than the published set's (the marker's
 * DomCycleBegin for that generation came first). HealBody takes the set for the phase colour once
 * (HealMarkSetNow), before its dead_at_start tests, tests against that set's cstart and pushes into
 * that set, so the leaf and the marker test a generation's names against the same start. A log
 * entry is {a, R}, R the record the heal pushed under (heal_x64.cc). As without DOMAINS there is no
 * bases test: an 8-aligned word inside S that is no object's header gets a mark bit (an over-mark),
 * and the marker refuses it at drain, counted (marktrace_x64.h).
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
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  uint64_t last_name;      // the name of this row's last name-only entry (HealMarkNameIn's repeat test)
  uint64_t name_overflow;  // sticky: a dead pair's name found the log full (the generation is INEXACT)
  uint64_t names_closed;   // loads of a dead pair after the set's name window closed (nothing written)
#endif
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
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  uint64_t* lmarks;  // LOS=1: one bit per slot of L (kLosSlots), set by the push of its object's header
  uint64_t* lgrey;   // the same shape: a won L bit no log had room for
#endif
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  uint64_t cstart;  // the domain cycle-start count of its generation (written with gen, before colour)
  uint64_t names_open;  // 1 from the set's begin or rollover until HealMarkNamesClose at its term
#endif
  HealLogEntry* logs[kHealCpus];     // kHealLogEntries entries each, for the CPUs setup saw; else null
  HealMarkRow rows[kHealCpus];
};
/* The words the leaf reads; written only by heal_mark_x64.cc. */
struct HealMarkWords {
  uint64_t sbase, mapped;  // S's mapped part, from heap_x64 at setup
  uint64_t* ythr;          // one word per group of S: HealMarkTag(gen) << 48 | thr
  uint64_t groups;         // mapped / kBlockBytes
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  uint64_t* lyoung;        // LOS=1: one word per slot of L: HealMarkTag(gen) << 48 once published in gen after its TAMS arm
#endif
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
/* gen's 16-bit tag, never 0 (a zeroed ythr word is young for no generation). Tags repeat every
   kHealTagPeriod generations; HealMarkRollover clears the tag a generation takes before it is used again.
   HEAL_TAG_PERIOD=N (build.sh, a test knob, 3 to 0xFFFF) makes the repeat come sooner. */
#if defined(KRAKEN_HEAL_TAG_PERIOD) && KRAKEN_HEAL_TAG_PERIOD
constexpr uint64_t kHealTagPeriod = KRAKEN_HEAL_TAG_PERIOD;
#else
constexpr uint64_t kHealTagPeriod = 0xFFFF;
#endif
#if defined(KRAKEN_HEAL_TAG_NEG) && KRAKEN_HEAL_TAG_NEG && !(defined(KRAKEN_HEAL_TAG_PERIOD) && KRAKEN_HEAL_TAG_PERIOD)
#error "heal mark: HEAL_TAG_NEG needs HEAL_TAG_PERIOD (a test image only)"
#endif
static_assert(kHealTagPeriod >= 3 && kHealTagPeriod <= 0xFFFF, "heal mark: the tag period is 3 to 0xFFFF");
constexpr uint64_t HealMarkTag(uint64_t gen) { return gen % kHealTagPeriod + 1; }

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

/* The mark path above of a in set s (h = a - 8, inside S's mapped part), the entry {a, rec}: the
   field to count (nullptr: counted here, young). Interrupts masked (the leaf). */
__attribute__((always_inline)) inline uint64_t HealCounts::*HealMarkPushIn(HealMarkSet* s, uint64_t a, uint64_t h,
                                                                           uint64_t sbase, uint64_t rec) {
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
    log[i].rec = rec;
    row->logn = i + 1;
    return &HealCounts::pushes;
  }
  HealBts64(s->grey, k);
  if (row != nullptr) HealIncLocal64(&row->greyn);
  return &HealCounts::overflow;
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
  return HealMarkPushIn(s, a, h, sbase, 0);
}

#if defined(KRAKEN_LOS) && KRAKEN_LOS
/* The L mark path in set `set` (nonzero) for an L base a with s the slot holding a - 8, its log entry
   {a, rec}: young if the slot's lyoung tag is the set's generation's (no bit, no late test), else the late
   test, a LOCK BTS of lmarks bit s, a log entry {a, rec} if won and its log has room, else lgrey bit s and
   the overflow count, as for S above. nullptr: counted here (young). Interrupts masked (the leaf). */
__attribute__((always_inline)) inline uint64_t HealCounts::*HealMarkPushLIn(HealMarkSet* set, uint64_t a, uint64_t s,
                                                                            uint64_t rec) {
  const uint64_t gen = HealLoad64(&set->gen);
  const uint64_t c = readgsdword(offsetof(Cpu, index));
  HealMarkRow* row = c < kHealCpus ? &set->rows[c] : nullptr;
  if ((HealLoad64(&gHealMark.lyoung[s]) >> 48) == HealMarkTag(gen)) {
    if (row != nullptr) HealIncLocal64(&row->young);
    return nullptr;
  }
  uint64_t* const marks = set->lmarks;
  const bool pre = row != nullptr && HealLoad64(&set->arm) == gen && (HealLoad64(&marks[s / 64]) >> (s % 64) & 1) == 0;
  if (pre) HealIncLocal64(&row->late_pre);  // before the BTS, as for S
  if (HealBts64(marks, s) != 0) {
    if (pre) HealIncLocal64(&row->late_dup);
    return &HealCounts::dups;
  }
  HealLogEntry* log = row != nullptr ? set->logs[c] : nullptr;
  const uint64_t i = row != nullptr ? row->logn : 0;
  if (log != nullptr && i < kHealLogEntries) {
    log[i].a = a;
    log[i].rec = rec;
    row->logn = i + 1;
    return &HealCounts::pushes;
  }
  HealBts64(set->lgrey, s);
  if (row != nullptr) HealIncLocal64(&row->greyn);
  return &HealCounts::overflow;
}

/* Push's field for an L base a under push mode `push` (heal_x64.cc's PushL: s the slot holding a - 8,
   live its state Live, is_hdr the slot's recorded header a - 8): count mode `count` for a Live slot, else
   outside. Mark mode: outside unless live and is_hdr (with one bit per slot, an interior word that won
   the bit would leave the header's push a dup, never logged); then the mark path above in the phase
   colour's set, its log entry {a, 0}. nullptr: counted here (young). Interrupts masked (the leaf). */
__attribute__((always_inline)) inline uint64_t HealCounts::*HealMarkPushL(uint64_t a, uint64_t s, bool live, bool is_hdr,
                                                                          uint64_t push, uint64_t HealCounts::*count) {
  if (push != kHealPushMark) return live ? count : &HealCounts::outside;
#if defined(KRAKEN_HEAL_NEG) && KRAKEN_HEAL_NEG == 8
  (void)is_hdr;
  if (!live) return &HealCounts::outside;  // HEAL_NEG=no_hdr_test: any word of a Live slot marks (ml3, ml4 FAIL)
#else
  if (!live || !is_hdr) return &HealCounts::outside;
#endif
  const uint64_t colour = HealLoad64(&gGcPhase) & kColourMask;
  HealMarkSet* const set = HealMarkSetOfColour(colour);
  if (set == nullptr) {  // as HealMarkPush: nothing marked, recorded
    HealStore64(&gHealMark.noset, colour | 1);
    return &HealCounts::outside;
  }
  return HealMarkPushLIn(set, a, s, 0);
}
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
/* With DOMAINS, the mark mode's L push (heal_x64.cc's PushL): outside unless live and is_hdr, as above;
   then the mark path in the set HealBody chose (nullptr: none serves the phase colour, recorded by
   HealMarkSetNow, and nothing marked), its log entry {a, rec}. LOS_NEG=l_no_rec (a test build): rec 0. */
__attribute__((always_inline)) inline uint64_t HealCounts::*HealMarkPushLSet(HealMarkSet* set, uint64_t a, uint64_t s,
                                                                             bool live, bool is_hdr, uint64_t rec) {
  // set == nullptr is unreachable in mark mode (HealBody faults on no set first): never a live count.
  if (!live || !is_hdr || set == nullptr) return &HealCounts::outside;
#if defined(KRAKEN_LOS_NEG_l_no_rec) && KRAKEN_LOS_NEG_l_no_rec
  (void)rec;
  return HealMarkPushLIn(set, a, s, 0);
#else
  return HealMarkPushLIn(set, a, s, rec);
#endif
}
#endif
#endif

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
/* The set serving the phase colour, from one load of the phase word after HealBody's (the colour
   healed to), so never older; nullptr when no set serves it, recorded in noset (every later trusted
   entry PANICs). HealBody calls it once, before its dead tests. Interrupts masked (the leaf). */
__attribute__((always_inline)) inline HealMarkSet* HealMarkSetNow() {
  const uint64_t colour = HealLoad64(&gGcPhase) & kColourMask;
  HealMarkSet* const s = HealMarkSetOfColour(colour);
  if (s == nullptr) HealStore64(&gHealMark.noset, colour | 1);
  return s;
}
/* The mark path of a under record rec in the set HealBody chose (s, nonzero). */
__attribute__((always_inline)) inline uint64_t HealCounts::*HealMarkPushSet(HealMarkSet* s, uint64_t a, uint64_t rec) {
  const uint64_t h = a - 8, sbase = gHealMark.sbase;
  if ((h & 7) != 0 || h < sbase || h - sbase >= gHealMark.mapped) return &HealCounts::outside;
  return HealMarkPushIn(s, a, h, sbase, rec);
}
/* A dead pair's name in the set HealBody chose (s, nonzero): the entry {0, name} in this CPU's log,
   with no BTS (a name has no mark bit), which the marker drains as the record's edge alone. Written
   only while s's name window is open (names_open, read in the same masked body as the write, so a
   body that read 1 ends before HealMarkNamesClose's round returns), and not when the row's last
   entry of this kind was the same name (that entry is in this generation's log, drained before its
   term). The field the leaf counts: names for a written entry and for the row's first full log
   (name_overflow, sticky until the row's reset: no grey bit, the generation INEXACT), so names moves
   at most kHealLogEntries + 1 times per row per generation; nullptr for a repeat, a later full log
   or a closed window (names_closed counted). Interrupts masked (the leaf). */
__attribute__((always_inline)) inline uint64_t HealCounts::*HealMarkNameIn(HealMarkSet* s, uint64_t name) {
  const uint64_t c = readgsdword(offsetof(Cpu, index));
  if (c >= kHealCpus) return nullptr;  // none past: the MADT walk
  HealMarkRow* const row = &s->rows[c];
  if (HealLoad64(&s->names_open) == 0) {
    HealIncLocal64(&row->names_closed);
#if !(defined(KRAKEN_HEAL_NEG) && KRAKEN_HEAL_NEG == 10)  // HEAL_NEG=names_never_close: written anyway
    return nullptr;
#endif
  }
  if (row->last_name == name) return nullptr;
  HealLogEntry* const log = s->logs[c];
  const uint64_t i = row->logn;
  if (log != nullptr && i < kHealLogEntries) {
    log[i].a = 0;
    log[i].rec = name;
    row->logn = i + 1;
    row->last_name = name;
#if defined(KRAKEN_HEAL_NEG) && KRAKEN_HEAL_NEG == 9  // HEAL_NEG=name_uncounted: the entry moves no field
    return nullptr;
#else
    return &HealCounts::names;
#endif
  }
#if defined(KRAKEN_HEAL_NEG) && KRAKEN_HEAL_NEG == 11  // HEAL_NEG=names_every_attempt: every full-log load counts
  row->name_overflow = 1;
  return &HealCounts::names;
#else
  if (row->name_overflow != 0) return nullptr;
  row->name_overflow = 1;
  return &HealCounts::names;
#endif
}
#endif

/* HealCycleBegin's admission of a mark descriptor without DOMAINS: HealMarkBegin's words only, and
   only while HealMarkBegin runs (begin_gen): set 0, its colour the descriptor's. */
inline bool HealMarkAdmit(const HealCycleDesc& d) {
  const HealMarkSet& s = gHealMark.sets[0];
  return d.push == kHealPushMark && s.marks != nullptr && gHealMark.begin_gen != 0 && d.start == gHealMark.begin_gen &&
         d.start == s.gen && d.good == s.colour && d.lo == gHealMark.sbase &&
         d.hi == gHealMark.sbase + gHealMark.mapped && d.bases == nullptr && d.marks == s.marks &&
         d.grey == s.grey && d.logs == s.logs
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
         && s.cstart != 0
#endif
      ;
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
   Step 2 also clears from ythr every word that carries gen's tag (left by a group last stamped
   kHealTagPeriod generations back, or a multiple), so no group reads young for gen before it is taken
   or placed in gen. Nothing is reset after the caller's publish. PANICs while noset. */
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
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
/* Generation gen's domain cycle-start count (the start the leaf's dead tests use for it). */
uint64_t HealMarkCycleStartOf(uint64_t gen);
/* The marker's release of a dead pair's heap cell: one 16-byte lock cmpxchg at cell (16-aligned,
   inside S's mapped part, else PANIC) expecting {tgt, name} as the marker read them and writing
   {0, 0}, only if name is an allocated record's name (the leaf's own test) that is dead_at_start
   against the published set's cycle-start count, both tested here and never taken from the caller.
   kHealNullDone: written. kHealNullLost: the cell no longer held that pair (a fresh store won and is
   never overwritten). kHealNullRefused: not a record's name, or not dead at the start; nothing
   written. Any context.
   The start is the PUBLISHED set's, which after a rollover is a later generation's than the one
   whose drain read the pair: a name dead at an earlier start is dead at every later one, and the
   leaf of the published generation treats it as dead too (no read of its target, no write). The
   exchange matches on value: a store of the identical {tgt, dead name} pair after the marker's read
   is nulled as well, which no reader can tell apart (the leaf never follows a dead name). */
constexpr uint64_t kHealNullDone = 0, kHealNullLost = 1, kHealNullRefused = 2;
uint64_t HealMarkNullDeadPair(uint64_t cell, uint64_t name, uint64_t tgt);
#endif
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
/* HealMarkRollover's tag sweeps so far, and the ythr words they cleared. */
void HealMarkTagCounts(uint64_t* sweeps, uint64_t* cleared);
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
/* The name window of the published set, generation gen (else PANIC), closed at the marker's term:
   names_open 0, then a round, so no body that read 1 still runs (without rounds it PANICs with more
   than one CPU, as HealMarkArm). From then on HealMarkNameIn writes nothing in that set. */
void HealMarkNamesClose(uint64_t gen);
/* Generation gen's set (gen one of the two sets', else PANIC): its rows' loads of a dead pair after
   the window closed, and whether any row found the log full for a name (the generation is INEXACT). */
uint64_t HealMarkNamesClosedOf(uint64_t gen);
bool HealMarkNameOverflowOf(uint64_t gen);
#endif
#if defined(KRAKEN_LOS) && KRAKEN_LOS
/* LOS=1: generation gen's L bitmaps (one bit per slot), as HealMarkBitsOf. HealMarkLosPublish is
   heap_x64's hook (KRAKEN_HEAL_MARK_LOS_PUBLISH) after slot s is Live: once HealMarkTams armed the
   published set, s is young for its generation (lyoung). PANICs on s >= kLosSlots. HealMarkRollover
   zeroes the idle set's L bitmaps with its S maps, and clears gen's tag from lyoung as from ythr. */
uint64_t* HealMarkLosBitsOf(uint64_t gen);
uint64_t* HealMarkLosGreyOf(uint64_t gen);
void HealMarkLosPublish(uint64_t s);
/* LOS=1: whether slot s is young for generation gen (its lyoung tag is gen's: published after gen's TAMS
   arm, so the push gave it no lmarks bit). The reclaim's dead test reads it. PANICs on s >= kLosSlots.
   Tags repeat every kHealTagPeriod generations, so the answer holds only until the rollover to a
   generation with gen's tag (gen + kHealTagPeriod), which clears that tag from lyoung: a caller tests a
   generation no older than the one the marker is bound to. */
bool HealMarkLosYoung(uint64_t gen, uint64_t s);
#endif

/* heal_x64.cc's hooks, on its existing lines (heal_x64.h defines them for every other image): Push's
   count line (f in count mode; the mark path in mark mode, nothing more counted for a young one) and
   HealCycleBegin's refusal of mark mode without DOMAINS. */
#define KRAKEN_HEAL_MARK_PUSH(a, push, f)                                \
  do {                                                                   \
    uint64_t HealCounts::*const heal_mark_f = HealMarkPush(a, push, f);  \
    if (heal_mark_f != nullptr) Bump(heal_mark_f);                       \
  } while (0)
#define KRAKEN_HEAL_MARK_ADMIT(d) HealMarkAdmit(d)
#if defined(KRAKEN_LOS) && KRAKEN_LOS
/* heal_x64.cc's PushL: the L push above, and the field it names. */
#define KRAKEN_HEAL_MARK_PUSH_L(a, s, live, is_hdr, push, f)                                       \
  do {                                                                                             \
    uint64_t HealCounts::*const heal_mark_f = HealMarkPushL(a, s, live, is_hdr, push, f);          \
    if (heal_mark_f != nullptr) Bump(heal_mark_f);                                                 \
  } while (0)
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
/* With DOMAINS (heal_x64.cc's PushL in mark mode): the L push into the set HealBody chose. */
#define KRAKEN_HEAL_MARK_PUSH_L_SET(a, s, live, is_hdr, rec, set)                                  \
  do {                                                                                             \
    uint64_t HealCounts::*const heal_mark_f = HealMarkPushLSet(set, a, s, live, is_hdr, rec);      \
    if (heal_mark_f != nullptr) Bump(heal_mark_f);                                                 \
  } while (0)
#endif
#endif
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
/* With DOMAINS (heal_x64.cc's HealBody and Push): the set chosen once, its start, its push. */
#define KRAKEN_HEAL_MARK_SET_NOW() HealMarkSetNow()
#define KRAKEN_HEAL_MARK_CSTART(s) HealLoad64(&(s)->cstart)
#define KRAKEN_HEAL_MARK_PUSH_SET(a, rec, s, f)                                 \
  do {                                                                          \
    uint64_t HealCounts::*const heal_mark_f = (s) != nullptr ? HealMarkPushSet(s, a, rec) : (f); \
    if (heal_mark_f != nullptr) Bump(heal_mark_f);                              \
  } while (0)
/* HealBody's dead pair path: the name's entry in the set chosen (none in count mode), and its field. */
#if defined(KRAKEN_HEAL_NEG) && KRAKEN_HEAL_NEG == 12  // HEAL_NEG=dead_no_name: no entry
#define KRAKEN_HEAL_MARK_NAME(name, s) \
  do {                                 \
    (void)(name);                      \
    (void)(s);                         \
  } while (0)
#else
#define KRAKEN_HEAL_MARK_NAME(name, s)                                                 \
  do {                                                                                 \
    if ((s) != nullptr) {                                                              \
      uint64_t HealCounts::*const heal_mark_f = HealMarkNameIn(s, name);               \
      if (heal_mark_f != nullptr) Bump(heal_mark_f);                                   \
    }                                                                                  \
  } while (0)
#endif
#endif

#endif  // KRAKEN_EFI_HEAL_MARK_X64_H_
