/*
 * Kraken EFI stub, x86-64: the marker's wiring to the heal's mark mode (mark_x64.h; built only in
 * the marker's test image with the E11 bridge: GC_MARKER_TEST=2, COLOURS=1, DOMAINS=0, build.sh
 * KRAKEN_HEAL_MARK). Untrusted, test-image code: it calls heal_mark_x64.h's entries, which check
 * their own preconditions, and writes no word heal_mark_x64.cc owns.
 *
 * Colours: generation g marks under MarkHealColourOf(g) = bit 44 + (g mod 3), so g = 0 is the boot
 * colour (kPhaseBoot) and three colours rotate. Heal generations: hgen = g + 1. The first MarkFlip
 * begins the heal cycle on the boot colour (HealMarkBegin(1)); every MarkFlip(g) then rolls the
 * heal over to hgen g + 1 under MarkHealColourOf(g), before it publishes that colour.
 *
 * MarkFlip(g): g - 1's term check (no heal push after it), HealMarkRollover(g + 1, the colour, the
 *   drained totals), the marker's bitmap bound to the new set, the drain reset, PhasePublish.
 * MarkFlipDone(g): HealMarkTams(g + 1) just before h1c; each termination round drains the set's logs and
 *   grey bits (MarkHealDrain); at the term the push total is kept and the census runs (MarkHealTerm).
 * Recolouring, so that at g's term every reachable reference carries colour(g) or colour(g - 1):
 *   (a) a scanned field with another colour is CASed to colour(g) (MarkHealField), never stored;
 *   (b) a root is written back to its exact source word: a stack slot in place, a register to the
 *       TCB field MarkRegsOf copied it from, never a register MarkRegsOf synthesized (a PANIC)
 *       (MarkHealRoot); a never-run thread's spawn words and a yield's results in the TCB
 *       (MarkHealTcb). The thread is stopped and claimed, or on its own CPU masked.
 *   Kernel line envs are not recoloured: the census PANICs on one outside the two colours.
 * The census (at each term): marked objects' trace words and line envs whose colour is neither
 * colour(g) nor colour(g - 1). Non-running threads' roots are not in it yet.
 */
#include "mark_x64.h"

#include "debug.h"          // PANIC, DisplayString, DisplayUint64
#include "gctab_x64.h"      // SccGcThreadRegs
#include "heal_x64.h"       // HealCountsNow, HealLogEntry, kHealCpus; heal_mark_x64.h (KRAKEN_HEAL_MARK)
#include "heap_x64.h"       // HeapSBase, HeapMappedBytes
#include "line_x64.h"       // LineSlot, kLines, LineSlotAt
#include "marker_x64.h"     // MarkBitmapBind
#include "marktrace_x64.h"  // MarkPeek, MarkAdoptHealed, TraceResult
#include "ord_x64.h"        // OrdLoad64, OrdStore64, Xadd64, Cas64
#include "runtime_x64.h"    // SccTcb, GprBlock, kSaved*, PhasePublish
#include "windows_x64.h"    // kColourShift, kColourMask
#include "x64.h"            // Load16
#include "x64_mmu.h"        // AllocatePages
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
#include "domain_x64.h"      // DomCycleBegin, DomCycleBeginRead, DomCycleEnd
#include "marker_dom_x64.h"  // MarkDomBind, MarkDomRecOf, MarkDomPublish, MarkDomReport
#endif

namespace {

struct MarkHealCounts {
  uint64_t flips, drained_log, drained_grey, adopt_refused, fields, fields_lost, roots, tcb_words, census_objects,
      stale_fields, stale_envs, stale_roots, srcmap, tw_under, tw_under_group, tw_over, tw_no_block, tw_noset, tw_stale, tw_cycles, tw_last_gen;
};
MarkHealCounts gN;  // Xadd64 only
#if defined(KRAKEN_MARKER_DOM_NEG) && KRAKEN_MARKER_DOM_NEG == 2
uint64_t gNegInjected = 0;  // MARKER_DOM_NEG=interior: the entries rewritten (one)
#endif

uint64_t gHgen = 0;    // the heal generation the marker binds and drains (0 before the first MarkFlip)
uint64_t gColour = 0;  // MarkHealColourOf of the last MarkFlip (0 before it): the recolour target
uint64_t gPrev1 = 0;   // the colour published for the previous generation (kPhaseBoot before the first MarkFlip)
uint64_t gPrev2 = 0;   // the one before that (0 until two generations are published)
uint64_t gHterm = 0, gHtermGen = 0;          // the heal's push total at the last term, and its generation
uint64_t gDrainedLog = 0, gDrainedGrey = 0;  // this generation's drained pushes (one drainer: MarkFlipDone)
uint64_t gDone[kHealCpus];                   // per CPU: the log entries drained this generation
uint64_t* gGreyDone = nullptr;               // the grey bits drained this generation
uint64_t gSBase = 0, gWords = 0;             // S's base and the bitmaps' words (MarkHealInit)

void Count(uint64_t MarkHealCounts::*f, uint64_t d = 1) { Xadd64(&(gN.*f), d); }

uint64_t HealPushesNow() {
  const HealCounts h = HealCountsNow();
  return h.pushes + h.overflow;
}

// A coloured reference into S: its colour bits (nonzero), else 0.
uint64_t ColourOfRef(uint64_t v) {
  if ((v >> 47) != 0) return 0;
  const uint64_t c = v & kColourMask, b = v & ~kColourMask;
  if (c == 0 || b < gSBase + 8 || b - gSBase >= gWords * 64 * 8) return 0;
  return c;
}

// v must move to colour c: a coloured reference to a marked object, with another colour.
bool Stale(uint64_t v, uint64_t c) {
  const uint64_t vc = ColourOfRef(v);
  return vc != 0 && vc != c && MarkPeek(v) == kTraceOld;
}

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
// rec: the log entry's record word (0 for a grey-bitmap adoption: no record, the generation INEXACT).
void Adopt(uint64_t a, uint64_t rec = 0) {
  if (!MarkAdoptHealedUnder(a, MarkDomRecOf(rec))) Count(&MarkHealCounts::adopt_refused);
}
#else
void Adopt(uint64_t a) {
  if (!MarkAdoptHealed(a)) Count(&MarkHealCounts::adopt_refused);
}
#endif

// Register i of r: the TCB word MarkRegsOf copied it from verbatim, or null for one it synthesized.
uint64_t* Source(SccTcb* t, const SccGcThreadRegs& r, uint64_t i) {
  GprBlock& g = t->gprs;
  if (t->saved == kSavedPreempted) {  // a drive stop: SccGcRegsFromTcb's order (gctab_x64.cc)
    uint64_t* const m[16] = {&g.rax, &g.rcx, &g.rdx, &g.rbx, &g.rsp, &g.rbp, &g.rsi, &g.rdi,
                             &g.r8,  &g.r9,  &g.r10, &g.r11, &g.r12, &g.r13, &g.r14, &g.r15};
    return m[i];
  }
  if (t->saved != kSavedAtCall && t->saved != kSavedAtYield) return nullptr;
  // MarkRegsOf's in-morestack case gives pc = rec[1], rbp = rec[0], rsp = rbp + 16; otherwise pc = *rsp.
  // rbx and r12-r15 are the TCB's in both cases.
  const bool in_ms = r.pc != *reinterpret_cast<const uint64_t*>(g.rsp);
  switch (i) {
    case 3: return &g.rbx;
    case 12: return &g.r12;
    case 13: return &g.r13;
    case 14: return &g.r14;
    case 15: return &g.r15;
#if defined(KRAKEN_MARKER_NEG) && KRAKEN_MARKER_NEG == 13  // MARKER_NEG=no_source_map: synthesized ones too
    case 4: return in_ms ? &g.rsp : nullptr;
    case 5: return &g.rbp;
#else
    case 5: return in_ms ? nullptr : &g.rbp;
#endif
    default: return nullptr;  // rsp (gpr[4]) is rsp + 8 or rbp + 16: never a TCB copy
  }
}

void Census(uint64_t gen) {
  const uint64_t c0 = MarkHealColourOf(gen), c1 = MarkHealColourOf(gen - 1);
  const uint64_t* const bits = HealMarkBitsOf(gHgen); KRAKEN_MARK_TW_TIME_BEGIN()
  uint64_t objects = 0, stale = 0, envs = 0;
  for (uint64_t w = 0; w < gWords; ++w) {
    for (uint64_t x = OrdLoad64(&bits[w]); x != 0; x &= x - 1) {
      const uint64_t hdr = gSBase + (w * 64 + __builtin_ctzll(x)) * 8;
      const uint64_t h = OrdLoad64(reinterpret_cast<const uint64_t*>(hdr));
      if ((h & 7) != 7 || h < 256) continue;  // not a header (as marktrace_x64.cc's IsHeader)
      const uint64_t trace = ((h >> 36) & ((uint64_t{1} << 28) - 1)) * ((h >> 22) & ((uint64_t{1} << 14) - 1));
      ++objects;
      for (uint64_t j = 0; j < trace; ++j) {  // the trace words below the header, as Scan reads them
        const uint64_t vc = ColourOfRef(OrdLoad64(reinterpret_cast<const uint64_t*>(hdr - 8 - 8 * j)));
        if (vc != 0 && vc != c0 && vc != c1) ++stale;
      }
    }
  } KRAKEN_MARK_TW_TIME_END(kTwCensus)
  for (uint64_t i = 0; i < kLines; ++i) {
    LineSlot* s = LineSlotAt(i);
    if (s == nullptr) break;
    uint64_t code = 0, env = 0;
    Load16(reinterpret_cast<uint64_t>(s->closure), &code, &env);
    if (code == 0) continue;
    const uint64_t vc = ColourOfRef(env);
    if (vc != 0 && vc != c0 && vc != c1) ++envs;
  }
  Count(&MarkHealCounts::census_objects, objects);
  Count(&MarkHealCounts::stale_fields, stale);
  Count(&MarkHealCounts::stale_envs, envs);
  if (envs != 0) PANIC("marker: a line env outside the generation's two colours (no kernel-root recolour)");
}

}  // namespace

uint64_t MarkHealColourOf(uint64_t gen) {
#if defined(KRAKEN_MARKER_NEG) && KRAKEN_MARKER_NEG == 12  // MARKER_NEG=two_colours: period 2
  return uint64_t{1} << (kColourShift + gen % 2);
#else
  return uint64_t{1} << (kColourShift + gen % 3);
#endif
}

void MarkHealInit() {
  gSBase = HeapSBase();
  gWords = HeapMappedBytes() / 8 / 64;  // as heal_mark_x64.cc's (S is whole groups)
  gGreyDone = reinterpret_cast<uint64_t*>(SideMapSlot(kSmGreyDone, (gWords * 8 + 4095) / 4096));
}

void MarkHealFlip(uint64_t gen) { KRAKEN_MARK_TW_TIME_FLIP()
  if (gHgen == 0) {
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
    // The boot generation (heal generation 1, marked by no cycle of the marker) gets a domain cycle
    // of its own, begun and ended around HealMarkBegin, so its set has a cycle-start count.
    DomCycleBegin();
    if (!HealMarkBegin(1)) PANIC("marker: HealMarkBegin refused the first generation");
    DomCycleEnd();
#else
    if (!HealMarkBegin(1)) PANIC("marker: HealMarkBegin refused the first generation");
#endif
    gHgen = 1;
    gPrev1 = kPhaseBoot;  // published before the first flip (the HealMarkBegin(1) cycle's colour)
    gPrev2 = 0;
  } else {
    if (gHtermGen + 1 != gen) PANIC("marker: a flip before the last generation's termination");
    if (HealPushesNow() != gHterm) PANIC("marker: a heal pushed after the termination");
  }
  if (gHgen != gen) PANIC("marker: the heal generation is not the flip's");
  const uint64_t colour = MarkHealColourOf(gen);
  // The published colours rotate through the three colour bits: one bit of kColourMask, unlike the
  // previous two generations' (the flipper is the only publisher, so these words need no atomics).
  if ((colour & ~kColourMask) != 0 || __builtin_popcountll(colour) != 1 || colour == gPrev1 || colour == gPrev2) {
    DisplayString("marker heal: colour check at generation ");
    DisplayUint64(gen);
    DisplayString("\n");
    PANIC("marker: generation colours do not rotate through three (colour(g) is colour(g-1) or colour(g-2))");
  }
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  // Generation gen is one domain cycle: begun here, before the rollover reads its count as the
  // new set's cycle-start; ended at gen's term (MarkHealTerm).
  DomCycleBeginRead();
#endif
  KRAKEN_MARK_TW_TIME_ROLLOVER(HealMarkRollover(gen + 1, colour, gDrainedLog, gDrainedGrey)) KRAKEN_MARK_HEAL_TAG_ALIAS(gen + 1) KRAKEN_MARK_TW_TIME_TWIN(gen + 1)
  gHgen = gen + 1;
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  MarkDomBind(gHgen);  // the drain's dead tests: this set's start, before the colour is published
#endif
  MarkBitmapBind(HealMarkBitsOf(gHgen));
  gDrainedLog = 0;
  gDrainedGrey = 0;
  for (uint64_t c = 0; c < kHealCpus; ++c) gDone[c] = 0;
  KRAKEN_MARK_TW_TIME_GREYDONE(for (uint64_t w = 0; w < gWords; ++w) gGreyDone[w] = 0;)
  OrdStore64(&gColour, colour);
  PhasePublish(colour);  // the only publisher: the flipper
  gPrev2 = gPrev1;
  gPrev1 = colour;
  Count(&MarkHealCounts::flips);
}

void MarkHealTams(uint64_t gen) {
  if (gHgen != gen + 1) PANIC("marker: h1c for a generation the heal was not rolled over to");
  HealMarkTams(gHgen);
}

void MarkHealDrain() {
  if (gHgen < 2) return;
  for (uint64_t c = 0; c < kHealCpus; ++c) {
    uint64_t n = 0;
    const HealLogEntry* log = HealMarkLogOf(gHgen, c, &n);
    if (log == nullptr) continue;
    for (; gDone[c] < n; ++gDone[c]) {
#if defined(KRAKEN_MARKER_DOM_NEG) && KRAKEN_MARKER_DOM_NEG == 2
      // MARKER_DOM_NEG=interior (a test build): drain-side injection, not through the leaf. Once per
      // boot, the first entry drained after the first rollover is rewritten in the real log to the
      // object's interior word a + 8, with the bit the leaf would have set for it (header index of
      // a + 8); the original object is still adopted, so nothing is under-marked. The drain must
      // refuse the interior word (no header at a): counted, never scanned, never charged, and the
      // report then PANICs on the refusal (MarkHealReport: a heal push the marker could not adopt).
      static bool injected = false;
      if (!injected) {
        injected = true;
        HealLogEntry* const e = const_cast<HealLogEntry*>(&log[gDone[c]]);
        const uint64_t a = e->a;
        OrdStore64(&e->a, a + 8);
        HealBts64(HealMarkBitsOf(gHgen), (a - gSBase) / 8);  // the bit of a + 8: its header word a
        Adopt(a);
        Xadd64(&gNegInjected, 1);
      }
#endif
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
      Adopt(log[gDone[c]].a, log[gDone[c]].rec);
#else
      Adopt(log[gDone[c]].a);
#endif
      ++gDrainedLog;
      Count(&MarkHealCounts::drained_log);
    }
  }
  const uint64_t* const grey = HealMarkGreyOf(gHgen); KRAKEN_MARK_TW_TIME_BEGIN()
  for (uint64_t w = 0; w < gWords; ++w) {
    for (uint64_t x = OrdLoad64(&grey[w]) & ~gGreyDone[w]; x != 0; x &= x - 1) {
      const uint64_t b = __builtin_ctzll(x);
      gGreyDone[w] |= uint64_t{1} << b;
      Adopt(gSBase + (w * 64 + b) * 8 + 8);
      ++gDrainedGrey;
      Count(&MarkHealCounts::drained_grey);
    }
  } KRAKEN_MARK_TW_TIME_END(kTwDrainGrey)
}

void MarkHealTerm(uint64_t gen) { KRAKEN_MARK_TW_TIME_TERM()
  gHterm = HealPushesNow();
  gHtermGen = gen;
  Census(gen);
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  MarkDomPublish(gen);  // the generation's charges: flushed, copied and zeroed, published when EXACT
  DomCycleEnd();  // gen's domain cycle: every walk and scan of it is done (the queue is closed)
#endif
}

void MarkHealField(uint64_t* p, uint64_t v, TraceResult r) {
#if defined(KRAKEN_MARKER_NEG) && KRAKEN_MARKER_NEG == 10  // MARKER_NEG=no_field_recolour
  (void)p, (void)v, (void)r;
#else
  if (r != kTraceQueued && r != kTraceOld && r != kTraceLate) return;
  const uint64_t c = OrdLoad64(&gColour), vc = ColourOfRef(v);
  if (c == 0 || vc == 0 || vc == c) return;
  // A lost CAS: a mutator or the heal stored meanwhile, a value that obeys the colour rule.
  Count(Cas64(p, v, (v & ~kColourMask) | c) == v ? &MarkHealCounts::fields : &MarkHealCounts::fields_lost);
#endif
}

void MarkHealRoot(SccTcb* t, const SccGcThreadRegs& r, uint64_t* where) { MarkHealStaleCheck(*where);
#if defined(KRAKEN_MARKER_NEG) && KRAKEN_MARKER_NEG == 11  // MARKER_NEG=no_root_recolour
  (void)t, (void)r, (void)where;
#else
  const uint64_t c = OrdLoad64(&gColour), v = *where;
  if (c == 0 || !Stale(v, c)) return;
  const uint64_t nv = (v & ~kColourMask) | c;
  if (where >= &r.gpr[0] && where < &r.gpr[16]) {  // WalkThread's copy: the source word is the TCB's
    uint64_t* const src = Source(t, r, static_cast<uint64_t>(where - &r.gpr[0]));
    if (src == nullptr) PANIC("marker: a root in a synthesized register");
    if (*src != v) PANIC("marker: a register root differs from its TCB source");
    *src = nv;
  }
  *where = nv;
  Count(&MarkHealCounts::roots);
#endif
}

void MarkHealTcb(SccTcb* t) { MarkHealStaleTcb(t);
#if defined(KRAKEN_MARKER_NEG) && KRAKEN_MARKER_NEG == 11
  (void)t;
#else
  const uint64_t c = OrdLoad64(&gColour);
  if (c == 0) return;
  GprBlock& g = t->gprs;
  uint64_t* const spawn[6] = {&g.rdi, &g.rsi, &g.rdx, &g.rcx, &g.r8, &g.r9};
  uint64_t* const results[3] = {&g.rax, &g.rdx, &g.rcx};
  uint64_t* const* w = t->saved == kSavedFull ? spawn : t->saved == kSavedAtYield ? results : nullptr;
  const uint64_t n = t->saved == kSavedFull ? 6 : t->saved == kSavedAtYield ? 3 : 0;
  for (uint64_t i = 0; i < n; ++i) {
    if (!Stale(*w[i], c)) continue;
    *w[i] = (*w[i] & ~kColourMask) | c;
    Count(&MarkHealCounts::tcb_words);
  }
#endif
}

int MarkHealYoung(uint64_t hdr) {
  if (gHgen < 2) return -1;
  return HealMarkIsYoung(hdr, gHgen) ? 1 : 0;
}

void MarkHealDispatch(SccTcb* t, uint64_t gen) { t->bad_mask = kColourMask & ~MarkHealColourOf(gen); }

void MarkHealReport() {
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  MarkDomReport();
#endif
  const MarkHealCounts& n = gN;
  DisplayString("marker heal: generation ");
  DisplayUint64(gHgen);
  DisplayString(", flips ");
  DisplayUint64(OrdLoad64(&n.flips));
  DisplayString(", drained log ");
  DisplayUint64(OrdLoad64(&n.drained_log));
  DisplayString(" grey ");
  DisplayUint64(OrdLoad64(&n.drained_grey));
  DisplayString(", adopt refused ");
  DisplayUint64(OrdLoad64(&n.adopt_refused));
#if defined(KRAKEN_MARKER_DOM_NEG) && KRAKEN_MARKER_DOM_NEG == 2
  DisplayString(" (injected ");
  DisplayUint64(OrdLoad64(&gNegInjected));
  DisplayString(")");
#endif
  DisplayString(", recoloured fields ");
  DisplayUint64(OrdLoad64(&n.fields));
  DisplayString(" lost ");
  DisplayUint64(OrdLoad64(&n.fields_lost));
  DisplayString(" roots ");
  DisplayUint64(OrdLoad64(&n.roots));
  DisplayString(" tcb ");
  DisplayUint64(OrdLoad64(&n.tcb_words));
  DisplayString("; census objects ");
  DisplayUint64(OrdLoad64(&n.census_objects));
  DisplayString(" stale fields ");
  DisplayUint64(OrdLoad64(&n.stale_fields));
  DisplayString(" envs ");
  DisplayUint64(OrdLoad64(&n.stale_envs)); MarkHealReportStale();
  DisplayString("\n");
  if (OrdLoad64(&n.adopt_refused) != 0) PANIC("marker: a heal push the marker could not adopt");
  if (OrdLoad64(&n.stale_roots) != 0) PANIC("marker: a root kept the colour two generations old (not recoloured)");
}

// Appended below every existing line (no PANIC line above moves). Declared in mark_x64.h.

// (b) checked at the walk, before any recolour (and in MARKER_NEG=no_root_recolour's image too): the
// walk before recoloured each of the thread's roots to colour(g - 1), and a word the thread got since
// came from a load (the heal: colour(g - 1) or colour(g)), an allocation or the kernel, or is a referent
// walk g - 1 did not mark (refused or late: counted elsewhere, so not judged here). So a coloured root to
// a marked old object (Stale's set) carries colour(g) or colour(g - 1); the third colour is one the walk
// before left (counted). Called after the walk's Root()/MarkObject of the same word, so a reachable old
// referent Peeks kTraceOld here.
// colour(g - 1) comes from colour(g) (the rotation), not from gPrev2, which MarkHealFlip stores after
// PhasePublish. Before the first MarkFlip gColour is 0: nothing to check. At g = 1, colour(0) is the boot colour.
void MarkHealStaleCheck(uint64_t v) {
  const uint64_t c0 = OrdLoad64(&gColour), vc = ColourOfRef(v);
  if (c0 == 0 || vc == 0 || vc == c0) return;
  const uint64_t k = static_cast<uint64_t>(__builtin_ctzll(c0)) - kColourShift;
  if (vc == uint64_t{1} << (kColourShift + (k + 2) % 3) || MarkPeek(v) != kTraceOld) return;
  Count(&MarkHealCounts::stale_roots);
}

// The TCB words MarkHealTcb recolours: a never-run thread's spawn words, a yield's results.
void MarkHealStaleTcb(SccTcb* t) {
  const GprBlock& g = t->gprs;
  if (t->saved == kSavedFull) {
    const uint64_t w[6] = {g.rdi, g.rsi, g.rdx, g.rcx, g.r8, g.r9};
    for (uint64_t v : w) MarkHealStaleCheck(v);
  } else if (t->saved == kSavedAtYield) {
    const uint64_t w[3] = {g.rax, g.rdx, g.rcx};
    for (uint64_t v : w) MarkHealStaleCheck(v);
  }
}

// Each walked thread's register source map (MarkHealRoot's write-back target) against MarkRegsOf's
// copy: a register Source() names must hold exactly the TCB word it names (MARKER_NEG=no_source_map
// names the TCB's rbp and rsp for a thread in morestack, where MarkRegsOf synthesized them).
void MarkHealSrcmap(SccTcb* t, const SccGcThreadRegs& r) {
  for (uint64_t i = 0; i < 16; ++i) {
    const uint64_t* const src = Source(t, r, i);
    if (src != nullptr && *src != r.gpr[i]) PANIC("marker: the register source map disagrees with the TCB");
  }
  Count(&MarkHealCounts::srcmap);
}

void MarkHealReportStale() {
  DisplayString(" roots ");
  DisplayUint64(OrdLoad64(&gN.stale_roots));
  DisplayString("; source maps checked ");
  DisplayUint64(OrdLoad64(&gN.srcmap)); KRAKEN_MARK_HEAL_TW_REPORT() KRAKEN_MARK_HEAL_TAG_REPORT() KRAKEN_MARK_CENSUS_REPORT() KRAKEN_MARK_TW_TIME_REPORT()
}

#if defined(KRAKEN_GC_VERIFY) && KRAKEN_GC_VERIFY && defined(KRAKEN_PHASE_HS) && KRAKEN_PHASE_HS
uint64_t PhaseGenLoad();  // phase_x64.cc: gPhaseGen (GC_MARKER_TEST=2, PHASE_HS)
// Rule BD5 at a dispatch under the lazy handshake (debug.h KRAKEN_BD5_BAD; colours_x64.cc), after
// PhaseDispatch flipped t and MarkHealDispatch set its mask for its generation (thread_x64.cc Resume:
// KRAKEN_PHASE_DISPATCH before KRAKEN_COLOUR_BD5): t's good colour is its own generation's, that
// generation is at most one flip behind gPhaseGen (a second publish needs this CPU's acknowledgement,
// and the dispatch runs masked), and the colour is the phase's current or previous one. A thread two
// generations old, or a mask that is not its generation's, fails.
bool MarkHealBd5Ok(const SccTcb* t) {
  const uint64_t ck = OrdLoad64(&t->ckpt), g = GoodColourOf(t->bad_mask);
  return g == MarkHealColourOf(ck) && ck + 1 >= PhaseGenLoad() && (g == PhaseGood() || g == PhasePrevGood());
}
extern Cpu gCpus[kMaxCpus];     // stub_x64.cc
extern "C" uint32_t gCpuCount;  // stub_x64.cc
// The collection's per-thread rule (debug.h KRAKEN_PHASE_THREAD_BAD; colours_x64.cc PhaseThreadsCount),
// C4Count's shape: a dispatched thread's mask is its own generation's; a running unit thread is at its
// CPU's acknowledgement, or armed one behind it (the round acknowledged the CPU and armed the thread);
// a queued or parked thread may lag any number of flips (lazy: flipped at its dispatch), and is not bad.
bool MarkHealThreadOk(const SccTcb* t) {
  const uint64_t ck = OrdLoad64(&t->ckpt), g = GoodColourOf(OrdLoad64(&t->bad_mask));
  if (t->saved != kSavedFull && t->state != kThreadInit && g != MarkHealColourOf(ck)) return false;
  if (t->state != kThreadRunning || t->kernel_code != 0) return true;
  for (uint32_t j = 0; j < gCpuCount; ++j) {
    if (gCpus[j].current != t) continue;
    const uint64_t ack = OrdLoad64(&gCpus[j].phase_ack);
    return ck == ack || (ck + 1 == ack && OrdLoad64(&gCpus[j].ckpt_pending) == ack);
  }
  return true;
}
#endif

#if defined(KRAKEN_GC_RECLAIM_TEST) && KRAKEN_GC_RECLAIM_TEST
// reclaim_x64.cc's cycle gate: a refused adopt (a heal-marked object never charged or scanned) or a
// stale field or env (a reference the heal did not recolour) refuses the cycle's release.
uint64_t MarkHealReclaimGate() {
  return OrdLoad64(&gN.adopt_refused) + OrdLoad64(&gN.stale_fields) + OrdLoad64(&gN.stale_envs) + OrdLoad64(&gN.tw_under) + OrdLoad64(&gN.tw_under_group) KRAKEN_MARK_CENSUS_GATE_ADD;
}
#endif

// The tripwire (mark_x64.h), at g's term on the flipper, after MarkTamsAll. Reads the heal's words
// (heal_mark_x64.h: gHealMark, gHealMarkCpu) and writes none of them.
// - Per CPU with a TAMS for g and a block: under if the heal's young record of that block has another
//   generation's tag or a threshold past the marker's TAMS (an object young to the marker, old to the
//   heal); over (reported) if the threshold is below it. A CPU with no block is counted; if the heal
//   still names a block for it with another tag, that is counted too (reported: after a refused take
//   it is the expected state).
// - Per group the marker stamped young in g: under (group) unless the heal's record carries g's tag and
//   a threshold at the group's start. The marker's stamp is read first: under TSO the heal's, stored
//   earlier in the same masked take, is then visible. With no set for the phase colour (noset) the
//   heal stamped nothing: counted apart, a trusted entry PANICs on it anyway.
// under and under (group) feed MarkHealReclaimGate, so the cycle's release is refused.
void MarkHealTw(uint64_t gen) {
  if (gHgen != gen + 1) PANIC("marker: the tripwire at a term the heal was not rolled over for");
  if (gHgen < 2) return;
  const uint64_t tag = HealMarkTag(gHgen), sbase = gHealMark.sbase, groups = gHealMark.groups;
  uint64_t under = 0, under_group = 0;
  for (uint32_t j = 0; j < kHealCpus; ++j) {
    const MarkTams t = MarkTamsOf(j);
    if (t.tams_gen != gen) continue;  // not joined, or no TAMS this cycle (MarkTamsAll checked the joined)
    if (t.tams_block == 0) {
      Count(&MarkHealCounts::tw_no_block);
      const uint64_t rb = HealLoad64(&gHealMarkCpu[j].block);
      if (rb >= sbase && (rb - sbase) / kBlockBytes < groups &&
          (HealLoad64(&gHealMark.ythr[(rb - sbase) / kBlockBytes]) >> 48) != tag) {
        Count(&MarkHealCounts::tw_stale);
      }
      continue;
    }
    if (t.tams_block < sbase || (t.tams_block - sbase) / kBlockBytes >= groups) {
      ++under;  // a block outside S: fail closed
      continue;
    }
    const uint64_t y = HealLoad64(&gHealMark.ythr[(t.tams_block - sbase) / kBlockBytes]);
    if ((y >> 48) != tag || (y & kHealMarkThrMask) > t.tams) {
      ++under;
    } else if ((y & kHealMarkThrMask) < t.tams) {
      Count(&MarkHealCounts::tw_over);
    }
  }
  if (HealLoad64(&gHealMark.noset) != 0) {
    Count(&MarkHealCounts::tw_noset);
  } else {
    for (uint64_t g = 0; g < groups; ++g) {
      if (MarkGroupGenOf(g) != gen) continue;  // the marker's stamp first
      const uint64_t y = HealLoad64(&gHealMark.ythr[g]);
      if ((y >> 48) != tag || (y & kHealMarkThrMask) > sbase + g * kBlockBytes) ++under_group;
    }
  }
  if (under + under_group != 0) {
    Count(&MarkHealCounts::tw_under, under);
    Count(&MarkHealCounts::tw_under_group, under_group);
    Count(&MarkHealCounts::tw_cycles);
    OrdStore64(&gN.tw_last_gen, gen);
  }
}

void MarkHealTwReport() {
  DisplayString(", tams disagree under ");
  DisplayUint64(OrdLoad64(&gN.tw_under));
  DisplayString(" (group ");
  DisplayUint64(OrdLoad64(&gN.tw_under_group));
  DisplayString(") cycles ");
  DisplayUint64(OrdLoad64(&gN.tw_cycles));
  DisplayString(" last ");
  DisplayUint64(OrdLoad64(&gN.tw_last_gen));
  DisplayString(" over ");
  DisplayUint64(OrdLoad64(&gN.tw_over));
  DisplayString(" (no block ");
  DisplayUint64(OrdLoad64(&gN.tw_no_block));
  DisplayString(", noset ");
  DisplayUint64(OrdLoad64(&gN.tw_noset));
  DisplayString("), stale heal block ");
  DisplayUint64(OrdLoad64(&gN.tw_stale));
}

#if defined(KRAKEN_MARKER_CENSUS) && KRAKEN_MARKER_CENSUS
uint64_t MarkYoungWindowNotGrey();  // marker_colour_x64.cc, MARKER_CENSUS
extern Cpu gCpus[kMaxCpus];     // stub_x64.cc (declared above only with GC_VERIFY and PHASE_HS)
extern "C" uint32_t gCpuCount;  // stub_x64.cc
namespace {
struct CensusCounts {
  uint64_t recorded, young_start, no_block, stale, stale_live, not_placed;
};
CensusCounts gCen;  // the flipper's only (the term)
}  // namespace

// At g's term on the flipper, after the tripwire (mark_x64.h, MARKER_CENSUS). Reads the heal's words and
// each joined CPU's block words; writes none of them. Read order (HealMarkTake stores the heal's block
// before its young word; the take's caller publishes block_start after both): block_start, the heal's
// block, its young word, then cur, so that block_start == the heal's block implies the stamp is seen.
void MarkCensus(uint64_t gen) {
  if (gHgen != gen + 1 || gHgen < 2) return;  // as the tripwire: the heal rolled over for g + 1
  const uint64_t tag = HealMarkTag(gHgen), sbase = gHealMark.sbase, groups = gHealMark.groups;
  const uint32_t self = ThisCpuIndex();
  for (uint32_t j = 0; j < gCpuCount && j < kHealCpus; ++j) {
    if (j != self && OrdLoad64(&gCpus[j].smp_joined) == 0) continue;
    if (HealLoad64(&gHealMarkCpu[j].tams_gen) != gHgen) {
      ++gCen.not_placed;
      continue;
    }
    const uint64_t bs = OrdLoad64(reinterpret_cast<const uint64_t*>(&gCpus[j].block_start));
    const uint64_t rb = HealLoad64(&gHealMarkCpu[j].block);
    if (rb == 0) {
      ++gCen.no_block;
      continue;
    }
    if (rb < sbase || (rb - sbase) / kBlockBytes >= groups) {
      ++gCen.stale_live;  // a block outside S: fail closed
      continue;
    }
    const uint64_t y = HealLoad64(&gHealMark.ythr[(rb - sbase) / kBlockBytes]);
    if ((y >> 48) == tag) {
      if ((y & kHealMarkThrMask) == rb) {
        ++gCen.young_start;
      } else {
        ++gCen.recorded;
      }
      continue;
    }
    const uint64_t cur = OrdLoad64(&gCpus[j].alloc_block->cur);
    if (bs == rb && cur >= rb && cur <= rb + kBlockBytes) {
      ++gCen.stale_live;
    } else {
      ++gCen.stale;
    }
  }
}

uint64_t MarkCensusGate() { return OrdLoad64(&gCen.stale_live) + MarkYoungWindowNotGrey(); }

void MarkCensusReport() {
  DisplayString("; census recorded ");
  DisplayUint64(gCen.recorded);
  DisplayString(" young from start ");
  DisplayUint64(gCen.young_start);
  DisplayString(" no block ");
  DisplayUint64(gCen.no_block);
  DisplayString(" stale ");
  DisplayUint64(gCen.stale);
  DisplayString(" stale live ");
  DisplayUint64(gCen.stale_live);
  DisplayString(" not placed ");
  DisplayUint64(gCen.not_placed);
}
#endif

#if defined(KRAKEN_HEAL_TAG_PERIOD) && KRAKEN_HEAL_TAG_PERIOD
// HEAL_TAG_PERIOD=N (build.sh, a test knob): the young tags repeat every N generations. Right after
// HealMarkRollover(gen) returns, before the publish, no ythr word may carry gen's tag: its only writer is a
// Take or Place for gen's TAMS, which HealMarkTams(gen) arms after the publish (the published set's tag is
// gen - 1's). A word that does is a tag left from kHealTagPeriod generations back that the rollover's sweep
// did not clear (HEAL_TAG_NEG=no_sweep): counted, read-only, like the tripwire's reads.
namespace {
uint64_t gTagAlias, gTagRollovers;  // the flipper's only
}  // namespace

void MarkHealTagAlias(uint64_t gen) {
  const uint64_t tag = HealMarkTag(gen), groups = gHealMark.groups;
  for (uint64_t g = 0; g < groups; ++g) {
    if ((HealLoad64(&gHealMark.ythr[g]) >> 48) == tag) ++gTagAlias;
  }
  ++gTagRollovers;
}

void MarkHealTagReport() {
  uint64_t sweeps = 0, cleared = 0;
  HealMarkTagCounts(&sweeps, &cleared);
  DisplayString(", tag period ");
  DisplayUint64(kHealTagPeriod);
  DisplayString(" alias ");
  DisplayUint64(gTagAlias);
  DisplayString(" (rollovers ");
  DisplayUint64(gTagRollovers);
  DisplayString(", sweeps ");
  DisplayUint64(sweeps);
  DisplayString(", cleared ");
  DisplayUint64(cleared);
  DisplayString(")");
}
#endif

#if defined(KRAKEN_MARK_TW_TIME) && KRAKEN_MARK_TW_TIME
// MARK_TW_TIME=1 (build.sh, a diagnostic knob; mark_x64.h): the per-generation fixed costs of the heal's
// mark mode, in TSC ticks, and three counts per generation. The rollover's two bitmap zeroings are one
// loop inside heal_mark_x64.cc, which no hook enters, so the line gives the whole rollover (an upper bound
// on that loop) and an estimate: the rollover less its sweep's load-only twin and less round A, the next
// rendezvous on the same flipper (its handler is a few words per CPU, the rollover's Round's is none);
// the loop zeroes marks and grey alike, so each is half of it. The census's scan includes the marked
// objects' trace words. Interrupts stay as the caller has them, as in the product, so `worst` may hold an
// interrupt's service. Each series has one writer (the flipper, or the term's drainer); the report sorts
// each once, after the run.
#include "smp_ord_x64.h"  // LfenceRdtsc
extern "C" uint32_t gCpuCount;  // stub_x64.cc: the CPUs started
namespace {
constexpr uint64_t kTwCap = uint64_t{1} << 17;  // samples kept per series; past it only n, sum, least, worst
const char* const kTwName[kTwSeries] = {
    "tw", "rollover (Round + tag sweep + 2 bitmaps)", "sweep twin (loads only)", "round A", "greydone",
    "drain grey scan (per round)", "census marks scan", "generation", "term rounds (count)",
    "drained grey (count)", "live bytes (count)"};
struct TwSeries {
  uint64_t n, sum, least, worst, nonzero;
  uint64_t s[kTwCap];
};
TwSeries gTw[kTwSeries];
uint64_t gTwTwinMatches;  // the twin's tag matches: 0 when the sweep ran (not under HEAL_TAG_NEG=no_sweep)
uint64_t gTwLastFlip;     // the TSC at the last MarkHealFlip's entry, 0 before the first
uint64_t gTwThisFlip;     // the TSC at this MarkHealFlip's entry (MarkTwTimeFlip), recorded once its rollover returns
// The term's samples (its drain scans, one per round, the census scan and the live bytes), staged by the
// term's single drainer and added only when the term completes (MarkTwTimeTermDone), with its rounds.
constexpr uint64_t kTwStageCap = 66;  // the rounds' drain scans (at most 64: marker_roots' kMarkTermRounds) + census + live
uint32_t gTwStageSeries[kTwStageCap];
uint64_t gTwStageValue[kTwStageCap];
uint64_t gTwStaged, gTwStageLost;

void TwSiftDown(uint64_t* a, uint64_t i, uint64_t n) {
  for (;;) {
    uint64_t c = 2 * i + 1;
    if (c >= n) return;
    if (c + 1 < n && a[c + 1] > a[c]) ++c;
    if (a[i] >= a[c]) return;
    const uint64_t t = a[i];
    a[i] = a[c];
    a[c] = t;
    i = c;
  }
}

void TwSort(uint64_t* a, uint64_t n) {
  for (uint64_t i = n / 2; i-- > 0;) TwSiftDown(a, i, n);
  for (uint64_t e = n; e-- > 1;) {
    const uint64_t t = a[0];
    a[0] = a[e];
    a[e] = t;
    TwSiftDown(a, 0, e);
  }
}

// The q/d quantile of the kept samples (sorted), the nearest rank at or below.
uint64_t TwQuantile(const TwSeries& m, uint64_t q, uint64_t d) {
  const uint64_t k = m.n < kTwCap ? m.n : kTwCap;
  if (k == 0) return 0;
  const uint64_t i = k * q / d;
  return m.s[i < k ? i : k - 1];
}

void TwShow(const char* label, uint64_t v) {
  DisplayString(label);
  DisplayUint64(v);
}

// a - b - c, or "negative".
void TwShowDiff(const char* label, uint64_t a, uint64_t b, uint64_t c) {
  DisplayString(label);
  if (a >= b + c) DisplayUint64(a - b - c); else DisplayString("negative");
}
}  // namespace

uint64_t MarkTwTimeStart() { return LfenceRdtsc(); }

void MarkTwTimeAdd(uint32_t series, uint64_t v) {
  TwSeries& m = gTw[series];
  if (m.n < kTwCap) m.s[m.n] = v;
  if (m.n == 0 || v < m.least) m.least = v;
  if (v > m.worst) m.worst = v;
  if (v != 0) ++m.nonzero;
  m.sum += v;
  ++m.n;
}

void MarkTwTimeEnd(uint32_t series, uint64_t t0) { MarkTwTimeAdd(series, LfenceRdtsc() - t0); }

void MarkTwTimeStageValue(uint32_t series, uint64_t v) {
  if (gTwStaged == kTwStageCap) {
    ++gTwStageLost;
    return;
  }
  gTwStageSeries[gTwStaged] = series;
  gTwStageValue[gTwStaged] = v;
  ++gTwStaged;
}

void MarkTwTimeStage(uint32_t series, uint64_t t0) { MarkTwTimeStageValue(series, LfenceRdtsc() - t0); }

// At the term's end (marker_roots, with its rounds): every staged sample of the term, then the rounds. A
// term the report interrupts (its census running when the unit ends) adds to no series.
void MarkTwTimeTermDone(uint64_t rounds) {
  for (uint64_t i = 0; i < gTwStaged; ++i) MarkTwTimeAdd(gTwStageSeries[i], gTwStageValue[i]);
  gTwStaged = 0;
  MarkTwTimeAdd(kTwRounds, rounds);
}

void MarkHealTwTimed(uint64_t gen) {
  const uint64_t t0 = MarkTwTimeStart();
  MarkHealTw(gen);
  MarkTwTimeEnd(kTwTripwire, t0);
}

void MarkTwTimeSweepTwin(uint64_t gen) {
  const uint64_t t0 = MarkTwTimeStart();
  const uint64_t tag = HealMarkTag(gen), groups = gHealMark.groups;
  uint64_t matches = 0;
  for (uint64_t g = 0; g < groups; ++g) {
    if ((HealLoad64(&gHealMark.ythr[g]) >> 48) == tag) ++matches;
  }
  MarkTwTimeEnd(kTwSweepTwin, t0);
  gTwTwinMatches += matches;
}

// At MarkHealFlip's entry: the time the generation just ended (flip to flip). Nothing is recorded here, so
// a flip that never completes its rollover (the report taken while the flipper waits in its round) adds no
// sample to any series.
void MarkTwTimeFlip() { gTwThisFlip = LfenceRdtsc(); }

// Once HealMarkRollover has returned, before the rollover's own sample: the generation's length and its
// drained grey bits (MarkHealFlip resets them after this). The first flip ends no generation (gHgen is
// already 1 there, so the test is on the last flip's time). So every series counts completed rollovers,
// as the flips count does.
void MarkTwTimeFlipDone() {
  if (gTwLastFlip != 0) {
    MarkTwTimeAdd(kTwGeneration, gTwThisFlip - gTwLastFlip);
    MarkTwTimeAdd(kTwGrey, gDrainedGrey);
  }
  gTwLastFlip = gTwThisFlip;
}

void MarkTwTimeTerm() { MarkTwTimeStageValue(kTwLive, MarkCountsOf().live_bytes); }

void MarkTwTimeReport() {
  uint64_t median[kTwSeries] = {};
  DisplayString("\nmarker tw time (ticks unless a count; median and p99.9 of the first 131072 samples): groups ");
  DisplayUint64(gHealMark.groups);
  TwShow(", cpus ", gCpuCount);
  for (uint32_t i = 0; i < kTwSeries; ++i) {
    TwSeries& m = gTw[i];
    TwSort(m.s, m.n < kTwCap ? m.n : kTwCap);
    median[i] = TwQuantile(m, 1, 2);
    DisplayString("; ");
    DisplayString(kTwName[i]);
    TwShow(" n ", m.n);
    TwShow(" least ", m.least);
    TwShow(" median ", median[i]);
    TwShow(" p99.9 ", TwQuantile(m, 999, 1000));
    TwShow(" worst ", m.worst);
    TwShow(" sum ", m.sum);
    TwShow(" nonzero ", m.nonzero);
    TwShow(" dropped ", m.n > kTwCap ? m.n - kTwCap : 0);  // median and p99.9: the first kTwCap samples only
  }
  TwShow("; twin matches ", gTwTwinMatches);
  TwShow(", staged lost ", gTwStageLost);
  // Medians only: the rollover is the bound; less its twin and round A, an estimate of its zeroing loop.
  TwShow("; rollover bound ", median[kTwRollover]);
  TwShowDiff(", est. zeroing (rollover - twin - round A) ", median[kTwRollover], median[kTwSweepTwin], median[kTwRoundA]);
}
#endif
