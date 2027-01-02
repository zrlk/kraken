/*
 * Kraken EFI stub, x86-64: the marker's wiring to the heal's mark mode (mark_x64.h; built in every marker
 * image with COLOURS=1: GC_MARKER=1 with DOMAINS, or the test image GC_MARKER_TEST=2 with the E11 bridge;
 * build.sh KRAKEN_HEAL_MARK). Untrusted code: it calls heal_mark_x64.h's entries, which check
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
 *   (c) a bound line's env is CASed to the walk's colour in its slot (MarkHealLineEnv, each root
 *       walk), and a rebind's install heals the new one (HealLineEnv); the census PANICs on one outside
 *       the two colours.
 * The census (at each term): marked objects' trace words and line envs whose colour is neither
 * colour(g) nor colour(g - 1). Non-running threads' roots are not in it yet.
 */
#include "mark_x64.h"

#include "debug.h"          // PANIC, DisplayString, DisplayUint64
#include "gctab_x64.h"      // SccGcThreadRegs
#include "heal_x64.h"       // HealCountsNow, HealLogEntry, kHealCpus; heal_mark_x64.h (KRAKEN_HEAL_MARK)
#include "heap_x64.h"       // HeapSBase, HeapMappedBytes
#include "line_x64.h"       // LineSlot, LineSlotCount, LineSlotAt
#include "marker_x64.h"     // MarkBitmapBind
#include "marktrace_x64.h"  // MarkPeek, MarkAdoptHealed, TraceResult
#include "ord_x64.h"        // OrdLoad64, OrdStore64, Xadd64, Cas64
#include "runtime_x64.h"    // SccTcb, GprBlock, kSaved*, PhasePublish
#include "windows_x64.h"    // kColourShift, kColourMask
#include "x64.h"            // Load16
#include "x64_mmu.h"        // AllocatePages
#if defined(KRAKEN_LOS) && KRAKEN_LOS
#include "los_geom_x64.h"   // LosHolds, LosFirstOfSlot: L's log entries, grey bits and census
#endif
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
#if defined(KRAKEN_LOS) && KRAKEN_LOS
constexpr uint64_t kLGreyWords = (kLosSlots + 63) / 64;
uint64_t gLGreyDone[kLGreyWords];  // the L grey bits drained this generation (fixed: one bit per slot of L)
uint64_t gLAdopted = 0, gLAdoptedRec = 0, gLGreyAdopted = 0, gLCensus = 0;  // L log entries adopted (with a record),
                                                                     // L grey bits adopted, L objects censused
#endif

void Count(uint64_t MarkHealCounts::*f, uint64_t d = 1) { Xadd64(&(gN.*f), d); }

uint64_t HealPushesNow() {
  const HealCounts h = HealCountsNow();
  return h.pushes + h.overflow KRAKEN_HEAL_NAMES_OF(h);
}

// A coloured reference into S (or, LOS=1, into L): its colour bits (nonzero), else 0.
uint64_t ColourOfRef(uint64_t v) {
  if ((v >> 47) != 0) return 0;
  const uint64_t c = v & kColourMask, b = v & ~kColourMask;
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  if (c != 0 && LosHolds(b)) return c;
#endif
  if (c == 0 || b < gSBase + 8 || b - gSBase >= gWords * 64 * 8) return 0;
  return c;
}

// v must move to colour c: a coloured reference to a marked object, with another colour.
bool Stale(uint64_t v, uint64_t c) {
  const uint64_t vc = ColourOfRef(v);
  return vc != 0 && vc != c && MarkPeek(v) == kTraceOld;
}

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
// rec: the log entry's record word (0 for a grey-bitmap adoption: no record, the generation INEXACT). log: a log
// entry (LOS=1: an L log entry is counted, and whether it carries a record; a grey adoption is counted apart).
void Adopt(uint64_t a, uint64_t rec = 0, bool log = false) { KRAKEN_MARK_HEAL_NAME_ADOPT(a, rec)
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  if (log && LosHolds(a)) {  // an L log entry: counted, and whether it carries a record (the heal's DOMAINS L push)
    Xadd64(&gLAdopted, 1);
    if (rec != 0) Xadd64(&gLAdoptedRec, 1);
  }
#else
  (void)log;
#endif
  if (!MarkAdoptHealedUnder(a, KRAKEN_NAME_EDGE_ADOPT(rec))) Count(&MarkHealCounts::adopt_refused);
}
#else
void Adopt(uint64_t a, bool log = false) {
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  if (log && LosHolds(a)) Xadd64(&gLAdopted, 1);
#else
  (void)log;
#endif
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
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  const uint64_t* const lbits = HealMarkLosBitsOf(gHgen);  // the marked L slots: their objects, as S's above
  for (uint64_t w = 0; w < kLGreyWords; ++w) {
    for (uint64_t x = OrdLoad64(&lbits[w]); x != 0; x &= x - 1) {
      unsigned j = 0;
      const uint64_t hdr = HeapLosHeaderOf(LosFirstOfSlot(w * 64 + __builtin_ctzll(x), &j));
      if (hdr == 0) continue;
      const uint64_t h = OrdLoad64(reinterpret_cast<const uint64_t*>(hdr));
      if ((h & 7) != 7 || h < 256) continue;
      const uint64_t trace = ((h >> 36) & ((uint64_t{1} << 28) - 1)) * ((h >> 22) & ((uint64_t{1} << 14) - 1));
      ++objects;
      Xadd64(&gLCensus, 1);
      for (uint64_t k = 0; k < trace; ++k) {
        const uint64_t vc = ColourOfRef(OrdLoad64(reinterpret_cast<const uint64_t*>(hdr - 8 - 8 * k)));
        if (vc != 0 && vc != c0 && vc != c1) ++stale;
      }
    }
  }
#endif
  for (uint64_t i = 0, n = LineSlotCount(); i < n; ++i) {
    LineSlot* s = LineSlotAt(i);
    if (s == nullptr) break;
    uint64_t code = 0, env = 0;
    Load16(reinterpret_cast<uint64_t>(s->closure), &code, &env);
    if (code == 0) continue;
    const uint64_t vc = ColourOfRef(env);
    if (vc != 0 && vc != c0 && vc != c1) {
      ++envs;
      // Before the PANIC below (never on a passing term): what the slot held and where the cycle was.
      const uint64_t a = env & ~kColourMask;
      DisplayString("marker: census: line slot ");
      DisplayUint64(i);
      DisplayString(", env colour ");
      DisplayHex(vc >> kColourShift, 1);
      DisplayString(", colours ");
      DisplayHex(c0 >> kColourShift, 1);
      DisplayString(" and ");
      DisplayHex(c1 >> kColourShift, 1);
      DisplayString(", generation ");
      DisplayUint64(gen);
      DisplayString(", young ");
      DisplayUint64(a >= 8 && MarkHealYoung(a - 8) == 1 ? 1 : 0);
      DisplayString(", marked ");
      DisplayUint64(MarkPeek(env) == kTraceOld ? 1 : 0);
      DisplayString("\n");
    }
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
  KRAKEN_MARK_HEAL_NAMES_FLIP(gen) KRAKEN_CC_START() DomCycleBeginRead();
#endif
  KRAKEN_MARK_TW_TIME_ROLLOVER(HealMarkRollover(gen + 1, colour, gDrainedLog, gDrainedGrey)) KRAKEN_MARK_HEAL_TAG_ALIAS(gen + 1) KRAKEN_MARK_TW_TIME_TWIN(gen + 1)
  gHgen = gen + 1;
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  MarkDomBind(gHgen);  // the drain's dead tests: this set's start, before the colour is published
#endif
  MarkBitmapBind(HealMarkBitsOf(gHgen));
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  MarkLosBitmapBind(HealMarkLosBitsOf(gHgen));
  for (uint64_t w = 0; w < kLGreyWords; ++w) gLGreyDone[w] = 0;
#endif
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
      if (!injected && log[gDone[c]].a != 0) {  // a push: a name-only entry has no object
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
      KRAKEN_MARK_HEAL_LAST_DRAIN(log[gDone[c]].a) Adopt(log[gDone[c]].a, log[gDone[c]].rec, true);
#else
      Adopt(log[gDone[c]].a, true);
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
      KRAKEN_MARK_HEAL_LAST_DRAIN(gSBase + (w * 64 + b) * 8 + 8) Adopt(gSBase + (w * 64 + b) * 8 + 8);
      ++gDrainedGrey;
      Count(&MarkHealCounts::drained_grey);
    }
  } KRAKEN_MARK_TW_TIME_END(kTwDrainGrey)
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  const uint64_t* const lgrey = HealMarkLosGreyOf(gHgen);  // the L grey bits: each slot's object, by its header
  for (uint64_t w = 0; w < kLGreyWords; ++w) {
    for (uint64_t x = OrdLoad64(&lgrey[w]) & ~gLGreyDone[w]; x != 0; x &= x - 1) {
      const uint64_t b = __builtin_ctzll(x);
      gLGreyDone[w] |= uint64_t{1} << b;
      unsigned j = 0;
      const uint64_t hdr = HeapLosHeaderOf(LosFirstOfSlot(w * 64 + b, &j));
      Xadd64(&gLGreyAdopted, 1);
      Adopt(hdr != 0 ? hdr + 8 : LosFirstOfSlot(w * 64 + b, &j));  // no header: Adopt refuses it (counted)
      ++gDrainedGrey;
      Count(&MarkHealCounts::drained_grey);
    }
  }
#endif
}

void MarkHealTerm(uint64_t gen) { KRAKEN_MARK_TW_TIME_TERM()
  KRAKEN_MARK_HEAL_NAMES_TERM(gen) gHterm = HealPushesNow();
  gHtermGen = gen;
  Census(gen);
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  MarkDomPublish(gen);  // the generation's charges: flushed, copied and zeroed, published when EXACT
  DomReturnCarves(KRAKEN_MARK_DOM_WALK_TAG(gen)); DomCycleEnd();  // carves of dead records back; then gen's domain cycle: every walk and scan of it is done (the queue is closed)
#endif
}

void MarkHealField(uint64_t* p, uint64_t v, TraceResult r) {
#if defined(KRAKEN_MARKER_NEG) && KRAKEN_MARKER_NEG == 10  // MARKER_NEG=no_field_recolour
  (void)p, (void)v, (void)r;
#else
  // kTraceYoung too: a young referent is not marked, but the field still takes the generation's colour.
  if (r != kTraceQueued && r != kTraceOld && r != kTraceLate && r != kTraceYoung && r != KRAKEN_HANDLE_FIELD_R) return;
  const uint64_t c = OrdLoad64(&gColour), vc = KRAKEN_HANDLE_FIELD_VC(r, v);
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
  if (c == 0 || !(Stale(v, c) || KRAKEN_STALE_HANDLE(v, c))) return;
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
    if (!(Stale(*w[i], c) || KRAKEN_STALE_HANDLE_TCB(*w[i], c))) continue;
    *w[i] = (*w[i] & ~kColourMask) | c;
    Count(&MarkHealCounts::tcb_words);
  }
#endif
}

#if defined(KRAKEN_LOS) && KRAKEN_LOS
bool MarkHealLosYoung(uint64_t s) { return gHgen != 0 && HealMarkLosYoung(gHgen, s); }
#endif

int MarkHealYoung(uint64_t hdr) {
  if (gHgen < 2) return -1;
  return HealMarkIsYoung(hdr, gHgen) ? 1 : 0;
}

void MarkHealDispatch(SccTcb* t, uint64_t gen) { ThreadMaskSet(t, kColourMask & ~MarkHealColourOf(gen)); }

void MarkHealReport() {
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  MarkDomReport(); KRAKEN_HEAL_HANDLER_REPORT()
#endif
  KRAKEN_LINE_HEAL_REPORT() const MarkHealCounts& n = gN;
  DisplayString("marker heal: generation ");
  DisplayUint64(gHgen);
  DisplayString(", flips ");
  DisplayUint64(OrdLoad64(&n.flips)); DisplayString(", heal calls "); DisplayUint64(HealCountsNow().calls); KRAKEN_MARK_HEAL_RECORD_EDGES()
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
  DisplayUint64(OrdLoad64(&n.stale_envs)); MarkHealReportStale(); KRAKEN_MARK_HEAL_NAMES_REPORT()
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  DisplayString("; L adopted ");
  DisplayUint64(OrdLoad64(&gLAdopted));
  DisplayString(", with a record ");
  DisplayUint64(OrdLoad64(&gLAdoptedRec));
  DisplayString(", L grey adopted ");
  DisplayUint64(OrdLoad64(&gLGreyAdopted));
  DisplayString(", L objects ");
  DisplayUint64(OrdLoad64(&gLCensus));
#endif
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
uint64_t PhaseGenLoad();  // phase_x64.cc: gPhaseGen (KRAKEN_MARKER, PHASE_HS)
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
// The collection's per-thread rule (debug.h KRAKEN_PHASE_THREAD_BAD; colours_x64.cc PhaseThreadsCount).
// (1) A thread that is running on a CPU (state Running, saved None, that CPU's current) has its own
// generation's mask, kernel code or not: Resume writes the mask at dispatch (thread_x64.cc,
// KRAKEN_PHASE_DISPATCH: PhaseDispatch, then MarkHealDispatch) before it sets current, Running and None.
// EnterThread's first thread is Running with no dispatch; its kInitialBadMask is generation 0's.
// Any other thread's mask may lag its ckpt by any number of flips, and is not bad: a switch-out sets
// saved before its flip (PhaseSwitchOut), and the stopped walk flips only stopped threads
// (marker_roots_x64.cc, StoppedNow), both with no mask write; the mask follows at the next dispatch.
// Only checks read a thread's mask while it is not running. (2) A running unit thread is at its CPU's
// acknowledgement, or armed one behind it (the round acknowledged the CPU and armed the thread).
// PHASE_THREAD_NEG=old_rule (a test build) judges (1) for every dispatched thread, the lagging ones too.
bool MarkHealThreadOk(const SccTcb* t) {
  const uint64_t ck = OrdLoad64(&t->ckpt), g = GoodColourOf(OrdLoad64(&t->bad_mask));
#if defined(KRAKEN_PHASE_THREAD_NEG) && KRAKEN_PHASE_THREAD_NEG == 2
  if (t->saved != kSavedFull && t->state != kThreadInit && g != MarkHealColourOf(ck)) return false;
#endif
  if (t->state != kThreadRunning) return true;
  for (uint32_t j = 0; j < gCpuCount; ++j) {
    if (gCpus[j].current != t) continue;
    if (t->saved == kSavedNone && g != MarkHealColourOf(ck)) return false;
    if (t->kernel_code != 0) return true;
    const uint64_t ack = OrdLoad64(&gCpus[j].phase_ack);
    return ck == ack || (ck + 1 == ack && OrdLoad64(&gCpus[j].ckpt_pending) == ack);
  }
  return true;
}
#endif

#if (defined(KRAKEN_GC_RECLAIM_TEST) && KRAKEN_GC_RECLAIM_TEST) || (defined(KRAKEN_GC_RECLAIM) && KRAKEN_GC_RECLAIM)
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
#include "page_alloc_x64.h"  // PageAllocForUnit, PageFree: the term stage's pages
extern "C" uint32_t gCpuCount;  // stub_x64.cc: the CPUs started
extern uint64_t gTicksPerSecond;  // stub_x64.cc (CalibrateTicks)
SccTcb* KernelSpawnDetached(const void* entry, uint64_t arg);  // thread_x64.cc
namespace {
constexpr uint64_t kTwCap = uint64_t{1} << 17;  // samples kept per series; past it only n, sum, least, worst
const char* const kTwName[kTwSeries] = {
    "tw", "rollover (Round + tag sweep + 2 bitmaps)", "sweep twin (loads only)", "round A", "greydone",
    "drain grey scan (per round)", "census marks scan", "generation", "term rounds (count)",
    "drained grey (count)", "live bytes (count)", "rollover run", "greydone run", "drain grey scan run",
    "census marks scan run", "generation run"};
struct TwSeries {
  uint64_t n, sum, least, worst, nonzero;
  uint64_t s[kTwCap];
};
TwSeries gTw[kTwSeries];
// The report's view: each series' summary as of the last completed flip. The flipper fills the buffer
// the report is not reading and then publishes it (TwCommit), so a report taken mid-flip reads the last
// complete one. A series' samples s[0 .. n) of a published n never change after the commit: an Add
// writes only s[n] with n increasing, and nothing resets n or s.
struct TwSum {
  uint64_t n, sum, least, worst, nonzero;
};
struct TwPub {
  uint64_t committed;  // the commits, this one included
  uint64_t flips;      // MarkTwTimeFlip's count at this commit
  TwSum series[kTwSeries];
};
TwPub gTwPub[2];
uint64_t gTwPublished;  // the buffer the report reads
uint64_t gTwFlips;      // MarkTwTimeFlip's count
uint64_t gTwTwinMatches;  // the twin's tag matches: 0 when the sweep ran (not under HEAL_TAG_NEG=no_sweep)
uint64_t gTwLastFlip;     // the TSC at the last MarkHealFlip's entry, 0 before the first
uint64_t gTwThisFlip;     // the TSC at this MarkHealFlip's entry (MarkTwTimeFlip), recorded once its rollover returns
uint64_t gTwLastFlipOff, gTwThisFlipOff;  // the flipper's switched-out total at those two entries
// The flipper's time off its CPU. Only the boot CPU ever runs it (a kernel thread never migrates), so
// only that CPU's Resume writes these, and only while the flipper is not running; the flipper reads them.
uint64_t gTwOwner;   // the flipper's SccTcb (its address), from the check on; 0 before
uint64_t gTwOff;     // its ticks switched out, summed
uint64_t gTwOffAt;   // the TSC at its last switch-out
uint64_t gTwOuts;    // its switch-outs
uint64_t gTwOpen;    // its timers open now
uint64_t gTwBlocks, gTwBlocksTimed;  // its Schedule entries (it never parks), and those with a timer open
uint64_t gTwForeign;  // timers started by another thread: their wall time only
// The check (MarkTwTimeCheck): one fixed work timed alone and beside a spinning thread on the same CPU.
// Alone runs rounds until its own run time reaches 20 ms (or the cap); shared runs as many rounds.
struct TwCheck {
  uint64_t wall, run, off, outs, gaps, isr, rounds, base;
  uint64_t lone_gaps, lone;  // gaps across which the flipper was never switched out: their count and ticks
  uint64_t off_gap, off_other;  // the switched-out ticks within gap steps, and within every other step
  // The gap steps, and those whose switched-out ticks exceed the step's gap by over 2 microseconds.
  uint64_t gap_steps, off_over;
  int64_t off_less_gap;  // over the gap steps, the largest switched-out ticks less the step's gap (signed)
};
TwCheck gTwCheckAlone, gTwCheckShared;
// The check's progress, for the report: 0 not run, 1 alone, 2 shared, 3 stopping the spinner, 4 done.
enum : uint64_t { kTwCheckNone, kTwCheckAlone, kTwCheckShared, kTwCheckStopping, kTwCheckDone };
uint64_t gTwCheckState;
uint64_t gTwSpinOn, gTwSpinDone, gTwSpinLeaving;  // the spinner's own on-CPU ticks; the stop and its answer
uint64_t gTwCpu;         // the flipper's CPU, from the check on
uint64_t gTwSpawnArmed;  // that CPU's slice right after the spinner's spawn: 0 not read, 1 armed, 2 not armed
uint64_t gTwSharedIrqs;  // interrupt ends on that CPU while the shared phase was open (ThreadPreemptCheck's hook)
constexpr uint64_t kTwCheckBytes = uint64_t{1} << 20, kTwCheckChunk = 4096, kTwCheckRoundCap = 4096;
constexpr uint64_t kTwCheckRoundSteps = kTwCheckBytes / kTwCheckChunk;
alignas(4096) uint8_t gTwCheckBuf[kTwCheckBytes];
uint64_t gTwCheckStep[kTwCheckRoundSteps];  // the first round's steps, which set the base
uint64_t gTwCheckOff[kTwCheckRoundSteps];  // and the flipper's switched-out ticks across each
// The term's samples (its drain scans, one per round, the census scan, each with its run time, and the
// live bytes), staged by the term's single drainer and added only when the term completes
// (MarkTwTimeTermDone), with its rounds.
// A term has as many rounds as it needs (marker_roots_x64.cc MarkFlipDone), so the stage is a chain of pages
// (PageAllocForUnit, which keeps the reserve), taken as the term's samples grow and given back when it ends.
// A page refused is `staged lost` (its sample is dropped); nothing else bounds the stage.
constexpr uint64_t kTwStagePairs = 255;
struct TwStagePage {
  TwStagePage* next;
  uint64_t n;  // pairs used in this page
  struct {
    uint64_t series, value;
  } p[kTwStagePairs];
};
static_assert(sizeof(TwStagePage) == 4096, "marker tw time: one stage page per page");
TwStagePage* gTwStageHead = nullptr;
TwStagePage* gTwStageTail = nullptr;
uint64_t gTwStageLost;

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

// The q/d quantile of the first k samples (sorted), the nearest rank at or below.
uint64_t TwQuantile(const uint64_t* s, uint64_t k, uint64_t q, uint64_t d) {
  if (k == 0) return 0;
  const uint64_t i = k * q / d;
  return s[i < k ? i : k - 1];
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

namespace {
// The run time's counterpart of a pass's series, or kTwSeries.
uint32_t TwRunOf(uint32_t series) {
  switch (series) {
    case kTwRollover: return kTwRolloverRun;
    case kTwGreyDone: return kTwGreyDoneRun;
    case kTwDrainGrey: return kTwDrainGreyRun;
    case kTwCensus: return kTwCensusRun;
    default: return kTwSeries;
  }
}

uint64_t TwSelf() { return readgsqword(offsetof(Cpu, current)); }

// The TSC and the switched-out total as one pair: the total changes only across a switch-out and its
// switch-in, so a second read that still finds it equal brackets no switch.
void TwNow(uint64_t* tsc, uint64_t* off) {
  for (;;) {
    const uint64_t o = OrdLoad64(&gTwOff);
    const uint64_t t = LfenceRdtsc();
    if (OrdLoad64(&gTwOff) == o) {
      *tsc = t;
      *off = o;
      return;
    }
  }
}

// A step past the base: a gap (over 50 microseconds: the CPU was away) or an interrupt (over 2). A gap
// with no switch-out across it is time the flipper lost without leaving its CPU (a long interrupt, or
// under QEMU the host running something else).
void TwClassify(TwCheck* r, uint64_t step, uint64_t base, uint64_t off) {
  const uint64_t x = step > base ? step - base : 0;
  if (x > gTicksPerSecond / 20000) {
    r->gaps += x;
    r->off_gap += off;
    ++r->gap_steps;
    if (off > x + gTicksPerSecond / 500000) ++r->off_over;
    const int64_t e = static_cast<int64_t>(off) - static_cast<int64_t>(x);
    if (r->gap_steps == 1 || e > r->off_less_gap) r->off_less_gap = e;
    if (off == 0) {
      ++r->lone_gaps;
      r->lone += x;
    }
  } else {
    r->off_other += off;
    if (x > gTicksPerSecond / 500000) r->isr += x;
  }
}

// The check's work on one 4 KiB chunk of gTwCheckBuf.
void TwCheckStore(uint64_t k, uint64_t v) {
  uint64_t* const q = reinterpret_cast<uint64_t*>(&gTwCheckBuf[k * kTwCheckChunk]);
  for (uint64_t w = 0; w < kTwCheckChunk / 8; ++w) OrdStore64(&q[w], v);
}

// One untimed round of the work, so the timed rounds start on a buffer already written once.
void TwCheckWarm() {
  for (uint64_t k = 0; k < kTwCheckRoundSteps; ++k) TwCheckStore(k, ~uint64_t{0});
}

// One timed work: rounds of stores over gTwCheckBuf, one TSC step per chunk. With rounds 0, the rounds
// run until their own run time reaches 20 ms or kTwCheckRoundCap (the count is the result's rounds);
// otherwise exactly rounds. The base is the first round's least step.
TwCheck TwCheckWork(uint64_t rounds) {
  TwCheck r = {};
  const MarkTwClock t0 = MarkTwTimeStart();
  const uint64_t outs0 = OrdLoad64(&gTwOuts), want = gTicksPerSecond / 50;
  uint64_t last, last_off, base = ~uint64_t{0}, round = 0;
  TwNow(&last, &last_off);
  for (;; ++round) {
    if (round == (rounds != 0 ? rounds : kTwCheckRoundCap)) break;
    if (rounds == 0 && round != 0) {
      uint64_t t, o;
      TwNow(&t, &o);
      if ((t - t0.tsc) - (o - t0.off) >= want) break;
    }
    for (uint64_t k = 0; k < kTwCheckRoundSteps; ++k) {
      TwCheckStore(k, round);
      uint64_t now, off;
      TwNow(&now, &off);
      if (round == 0) {
        gTwCheckStep[k] = now - last;
        gTwCheckOff[k] = off - last_off;
      } else {
        TwClassify(&r, now - last, base, off - last_off);
      }
      last = now;
      last_off = off;
    }
    if (round == 0) {
      for (uint64_t k = 0; k < kTwCheckRoundSteps; ++k) base = gTwCheckStep[k] < base ? gTwCheckStep[k] : base;
      for (uint64_t k = 0; k < kTwCheckRoundSteps; ++k) TwClassify(&r, gTwCheckStep[k], base, gTwCheckOff[k]);
    }
  }
  uint64_t t1, o1;
  TwNow(&t1, &o1);
  --gTwOpen;
  r.wall = t1 - t0.tsc;
  r.off = o1 - t0.off;
  r.run = r.wall - r.off;
  r.outs = OrdLoad64(&gTwOuts) - outs0;
  r.rounds = round;
  r.base = base;
  return r;
}

using TwParkFn = KRAKEN_SCC_ABI void (*)();

// The check's other thread, on the flipper's CPU: its own on-CPU ticks (steps under 2 microseconds),
// until the flipper stops it; then parked for good (a detached kernel thread never exits).
[[noreturn]] KRAKEN_SCC_ABI void TwSpinner(uint64_t) {
  const uint64_t near = gTicksPerSecond / 500000;
  uint64_t last = LfenceRdtsc();
  while (OrdLoad64(&gTwSpinDone) == 0) {
    const uint64_t now = LfenceRdtsc();
    if (now - last < near) OrdStore64(&gTwSpinOn, OrdLoad64(&gTwSpinOn) + (now - last));
    last = now;
  }
  OrdStore64(&gTwSpinLeaving, 1);
  for (;;) reinterpret_cast<TwParkFn>(const_cast<void*>(gKabi.routine[kSccRtPark]))();
}
}  // namespace

MarkTwClock MarkTwTimeStart() {
  MarkTwClock c = {};
  TwNow(&c.tsc, &c.off);
  c.owned = gTwOwner != 0 && TwSelf() == gTwOwner;
  if (c.owned) ++gTwOpen; else ++gTwForeign;
  return c;
}

// Resume's hook (interrupts masked): the flipper leaving its CPU, or coming back to it.
void MarkTwTimeSwitch(const void* from, const void* to) {
  const uint64_t o = OrdLoad64(&gTwOwner);
  if (o == 0) return;
  const uint64_t f = reinterpret_cast<uint64_t>(from), t = reinterpret_cast<uint64_t>(to);
  if (f == o && t != o) {
    OrdStore64(&gTwOffAt, LfenceRdtsc());
    OrdStore64(&gTwOuts, OrdLoad64(&gTwOuts) + 1);
  } else if (t == o && f != o) {
    OrdStore64(&gTwOff, OrdLoad64(&gTwOff) + (LfenceRdtsc() - OrdLoad64(&gTwOffAt)));
  }
}

// Schedule's hook: the flipper entering Schedule (it never parks, so this is expected never to happen
// while one of its timers is open).
void MarkTwTimeBlock(const void* self) {
  const uint64_t o = OrdLoad64(&gTwOwner);
  if (o == 0 || reinterpret_cast<uint64_t>(self) != o) return;
  ++gTwBlocks;
  if (gTwOpen != 0) ++gTwBlocksTimed;
}

// ThreadPreemptCheck's hook (an interrupt's end, interrupts masked): counted on the flipper's CPU while the
// check's shared phase is open. Only that CPU writes the count.
void MarkTwTimeInterrupt() {
  if (OrdLoad64(&gTwCheckState) != kTwCheckShared || ThisCpuIndex() != OrdLoad64(&gTwCpu)) return;
  OrdStore64(&gTwSharedIrqs, OrdLoad64(&gTwSharedIrqs) + 1);
}

// On the flipper, before its first flip: the owner set, one untimed round, then the work alone (its
// rounds calibrated), then as many rounds beside the spinner, which is stopped and seen parked before
// the flipper goes on.
void MarkTwTimeCheck() {
  OrdStore64(&gTwCpu, ThisCpuIndex());
  OrdStore64(&gTwOwner, TwSelf());
  OrdStore64(&gTwCheckState, kTwCheckAlone);
  TwCheckWarm();
  gTwCheckAlone = TwCheckWork(0);
  // The spawn and the read of this CPU's slice with no interrupt between them: with no slice armed, the
  // spinner runs only after some unrelated interrupt (KernelSpawn arms one). The spawn's slot refill and
  // stack take run masked too, a latency this check accepts.
  const uint64_t fl = IrqSaveCli();
  SccTcb* const spinner = KernelSpawnDetached(reinterpret_cast<const void*>(&TwSpinner), 0);
  OrdStore64(&gTwSpawnArmed, readgsqword(offsetof(Cpu, slice_entry) + offsetof(TimerEntry, queued)) != 0 ? 1 : 2);
  IrqRestore(fl);
  if (spinner == nullptr) PANIC("marker tw time: the check's thread was not spawned");
  OrdStore64(&gTwCheckState, kTwCheckShared);
  gTwCheckShared = TwCheckWork(gTwCheckAlone.rounds);
  OrdStore64(&gTwCheckState, kTwCheckStopping);
  OrdStore64(&gTwSpinDone, 1);
  while (OrdLoad64(reinterpret_cast<const uint64_t*>(&spinner->state)) != kThreadBlocked) __asm__ volatile("pause");
  OrdStore64(&gTwCheckState, kTwCheckDone);
}

void MarkTwTimeAdd(uint32_t series, uint64_t v) {
  TwSeries& m = gTw[series];
  if (m.n < kTwCap) m.s[m.n] = v;
  if (m.n == 0 || v < m.least) m.least = v;
  if (v > m.worst) m.worst = v;
  if (v != 0) ++m.nonzero;
  m.sum += v;
  ++m.n;
}

void MarkTwTimeEnd(uint32_t series, const MarkTwClock& t0) {
  uint64_t t1, o1;
  TwNow(&t1, &o1);
  MarkTwTimeAdd(series, t1 - t0.tsc);
  if (!t0.owned) return;
  --gTwOpen;
  const uint32_t run = TwRunOf(series);
  if (run != kTwSeries) MarkTwTimeAdd(run, (t1 - t0.tsc) - (o1 - t0.off));
}

void MarkTwTimeStageValue(uint32_t series, uint64_t v) {
  TwStagePage* t = gTwStageTail;
  if (t == nullptr || t->n == kTwStagePairs) {
    TwStagePage* const g = reinterpret_cast<TwStagePage*>(PageAllocForUnit());  // zeroed
    if (g == nullptr) {
      ++gTwStageLost;  // no page: the sample is dropped, counted
      return;
    }
    if (t == nullptr) gTwStageHead = g; else t->next = g;
    gTwStageTail = t = g;
  }
  t->p[t->n].series = series;
  t->p[t->n].value = v;
  ++t->n;
}

void MarkTwTimeStage(uint32_t series, const MarkTwClock& t0) {
  uint64_t t1, o1;
  TwNow(&t1, &o1);
  MarkTwTimeStageValue(series, t1 - t0.tsc);
  if (!t0.owned) return;
  --gTwOpen;
  const uint32_t run = TwRunOf(series);
  if (run != kTwSeries) MarkTwTimeStageValue(run, (t1 - t0.tsc) - (o1 - t0.off));
}

// At the term's end (marker_roots, with its rounds): every staged sample of the term, then the rounds. A
// term the report interrupts (its census running when the unit ends) adds to no series.
void MarkTwTimeTermDone(uint64_t rounds) {
  for (TwStagePage* g = gTwStageHead; g != nullptr;) {
    for (uint64_t i = 0; i < g->n; ++i) MarkTwTimeAdd(static_cast<uint32_t>(g->p[i].series), g->p[i].value);
    TwStagePage* const next = g->next;
    PageFree(reinterpret_cast<uint64_t>(g));
    g = next;
  }
  gTwStageHead = gTwStageTail = nullptr;
  MarkTwTimeAdd(kTwRounds, rounds);
}

namespace {
// The flip's last TW sample is tw's, so its commit follows it: every series' summary into the buffer the
// report is not reading, then that buffer published. The flipper is the only writer.
void TwCommit() {
  const uint64_t b = 1 - OrdLoad64(&gTwPublished);
  TwPub& p = gTwPub[b];
  for (uint32_t i = 0; i < kTwSeries; ++i) {
    const TwSeries& m = gTw[i];
    p.series[i] = {m.n, m.sum, m.least, m.worst, m.nonzero};
  }
  p.committed = gTwPub[1 - b].committed + 1;
  p.flips = gTwFlips;
  OrdStore64(&gTwPublished, b);
}
}  // namespace

void MarkHealTwTimed(uint64_t gen) {
  const MarkTwClock t0 = MarkTwTimeStart();
  MarkHealTw(gen);
  MarkTwTimeEnd(kTwTripwire, t0);
  TwCommit();
}

void MarkTwTimeSweepTwin(uint64_t gen) {
  const MarkTwClock t0 = MarkTwTimeStart();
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
void MarkTwTimeFlip() {
  TwNow(&gTwThisFlip, &gTwThisFlipOff);
  ++gTwFlips;
}

// Once HealMarkRollover has returned, before the rollover's own sample: the generation's length and its
// drained grey bits (MarkHealFlip resets them after this). The first flip ends no generation (gHgen is
// already 1 there, so the test is on the last flip's time). So every series counts completed rollovers,
// as the flips count does.
void MarkTwTimeFlipDone() {
  if (gTwLastFlip != 0) {
    MarkTwTimeAdd(kTwGeneration, gTwThisFlip - gTwLastFlip);
    MarkTwTimeAdd(kTwGenerationRun, (gTwThisFlip - gTwLastFlip) - (gTwThisFlipOff - gTwLastFlipOff));
    MarkTwTimeAdd(kTwGrey, gDrainedGrey);
  }
  gTwLastFlip = gTwThisFlip;
  gTwLastFlipOff = gTwThisFlipOff;
}

void MarkTwTimeTerm() { MarkTwTimeStageValue(kTwLive, MarkCountsOf().live_bytes); }

void MarkTwTimeReport() {
  uint64_t median[kTwSeries] = {};
  const TwPub& c = gTwPub[OrdLoad64(&gTwPublished)];
  DisplayString("\nmarker tw time (ticks unless a count; median and p99.9 of the first 131072 samples): groups ");
  DisplayUint64(gHealMark.groups);
  TwShow(", cpus ", gCpuCount);
  // Every series as of the last commit; only its committed prefix is sorted, so the samples past it keep
  // their order for the beyond-commit list below.
  for (uint32_t i = 0; i < kTwSeries; ++i) {
    TwSeries& m = gTw[i];
    const TwSum& p = c.series[i];
    const uint64_t kept = p.n < kTwCap ? p.n : kTwCap;
    TwSort(m.s, kept);
    median[i] = TwQuantile(m.s, kept, 1, 2);
    DisplayString("; ");
    DisplayString(kTwName[i]);
    TwShow(" n ", p.n);
    TwShow(" least ", p.least);
    TwShow(" median ", median[i]);
    TwShow(" p99.9 ", TwQuantile(m.s, kept, 999, 1000));
    TwShow(" worst ", p.worst);
    TwShow(" sum ", p.sum);
    TwShow(" nonzero ", p.nonzero);
    TwShow(" dropped ", p.n > kTwCap ? p.n - kTwCap : 0);  // median and p99.9: the first kTwCap samples only
  }
  TwShow("; committed ", c.committed);
  DisplayString(c.flips == gTwFlips ? " cut mid-flip no" : " cut mid-flip yes");
  // The samples a flip the report cut had added (not judged): those past the commit, in the kept range.
  for (uint32_t i = 0; i < kTwSeries; ++i) {
    const TwSeries& m = gTw[i];
    const uint64_t n = c.series[i].n;
    if (m.n <= n) continue;
    DisplayString("; beyond commit: ");
    DisplayString(kTwName[i]);
    for (uint64_t j = n; j < m.n && j < kTwCap; ++j) TwShow(" ", m.s[j]);
    if (m.n > kTwCap) TwShow(" beyond dropped ", m.n - (n > kTwCap ? n : kTwCap));
  }
  // A term the report cut: its staged samples, never added to a series (not judged).
  bool first = true;
  for (const TwStagePage* g = gTwStageHead; g != nullptr; g = g->next) {
    for (uint64_t i = 0; i < g->n; ++i) {
      DisplayString(first ? "; staged: " : ", ");
      first = false;
      DisplayString(kTwName[g->p[i].series]);
      TwShow(" ", g->p[i].value);
    }
  }
  TwShow("; twin matches ", gTwTwinMatches);
  TwShow(", staged lost ", gTwStageLost);
  // Medians only: the rollover is the bound; less its twin and round A, an estimate of its zeroing loop.
  TwShow("; rollover bound ", median[kTwRollover]);
  TwShowDiff(", est. zeroing (rollover - twin - round A) ", median[kTwRollover], median[kTwSweepTwin], median[kTwRoundA]);
  TwShow("; switched out ", OrdLoad64(&gTwOff));
  TwShow(" in ", OrdLoad64(&gTwOuts));
  TwShow(" switch-outs; flipper blocks ", gTwBlocks);
  TwShow(", timed ", gTwBlocksTimed);
  TwShow("; foreign ", gTwForeign);
  const TwCheck* const ck[2] = {&gTwCheckAlone, &gTwCheckShared};
  const char* const ckName[2] = {"; check alone", "; check shared"};
  const uint64_t state = OrdLoad64(&gTwCheckState);
  if (state == kTwCheckNone) DisplayString("; check not run");
  if (state != kTwCheckNone && state != kTwCheckDone) {
    TwShow("; check cut by unit end (state ", state);
    DisplayString(")");
  }
  if (state >= kTwCheckShared) {
    TwShow("; check rounds ", gTwCheckAlone.rounds);
    DisplayString(gTwCheckAlone.rounds == kTwCheckRoundCap ? " capped yes" : " capped no");
  }
  for (uint32_t i = 0; i < 2; ++i) {
    if (state == kTwCheckNone) break;
    DisplayString(ckName[i]);
    // A phase the unit's end cut prints no numbers: alone is complete from state 2, shared from 3.
    if (state < (i == 0 ? kTwCheckShared : kTwCheckStopping)) {
      DisplayString(" incomplete");
      continue;
    }
    TwShow(" run ", ck[i]->run);
    TwShow(" wall ", ck[i]->wall);
    TwShow(" off ", ck[i]->off);
    TwShow(" outs ", ck[i]->outs);
    TwShow(" gaps ", ck[i]->gaps);
    TwShow(" isr ", ck[i]->isr);
    TwShow(" base ", ck[i]->base);
    TwShow(" gaps without switch-out ", ck[i]->lone_gaps);
    TwShow(" ticks ", ck[i]->lone);
    TwShow(" off in gap steps ", ck[i]->off_gap);
    TwShow(" off elsewhere ", ck[i]->off_other);
    TwShow(" off outside steps ", ck[i]->off - ck[i]->off_gap - ck[i]->off_other);
    TwShow(" gap steps ", ck[i]->gap_steps);
    TwShow(" off over gap + 2 us (", gTicksPerSecond / 500000);
    TwShow(" ticks) ", ck[i]->off_over);
    if (ck[i]->off_less_gap >= 0) {
      TwShow(" largest off less gap ", static_cast<uint64_t>(ck[i]->off_less_gap));
    } else {
      TwShow(" largest off less gap -", static_cast<uint64_t>(-ck[i]->off_less_gap));
    }
    // Per switch-out, the gaps the switched-out total does not cover (the switch path either side of
    // Resume's stamp, which stays in run), or the reverse, signed.
    const uint64_t outs = ck[i]->outs == 0 ? 1 : ck[i]->outs;
    if (ck[i]->gaps >= ck[i]->off) {
      TwShow(" (gaps - off)/outs ", (ck[i]->gaps - ck[i]->off) / outs);
    } else {
      TwShow(" (gaps - off)/outs -", (ck[i]->off - ck[i]->gaps) / outs);
    }
  }
  if (state == kTwCheckDone && gTwCheckAlone.run != 0 && gTwCheckAlone.outs + gTwCheckShared.outs != 0) {
    // The shared phase's run less the alone phase's, less the switch path's residue (r = gaps - off per
    // switch-out, over both phases): |run_s - run_a - (outs_s - outs_a) r| / run_a, in thousandths.
    const TwCheck& a = gTwCheckAlone;
    const TwCheck& h = gTwCheckShared;
    const int64_t r = (static_cast<int64_t>(a.gaps - a.off) + static_cast<int64_t>(h.gaps - h.off)) /
                      static_cast<int64_t>(a.outs + h.outs);
    int64_t d = static_cast<int64_t>(h.run - a.run) - (static_cast<int64_t>(h.outs) - static_cast<int64_t>(a.outs)) * r;
    if (d < 0) d = -d;
    TwShow("; shared less alone, less the residue (thousandths) ", static_cast<uint64_t>(d) * 1000 / a.run);
  }
  TwShow("; the other thread on the CPU ", OrdLoad64(&gTwSpinOn));
  TwShow(", left ", OrdLoad64(&gTwSpinLeaving));
  const uint64_t armed = OrdLoad64(&gTwSpawnArmed);
  DisplayString(armed == 0 ? "; slice armed at spawn not read" : armed == 1 ? "; slice armed at spawn yes"
                                                                             : "; slice armed at spawn no");
  TwShow("; shared interrupts ", OrdLoad64(&gTwSharedIrqs));
}
#endif

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
// MarkHealTcb with DOMAINS (mark_x64.h, KRAKEN_MARK_HEAL_TCB_OF): MarkHealStaleTcb's check, then MarkHealTcb's
// recolour, on the words MarkTcbWords takes as roots, so a dead pair's target, which the walk does not
// follow, is neither checked nor recoloured, and a word the entry does not declare is not touched. Called
// after MarkTcbRoots took the same words; a refused classification was counted there.
namespace {
void StaleTcbWord(void*, uint64_t* w, uint64_t) { MarkHealStaleCheck(OrdLoad64(w)); }
void RecolourTcbWord(void* cx, uint64_t* w, uint64_t) {
  const uint64_t c = *static_cast<const uint64_t*>(cx);
  if (!(Stale(*w, c) || KRAKEN_STALE_HANDLE_TCB(*w, c))) return;
  *w = (*w & ~kColourMask) | c;
  Count(&MarkHealCounts::tcb_words);
}
}  // namespace

void MarkHealTcbWords(SccTcb* t) {
  if (!MarkTcbWords(t, 0, true, StaleTcbWord, nullptr)) return;
#if !defined(KRAKEN_MARKER_NEG) || KRAKEN_MARKER_NEG != 11  // MARKER_NEG=no_root_recolour
  uint64_t c = OrdLoad64(&gColour);
  if (c != 0) MarkTcbWords(t, 0, true, RecolourTcbWord, &c);
  if (c != 0) MarkHealDeadTcbWords(t, c);
#endif
}
#endif

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
// A dead pair's name and colour (mark_x64.h).
namespace {
bool gLastDrain = false;  // inside MarkHealNamesTerm's last drain (the flipper's)
uint64_t gNamesAdopted = 0, gNamesClosed = 0, gNameOverflowGens = 0, gDeadTargets = 0;  // Xadd64, or the flipper's

// v moved to colour c, its address and the rest unchanged: a coloured reference into S with another colour.
bool RecolourDead(uint64_t* w, uint64_t c) {
  const uint64_t v = *w, vc = ColourOfRef(v);
  if (c == 0 || vc == 0 || vc == c) return false;
  *w = (v & ~kColourMask) | c;
  Xadd64(&gDeadTargets, 1);
  return true;
}
void RecolourDeadTcbWord(void* cx, uint64_t* w, uint64_t) { RecolourDead(w, *static_cast<const uint64_t*>(cx)); }
}  // namespace

void MarkHealNameAdopt(uint64_t rec) {
  (void)KRAKEN_NAME_EDGE_ADOPT(rec);  // the record's NameEdge (idempotent per generation); no object to adopt
  Xadd64(&gNamesAdopted, 1);
}

void MarkHealLastDrainCheck(uint64_t a) {
  if (gLastDrain && a != 0) PANIC("marker: a heal pushed after the termination");
}

void MarkHealNamesTerm(uint64_t gen) {
  if (gHgen != gen + 1) PANIC("marker: a termination of a generation the heal was not rolled over to");
  // The window closed with a round: every name entry is written before it, so the last drain takes
  // them all, and nothing is written in this set after it (heal_mark_x64.h, HealMarkNameIn).
  HealMarkNamesClose(gHgen);
  gLastDrain = true;
  MarkHealDrain();
  gLastDrain = false;
  if (HealMarkNameOverflowOf(gHgen)) {  // a name lost to a full log: nothing is published from this generation
    MarkDomCharge(0, 1);
    ++gNameOverflowGens;
  }
}

void MarkHealNamesFlip(uint64_t gen) {
  // The set of generation gen - 1, which this rollover zeroes: its loads after its window closed.
  if (gen >= 2) gNamesClosed += HealMarkNamesClosedOf(gen - 1);
}

void MarkHealNamesReport() {
  uint64_t closed = gNamesClosed;
  if (gHgen >= 2) closed += HealMarkNamesClosedOf(gHgen) + HealMarkNamesClosedOf(gHgen - 1);
  DisplayString("; names drained ");
  DisplayUint64(OrdLoad64(&gNamesAdopted));
  DisplayString(", names after close ");
  DisplayUint64(closed);
  DisplayString(" overflow generations ");
  DisplayUint64(gNameOverflowGens);
  DisplayString(", dead targets recoloured ");
  DisplayUint64(OrdLoad64(&gDeadTargets));
}

void MarkHealDeadTarget(SccTcb* t, const SccGcThreadRegs& r, uint64_t* where) {
  const uint64_t v = *where;
  if (!RecolourDead(where, OrdLoad64(&gColour))) return;
  if (where >= &r.gpr[0] && where < &r.gpr[16]) {  // WalkThread's copy: the source word is the TCB's
    uint64_t* const src = Source(t, r, static_cast<uint64_t>(where - &r.gpr[0]));
    if (src == nullptr) PANIC("marker: a dead pair's target in a synthesized register");
    if (*src != v) PANIC("marker: a dead pair's register target differs from its TCB source");
    *src = *where;
  }
}

void MarkHealDeadTcbWords(SccTcb* t, uint64_t colour) {
#if defined(KRAKEN_MARKER_DOM_NEG) && KRAKEN_MARKER_DOM_NEG == 11  // MARKER_DOM_NEG=no_dead_recolour
  (void)t, (void)colour;
#else
  MarkTcbDeadTargets(t, RecolourDeadTcbWord, &colour);
#endif
}
#endif

void MarkHealLineEnv(uint64_t* closure, uint64_t code, uint64_t env) {
#if defined(KRAKEN_LINE_ENV_NEG) && KRAKEN_LINE_ENV_NEG == 1  // LINE_ENV_NEG=no_walk_recolour: the census must PANIC
  (void)closure, (void)code, (void)env;
#else
  const uint64_t c = OrdLoad64(&gColour);
  if (c == 0 || code == 0 || !Stale(env, c)) return;
  const HealPair old = HealCas128(closure, code, env, code, (env & ~kColourMask) | c);
  LineHealCount(old.lo == code && old.hi == env ? kLineHealWalkRecoloured : kLineHealWalkLost);
#endif
}
