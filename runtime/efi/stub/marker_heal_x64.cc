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
 * MarkFlipDone(g): HealMarkTams(g + 1) at h1c; each termination round drains the set's logs and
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

namespace {

struct MarkHealCounts {
  uint64_t flips, drained_log, drained_grey, adopt_refused, fields, fields_lost, roots, tcb_words, census_objects,
      stale_fields, stale_envs, stale_roots, srcmap;
};
MarkHealCounts gN;  // Xadd64 only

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

void Adopt(uint64_t a) {
  if (!MarkAdoptHealed(a)) Count(&MarkHealCounts::adopt_refused);
}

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
  const uint64_t* const bits = HealMarkBitsOf(gHgen);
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
  }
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
  gGreyDone = reinterpret_cast<uint64_t*>(AllocatePages((gWords * 8 + 4095) / 4096));
}

void MarkHealFlip(uint64_t gen) {
  if (gHgen == 0) {
    if (!HealMarkBegin(1)) PANIC("marker: HealMarkBegin refused the first generation");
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
  HealMarkRollover(gen + 1, colour, gDrainedLog, gDrainedGrey);
  gHgen = gen + 1;
  MarkBitmapBind(HealMarkBitsOf(gHgen));
  gDrainedLog = 0;
  gDrainedGrey = 0;
  for (uint64_t c = 0; c < kHealCpus; ++c) gDone[c] = 0;
  for (uint64_t w = 0; w < gWords; ++w) gGreyDone[w] = 0;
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
      Adopt(log[gDone[c]].a);
      ++gDrainedLog;
      Count(&MarkHealCounts::drained_log);
    }
  }
  const uint64_t* const grey = HealMarkGreyOf(gHgen);
  for (uint64_t w = 0; w < gWords; ++w) {
    for (uint64_t x = OrdLoad64(&grey[w]) & ~gGreyDone[w]; x != 0; x &= x - 1) {
      const uint64_t b = __builtin_ctzll(x);
      gGreyDone[w] |= uint64_t{1} << b;
      Adopt(gSBase + (w * 64 + b) * 8 + 8);
      ++gDrainedGrey;
      Count(&MarkHealCounts::drained_grey);
    }
  }
}

void MarkHealTerm(uint64_t gen) {
  gHterm = HealPushesNow();
  gHtermGen = gen;
  Census(gen);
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
  DisplayUint64(OrdLoad64(&gN.srcmap));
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
  return OrdLoad64(&gN.adopt_refused) + OrdLoad64(&gN.stale_fields) + OrdLoad64(&gN.stale_envs);
}
#endif
