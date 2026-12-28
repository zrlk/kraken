/*
 * Kraken EFI stub, x86-64: the marker's dead groups, released (reclaim_x64.h;
 * built only with GC_RECLAIM_TEST=1).
 */
#include "reclaim_x64.h"

#include "debug.h"             // PANIC, DisplayString, DisplayUint64
#include "heap_x64.h"          // HeapSBase, HeapMappedBytes, HeapRegionState, kBlockBytes
#include "mark_x64.h"          // MarkCycleGen, gMarkOpenFrontiers
#include "marker_roots_x64.h"  // MarkRootCountsOf
#include "marker_x64.h"        // MarkLiveBytes, MarkCountsOf
#include "marktrace_x64.h"     // TraceCountsOf
#include "ord_x64.h"           // OrdLoad64, OrdStore64, SpinAcquireIrq32
#include "sidemap_x64.h"       // SideMapSlot, kSmReclaim, kSmTermMarks
#include "runtime_x64.h"       // HeapReclaimGroup

uint64_t ReclaimUnitSpawns();  // thread_x64.cc, appended under GC_RECLAIM_TEST
#if defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK
uint64_t MarkHealReclaimGate();  // marker_heal_x64.cc: adopt refusals + stale fields + stale envs
#define KRAKEN_RECLAIM_HEAL_GATE() MarkHealReclaimGate()
#else
#define KRAKEN_RECLAIM_HEAL_GATE() uint64_t{0}
#endif

namespace {

uint64_t gTabState = 0;  // the candidate tables (Tables): 0 untaken, 1 being taken, 2 taken
constexpr int kGateWords = 17;

// A dead list: cycle g's dead groups, armed at the first snapshot of g + 2 or
// later (after MarkHealFlip's checks: the rollover's step 2 finds no append to
// g's set after its step 0, and the term check no heal push after g + 1's
// term), then consumable by any later GC_VERIFY collection: its groups are no
// later snapshot's candidates and nothing else frees them, so waiting is sound.
// Three lists at most; a mark end that finds three pending lists lists nothing.
struct DeadList {
  uint64_t gen;  // 0: empty
  bool armed;
  uint64_t n;
  uint64_t gate[kGateWords];  // the gate words at MarkEnd(gen): the arm refuses if any moved since
  uint32_t* first;  // Groups() entries each, from the side maps (Tables)
  uint32_t* len;
};
DeadList gL[3];
uint64_t* gCand = nullptr; uint64_t gCandWords = 0;  // the snapshot's candidates, one bit per group (Tables)
uint64_t gSnapGen;
uint64_t gGate[kGateWords];
uint32_t gLock;

// Counts, under gLock.
uint64_t gRefusedMask;  // the gate words that moved in a refused cycle (bit k: GateNow's word k)
uint64_t gCycles, gNoSnapshot, gCandidates, gDead, gDeadGroups, gRefusedCycles, gStale, gConsumed, gReleased,
    gReleasedGroups;

// The candidate tables, sized by S's groups and taken once from their side-map slot (sidemap_x64.h):
// the three lists' first and len, then gCand. The first caller takes them; a racing caller waits.
void Tables(uint64_t n) {
  if (Cas64(&gTabState, 0, 1) == 0) {
    const uint64_t words = (n + 63) / 64;
    const uint64_t a = SideMapSlot(kSmReclaim, (3 * 2 * n * 4 + words * 8 + 4095) / 4096);
    for (uint64_t i = 0; i < 3; ++i) {
      gL[i].first = reinterpret_cast<uint32_t*>(a + (2 * i) * n * 4);
      gL[i].len = reinterpret_cast<uint32_t*>(a + (2 * i + 1) * n * 4);
    }
    gCand = reinterpret_cast<uint64_t*>(a + 3 * 2 * n * 4);
    gCandWords = words;
    OrdStore64(&gTabState, 2);
  }
  while (OrdLoad64(&gTabState) != 2) __asm__ volatile("pause");
}

uint64_t Groups() {
  const uint64_t n = HeapMappedBytes() / kBlockBytes;
  if (OrdLoad64(&gTabState) != 2) Tables(n);
  return n;
}

HeapRegion StateOf(uint64_t g) { return HeapRegionState(HeapSBase() + g * kBlockBytes); }

uint64_t gBusy;      // mark ends that found three lists pending
uint64_t gDemand;    // 1 while an armed list waits for a collection (stored under gLock, read without)
uint64_t gDemanded;  // collections ReclaimDemand added (written under GcLock, by SccGcVerifyAt's caller)

void Drop(DeadList& l) {
  if (l.gen != 0) {
    ++gStale;
  }
  l.gen = 0;
  l.armed = false;
  l.n = 0;
}

void GateNow(uint64_t* v) {
  const TraceCounts t = TraceCountsOf();
  const MarkCounts m = MarkCountsOf();
  const MarkRootCounts r = MarkRootCountsOf();
  const uint64_t w[kGateWords] = {t.refused_align,    t.refused_header,  t.refused_extent, t.refused_mark,
                                  t.overflows,        t.late_marked,     m.refused_outside, m.refused_region,
                                  m.charge_unmarked,  r.routine_args,    r.vectors_refused, r.walks_refused,
                                  r.regs_refused,     r.late_roots,      r.stopped_lost,
                                  KRAKEN_RECLAIM_HEAL_GATE() KRAKEN_CC_GATE(),
                                  OrdLoad64(&gMarkOpenFrontiers)};
  for (int k = 0; k < kGateWords; ++k) v[k] = w[k];
}

}  // namespace

void ReclaimSnapshot(uint64_t gen) {
  const uint64_t n = Groups();
  uint64_t now[kGateWords];
  GateNow(now);
  const uint64_t fl = SpinAcquireIrq32(&gLock);
  for (DeadList& l : gL) {
    if (l.gen == 0 || l.armed) continue;
    if (gen >= l.gen + 2) {
      // MarkHealFlip(gen) has run its checks (it precedes this in MarkFlip). The late counters of
      // l.gen (late roots, late marks, the heal's words) accrue after its term: none may have moved
      // since MarkEnd(l.gen), else the list is refused.
      uint64_t moved = 0;
      for (int k = 0; k < kGateWords; ++k) moved |= now[k] != l.gate[k] ? uint64_t{1} << k : 0;
      if (moved != 0) {
        gRefusedMask |= moved;
        ++gRefusedCycles;
        l.gen = 0;
        l.n = 0;
        continue;
      }
      l.armed = true;  // and it stays consumable until a collection takes it: its groups are no snapshot's
      OrdStore64(&gDemand, 1);
    }
  }
  for (uint64_t i = 0; i < gCandWords; ++i) gCand[i] = 0;
  for (uint64_t g = 0; g < n; ++g) {
    const HeapRegion s = StateOf(g);
    if (s == kRegAllocated || s == kRegRunHead) gCand[g / 64] |= uint64_t{1} << (g % 64);
  }
  // A group on a pending list is released by a later collection: never a candidate twice.
  for (const DeadList& l : gL) {
    for (uint64_t i = 0; i < l.n; ++i) gCand[l.first[i] / 64] &= ~(uint64_t{1} << (l.first[i] % 64));
  }
  for (uint64_t i = 0; i < gCandWords; ++i) gCandidates += __builtin_popcountll(gCand[i]);
  GateNow(gGate);
  gSnapGen = gen; KRAKEN_RECLAIM_CAND_GEN(gen)
  SpinReleaseIrq32(&gLock, fl);
}

void ReclaimMarkEnd(uint64_t gen) {
  uint64_t now[kGateWords];
  GateNow(now);
  const uint64_t n = Groups();
  const uint64_t fl = SpinAcquireIrq32(&gLock);
  ++gCycles; KRAKEN_RECLAIM_AUDIT_TERM(gen) KRAKEN_WAIT_END_GEN(gen)
  DeadList* lp = nullptr;
  for (DeadList& f : gL) {
    if (f.gen == 0 && lp == nullptr) lp = &f;
  }
  if (lp == nullptr) {  // three lists pending (no collection since): this cycle lists nothing
    ++gBusy;
    gSnapGen = 0;
    SpinReleaseIrq32(&gLock, fl);
    return;
  }
  DeadList& l = *lp;
  if (gSnapGen != gen) {
    ++gNoSnapshot;
    SpinReleaseIrq32(&gLock, fl);
    return;
  }
  gSnapGen = 0;
  uint64_t moved = now[kGateWords - 1] != 0 ? uint64_t{1} << (kGateWords - 1) : 0;  // an open frontier
  for (int k = 0; k < kGateWords; ++k) moved |= now[k] != gGate[k] ? uint64_t{1} << k : 0;
  if (moved != 0) {
    gRefusedMask |= moved;
    ++gRefusedCycles;
    SpinReleaseIrq32(&gLock, fl);
    return;
  }
  uint64_t k = 0;
  for (uint64_t g = 0; g < n; ++g) {
    if (((gCand[g / 64] >> (g % 64)) & 1) == 0) continue;
    const HeapRegion s = StateOf(g);
    uint64_t e = g + 1;
    if (s == kRegRunHead) {
      while (e < n && StateOf(e) == kRegRunTail) ++e;
    } else if (s != kRegAllocated) {
      PANIC("reclaim: a candidate group left its state before the release");
    }
    uint64_t live = 0;
    for (uint64_t j = g; j < e; ++j) live += MarkLiveBytes(j);
    if (live != 0) continue;
    // A candidate was Allocated or RunHead when the snapshot (before h1c) read it, so every object in
    // it predates every CPU's TAMS for gen and no young stamp of gen covers it: never young-skipped.
    for (uint64_t j = g; j < e; ++j) {
      if (MarkYoung(HeapSBase() + j * kBlockBytes)) PANIC("reclaim: a dead candidate group reads young");
    }
    l.first[k] = static_cast<uint32_t>(g); KRAKEN_RECLAIM_NEG18_LISTED(g, e, gen)
    l.len[k] = static_cast<uint32_t>(e - g);
    gDeadGroups += e - g;
    ++k;
  }
  gDead += k;
  l.n = k;
  l.gen = k != 0 ? gen : 0;
  for (int j = 0; j < kGateWords; ++j) l.gate[j] = now[j];
  SpinReleaseIrq32(&gLock, fl);
}

void ReclaimAtCollection(const uint64_t* marks, uint64_t* bases, uint64_t lo) {
  // Every armed list (cycle g's, armed at the snapshot of g + 2 or later), oldest first.
  for (;;) {
    const uint64_t fl = SpinAcquireIrq32(&gLock);
    DeadList* lp = nullptr;
    for (DeadList& l : gL) {
      if (l.gen != 0 && l.armed && (lp == nullptr || l.gen < lp->gen)) lp = &l;
    }
    if (lp == nullptr) {
      OrdStore64(&gDemand, 0);  // no armed list left (ReclaimSnapshot arms under gLock)
      SpinReleaseIrq32(&gLock, fl);
      return;
    }
    DeadList& l = *lp;
    if (KRAKEN_RECLAIM_ORACLE_PARTIAL()) {  // the oracle saw one thread of several: release nothing
      gRefusedMask |= uint64_t{1} << kGateWords; KRAKEN_RECLAIM_PARTIAL_CAUSES(gRefusedMask, kGateWords)
      ++gRefusedCycles;
      Drop(l);
      SpinReleaseIrq32(&gLock, fl);
      continue;
    }
    const uint64_t s = HeapSBase();
    if (lo != s) PANIC("reclaim: the oracle's bitmaps do not start at S");  // gcmark HeapInit: gHeapLo = HeapSBase()
    // The oracle first, over the whole list: a veto releases nothing.
    for (uint64_t i = 0; i < l.n; ++i) {
      const uint64_t glo = s + l.first[i] * kBlockBytes, ghi = glo + l.len[i] * kBlockBytes;
      for (uint64_t w = (glo - lo) / 512; w < (ghi - lo) / 512; ++w) {
        KRAKEN_RECLAIM_NEG18_VETO(l.first[i], l.first[i] + l.len[i], marks[w]) KRAKEN_RECLAIM_VETO_CLASS(marks, w) if (marks[w] != 0) PANIC("reclaim: release with the oracle disagreeing");
      }
    } KRAKEN_RECLAIM_AUDIT_ONLY(l, fl)
    for (uint64_t i = 0; i < l.n; ++i) {
      const uint64_t glo = s + l.first[i] * kBlockBytes, ghi = glo + l.len[i] * kBlockBytes;
      // Bases first: no CPU records into a retired block or a run it does not hold.
      for (uint64_t w = (glo - lo) / 512; w < (ghi - lo) / 512; ++w) OrdStore64(&bases[w], 0);
      KRAKEN_RECLAIM_NEG18_RELEASE(l.first[i], l.first[i] + l.len[i]) if (HeapReclaimGroup(glo) != l.len[i]) PANIC("reclaim: a listed group was not released whole");
      gReleasedGroups += l.len[i]; KRAKEN_MARKER_DOM_HOLD_RELEASE()
    }
    gReleased += l.n;
    ++gConsumed;
    const uint64_t lgen = l.gen, ln = l.n;
    l.gen = 0;
    l.armed = false;
    l.n = 0;
    SpinReleaseIrq32(&gLock, fl);
    DisplayString("reclaim: released the list of generation ");
    DisplayUint64(lgen);
    DisplayString(": ");
    DisplayUint64(ln);
    DisplayString(" dead blocks or runs\n"); KRAKEN_FRAG_RELEASED(lgen, ln)
  }
}

void ReclaimReport() {
  // The unit's end path takes no lock: plain loads of counts that only gLock's holders write (a report
  // racing a cycle may mix two cycles' counts; it is a report, not a check).
  const uint64_t v[] = {OrdLoad64(&gCycles),         OrdLoad64(&gNoSnapshot), OrdLoad64(&gCandidates),
                        OrdLoad64(&gDead),           OrdLoad64(&gDeadGroups), OrdLoad64(&gRefusedCycles),
                        OrdLoad64(&gStale),          OrdLoad64(&gConsumed),   OrdLoad64(&gReleased),
                        OrdLoad64(&gReleasedGroups), OrdLoad64(&gRefusedMask), OrdLoad64(&gBusy),
                        OrdLoad64(&gDemanded)};
  DisplayString("reclaim: cycles ");
  DisplayUint64(v[0]);
  DisplayString(" (no snapshot ");
  DisplayUint64(v[1]);
  DisplayString("), candidates ");
  DisplayUint64(v[2]);
  DisplayString(", dead ");
  DisplayUint64(v[3]);
  DisplayString(" (groups ");
  DisplayUint64(v[4]);
  DisplayString("), refused cycles ");
  DisplayUint64(v[5]);
  DisplayString(" (mask ");
  DisplayUint64(v[10]);
  DisplayString(")");
  DisplayString(", stale lists ");
  DisplayUint64(v[6]);
  DisplayString(", not listed ");
  DisplayUint64(v[11]);
  DisplayString(", demand collections ");
  DisplayUint64(v[12]);
  DisplayString(", lists released ");
  DisplayUint64(v[7]);
  DisplayString(", released ");
  DisplayUint64(v[8]);
  DisplayString(" (groups ");
  DisplayUint64(v[9]);
  DisplayString("), oracle vetoes 0\n"); KRAKEN_RECLAIM_NEG18_REPORT() KRAKEN_RECLAIM_AUDIT_REPORT() KRAKEN_WAIT_REPORT() KRAKEN_FRAG_REPORT()
}

bool ReclaimDemand() {
  if (OrdLoad64(&gDemand) == 0) return false;  // a stale 0 only defers the release to a later collection
  gDemanded = gDemanded + 1;  // SccGcVerifyAt holds GcLock
  return true;
}

#if defined(KRAKEN_GC_VERIFY_ALLTHREADS) && KRAKEN_GC_VERIFY_ALLTHREADS == 2
/* GC_VERIFY_ALLTHREADS=2: the audit (debug.h). The oracle (gcmark_x64.cc, every unit thread) and the
   marker key their bitmaps alike (one bit per header word of S), so at the first unit collection after
   cycle g's term (gMarkTerm == gMarkGen == g, read before and after; MarkFlip stores gMarkGen before
   it clears the bitmap) each object the oracle reached is tested against the marker's bit:
   - in a group of g's snapshot (gCand, filled by ReclaimSnapshot(g)): the object was allocated before
     every CPU's TAMS for g and is reachable now, so it was reachable at g's start and must be marked:
     a PANIC, its text saying whether a strict root reached it or only a conservative word;
   - in any other group, unmarked and not young (MarkYoung, the marker's own young test, so this count
     is not independent): counted only ("wide").
   The marker's bit is read as it was at g's term: ReclaimMarkEnd(g) (under gLock, the term's own call)
   copies the marker's words of g's candidate groups (ReclaimAuditTerm), the state its dead lists are
   built from, so a bit set after the term (a late grey, the heal's mark mode) cannot pass the audit.
   Bits that differ between the copy and the bitmap at the audit are counted (set late, cleared).
   The audit holds gLock (ReclaimSnapshot, which refills gCand, takes it too). Lists are still built
   and vetoed, then dropped instead of released (KRAKEN_RECLAIM_AUDIT_ONLY), so nothing is freed; the
   PANIC rule depends on that (no candidate group is reused within g).
   Audits are counted complete or incomplete (SccGcOracleIncomplete: the oracle lacked some thread's
   roots, so it may reach fewer objects; what it reaches is still reachable), and a generation that
   reached no audit attempt before the next flip is counted missed. */
uint64_t MarkAuditGen();   // marker_roots_x64.cc: gMarkGen
uint64_t MarkAuditTerm();  // marker_roots_x64.cc: gMarkTerm
uint64_t MarkAuditWord(uint64_t i);  // marker_x64.cc: the marker's bitmap word i (0 outside it)
uint64_t SccGcOracleStrictWord(uint64_t w);  // gcmark_x64.cc (debug.h)
uint64_t AllocatePages(uint64_t pages);      // x64_mmu.h; PANICs when its block is exhausted

namespace {
uint64_t gCandGen;   // the generation whose snapshot filled gCand (under gLock)
uint64_t gAuditGen;  // the last generation audited or skipped
uint64_t gAudits, gAuditNoTerm, gAuditNoCand, gAuditRaced, gAuditObjects, gAuditCandObjects, gAuditWide, gAuditKept;
uint64_t gAuditIncomplete, gAuditMissed, gAuditNoTermMarks, gAuditSetLate, gAuditCleared;
uint64_t* gTermMarks;  // the marker's words of gTermGen's candidate groups, copied at its term
uint64_t gTermGen, gTermGroups;
}  // namespace

void ReclaimAuditTerm(uint64_t gen) {  // ReclaimMarkEnd holds gLock
  gTermGen = 0;
  if (gCandGen != gen) return;
  const uint64_t n = Groups(), per = kBlockBytes / 512;
  if (gTermMarks == nullptr) {
    gTermMarks = reinterpret_cast<uint64_t*>(SideMapSlot(kSmTermMarks, (n * per * 8 + 4095) / 4096));
    gTermGroups = n;
  }
  if (n > gTermGroups) PANIC("reclaim: audit: S grew past the term copy");
  for (uint64_t grp = 0; grp < n; ++grp) {
    if (((gCand[grp / 64] >> (grp % 64)) & 1) == 0) continue;
    for (uint64_t w = grp * per; w < (grp + 1) * per; ++w) gTermMarks[w] = MarkAuditWord(w);
  }
  gTermGen = gen;
}

void ReclaimCandGen(uint64_t gen) { gCandGen = gen; }
void ReclaimAuditKept() { ++gAuditKept; }

void ReclaimAudit(const uint64_t* marks, uint64_t lo) {
  const uint64_t g = MarkAuditGen();
  if (g == 0 || g == gAuditGen) return;
  if (MarkAuditTerm() != g) {  // g's cycle has not reached its term yet
    ++gAuditNoTerm;
    return;
  }
  const uint64_t fl = SpinAcquireIrq32(&gLock);
  if (gAuditGen != 0 && g > gAuditGen + 1) gAuditMissed += g - gAuditGen - 1;
  gAuditGen = g;
  if (gCandGen != g) {
    ++gAuditNoCand;
    SpinReleaseIrq32(&gLock, fl);
    return;
  }
  if (gTermGen != g) {  // g's term listed nothing it could copy (ReclaimMarkEnd returned before)
    ++gAuditNoTermMarks;
    SpinReleaseIrq32(&gLock, fl);
    return;
  }
  if (lo != HeapSBase()) PANIC("reclaim: audit: the oracle's bitmaps do not start at S");
  const uint64_t n = Groups(), per = kBlockBytes / 512;  // bitmap words per group
  uint64_t objects = 0, cand_objects = 0, wide = 0, strict_bad = 0, cons_bad = 0, first_bad = 0;
  uint64_t set_late = 0, cleared = 0, bad_late = 0;
  for (uint64_t grp = 0; grp < n; ++grp) {
    const bool cand = ((gCand[grp / 64] >> (grp % 64)) & 1) != 0;
    for (uint64_t w = grp * per; w < (grp + 1) * per; ++w) {
      if (cand) {
        const uint64_t now = MarkAuditWord(w);
        set_late += static_cast<uint64_t>(__builtin_popcountll(now & ~gTermMarks[w]));
        cleared += static_cast<uint64_t>(__builtin_popcountll(gTermMarks[w] & ~now));
      }
      for (uint64_t m = marks[w]; m != 0; m &= m - 1) {
        const uint64_t b = static_cast<uint64_t>(__builtin_ctzll(m));
        const uint64_t hdr = lo + 8 * (64 * w + b);
        ++objects;
        if (cand) ++cand_objects;
        if (!cand) {
          if (!MarkTest(hdr) && !MarkYoung(hdr)) ++wide;
          continue;
        }
        if (((gTermMarks[w] >> b) & 1) != 0) continue;  // marked at g's term
        if (MarkTest(hdr)) ++bad_late;
        if (first_bad == 0) first_bad = hdr + 8;
        if (((SccGcOracleStrictWord(w) >> b) & 1) != 0) {
          ++strict_bad;
        } else {
          ++cons_bad;
        }
      }
    }
  }
  if (MarkAuditGen() != g || MarkAuditTerm() != g) {  // a flip began: the compare is void
    ++gAuditRaced;
    SpinReleaseIrq32(&gLock, fl);
    return;
  }
  ++gAudits;
  if (SccGcOracleIncomplete() != 0) ++gAuditIncomplete;
  gAuditSetLate += set_late;
  gAuditCleared += cleared;
  gAuditObjects += objects;
  gAuditCandObjects += cand_objects;
  gAuditWide += wide;
  SpinReleaseIrq32(&gLock, fl);
  if (strict_bad != 0 || cons_bad != 0) {
    DisplayString("reclaim: audit: generation ");
    DisplayUint64(g);
    DisplayString(", unmarked in a candidate group: strict ");
    DisplayUint64(strict_bad);
    DisplayString(", conservative only ");
    DisplayUint64(cons_bad);
    DisplayString(" (marked after the term ");
    DisplayUint64(bad_late);
    DisplayString("), first base ");
    DisplayUint64(first_bad);
    DisplayString("\n");
    if (strict_bad != 0) PANIC("reclaim: audit: an object the oracle reached is unmarked in a candidate group");
    PANIC("reclaim: audit: an object the oracle reached is unmarked in a candidate group (conservative root)");
  }
}

void ReclaimAuditReport() {
  // "unmarked candidate 0" is a constant: a nonzero count PANICs in ReclaimAudit before any report.
  const uint64_t v[] = {gAudits,       gAudits - gAuditIncomplete, gAuditIncomplete, gAuditMissed,
                        gAuditNoTerm,  gAuditNoCand,               gAuditNoTermMarks, gAuditRaced,
                        gAuditObjects, gAuditCandObjects,          gAuditSetLate,    gAuditCleared,
                        gAuditWide,    gAuditKept};
  static const char* const kLabels[] = {"reclaim: audit: audits ", " (complete ", ", incomplete ", "), missed generations ",
                                        ", no term yet ", ", no snapshot ", ", no term copy ", ", raced ",
                                        ", objects ", " (in candidate groups ", "; marker bits set after the term ",
                                        ", cleared ", "), unmarked candidate 0, wide (not independent) ",
                                        ", lists dropped unreleased "};
  for (uint64_t i = 0; i < sizeof(v) / sizeof(v[0]); ++i) {
    DisplayString(kLabels[i]);
    DisplayUint64(v[i]);
  }
  DisplayString("\n");
}
#endif

#if defined(KRAKEN_GC_DRIVER) && KRAKEN_GC_DRIVER
// GC_DRIVER=1 (phase_x64.cc, the driver's held cycles): dead lists built and not yet armed, plain loads (a
// hint for the driver, not a check).
uint64_t ReclaimUnarmedLists() {
  uint64_t n = 0;
  for (const DeadList& l : gL) n += l.gen != 0 && !l.armed ? 1 : 0;
  return n;
}
#endif

#if defined(KRAKEN_WAIT_CYCLE) && KRAKEN_WAIT_CYCLE
uint64_t gWaitEndGen;  // stored under gLock by ReclaimMarkEnd (KRAKEN_WAIT_END_GEN)

// WAIT_CYCLE (thread_x64.cc): generation g is settled once its mark end has run and no dead list of a
// generation up to g is pending (each consumed by a collection, dropped, or never made: no snapshot,
// three lists pending, or a refused gate).
bool ReclaimSettled(uint64_t g) {
  const uint64_t fl = SpinAcquireIrq32(&gLock);
  bool settled = OrdLoad64(&gWaitEndGen) >= g;
  for (const DeadList& l : gL) settled = settled && (l.gen == 0 || l.gen > g);
  SpinReleaseIrq32(&gLock, fl);
  return settled;
}
#endif

#if defined(KRAKEN_FRAG_TRACE) && KRAKEN_FRAG_TRACE
/* FRAG_TRACE=1 (build.sh; debug.h): how S's free groups stand for a run, which needs whole consecutive
   free groups. A sample reads each group's state once (HeapRegionState of its first region; plain loads
   and no heap lock: a sample that races a take, a rollback or a release may count the groups in flight
   either way; it is a report, not a check) and prints
     frag: <event> <a> <b>: groups G, free F (largest L, stretches H), run groups R, block groups K, other O; committed C
   C is HeapBudgetSum, the budget's committed bytes. The events:
   - "released": after a list's release (ReclaimAtCollection), a = its generation, b = its dead blocks or runs;
   - "run refused by S": HeapCpuRun's budget took the run's bytes and HeapAllocRun found no free window,
     a = the bytes, b = the groups they need;
   - "run refused by the budget": the budget refused the bytes first (a, b as above).
   Every placed run also prints `frag: placed <groups>: committed C`, C read after the run's charge (no sample).
   Only the first kFragRefusalLines refusals of each kind print a line; every refusal is counted, and every
   refusal by S is sampled. A refusal by S with free >= the groups needed is a fragmentation refusal (each
   retry of a waiting request is one more). C is read after HeapCpuRun's refund, so it excludes the refused
   bytes. The end line (FragReport: the unit's exit or abort) gives the counts, the first S refusal's
   sample, the fragmentation refusals' count and the one with the smallest C (its need, sample and C), and
   the sample with the smallest largest/free stretch. */
#include "heap_budget_x64.h"  // HeapBudgetSum

namespace {
constexpr uint64_t kFragRefusalLines = 8;
struct FragSample {
  uint64_t groups, free, largest, stretches, run, block, other;
};
struct FragState {
  uint64_t samples, s_refusals, budget_refusals, first_need;
  uint64_t frag_refusals, frag_need, frag_committed;  // refusals by S with free >= need; the smallest C of one, its need
  bool have_first, have_min, have_frag;
  // Samples: at the first refusal by S; the smallest largest/free (free > 0); the fragmentation refusal of smallest C.
  FragSample first, min, frag;
};
FragState gFrag;  // written under gFragLock; FragReport reads it without
uint32_t gFragLock;

FragSample FragTake() {
  FragSample s{};
  s.groups = HeapMappedBytes() / kBlockBytes;
  uint64_t stretch = 0;
  for (uint64_t g = 0; g < s.groups; ++g) {
    const HeapRegion r = HeapRegionState(HeapSBase() + g * kBlockBytes);
    if (r == kRegFreeZeroed || r == kRegFreeDirty) {
      ++s.free;
      if (++stretch == 1) ++s.stretches;
      if (stretch > s.largest) s.largest = stretch;
      continue;
    }
    stretch = 0;
    if (r == kRegRunHead || r == kRegRunTail) {
      ++s.run;
    } else if (r == kRegAllocating || r == kRegAllocated) {
      ++s.block;
    } else {
      ++s.other;
    }
  }
  return s;
}

// Under gFragLock.
void FragNote(const FragSample& s) {
  ++gFrag.samples;
  if (s.free != 0 && (!gFrag.have_min || s.largest * gFrag.min.free < gFrag.min.largest * s.free)) {
    gFrag.min = s;
    gFrag.have_min = true;
  }
}

void FragShow(const FragSample& s) {
  DisplayString("groups ");
  DisplayUint64(s.groups);
  DisplayString(", free ");
  DisplayUint64(s.free);
  DisplayString(" (largest ");
  DisplayUint64(s.largest);
  DisplayString(", stretches ");
  DisplayUint64(s.stretches);
  DisplayString("), run groups ");
  DisplayUint64(s.run);
  DisplayString(", block groups ");
  DisplayUint64(s.block);
  DisplayString(", other ");
  DisplayUint64(s.other);
}

void FragLine(const char* event, uint64_t a, uint64_t b, const FragSample& s) {
  DisplayString("frag: ");
  DisplayString(event);
  DisplayString(" ");
  DisplayUint64(a);
  DisplayString(" ");
  DisplayUint64(b);
  DisplayString(": ");
  FragShow(s);
  DisplayString("; committed ");
  DisplayUint64(HeapBudgetSum());
  DisplayString("\n");
}
}  // namespace

void FragReleased(uint64_t gen, uint64_t n) {
  const uint64_t fl = SpinAcquireIrq32(&gFragLock);
  const FragSample s = FragTake();
  FragNote(s);
  FragLine("released", gen, n, s);
  SpinReleaseIrq32(&gFragLock, fl);
}

void FragRunRefused(bool by_s, uint64_t need) {
  const uint64_t groups = (need + kBlockBytes - 1) / kBlockBytes;
  const uint64_t fl = SpinAcquireIrq32(&gFragLock);
  const uint64_t k = by_s ? ++gFrag.s_refusals : ++gFrag.budget_refusals;
  if (by_s || k <= kFragRefusalLines) {
    const FragSample s = FragTake();
    FragNote(s);
    if (by_s && !gFrag.have_first) {
      gFrag.first = s;
      gFrag.first_need = groups;
      gFrag.have_first = true;
    }
    if (by_s && s.free >= groups) {
      const uint64_t c = HeapBudgetSum();
      ++gFrag.frag_refusals;
      if (!gFrag.have_frag || c < gFrag.frag_committed) {
        gFrag.frag = s;
        gFrag.frag_need = groups;
        gFrag.frag_committed = c;
        gFrag.have_frag = true;
      }
    }
    if (k <= kFragRefusalLines) FragLine(by_s ? "run refused by S" : "run refused by the budget", need, groups, s);
  }
  SpinReleaseIrq32(&gFragLock, fl);
}

void FragRunPlaced(uint64_t need) {
  const uint64_t fl = SpinAcquireIrq32(&gFragLock);
  DisplayString("frag: placed ");
  DisplayUint64((need + kBlockBytes - 1) / kBlockBytes);
  DisplayString(": committed ");
  DisplayUint64(HeapBudgetSum());
  DisplayString("\n");
  SpinReleaseIrq32(&gFragLock, fl);
}

// The end line takes no lock: AbortMessage prints it at the abort, where a CPU stopped inside
// FragReleased, FragRunRefused or FragRunPlaced keeps gFragLock for good. So a line may mix counts
// from before and after another CPU's update (one still running at the exit, one stopped at the
// abort); it is a report, not a check.
void FragReport() {
  const FragSample now = FragTake();
  DisplayString("frag: end: samples ");
  DisplayUint64(gFrag.samples);
  DisplayString(", runs refused by S ");
  DisplayUint64(gFrag.s_refusals);
  DisplayString(", by the budget ");
  DisplayUint64(gFrag.budget_refusals);
  if (gFrag.have_first) {
    DisplayString("; first refused by S: need ");
    DisplayUint64(gFrag.first_need);
    DisplayString(", ");
    FragShow(gFrag.first);
  } else {
    DisplayString("; none refused by S");
  }
  DisplayString("; fragmentation refusals ");
  DisplayUint64(gFrag.frag_refusals);
  if (gFrag.have_frag) {
    DisplayString(" (smallest committed ");
    DisplayUint64(gFrag.frag_committed);
    DisplayString(": need ");
    DisplayUint64(gFrag.frag_need);
    DisplayString(", ");
    FragShow(gFrag.frag);
    DisplayString(")");
  }
  if (gFrag.have_min) {
    DisplayString("; smallest largest/free: ");
    FragShow(gFrag.min);
  }
  DisplayString("; now: ");
  FragShow(now);
  DisplayString("; committed ");
  DisplayUint64(HeapBudgetSum());
  DisplayString("\n");
}
#endif
