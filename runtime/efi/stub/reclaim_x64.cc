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
#include "runtime_x64.h"       // HeapReclaimGroup

uint64_t ReclaimUnitSpawns();  // thread_x64.cc, appended under GC_RECLAIM_TEST
#if defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK
uint64_t MarkHealReclaimGate();  // marker_heal_x64.cc: adopt refusals + stale fields + stale envs
#define KRAKEN_RECLAIM_HEAL_GATE() MarkHealReclaimGate()
#else
#define KRAKEN_RECLAIM_HEAL_GATE() uint64_t{0}
#endif

namespace {

constexpr uint64_t kMaxGroups = uint64_t{1} << 15;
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
  uint32_t first[kMaxGroups];
  uint32_t len[kMaxGroups];
};
DeadList gL[3];
uint64_t gCand[kMaxGroups / 64];  // the snapshot's candidates, one bit per group
uint64_t gSnapGen;
uint64_t gGate[kGateWords];
uint32_t gLock;

// Counts, under gLock.
uint64_t gRefusedMask;  // the gate words that moved in a refused cycle (bit k: GateNow's word k)
uint64_t gCycles, gNoSnapshot, gCandidates, gDead, gDeadGroups, gRefusedCycles, gStale, gConsumed, gReleased,
    gReleasedGroups;

uint64_t Groups() {
  const uint64_t n = HeapMappedBytes() / kBlockBytes;
  if (n > kMaxGroups) PANIC("reclaim: S has more groups than the candidate table");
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
                                  KRAKEN_RECLAIM_HEAL_GATE(),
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
  for (uint64_t i = 0; i < kMaxGroups / 64; ++i) gCand[i] = 0;
  for (uint64_t g = 0; g < n; ++g) {
    const HeapRegion s = StateOf(g);
    if (s == kRegAllocated || s == kRegRunHead) gCand[g / 64] |= uint64_t{1} << (g % 64);
  }
  // A group on a pending list is released by a later collection: never a candidate twice.
  for (const DeadList& l : gL) {
    for (uint64_t i = 0; i < l.n; ++i) gCand[l.first[i] / 64] &= ~(uint64_t{1} << (l.first[i] % 64));
  }
  for (uint64_t i = 0; i < kMaxGroups / 64; ++i) gCandidates += __builtin_popcountll(gCand[i]);
  GateNow(gGate);
  gSnapGen = gen;
  SpinReleaseIrq32(&gLock, fl);
}

void ReclaimMarkEnd(uint64_t gen) {
  uint64_t now[kGateWords];
  GateNow(now);
  const uint64_t n = Groups();
  const uint64_t fl = SpinAcquireIrq32(&gLock);
  ++gCycles;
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
    l.first[k] = static_cast<uint32_t>(g);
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
    if (ReclaimUnitSpawns() != 0) {  // the oracle saw one thread of several: release nothing
      gRefusedMask |= uint64_t{1} << kGateWords;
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
        if (marks[w] != 0) PANIC("reclaim: release with the oracle disagreeing");
      }
    }
    for (uint64_t i = 0; i < l.n; ++i) {
      const uint64_t glo = s + l.first[i] * kBlockBytes, ghi = glo + l.len[i] * kBlockBytes;
      // Bases first: no CPU records into a retired block or a run it does not hold.
      for (uint64_t w = (glo - lo) / 512; w < (ghi - lo) / 512; ++w) OrdStore64(&bases[w], 0);
      if (HeapReclaimGroup(glo) != l.len[i]) PANIC("reclaim: a listed group was not released whole");
      gReleasedGroups += l.len[i];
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
    DisplayString(" dead blocks or runs\n");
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
  DisplayString("), oracle vetoes 0\n");
}

bool ReclaimDemand() {
  if (OrdLoad64(&gDemand) == 0) return false;  // a stale 0 only defers the release to a later collection
  gDemanded = gDemanded + 1;  // SccGcVerifyAt holds GcLock
  return true;
}
