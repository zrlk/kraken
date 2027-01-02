/*
 * Kraken EFI stub, x86-64: the marker's dead groups, released (reclaim_x64.h;
 * built with GC_RECLAIM=1, the product release, or GC_RECLAIM_TEST=1, the test's).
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
#include "gc_driver_x64.h"     // GcDriverLine
#include "windows_x64.h"       // kSlotWindowBase, kSlotStride, kTcbPrefix, kColourMask
#include "x64.h"               // rdtsc
#if defined(KRAKEN_LOS) && KRAKEN_LOS && defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK
#include "los_geom_x64.h"  // LosFirstOfSlot: L's candidates and dead slots
#define KRAKEN_RECLAIM_LOS 1
#define KRAKEN_RECLAIM_LOS_CLEAR(l) (l).ln = 0;
uint64_t HeapCpuLosRelease(uint64_t base);  // runtime_x64.cc: Hold, the charge words, Retire, the credit
#if defined(KRAKEN_GC_RECLAIM_TEST) && KRAKEN_GC_RECLAIM_TEST
bool SccGcOracleLMarked(uint64_t s);  // gcmark_x64.cc: the oracle's L marks, this collection
void SccGcOracleLForget(uint64_t s);  // gcmark_x64.cc: slot s's recorded bit cleared before its release
#endif
#else
#define KRAKEN_RECLAIM_LOS_CLEAR(l)
#endif

#if defined(KRAKEN_GC_RECLAIM) && KRAKEN_GC_RECLAIM
extern "C" uint32_t gCpuCount;  // stub_x64.cc: the CPUs started
extern "C" uint64_t SlotWindowMark();  // ord_x64.asm: the threads' slots handed out so far
#endif

#if defined(KRAKEN_GC_RECLAIM_TEST) && KRAKEN_GC_RECLAIM_TEST
uint64_t ReclaimUnitSpawns();  // thread_x64.cc, appended under GC_RECLAIM_TEST
#endif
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
#if defined(KRAKEN_RECLAIM_LOS)
  uint64_t ln;                 // LOS=1: the dead large objects' slots listed (fixed: at most every slot of L)
  uint64_t lslot[kLosSlots];
#endif
};
DeadList gL[3];
uint64_t* gCand = nullptr; uint64_t gCandWords = 0;  // the snapshot's candidates, one bit per group (Tables)
uint64_t gSnapGen;
#if defined(KRAKEN_RECLAIM_LOS)
uint64_t gLCand[(kLosSlots + 63) / 64];  // the snapshot's L candidates: Live slots (a recorded header), one bit each
uint64_t gLCandidates, gLDead, gLYoung, gLReleased;  // under gLock (gLReleased: ReclaimRelease's, stored after each)
#endif
uint64_t gGate[kGateWords];
uint32_t gLock;

// Counts, under gLock.
uint64_t gRefusedMask;  // the gate words that moved in a refused cycle (bit k: GateNow's word k)
uint64_t gCycles, gNoSnapshot, gCandidates, gDead, gDeadGroups, gRefusedCycles, gStale, gConsumed, gReleased,
    gReleasedGroups;
#if defined(KRAKEN_GC_RECLAIM) && KRAKEN_GC_RECLAIM
// ReclaimRelease's: the lists and groups it released, and the armed lists it refused (kPairsCovered, kHeldVictim).
uint64_t gDrvLists, gDrvGroups, gDrvRefusedPair, gDrvRefusedHeld;
uint64_t gDrvReleasedGen, gDrvReleasedAt;  // the last released list's generation, and when its release returned
uint64_t gEndGen;  // the last generation whose mark end ran (KRAKEN_RECLAIM_END_GEN, under gLock)
uint64_t gUnrunRefused;  // cycles that listed nothing for a never-run child's word (UnrunWords; under gLock)
constexpr int kUnrunBit = kGateWords + 1;  // its bit in gRefusedMask (kGateWords' is the test build's partial oracle)
uint64_t gSettledTo;  // every generation up to it is settled (PublishSettled; ReclaimSettled reads it without gLock)
#endif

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

#if defined(KRAKEN_GC_RECLAIM) && KRAKEN_GC_RECLAIM
// A spawn word that names an object's base, unmarked and not young in the cycle whose term ran. Any other
// word is no reference (marker_roots_x64.cc Root) and is ignored; MarkPeekQuiet moves no gate word for it.
bool UnrunOld(uint64_t v) {
  if (MarkPeekQuiet(v) != kTraceUnmarked) return false;
  const uint64_t b = (v >> 47) == 0 ? v & ~kColourMask : v;
  return !MarkYoung(b - 8);
}

#if (defined(KRAKEN_GC_DRIVER_NEG) && KRAKEN_GC_DRIVER_NEG == 3) || \
    (defined(KRAKEN_GC_DRIVER_TEST) && KRAKEN_GC_DRIVER_TEST == 4)
// GC_DRIVER_NEG=unrun_child / GC_DRIVER_TEST=unrun_interior (test builds): one more word, as if a never-run
// child held it, at each mark end that has a dead candidate group: the base of the first unmarked old object
// in the lowest one (a word the test must count), or that object's header's address where that is no base
// (a word in S that is no reference: the test must ignore it and move no gate word; an object with no scalar
// words ends with its header, so its base may be the next object's header's address, and is then skipped).
// gUnrunInjected counts the mark ends that had one.
uint64_t gUnrunInjected;
uint64_t UnrunInjected() {
  const uint64_t n = Groups(), s = HeapSBase();
  for (uint64_t g = 0; g < n; ++g) {
    if (((gCand[g / 64] >> (g % 64)) & 1) == 0 || StateOf(g) != kRegAllocated || MarkLiveBytes(g) != 0) continue;
    for (uint64_t a = s + g * kBlockBytes + 8; a < s + (g + 1) * kBlockBytes; a += 8) {
      if (!UnrunOld(a)) continue;
#if defined(KRAKEN_GC_DRIVER_NEG) && KRAKEN_GC_DRIVER_NEG == 3
      ++gUnrunInjected;
      return 1;
#else
      if (MarkPeekQuiet(a - 8) != kTraceRefused) continue;  // a base too: a pointer-only object's header is its last word
      ++gUnrunInjected;
      return UnrunOld(a - 8) ? 1 : 0;
#endif
    }
  }
  return 0;
}
#define KRAKEN_RECLAIM_UNRUN_INJECTED() UnrunInjected()
#else
#define KRAKEN_RECLAIM_UNRUN_INJECTED() uint64_t{0}
#endif

// The never-run children's words that UnrunOld counts, over every unit thread Runnable with kSavedFull.
// SpawnPublish stores the words, then saved, then state, so a thread read Runnable (an ordered load) and
// then kSavedFull has its words. Read with no claim: a child that starts meanwhile leaves its own words,
// all live, so a race can only refuse a cycle more, never list one more.
uint64_t UnrunWords() {
  uint64_t k = 0;
  const uint64_t hi = SlotWindowMark();
  for (uint64_t a = kSlotWindowBase; a < hi; a += kSlotStride) {
    const SccTcb* t = reinterpret_cast<const SccTcb*>(a + kTcbPrefix);  // the TCB's place in its slot
    if (t->kernel_code != 0) continue;
    if (OrdLoad64(reinterpret_cast<const uint64_t*>(&t->state)) != kThreadRunnable || t->saved != kSavedFull) continue;
    const uint64_t w[6] = {t->gprs.rdi, t->gprs.rsi, t->gprs.rdx, t->gprs.rcx, t->gprs.r8, t->gprs.r9};
    KRAKEN_RECLAIM_UNRUN_COUNT(t, w, k)  // DOMAINS: the words its entry declares (reclaim_x64.h)
  }
  return k + KRAKEN_RECLAIM_UNRUN_INJECTED();
}
#endif
#include "reclaim_unrun_real_x64.h"  // GC_DRIVER_TEST=unrun_real (on this line: no line moves)
uint64_t gBusy;      // mark ends that found three lists pending
#if defined(KRAKEN_GC_RECLAIM_TEST) && KRAKEN_GC_RECLAIM_TEST
uint64_t gDemand;    // 1 while an armed list waits for a collection (stored under gLock, read without)
#endif
uint64_t gDemanded;  // collections ReclaimDemand added (written under GcLock, by SccGcVerifyAt's caller)

#if defined(KRAKEN_GC_RECLAIM_TEST) && KRAKEN_GC_RECLAIM_TEST
void Drop(DeadList& l) {
  if (l.gen != 0) {
    ++gStale;
  }
  l.gen = 0;
  l.armed = false;
  l.n = 0;
  KRAKEN_RECLAIM_LOS_CLEAR(l)
}
#endif

/* The gate's 17 words. Word 4 counts backstop flags found set at a term
   (flags left set, MarkqFlagsLeft): a push that finds no chunk leaves its
   object marked with its bit and its group's flag set in the backstop, and
   the workers repair every flagged group before the term (MarkqTryTerminate
   waits for the flags to clear), so an honest run leaves it at 0 and a
   skipped repair moves it. Large objects (L) have one bit per slot, their own
   flag, in the images that trace L (LOS=1 under the marker, which build.sh
   allows only with the heal's mark mode), and the word counts those bits too
   (LOS_NEG=backstop_skips_l takes them unrepaired, past this word: its row is
   the released object's contents). Word 14 is a reserved zero: a stop claim the stopped walk
   loses goes to a dispatch that flips the thread, and the flip walks it in
   the same routine (phase_x64.cc, PhaseCkptFlip); stopped_lost still counts,
   on the marker's line. kGateWords and every word's position are unchanged. */
void GateNow(uint64_t* v) {
  const TraceCounts t = TraceCountsOf();
  const MarkCounts m = MarkCountsOf();
  const MarkRootCounts r = MarkRootCountsOf();
  const uint64_t w[kGateWords] = {t.refused_align,    t.refused_header,  t.refused_extent, t.refused_mark,
                                  t.flags_left,       t.late_marked,  m.refused_outside, m.refused_region,
                                  m.charge_unmarked,  r.routine_args,    r.vectors_refused, r.walks_refused,
                                  r.regs_refused,     r.late_roots,      uint64_t{0},
                                  KRAKEN_RECLAIM_HEAL_GATE() KRAKEN_CC_GATE(),
                                  OrdLoad64(&gMarkOpenFrontiers)};
  for (int k = 0; k < kGateWords; ++k) v[k] = w[k];
}

#if defined(KRAKEN_GC_RECLAIM) && KRAKEN_GC_RECLAIM
// Under gLock, before it is dropped, wherever gEndGen or a list's generation changed (KRAKEN_RECLAIM_SETTLED): the
// highest g that is settled, gEndGen >= g with no list of a generation up to g pending, stored in one word.
void PublishSettled() {
  uint64_t s = gEndGen;
  for (const DeadList& l : gL) {
    if (l.gen != 0 && l.gen - 1 < s) s = l.gen - 1;
  }
  OrdStore64(&gSettledTo, s);
}
#endif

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
        KRAKEN_RECLAIM_LOS_CLEAR(l)
        continue;
      }
      l.armed = true;  // and it stays consumable until a collection takes it: its groups are no snapshot's
#if defined(KRAKEN_GC_RECLAIM_TEST) && KRAKEN_GC_RECLAIM_TEST
      OrdStore64(&gDemand, 1);
#endif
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
#if defined(KRAKEN_RECLAIM_LOS)
  // L: every slot with a recorded header (Live, or Taking inside its publish, which publishes before any mark end),
  // and on no pending list.
  for (uint64_t w = 0; w < (kLosSlots + 63) / 64; ++w) gLCand[w] = 0;
  for (uint64_t s = 0; s < kLosSlots; ++s) {
    unsigned j = 0;
    if (HeapLosHeaderOf(LosFirstOfSlot(s, &j)) != 0) gLCand[s / 64] |= uint64_t{1} << (s % 64);
  }
  for (const DeadList& l : gL) {
    for (uint64_t i = 0; i < l.ln; ++i) gLCand[l.lslot[i] / 64] &= ~(uint64_t{1} << (l.lslot[i] % 64));
  }
  for (uint64_t w = 0; w < (kLosSlots + 63) / 64; ++w) gLCandidates += __builtin_popcountll(gLCand[w]);
#endif
  GateNow(gGate);
  gSnapGen = gen; KRAKEN_RECLAIM_CAND_GEN(gen)
  KRAKEN_RECLAIM_SETTLED()
  SpinReleaseIrq32(&gLock, fl);
}

void KRAKEN_RECLAIM_MARK_END_NAME(uint64_t gen) {
  uint64_t now[kGateWords];
  GateNow(now);
  const uint64_t n = Groups();
#if defined(KRAKEN_GC_RECLAIM) && KRAKEN_GC_RECLAIM
  const uint64_t unrun = UnrunWords();  // before the lock: O(slots), on this flipper
#endif
  const uint64_t fl = SpinAcquireIrq32(&gLock);
  ++gCycles; KRAKEN_RECLAIM_AUDIT_TERM(gen) KRAKEN_RECLAIM_END_GEN(gen)
  DeadList* lp = nullptr;
  for (DeadList& f : gL) {
    if (f.gen == 0 && lp == nullptr) lp = &f;
  }
  if (lp == nullptr) {  // three lists pending (no collection since): this cycle lists nothing
    ++gBusy; KRAKEN_RECLAIM_PATH(1)
    gSnapGen = 0;
    KRAKEN_RECLAIM_SETTLED()
    SpinReleaseIrq32(&gLock, fl);
    return;
  }
  DeadList& l = *lp;
  if (gSnapGen != gen) {
    ++gNoSnapshot; KRAKEN_RECLAIM_PATH(2)
    KRAKEN_RECLAIM_SETTLED()
    SpinReleaseIrq32(&gLock, fl);
    return;
  }
  gSnapGen = 0;
  uint64_t moved = now[kGateWords - 1] != 0 ? uint64_t{1} << (kGateWords - 1) : 0;  // an open frontier
  for (int k = 0; k < kGateWords; ++k) moved |= now[k] != gGate[k] ? uint64_t{1} << k : 0;
  if (moved != 0) {
    gRefusedMask |= moved;
    ++gRefusedCycles; KRAKEN_RECLAIM_PATH(3)
    KRAKEN_RECLAIM_SETTLED()
    SpinReleaseIrq32(&gLock, fl);
    return;
  }
#if defined(KRAKEN_GC_RECLAIM) && KRAKEN_GC_RECLAIM
  if (unrun != 0) {  // a never-run child names an unmarked old object: its closure may be unmarked anywhere
    gRefusedMask |= uint64_t{1} << kUnrunBit;
    ++gRefusedCycles;
    ++gUnrunRefused; KRAKEN_RECLAIM_PATH(4)
    PublishSettled();
    SpinReleaseIrq32(&gLock, fl);
    return;
  }
#endif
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
#if defined(KRAKEN_RECLAIM_LOS)
  // L: a candidate slot whose object gen's mark left unmarked and that is not young for gen (published after
  // gen's TAMS arm: no bit by design) is dead. Only this path releases a Live slot in a collecting image.
  uint64_t kl = 0;
#if !(defined(KRAKEN_LOS_NEG_reclaim_skips_l) && KRAKEN_LOS_NEG_reclaim_skips_l)  // LOS_NEG=reclaim_skips_l: none
  for (uint64_t s = 0; s < kLosSlots; ++s) {
    if (((gLCand[s / 64] >> (s % 64)) & 1) == 0) continue;
    unsigned j = 0;
    const uint64_t hdr = HeapLosHeaderOf(LosFirstOfSlot(s, &j));
    if (hdr == 0) PANIC("reclaim: a large-object candidate left Live before the release");
#if defined(KRAKEN_LOS_NEG_l_list_marked) && KRAKEN_LOS_NEG_l_list_marked
    // LOS_NEG=l_list_marked (the oracle image): the first marked, non-young candidate is listed as dead too, so
    // the oracle's veto must stop its list (one per boot).
    static bool listed_marked = false;
    if (!listed_marked && MarkTest(hdr) && !MarkHealLosYoung(s)) {
      listed_marked = true;
      l.lslot[kl++] = s;
      continue;
    }
#endif
    if (MarkTest(hdr)) continue;
    if (MarkHealLosYoung(s)) {
      ++gLYoung;
      continue;
    }
    l.lslot[kl++] = s;
  }
#endif
  gLDead += kl;
  l.ln = kl;
  l.gen = k != 0 || kl != 0 || kGcEmptyListTest ? gen : 0; KRAKEN_RECLAIM_PATH(5)
#else
  l.gen = k != 0 || kGcEmptyListTest ? gen : 0; KRAKEN_RECLAIM_PATH(5)
#endif
  for (int j = 0; j < kGateWords; ++j) l.gate[j] = now[j];
  KRAKEN_RECLAIM_SETTLED()
  SpinReleaseIrq32(&gLock, fl);
}

#if defined(KRAKEN_GC_RECLAIM_TEST) && KRAKEN_GC_RECLAIM_TEST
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
#if defined(KRAKEN_RECLAIM_LOS)
    for (uint64_t i = 0; i < l.ln; ++i) {  // and every listed L object: the oracle must not have marked it
      if (SccGcOracleLMarked(l.lslot[i])) PANIC("reclaim: release with the oracle disagreeing");
    }
#endif
    for (uint64_t i = 0; i < l.n; ++i) {
      const uint64_t glo = s + l.first[i] * kBlockBytes, ghi = glo + l.len[i] * kBlockBytes;
      // Bases first: no CPU records into a retired block or a run it does not hold.
      for (uint64_t w = (glo - lo) / 512; w < (ghi - lo) / 512; ++w) OrdStore64(&bases[w], 0);
      KRAKEN_RECLAIM_NEG18_RELEASE(l.first[i], l.first[i] + l.len[i]) if (HeapReclaimGroup(glo) != l.len[i]) PANIC("reclaim: a listed group was not released whole");
      gReleasedGroups += l.len[i]; KRAKEN_MARKER_DOM_HOLD_RELEASE()
    }
#if defined(KRAKEN_RECLAIM_LOS)
    for (uint64_t i = 0; i < l.ln; ++i) {  // the L objects: recorded bit first, then HeapCpuLosRelease (as ReclaimRelease)
      unsigned j = 0;
      SccGcOracleLForget(l.lslot[i]);
      if (HeapCpuLosRelease(LosFirstOfSlot(l.lslot[i], &j)) == 0) PANIC("reclaim: a listed large object was not Live");
      OrdStore64(&gLReleased, gLReleased + 1);
    }
#endif
    gReleased += l.n;
    ++gConsumed;
    const uint64_t lgen = l.gen, ln = l.n;
    l.gen = 0;
    l.armed = false;
    l.n = 0;
    KRAKEN_RECLAIM_LOS_CLEAR(l)
    SpinReleaseIrq32(&gLock, fl);
    DisplayString("reclaim: released the list of generation ");
    DisplayUint64(lgen);
    DisplayString(": ");
    DisplayUint64(ln);
    DisplayString(" dead blocks or runs\n"); KRAKEN_FRAG_RELEASED(lgen, ln)
  }
}
#endif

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
#if defined(KRAKEN_RECLAIM_LOS)
  DisplayString("), oracle vetoes 0; L candidates ");
  DisplayUint64(OrdLoad64(&gLCandidates));
  DisplayString(", L dead ");
  DisplayUint64(OrdLoad64(&gLDead));
  DisplayString(" (young ");
  DisplayUint64(OrdLoad64(&gLYoung));
  DisplayString("), L released ");
  DisplayUint64(OrdLoad64(&gLReleased));
  DisplayString("\n");
#else
  DisplayString("), oracle vetoes 0\n");
#endif
#if defined(KRAKEN_GC_RECLAIM) && KRAKEN_GC_RECLAIM
  const uint64_t d[] = {OrdLoad64(&gDrvLists), OrdLoad64(&gDrvGroups), OrdLoad64(&gDrvRefusedPair),
                        OrdLoad64(&gDrvRefusedHeld), OrdLoad64(&gUnrunRefused)};
  DisplayString("reclaim: released by the driver: lists ");
  DisplayUint64(d[0]);
  DisplayString(", groups ");
  DisplayUint64(d[1]);
  DisplayString(", refused (pair coverage) ");
  DisplayUint64(d[2]);
  DisplayString(", refused (held victim) ");
  DisplayUint64(d[3]);
  DisplayString(", refused (unrun child) ");
  DisplayUint64(d[4]); KRAKEN_RECLAIM_REAL_REPORT()
  DisplayString("\n");
#if (defined(KRAKEN_GC_DRIVER_NEG) && KRAKEN_GC_DRIVER_NEG == 3) || \
    (defined(KRAKEN_GC_DRIVER_TEST) && KRAKEN_GC_DRIVER_TEST == 4)
  DisplayString("reclaim: unrun-child test words ");
  DisplayUint64(OrdLoad64(&gUnrunInjected));
  DisplayString("\n");
#endif
  // Over every started CPU (heap_x64.h; plain reads, a report): searches for a free group or window run
  // again because a release overlapped them, the refusals after the last such search, and every search
  // that found no group for a block or window for a run (no_group; a run's lost windows are run_refused).
  uint64_t rescans = 0, capped = 0, no_group = 0, run_refused = 0;
  for (uint32_t c = 0; c < gCpuCount; ++c) {
    const HeapCounts h = HeapCountsOf(c);
    rescans += h.rescans;
    capped += h.rescan_capped;
    no_group += h.no_group;
    run_refused += h.run_refused;
  }
  DisplayString("heap: rescans ");
  DisplayUint64(rescans);
  DisplayString(", rescan_capped ");
  DisplayUint64(capped);
  DisplayString(", no group ");
  DisplayUint64(no_group);
  DisplayString(", run windows refused ");
  DisplayUint64(run_refused);
  DisplayString("\n");
#endif
  KRAKEN_RECLAIM_NEG18_REPORT() KRAKEN_RECLAIM_AUDIT_REPORT() KRAKEN_ALLOC_WAIT_REPORT() KRAKEN_RETAKE_REPORT() KRAKEN_FRAG_REPORT()
#if defined(KRAKEN_GC_RECLAIM) && KRAKEN_GC_RECLAIM
  GcDriverLine();  // after the wait line: the end's label and the driver line (no lock)
#endif
}

#if defined(KRAKEN_GC_RECLAIM_TEST) && KRAKEN_GC_RECLAIM_TEST
bool ReclaimDemand() {
  if (OrdLoad64(&gDemand) == 0) return false;  // a stale 0 only defers the release to a later collection
  gDemanded = gDemanded + 1;  // SccGcVerifyAt holds GcLock
  return true;
}
#endif

#if defined(KRAKEN_GC_RECLAIM) && KRAKEN_GC_RECLAIM
namespace {
// A DOMAINS image's marker reads a dom unit's frame pairs (mark_x64.h; a walk that cannot read a frame's pairs is
// refused) and follows each target by MarkDomFramePair's rule. A release that depends on them is tested as one that
// depends on any other root: by the closure-check lever in its test images (GC_CLOSURE_CHECK=1), whose walk reads
// the same pair records and roots the targets by the same rule (closure_check_x64.h, with its stated limits), and by
// the all-thread oracle in the test builds. This image has no check of its own. So a DOMAINS image releases as any
// other. The constant stays so that the driver's line keeps its pair-coverage count (0) in every image.
constexpr bool kPairsCovered = true;
// MARKER_DOM_HOLD (debug.h): a held victim's objects are never marked, so every armed list is refused.
#if defined(KRAKEN_MARKER_DOM_HOLD) && KRAKEN_MARKER_DOM_HOLD
constexpr bool kHeldVictim = true;
#else
constexpr bool kHeldVictim = false;
#endif
}  // namespace

void ReclaimRelease() {
  for (;;) {
    uint64_t fl = SpinAcquireIrq32(&gLock);
    DeadList* lp = nullptr;
    for (DeadList& l : gL) {
      if (l.gen != 0 && l.armed && (lp == nullptr || l.gen < lp->gen)) lp = &l;
    }
    if (lp == nullptr) {
      SpinReleaseIrq32(&gLock, fl);
      return;
    }
    DeadList& l = *lp;
    if (kHeldVictim || !kPairsCovered) {
      ++(kHeldVictim ? gDrvRefusedHeld : gDrvRefusedPair);
      l.gen = 0;
      l.armed = false;
      l.n = 0;
      KRAKEN_RECLAIM_LOS_CLEAR(l)
      PublishSettled();
      SpinReleaseIrq32(&gLock, fl);
      continue;
    }
    const uint64_t n = l.n; KRAKEN_RECLAIM_REAL_CHECK(l)
    SpinReleaseIrq32(&gLock, fl);
    // Outside gLock: HeapReclaimGroup masks each group on this CPU, and interrupts are on between groups.
    // Every writer of an armed list runs on this flipper
    // (ReclaimMarkEnd fills only an empty list, ReclaimSnapshot arms or refuses only unarmed ones), so l
    // stays as read, and its groups stay off the candidates until it is cleared below. The group counts
    // are this flipper's alone in this build and are stored after each release, so a unit end that stops
    // the flipper inside a list still reports every group released (and credited) so far.
    const uint64_t s = HeapSBase();
    for (uint64_t i = 0; i < n; ++i) { RetakeReleasing(l.first[i], l.len[i]); KRAKEN_RECLAIM_NEG18_ZERO(l.first[i], l.len[i])  // before the group is free
      if (HeapReclaimGroup(s + l.first[i] * kBlockBytes) != l.len[i]) PANIC("reclaim: a listed group was not released whole");
      // The two counts together (one masked section): a unit end's stop never splits them.
      const uint64_t gfl = IrqSaveCli(); KRAKEN_RECLAIM_NEG18_RELEASED(l.first[i], l.len[i])
      OrdStore64(&gReleasedGroups, gReleasedGroups + l.len[i]);
      OrdStore64(&gDrvGroups, gDrvGroups + l.len[i]);
      IrqRestore(gfl);
    }
#if defined(KRAKEN_RECLAIM_LOS)
    // The dead large objects: each slot's object released through HeapCpuLosRelease (Hold, its charge words,
    // Retire, the credit). The slot stayed Live since the mark end: nothing else releases a Live slot here.
    for (uint64_t i = 0; i < l.ln; ++i) {
      unsigned j = 0;
      const uint64_t first = LosFirstOfSlot(l.lslot[i], &j);
      if (HeapCpuLosRelease(first) == 0) PANIC("reclaim: a listed large object was not Live");
      OrdStore64(&gLReleased, gLReleased + 1);
    }
#endif
    fl = SpinAcquireIrq32(&gLock);
    gReleased += n;
    ++gConsumed;
    ++gDrvLists;
    OrdStore64(&gDrvReleasedGen, l.gen);
    OrdStore64(&gDrvReleasedAt, rdtsc());
    l.gen = 0;
    l.armed = false;
    l.n = 0;
    KRAKEN_RECLAIM_LOS_CLEAR(l)
    PublishSettled();
    SpinReleaseIrq32(&gLock, fl);
  }
}

// The allocation wait (thread_x64.cc): generation g is settled once its mark end has run and no dead list of a
// generation up to g is pending (each released, refused, or never made: no snapshot, three lists pending, or a
// refused gate). Called with the wait list's lock held: it reads the word PublishSettled stores before gLock is
// dropped and takes no lock, so gLock is never taken under the wait list's lock and a waiter never spins behind
// the flipper's group loops.
bool ReclaimSettled(uint64_t g) { return OrdLoad64(&gSettledTo) >= g; }

#if defined(KRAKEN_ALLOC_WAIT_SETTLE_CHECK) && KRAKEN_ALLOC_WAIT_SETTLE_CHECK
// ALLOC_WAIT_SETTLE_CHECK=1 (a test build): the settle computed from the lists under gLock, which thread_x64.cc then
// takes under the wait list's lock: each settle wake must agree with it.
bool ReclaimSettledLocked(uint64_t g) {
  const uint64_t fl = SpinAcquireIrq32(&gLock);
  bool settled = gEndGen >= g;
  for (const DeadList& l : gL) settled = settled && (l.gen == 0 || l.gen > g);
  SpinReleaseIrq32(&gLock, fl);
  return settled;
}
#endif
#endif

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
uint64_t gAuditIncomplete, gAuditMissed, gAuditNoTermMarks, gAuditSetLate, gAuditCleared, gAuditPairDead, gPairDeadN, gPairDead[8];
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
void ReclaimAuditKept() { ++gAuditKept; }  void ReclaimDeadPairTarget(uint64_t t) { const uint64_t s = HeapSBase(), a = t & ~kColourMask; if (a < s || a - s >= Groups() * kBlockBytes) return; const uint64_t g = (a - s) / kBlockBytes; for (uint64_t i = 0; i < gPairDeadN; ++i) { if (gPairDead[i] == g) return; } if (gPairDeadN < 8) gPairDead[gPairDeadN++] = g; }  // no lock: the oracle's walk and ReclaimAudit run in one collection, on the BSP's one unit thread (gcmark_x64.cc)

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
  ++gAudits; for (uint64_t i = 0; i < gPairDeadN; ++i) { if (((gCand[gPairDead[i] / 64] >> (gPairDead[i] % 64)) & 1) != 0) { ++gAuditPairDead; break; } }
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
                        gAuditWide,    gAuditPairDead,             gAuditKept};
  static const char* const kLabels[] = {"reclaim: audit: audits ", " (complete ", ", incomplete ", "), missed generations ",
                                        ", no term yet ", ", no snapshot ", ", no term copy ", ", raced ",
                                        ", objects ", " (in candidate groups ", "; marker bits set after the term ",
                                        ", cleared ", "), unmarked candidate 0, wide (not independent) ",
                                        ", pair-target groups compared ", ", lists dropped unreleased "};
  for (uint64_t i = 0; i < sizeof(v) / sizeof(v[0]); ++i) {
    DisplayString(kLabels[i]);
    DisplayUint64(v[i]);
  }
  DisplayString("\n");
}
#endif

#if defined(KRAKEN_GC_RECLAIM) && KRAKEN_GC_RECLAIM
// The collection driver's run rule (gc_driver_x64.cc, its held cycles): dead lists built and not yet armed,
// plain loads (a hint for the driver, not a check).
uint64_t ReclaimUnarmedLists() {
  uint64_t n = 0;
  for (const DeadList& l : gL) n += l.gen != 0 && !l.armed ? 1 : 0;
  return n;
}
// Its release time (T_rel): the last list ReclaimRelease released, and the TSC when that release returned.
uint64_t ReclaimReleasedGen() { return OrdLoad64(&gDrvReleasedGen); }
uint64_t ReclaimReleasedAt() { return OrdLoad64(&gDrvReleasedAt); }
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

#if defined(KRAKEN_GC_RECLAIM) && KRAKEN_GC_RECLAIM
#if !(defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK)
#error "reclaim: GC_RECLAIM's retake line reads the heal's young stamp (HEAL_MARK; build.sh)"
#endif
#include "heal_x64.h"  // heal_mark_x64.h: HealMarkSetOfColour, HealMarkIsYoung, HealLoad64
uint64_t PhaseGenLoad();  // phase_x64.cc: gPhaseGen (KRAKEN_MARKER)
// The retakes: block takes (HeapCpuNewBlock) of groups ReclaimRelease released.
// Per group of S: its retiring CPU + 1 (stored at the retire and taken at the release; 0 when the group was
// not retired as a block since its last release, e.g. a run's), and the release's record (the release's
// generation << 16 | that CPU + 1), stored before the group is free and taken by the first block take after
// it, so each release counts at most once. The release runs in MarkFlipDone(k), after PhaseFlip stored
// gPhaseGen := k, so its generation is PhaseGenLoad(). A take is in the same generation if it reads
// PhaseGenLoad() == k while the heal's published set is still generation k + 1 (MarkHealFlip's rollover;
// a take after the next rollover is the next cycle's). MarkFlipDone arms that set's TAMS (HealMarkTams)
// before h1c and the release, so a same-generation take finds it armed, or PANICs, and is checked:
// HealMarkTake then stamped the group young from its start (HealMarkIsYoung at g + 16, the old row's
// address). A take with no published set (noset) is not counted: the heal's own entries refuse it.
namespace {
constexpr uint64_t kRetakeGroups = HeapMappedFor(uint64_t{KRAKEN_HEAP_MB} << 20, kMaxCpus) / kBlockBytes;
uint64_t gRetakeOwner[kRetakeGroups], gRetakeRel[kRetakeGroups];
uint64_t gRetakes, gRetakeOther, gRetakeSameGen, gRetakeChecked, gRetakeYoung;  // Xadd64

uint64_t RetakeIndex(uint64_t base) {
  const uint64_t s = HeapSBase();
  if (base < s || (base - s) % kBlockBytes != 0 || (base - s) / kBlockBytes >= kRetakeGroups) {
    PANIC("reclaim: a retake record for an address that is not a group of S");
  }
  return (base - s) / kBlockBytes;
}

const HealMarkSet* RetakeSet() { return HealMarkSetOfColour(HealLoad64(&gGcPhase) & kColourMask); }
}  // namespace

void RetakeRetired(uint64_t start, uint32_t cpu) { OrdStore64(&gRetakeOwner[RetakeIndex(start)], uint64_t{cpu} + 1); }

void RetakeReleasing(uint64_t first, uint64_t len) {
  const uint64_t k = PhaseGenLoad(), s = HeapSBase();
  for (uint64_t j = 0; j < len; ++j) {
    const uint64_t i = RetakeIndex(s + (first + j) * kBlockBytes);
    OrdStore64(&gRetakeRel[i], k << 16 | Xchg64(&gRetakeOwner[i], 0));
  }
}

void RetakeTaken(uint64_t g, uint32_t cpu) {
  if (g == 0) return;
  const uint64_t rel = Xchg64(&gRetakeRel[RetakeIndex(g)], 0);
  if (rel == 0) return;
  const uint64_t k = rel >> 16, owner = rel & 0xFFFF;
  Xadd64(&gRetakes, 1);
  if (owner != 0 && owner - 1 != cpu) Xadd64(&gRetakeOther, 1);
  const HealMarkSet* const hs = RetakeSet();
  if (PhaseGenLoad() != k || hs == nullptr || HealLoad64(&hs->gen) != k + 1) return;
  Xadd64(&gRetakeSameGen, 1);
  // The order (marker_roots_x64.cc, MarkFlipDone): HealMarkTams(k + 1), then h1c, then the release.
  if (HealLoad64(&hs->tams) != k + 1) PANIC("reclaim: a released group taken before its generation's heal TAMS was armed");
  Xadd64(&gRetakeChecked, 1);
  if (HealMarkIsYoung(g + 16, k + 1)) Xadd64(&gRetakeYoung, 1);
}

void RetakeReport() {
  // Read in the reverse of the bump order (retakes, other, same, checked, young), so a take still in flight on
  // another CPU can only leave a count read later larger: young <= checked <= same <= retakes and other <=
  // retakes in every report, and with no take in flight checked = same.
  const uint64_t young = OrdLoad64(&gRetakeYoung), checked = OrdLoad64(&gRetakeChecked);
  const uint64_t same = OrdLoad64(&gRetakeSameGen), other = OrdLoad64(&gRetakeOther), retakes = OrdLoad64(&gRetakes);
  DisplayString("reclaim: retakes ");
  DisplayUint64(retakes);
  DisplayString(" (by another CPU ");
  DisplayUint64(other);
  DisplayString(", same generation ");
  DisplayUint64(same);
  DisplayString("), young ");
  DisplayUint64(young);
  DisplayString(" of checked ");
  DisplayUint64(checked);
  DisplayString("\n");
}
#endif

#if defined(KRAKEN_GC_RECLAIM) && KRAKEN_GC_RECLAIM && defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
// UnrunWords' count of one never-run child (reclaim_x64.h, KRAKEN_RECLAIM_UNRUN_COUNT): UnrunOld over the
// words MarkTcbWords takes as roots, its plain roots and its live pairs' targets. A dead pair's target is not
// followed by the marker, so it is unmarked and old, and counting it would refuse every cycle while the child
// stays unrun. Below every existing line, so no PANIC's line moves.
namespace {
void UnrunTcbWord(void* cx, uint64_t* w, uint64_t) { *static_cast<uint64_t*>(cx) += UnrunOld(OrdLoad64(w)) ? 1 : 0; }
}  // namespace

uint64_t ReclaimUnrunTcb(const SccTcb* t, const uint64_t (&w)[6]) {
  uint64_t k = 0;
  if (MarkTcbWords(t, 0, true, UnrunTcbWord, &k)) return k;
  // Refused (a thread that started meanwhile, or an entry the marker's walk refuses too, which its report
  // PANICs on): every argument word, the cautious side (a cycle more refused, never one more listed).
  k = 0;
  for (uint64_t v : w) k += UnrunOld(v) ? 1 : 0;
  return k;
}
#endif
