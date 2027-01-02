/*
 * Kraken EFI stub, x86-64: the marker's domain side (marker_dom_x64.h; built only in the marker's
 * test image with DOMAINS).
 */
#include "marker_dom_x64.h"

#include "debug.h"        // DisplayString, DisplayUint64
#include "dom_alloc_x64.h"  // kDomFlagsWord, kDomStackWord, DomK7bChargeWords
#include "domain_x64.h"   // DomInRecordSpace, DomRecordOfName, DomDeadAtStart, kDomNicheMask
#include "heal_x64.h"     // heal_mark_x64.h (KRAKEN_HEAL_MARK): HealMarkCycleStartOf, HealMarkNullDeadPair
#include "heap_x64.h"     // HeapLBase, HeapLBytes (LOS: a dead pair's cell in L)
#include "mark_x64.h"     // KRAKEN_MARK_HEAL_FIELD
#include "marktrace_x64.h"  // MarkObject, TraceResult
#include "heal_ord_x64.h"  // HealCas128
#include "line_x64.h"      // LinePhase2Words: the line slots' record words
#include "ord_x64.h"      // OrdLoad64, OrdStore64, Xadd64, Xchg64, Cas64, IrqSaveCli, IrqRestore
#include "runtime_x64.h"  // SccTcb (acting, home, state), kThreadAllocated, kThreadBlocked
#include "stack_x64.h"    // ThreadStackOf, DomBuildChain, kDomBuildMax
#include "thread_x64.h"   // CpuRound (KRAKEN_SMP_ROUNDS)
#include "windows_x64.h"  // kColourMask, kSlotWindowBase, kSlotStride, kTcbPrefix
#include "x64.h"          // ThisCpuIndex, kMaxCpus

extern "C" uint64_t SlotWindowMark();  // ord_x64.asm (marker_roots_x64.cc declares it the same way)

namespace {

struct DomCounts {
  uint64_t pairs_live, pairs_dead, pair_last, pair_noname, null_done, null_lost, null_refused, unaligned, null_traced;
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  uint64_t pair_in_l;  // a dead pair whose cell is in L: never offered, traced as a refused one
#endif
};
DomCounts gD;  // Xadd64 only
uint64_t gStartNow = 0;  // the bound generation's cstart (the flipper writes it, before PhasePublish)
#if defined(KRAKEN_MARKER_DOM_NEG) && KRAKEN_MARKER_DOM_NEG == 1
uint64_t gStartFirst = 0;  // MARKER_DOM_NEG=stale_start: the first generation's start, kept
#endif

void Count(uint64_t DomCounts::*f) { Xadd64(&(gD.*f), 1); }

// Charging (marker_dom_x64.h). One cache per CPU, written only on its CPU with interrupts masked.
constexpr uint64_t kMarkDomCacheWays = 4;
struct ChargeCache {
  uint64_t rec[kMarkDomCacheWays], bytes[kMarkDomCacheWays];
  uint64_t next;     // the way to evict next (round robin)
  uint64_t touched;  // this CPU's touched list: a record's name, linked through touched_link; 0 ends it
};
ChargeCache gCache[kMaxCpus];
uint64_t gOpen = 0;     // 1 from MarkDomBind to MarkDomPublish: charges go to the generation's start + 1
uint64_t gInexact = 0;  // the generation being charged is INEXACT (a charge to no record, or while closed)
uint64_t gFlushed = 0;  // bytes added to charge_cur since the last publication (Xadd64)
struct ChargeCounts {
  uint64_t uncharged, closed, claims, claim_lost, record_edges, pages_charged, home_dead;
  uint64_t gens_exact, gens_inexact, table_full;
  uint64_t victims_skipped, victims, phase2_roots, victim_only;
};
ChargeCounts gC;  // Xadd64 only
void CountC(uint64_t ChargeCounts::*f, uint64_t d = 1) { Xadd64(&(gC.*f), d); }

// The publication: the generation's table is built in gTable[gBuild] and published by making it gPub.
constexpr uint64_t kMarkDomTableCap = 2048;
struct PubEntry {
  uint64_t name, bytes;
};
PubEntry gTable[2][kMarkDomTableCap];
uint64_t gTableN[2] = {0, 0};
uint64_t gTableGen[2] = {0, 0};
uint64_t gPub = 2;  // the published table's index (2: none yet); written by the flipper only
uint64_t gLastBytes = 0, gLastRecords = 0, gLastGen = 0, gLastExact = 0, gAllBytes = 0;  // gAllBytes: every generation's copied sum

// Phase 2 (MarkDomPhase2): the records a generation reaches only through record-only roots are counted, not
// listed: the kill hands every victim to its home CPU (DomKillHandOffWalk), so no reader of such a set remains.
// gVictimOnlyGen is the count of the generation being published, gVictimOnlyMax the largest; the flipper's.
uint64_t gVictimOnlyGen = 0, gVictimOnlyMax = 0;
#if defined(KRAKEN_MARKER_DOM_NEG) && KRAKEN_MARKER_DOM_NEG == 12
// MARKER_DOM_NEG=vo_cap64 (a test build): the 64-entry list's overflow, which made the generation INEXACT.
constexpr uint64_t kMarkDomNegVictimOnlyCap = 64;
#endif

void CountVictimOnly() {
  CountC(&ChargeCounts::victim_only);
  ++gVictimOnlyGen;
#if defined(KRAKEN_MARKER_DOM_NEG) && KRAKEN_MARKER_DOM_NEG == 12
  if (gVictimOnlyGen > kMarkDomNegVictimOnlyCap) OrdStore64(&gInexact, 1);
#endif
}

DomRecord* RecOfName(uint64_t name) { return reinterpret_cast<DomRecord*>(name & kDomRecordAddrMask); }

uint64_t Tag() { return OrdLoad64(&gStartNow) + 1; }  // +1: 0 means never

// bytes into rec's charge_cur, after its touched claim (one CAS, no retry; the winner lists it).
void FlushOne(ChargeCache& c, uint64_t rec, uint64_t bytes) {
  DomRecord* const r = RecOfName(rec);
  const uint64_t tag = Tag();
  if (const uint64_t ce = OrdLoad64(&r->cepoch); ce != tag) {
    if (Cas64(&r->cepoch, ce, tag) == ce) {
      OrdStore64(&r->touched_link, c.touched);
      c.touched = rec;
      CountC(&ChargeCounts::claims);
    } else {
      CountC(&ChargeCounts::claim_lost);  // another CPU's claim won: it lists the record
    }
  }
  Xadd64(&r->charge_cur, bytes);
  Xadd64(&gFlushed, bytes);
}

void FlushCache(ChargeCache& c) {
  for (uint64_t w = 0; w < kMarkDomCacheWays; ++w) {
    if (c.rec[w] != 0) FlushOne(c, c.rec[w], c.bytes[w]);
    c.rec[w] = 0;
    c.bytes[w] = 0;
  }
}

#if KRAKEN_SMP_ROUNDS
void FlushFn(void*) { FlushCache(gCache[ThisCpuIndex()]); }  // the publication's round, each CPU's own cache
// The publication's second round, after the epoch ended: each CPU's allowance goes back, so none
// outlives its epoch (dom_alloc_x64.cc). A refill is masked, so it runs wholly before or after this.
void DropFn(void*) { DomAllocH1Refund(); }
#endif

// A name word's record lives: its slab page charged whole to its creator once per generation, then
// its parent unless it is dead_at_start; stops at a record already reached this generation.
// phase2: a record-only root's edge (MarkDomPhase2); each record it reaches first is listed victim-only.
void NameEdge(uint64_t name, bool phase2 = false) {
  const uint64_t tag = Tag(), start = OrdLoad64(&gStartNow);
  for (DomRecord* c = DomRecordOfName(name); c != nullptr;) {
    auto* const pg = reinterpret_cast<DomSlabPage*>(DomNameOf(c) & ~(kDomPageBytes - 1));
    const uint64_t bit = uint64_t{1} << ((DomNameOf(c) & (kDomPageBytes - 1)) - kDomPageHeaderBytes) / kDomRecordBytes;
    // {reached, reached_ep}: one 16-byte CAS, so a stale generation's bits never mix with this one's.
    uint64_t lo = OrdLoad64(&pg->reached), hi = OrdLoad64(&pg->reached_ep);
    for (;;) {
      if (hi == tag && (lo & bit) != 0) return;  // reached this generation: its ancestors were too
      const uint64_t nlo = hi == tag ? lo | bit : bit;
      const HealPair was = HealCas128(&pg->reached, lo, hi, nlo, tag);
      if (was.lo == lo && was.hi == hi) break;
      lo = was.lo, hi = was.hi;
    }
    if (phase2) CountVictimOnly();
    CountC(&ChargeCounts::record_edges);
    if (const uint64_t ce = OrdLoad64(&pg->charged_epoch); ce != tag && Cas64(&pg->charged_epoch, ce, tag) == ce) {
      CountC(&ChargeCounts::pages_charged);
      if (DomRecord* const cr = DomRecordOfName(OrdLoad64(&pg->creator)); cr != nullptr) {
        MarkDomCharge(DomNameOf(cr), kDomPageBytes);
      } else {
        MarkDomCharge(0, kDomPageBytes);  // no creator record: INEXACT
      }
    }
    if (DomDeadAtStart(c, start)) return;
    const uint64_t p = OrdLoad64(&c->parent);
    c = p == 0 ? nullptr : DomRecordOfName(p);
  }
}

// A thread's HOME and ACTING words, the one accessor of both (B3D's DomThreadAttach): one MOV each, and
// x86 does not reorder a load with other loads (Intel SDM Vol. 3A (253668-090US) §11.2.2), which is the
// acquire half; the release half is the writers' (switch-out, K4, K10b): one MOV each, after the words
// the name publishes.
struct Attach {
  uint64_t home, acting;
};
Attach ThreadAttach(const SccTcb* t) { return Attach{OrdLoad64(&t->home), OrdLoad64(&t->acting)}; }

// A record-space test on a name word: the leaf's form (niche and colour bits stripped).
bool IsName(uint64_t v) {
  if ((v >> 47) != 0) return false;
  return DomInRecordSpace(v & ~kDomNicheMask & ~kColourMask);
}

}  // namespace

uint64_t MarkDomUncharged() { return OrdLoad64(&gC.uncharged); }
uint64_t MarkDomClosed() { return OrdLoad64(&gC.closed); }

uint64_t MarkDomStart() {
#if defined(KRAKEN_MARKER_DOM_NEG) && KRAKEN_MARKER_DOM_NEG == 1
  return OrdLoad64(&gStartFirst);  // MARKER_DOM_NEG=stale_start (a test build): the drain's start never moves
#else
  return OrdLoad64(&gStartNow) KRAKEN_MARKER_DOM_NEG6_AHEAD;
#endif
}

void MarkDomBind(uint64_t hgen) {
  const uint64_t s = HealMarkCycleStartOf(hgen);
  OrdStore64(&gStartNow, s);
  OrdStore64(&gOpen, 1);  // after the start: a charge that sees the generation open claims with its tag
#if defined(KRAKEN_MARKER_DOM_NEG) && KRAKEN_MARKER_DOM_NEG == 1
  if (OrdLoad64(&gStartFirst) == 0) OrdStore64(&gStartFirst, s);
#endif
}

uint64_t MarkDomTraceWord(uint64_t b, uint64_t j, uint64_t trace, uint64_t v) {
  if (!IsName(v) || (v & kDomHandleBit) != 0) return 0;  // a handle: one trace word (MarkObjectUnder's record arm)
  if (j + 1 >= trace) {  // a name with no target word after it: the name alone (record space is never traced)
    Count(&DomCounts::pair_last);
    return 1;
  }
  const DomRecord* r = DomRecordOfName(v);
  if (r == nullptr) {  // in record space but no record's name: its next word stays an ordinary word
    Count(&DomCounts::pair_noname);
    return 1;
  }
  uint64_t* const tp = reinterpret_cast<uint64_t*>(b - 16 - 8 * (j + 1));
  if (!DomDeadAtStart(r, MarkDomStart())) {  // the dead test BEFORE the target is read
    Count(&DomCounts::pairs_live); KRAKEN_MARKER_DOM_NEG5_OFFER(tp, v)
    NameEdge(v);
    const uint64_t t = OrdLoad64(tp);
    [[maybe_unused]] const TraceResult tr = MarkObjectUnder(t, DomNameOf(r));  // the target under the name's record
    KRAKEN_MARK_HEAL_FIELD(tp, t, tr)
    return 2;
  }
  Count(&DomCounts::pairs_dead);
  const uint64_t cell = reinterpret_cast<uint64_t>(tp), t = OrdLoad64(tp);
  uint64_t got = kHealNullRefused;
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  bool in_l = false;
#endif
  if ((cell & 15) != 0) {
    Count(&DomCounts::unaligned);  // no release can be asked: traced below, as a refused one
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  } else if (cell - HeapLBase() < HeapLBytes()) {
    // A pair inside a large object. No compiled unit makes one (the checker's heap and cell rules keep
    // every pair in a small DCell object); a unit that forges one must not PANIC the kernel, and the
    // release takes only S's granules (a cell off them is its defect fail-stop). So it is not offered:
    // traced below as a refused one, and counted. Cost per dead pair: two calls (a load each), a
    // subtract and a compare.
    in_l = true;
    Count(&DomCounts::pair_in_l);
#endif
  } else {
    got = HealMarkNullDeadPair(cell, v, t);
    if (got == kHealNullDone) Count(&DomCounts::null_done);
    if (got == kHealNullLost) Count(&DomCounts::null_lost);  // a store replaced the pair after t was read
    if (got == kHealNullRefused) Count(&DomCounts::null_refused);
  }
  if (got == kHealNullRefused) {
    // The release's own test found the name not dead at the published start (or was not asked): the
    // pair is traced as a live one, with t, the target that test was asked about (a refusal writes
    // nothing). So no pair the leaf takes as live is left untraced, whatever the two starts are; in a
    // correct run they are the same and both counts stay 0 (the report prints them, qemu_smoke checks
    // them: a refused one is the two starts differing, an unaligned one a cell off its granule).
#if defined(KRAKEN_LOS) && KRAKEN_LOS
    if ((cell & 15) == 0 && !in_l) Count(&DomCounts::null_traced);  // an unaligned or an L one: counted above
#else
    if ((cell & 15) == 0) Count(&DomCounts::null_traced);  // an unaligned one is counted above, once
#endif
    NameEdge(v);
    [[maybe_unused]] const TraceResult tr = MarkObjectUnder(t, DomNameOf(r));
    KRAKEN_MARK_HEAL_FIELD(tp, t, tr)
  }
  return 2;
}

void MarkDomCharge(uint64_t rec, uint64_t bytes) {
  KRAKEN_DOM_PUB_TEST_UNCHARGE(rec); KRAKEN_DOM_RET_TOUCH(rec);
  if (bytes == 0) return;
  const uint64_t fl = IrqSaveCli();
  if (rec == 0 || OrdLoad64(&gOpen) == 0) {
    CountC(rec == 0 ? &ChargeCounts::uncharged : &ChargeCounts::closed);
    OrdStore64(&gInexact, 1);  // fail-closed: the publication that reads it next is INEXACT (this generation's, or the next)
    IrqRestore(fl);
    return;
  }
  ChargeCache& c = gCache[ThisCpuIndex()];
  uint64_t w = 0;
  while (w < kMarkDomCacheWays && c.rec[w] != rec && c.rec[w] != 0) ++w;
  if (w == kMarkDomCacheWays) {  // full, no match: evict one
    w = c.next;
    c.next = (c.next + 1) % kMarkDomCacheWays;
    FlushOne(c, c.rec[w], c.bytes[w]);
    c.rec[w] = 0;
    c.bytes[w] = 0;
  }
  c.rec[w] = rec;
  c.bytes[w] += bytes;
  IrqRestore(fl);
}

uint64_t MarkDomRecOf(uint64_t w) {
  const DomRecord* r = w != 0 ? DomRecordOfName(w) : nullptr;
  return r != nullptr ? DomNameOf(r) : 0;
}

namespace {
// The open builds' domains of t (its kernel-held chain, innermost last), each a name edge.
void BuildEdges(const SccTcb* t, bool phase2) {
  const DomBuildChain& b = ThreadStackOf(const_cast<SccTcb*>(t))->build;
  uint32_t d = *reinterpret_cast<const volatile uint32_t*>(&b.depth);
  if (d > kDomBuildMax) d = kDomBuildMax;
  for (uint32_t i = 0; i < d; ++i) {
    if (const uint64_t n = MarkDomRecOf(OrdLoad64(&b.name[i])); n != 0) NameEdge(n, phase2);
  }
}

void Phase2Root(uint64_t name) {
  if (name == 0) return;
  CountC(&ChargeCounts::phase2_roots);
  NameEdge(name, true);
}

void Phase2Word(uint64_t w) { Phase2Root(MarkDomRecOf(w)); }
}  // namespace

uint64_t MarkDomThreadRec(const SccTcb* t) {
  const Attach w = ThreadAttach(t);
  const uint64_t h = MarkDomRecOf(w.home), a = MarkDomRecOf(w.acting);
  if (h != 0) NameEdge(h);
  if (a != 0) NameEdge(a);
  BuildEdges(t, false);
  const uint64_t start = OrdLoad64(&gStartNow);
  if (a != 0 && !DomDeadAtStart(RecOfName(a), start)) return a;
  if (h != 0 && DomDeadAtStart(RecOfName(h), start)) CountC(&ChargeCounts::home_dead);  // charged to it, counted
  return h;
}

bool MarkDomWalk(const SccTcb* t, bool late, uint64_t* rec) {
  *rec = 0;
  const uint64_t h = MarkDomRecOf(ThreadAttach(t).home);
  // A victim (HOME dead_at_start) is not walked, unless it is in its kill (kDomInKill): that one runs the
  // kill to its end as kernel code, so it is walked (an over-mark).
  if (h != 0 && DomDeadAtStart(RecOfName(h), OrdLoad64(&gStartNow)) &&
      (OrdLoad64(&t->kernel_spare2[kDomFlagsWord]) & kDomInKill) == 0) {
    CountC(&ChargeCounts::victims_skipped);
    return false;
  }
  KRAKEN_MARKER_DOM_NEG4_SKIP(h) if (!late) *rec = MarkDomThreadRec(t);  // late: nothing is marked or charged
  return true;
}

namespace {
// Phase 2 (marker_dom_x64.h), the publication's first step.
void Phase2() {
  gVictimOnlyGen = 0;
  const uint64_t start = OrdLoad64(&gStartNow);
  const uint64_t hi = SlotWindowMark();
  for (uint64_t s = kSlotWindowBase; s < hi; s += kSlotStride) {
    const SccTcb* t = reinterpret_cast<const SccTcb*>(s + kTcbPrefix);
    const uint64_t st = OrdLoad64(reinterpret_cast<const uint64_t*>(&t->state));  // the state first, then its words
    if (st >= kThreadAllocated && st <= kThreadBlocked) {
      const Attach w = ThreadAttach(t);
      const uint64_t h = MarkDomRecOf(w.home);
      if (h != 0 && DomDeadAtStart(RecOfName(h), start)) {  // a victim, never run or not: its names
        CountC(&ChargeCounts::victims);
        Phase2Root(h);
        Phase2Root(MarkDomRecOf(w.acting));
        BuildEdges(t, true);
      }
    }
    // Every TCB's tier-2 stack-charge word, whatever its state (a reaped thread keeps it until its refund).
    Phase2Word(OrdLoad64(&t->kernel_spare2[kDomStackWord]) & kDomRecordAddrMask); Phase2Word(OrdLoad64(&t->kernel_spare2[kDomSlotWord]) & kDomRecordAddrMask);  // and its slot's charge record (K4)
  }
  DomK7bChargeWords(&Phase2Word); KRAKEN_MARK_DOM_TIMER_WORD(Phase2Word)  // the tier-1 pool ranges' and each CPU's charge record; the alarm grant's timer domain
  LinePhase2Words(start, &Phase2Word);  // each line slot's binder record: rooted while not dead_at_start, else cleared
  if (gVictimOnlyGen > gVictimOnlyMax) gVictimOnlyMax = gVictimOnlyGen;
}
}  // namespace

uint64_t MarkDomSelfRec() {
  SccTcb* t;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(t));
  if (t == nullptr) return 0;
  const uint64_t a = MarkDomRecOf(OrdLoad64(&t->acting));
  return a != 0 ? a : MarkDomRecOf(OrdLoad64(&t->home));
}

void MarkDomPublish(uint64_t gen) {
  Phase2();  // the record-only roots, while the generation is open (their page charges are its)
  OrdStore64(&gOpen, 0);  // a charge from here on is counted closed and makes the next generation INEXACT
#if KRAKEN_SMP_ROUNDS
  CpuRound(&FlushFn, nullptr);  // every CPU: a charge masked across its push has reached its cache already
#else
  PANIC("marker dom: the publication without rounds (KRAKEN_SMP_ROUNDS)");
#endif
  const uint64_t b = gPub == 0 ? 1 : 0;  // the table not published
  uint64_t n = 0, sum = 0;
  bool full = false;
  for (uint64_t cpu = 0; cpu < kMaxCpus; ++cpu) {
    for (uint64_t name = gCache[cpu].touched; name != 0;) {
      DomRecord* const r = RecOfName(name);
      const uint64_t next = OrdLoad64(&r->touched_link);
#if defined(KRAKEN_MARKER_DOM_NEG) && KRAKEN_MARKER_DOM_NEG == 3
      const uint64_t v = OrdLoad64(&r->charge_cur);  // MARKER_DOM_NEG=no_zero (a test build): copied, not zeroed
#else
      const uint64_t v = Xchg64(&r->charge_cur, 0);  // copy-then-zero: the next generation's claim finds 0
#endif
      OrdStore64(&r->touched_link, 0);
      DomPublishTraced(r, v);  // the slot the brake's readers do not read now, whatever the table
      sum += v;
      if (n < kMarkDomTableCap) {
        gTable[b][n++] = PubEntry{name, v};
      } else {
        full = true;
      }
      name = next;
    }
    gCache[cpu].touched = 0;
  }
  const uint64_t flushed = Xchg64(&gFlushed, 0);
  if (sum != flushed) PANIC("marker dom: the publication copied other than the charges flushed (a charge lost or added twice)");
  if (full) CountC(&ChargeCounts::table_full);
  const bool inexact = Xchg64(&gInexact, 0) != 0;  // read-and-clear every generation, so a full table leaves no flag for the next
  // Charges with none to no record make the slots just written the brake's (a full table is the
  // report's only); then the epoch ends, and the second round drops every allowance of it.
  DomPublishEnd(KRAKEN_DOM_PUB_EXACT(!inexact));
#if KRAKEN_SMP_ROUNDS
  CpuRound(&DropFn, nullptr);
#endif
#if KRAKEN_DOM_WAIT
  WaitWakeDom();  // every domain waiter, after the epoch's words and the drop
#endif
  const bool exact = !full && !inexact;
  gLastGen = gen, gLastBytes = sum, gLastRecords = n, gLastExact = exact ? 1 : 0;
  gAllBytes += sum;
  if (!exact) {
    CountC(&ChargeCounts::gens_inexact);
    return;  // INEXACT: nothing published; the last publication stays
  }
  gTableN[b] = n;
  gTableGen[b] = gen;
  // The table is double-buffered with no reader protocol: the flipper's report is its only reader. The
  // brake reads the records' traced slots instead (DomPublishTraced above, DomBrakeSum).
  OrdStore64(&gPub, b);
  CountC(&ChargeCounts::gens_exact);
}

uint64_t MarkDomPublishedGen() {
  const uint64_t p = OrdLoad64(&gPub);
  return p < 2 ? gTableGen[p] : 0;
}

uint64_t MarkDomPublished(uint64_t name) {
  const uint64_t p = OrdLoad64(&gPub);
  if (p >= 2) return 0;
  for (uint64_t i = 0; i < gTableN[p]; ++i) {
    if (gTable[p][i].name == name) return gTable[p][i].bytes;
  }
  return 0;
}

void MarkDomFramePairReport();  // below, with the frame pairs

void MarkDomReport() {
  DisplayString("marker dom: start ");
  DisplayUint64(OrdLoad64(&gStartNow));
  DisplayString(", pairs live ");
  DisplayUint64(OrdLoad64(&gD.pairs_live));
  DisplayString(" dead ");
  DisplayUint64(OrdLoad64(&gD.pairs_dead));
  DisplayString(", no target ");
  DisplayUint64(OrdLoad64(&gD.pair_last));
  DisplayString(", no record ");
  DisplayUint64(OrdLoad64(&gD.pair_noname));
  DisplayString(", nulled ");
  DisplayUint64(OrdLoad64(&gD.null_done));
  DisplayString(" lost ");
  DisplayUint64(OrdLoad64(&gD.null_lost));
  DisplayString(" refused ");
  DisplayUint64(OrdLoad64(&gD.null_refused));
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  DisplayString(" in L ");
  DisplayUint64(OrdLoad64(&gD.pair_in_l));
#endif
  DisplayString(" unaligned ");
  DisplayUint64(OrdLoad64(&gD.unaligned));
  DisplayString(" traced ");
  DisplayUint64(OrdLoad64(&gD.null_traced));
  DisplayString("; charges: exact gens ");
  DisplayUint64(OrdLoad64(&gC.gens_exact));
  DisplayString(" inexact ");
  DisplayUint64(OrdLoad64(&gC.gens_inexact));
  DisplayString(", last gen ");
  DisplayUint64(gLastGen);
  DisplayString(gLastExact != 0 ? " EXACT" : " INEXACT");
  DisplayString(" records ");
  DisplayUint64(gLastRecords);
  DisplayString(" bytes ");
  DisplayUint64(gLastBytes);
  DisplayString(", all gens bytes ");
  DisplayUint64(gAllBytes);
  DisplayString(", published gen ");
  DisplayUint64(MarkDomPublishedGen());
  DisplayString(", uncharged ");
  DisplayUint64(OrdLoad64(&gC.uncharged));
  DisplayString(" closed ");
  DisplayUint64(OrdLoad64(&gC.closed));
  DisplayString(", claims ");
  DisplayUint64(OrdLoad64(&gC.claims));
  DisplayString(" lost ");
  DisplayUint64(OrdLoad64(&gC.claim_lost));
  DisplayString(", record edges ");
  DisplayUint64(OrdLoad64(&gC.record_edges));
  DisplayString(" pages ");
  DisplayUint64(OrdLoad64(&gC.pages_charged));
  DisplayString(", home dead ");
  DisplayUint64(OrdLoad64(&gC.home_dead));
  DisplayString(", table full ");
  DisplayUint64(OrdLoad64(&gC.table_full));
  DisplayString("; phase 2: victims skipped ");
  DisplayUint64(OrdLoad64(&gC.victims_skipped));
  DisplayString(" listed ");
  DisplayUint64(OrdLoad64(&gC.victims));
  DisplayString(", roots ");
  DisplayUint64(OrdLoad64(&gC.phase2_roots));
  DisplayString(", victim only ");
  DisplayUint64(OrdLoad64(&gC.victim_only));
  DisplayString(" (last gen ");
  DisplayUint64(gVictimOnlyGen);
  DisplayString(" max ");
  DisplayUint64(gVictimOnlyMax);
  DisplayString(")");
  uint64_t pub[6];
  DomPubCounts(pub);
  DisplayString("; publication: epoch ");
  DisplayUint64(pub[0]);
  DisplayString(" exact ");
  DisplayUint64(pub[1]);
  DisplayString(", claims reset ");
  DisplayUint64(pub[2]);
  DisplayString(" kept ");
  DisplayUint64(pub[3]);
  DisplayString(", refunds dropped ");
  DisplayUint64(pub[4]);
  DisplayString(" undone ");
  DisplayUint64(pub[5]);
  MarkDomFramePairReport();
  DisplayString("\n"); KRAKEN_MARKER_DOM_NEG5_REPORT()
}

#if defined(KRAKEN_MARKER_DOM_NEG) && KRAKEN_MARKER_DOM_NEG == 4
// MARKER_DOM_NEG=skip_live (a test build; marker_dom_x64.h, KRAKEN_MARKER_DOM_NEG4_SKIP): a thread whose
// HOME is alive and not the root is skipped as if it were a victim, a victim test too wide; the row must
// see the live objects it leaves unmarked.
bool MarkDomNeg4Skip(uint64_t h) {
  const DomRecord* const hr = h != 0 ? RecOfName(h) : nullptr;
  if (hr == nullptr || OrdLoad64(&hr->parent) == 0) return false;
  CountC(&ChargeCounts::victims_skipped);
  return true;
}
#endif

#if defined(KRAKEN_MARKER_DOM_NEG) && KRAKEN_MARKER_DOM_NEG == 5
// MARKER_DOM_NEG=null_live (a test build; marker_dom_x64.h, KRAKEN_MARKER_DOM_NEG5_OFFER): a live pair,
// one whose name is a record's (MarkDomTraceWord found it) and alive at the start, is also offered to
// heal_mark's dead-pair release before it is marked as usual. The release's own dead test must refuse it.
// Counted apart from the dead pairs' counts: offered, refused, and (each a failure of that test) nulled
// or lost; unaligned cells are not offered (the release PANICs on them).
namespace {
uint64_t gNeg5Offered, gNeg5Refused, gNeg5Done, gNeg5Lost, gNeg5Unaligned;
}  // namespace
void MarkDomNeg5Offer(uint64_t* tp, uint64_t name) {
  const uint64_t cell = reinterpret_cast<uint64_t>(tp);
  if ((cell & 15) != 0) {
    Xadd64(&gNeg5Unaligned, 1);
    return;
  }
  Xadd64(&gNeg5Offered, 1);
  switch (HealMarkNullDeadPair(cell, name, OrdLoad64(tp))) {
    case kHealNullDone: Xadd64(&gNeg5Done, 1); break;
    case kHealNullLost: Xadd64(&gNeg5Lost, 1); break;
    default: Xadd64(&gNeg5Refused, 1); break;
  }
}
void MarkDomNeg5Report() {
  DisplayString("marker dom null_live: offered ");
  DisplayUint64(OrdLoad64(&gNeg5Offered));
  DisplayString(", refused ");
  DisplayUint64(OrdLoad64(&gNeg5Refused));
  DisplayString(", nulled ");
  DisplayUint64(OrdLoad64(&gNeg5Done));
  DisplayString(", lost ");
  DisplayUint64(OrdLoad64(&gNeg5Lost));
  DisplayString(", unaligned ");
  DisplayUint64(OrdLoad64(&gNeg5Unaligned));
  DisplayString("\n");
}
#endif

// Frame pairs (marker_dom_x64.h, MarkDomFramePair).
namespace {
struct FramePairCounts {
  uint64_t live, dead_scoped, dead, null_name, no_record;
};
FramePairCounts gFp;  // Xadd64 only
void CountFp(uint64_t FramePairCounts::*f) { Xadd64(&(gFp.*f), 1); }
}  // namespace

uint64_t MarkDomFramePair(uint64_t name, bool scoped, uint64_t walk_rec, bool late) {
  // Late: classified the same way, but nothing reached, charged or counted (MarkDomWalk's rule).
  const auto count = [late](uint64_t FramePairCounts::*f) {
    if (!late) CountFp(f);
  };
  if (name == 0) {  // a null pointer: its target word read as an ordinary root (0 or an over-mark)
    count(&FramePairCounts::null_name);
    return walk_rec;
  }
  if (!IsName(name)) {  // not in record space: an ordinary root's target (an over-mark)
    count(&FramePairCounts::no_record);
    return walk_rec;
  }
  const DomRecord* r = DomRecordOfName(name);  // strips the niche and colour bits, as IsName does
  if (r == nullptr) {  // in record space but no record's name: the same over-mark
    count(&FramePairCounts::no_record);
    return walk_rec;
  }
  if (!late) NameEdge(name);  // the record lives, whatever the dead test says
  if (KRAKEN_MARKER_DOM_NEG9_LIVE(!DomDeadAtStart(r, MarkDomStart()))) {  // the dead test BEFORE the target is read
    count(&FramePairCounts::live);
    return DomNameOf(r);
  }
  if (scoped KRAKEN_MARKER_DOM_NEG10_SCOPED) {  // dead, inside an access scope: the target stays reachable under the dead record
    count(&FramePairCounts::dead_scoped);
    return DomNameOf(r);
  }
  count(&FramePairCounts::dead);
  return kMarkDomNoFollow;
}

void MarkDomFramePairReport() {
  DisplayString("; frame pairs live ");
  DisplayUint64(OrdLoad64(&gFp.live));
  DisplayString(" dead scoped ");
  DisplayUint64(OrdLoad64(&gFp.dead_scoped));
  DisplayString(" dead ");
  DisplayUint64(OrdLoad64(&gFp.dead));
  DisplayString(", null ");
  DisplayUint64(OrdLoad64(&gFp.null_name));
  DisplayString(" no record ");
  DisplayUint64(OrdLoad64(&gFp.no_record));
}

#if defined(KRAKEN_LINE_REC_TEST) && KRAKEN_LINE_REC_TEST
bool MarkDomReached(uint64_t name) {
  const DomRecord* const c = DomRecordOfName(name);
  if (c == nullptr) return false;
  const auto* const pg = reinterpret_cast<const DomSlabPage*>(DomNameOf(c) & ~(kDomPageBytes - 1));
  const uint64_t bit = uint64_t{1} << ((DomNameOf(c) & (kDomPageBytes - 1)) - kDomPageHeaderBytes) / kDomRecordBytes;
  return OrdLoad64(&pg->reached_ep) == Tag() && (OrdLoad64(&pg->reached) & bit) != 0;
}
#endif

uint64_t MarkDomNameEdge(uint64_t w) {
  const uint64_t r = MarkDomRecOf(w);
  if (r != 0) NameEdge(r);
  return r;
}

bool MarkDomIsHandle(uint64_t v) { return DomIsHandleWord(v); }

void MarkDomHandleEdge(uint64_t v) {
  const DomRecord* r = DomRecordOfHandle(v);
  if (r != nullptr) NameEdge(DomNameOf(r));
}

// The carve return's input (domain_x64.h, DomReturnCarves): the generation's start + 1 when gen is the
// generation just published and it was EXACT; 0 otherwise (nothing is returned then).
uint64_t MarkDomExactTag(uint64_t gen) {
  KRAKEN_DOM_RET_WALK(gLastGen == gen && gLastExact != 0);
#if defined(KRAKEN_DOM_RETURN_NEG) && KRAKEN_DOM_RETURN_NEG == 3  // DOM_RETURN_NEG=inexact_return: EXACT not tested
  return gLastGen == gen ? OrdLoad64(&gStartNow) + 1 : 0;
#else
  return gLastGen == gen && gLastExact != 0 ? OrdLoad64(&gStartNow) + 1 : 0;
#endif
}

#if defined(KRAKEN_DOM_FREE) && KRAKEN_DOM_FREE
// DOM_FREE (domain_x64.h): the walk's tag is the generation's start + 1 when its heal set lost no name to a
// full log (a lost name is an edge the reach bits miss), whether or not the generation was EXACT.
uint64_t MarkDomReachTag(uint64_t gen) {
#if defined(KRAKEN_DOM_FREE_NEG) && KRAKEN_DOM_FREE_NEG == 1  // DOM_FREE_NEG=overflow_ignored: the lost name not tested
  const bool whole = gLastGen == gen;
#else
  const bool whole = gLastGen == gen && !HealMarkNameOverflowOf(gen + 1) && !KRAKEN_DOM_FREE_TEST_OVERFLOW();
#endif
  KRAKEN_DOM_RET_WALK(whole);
  return whole ? OrdLoad64(&gStartNow) + 1 : 0;
}
#endif
