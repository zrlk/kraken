/*
 * Kraken EFI stub, x86-64: the closure-check debug lever (closure_check_x64.h; built only with
 * GC_CLOSURE_CHECK=1). Untrusted, debug-only. Independence: it builds a thread's registers from the TCB
 * and walks its frames with gctab's maps API itself; it calls no marker, gcroots or gcmark function (the
 * build's nm check), and reads the marker's bits only through the heal's set (HealMarkBitsOf).
 * With DOMAINS its walk also reads each frame's pair records (SccGcEntryPairs) and follows a pair's target as the
 * marker's rule says (marker_dom_x64.h, MarkDomFramePair): unless the name is a record's that is dead at the
 * generation's cycle start (the heal set's, HealMarkCycleStartOf) and the pair is not scoped.
 * With DOMAINS it builds the record-reach set R by the marker's edge rules from its own reads (frame pairs,
 * the objects of K, TCB words, the kernel's charge words) and reads the marker's record bits only through the
 * slab pages' {reached, reached_ep} words, at the term.
 * Stated limits: a misreading of the TCB layout or of gctab's maps shared with the marker is not caught, nor,
 * with DOMAINS, one of the domain module's record lookup and dead test (DomRecordOfName, DomDeadAtStart), which
 * the pair arm and the marker both call; the line closures' envs are read at the term (later than
 * MarkKernelRoots), which relies on a kernel env store being covered by the barrier or the young window.
 * R's heap pairs and kernel words are read at the term, later than the marker read them; a record slot freed
 * and taken again within one generation (DOM_RECLAIM) counts as in use at its start.
 */
#include "closure_check_x64.h"

#include "debug.h"        // PANIC, DisplayString, DisplayUint64
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
#include "dom_alloc_x64.h"  // kDomFlagsWord, kDomStackWord, kDomSlotWord, DomK7bChargeWords
#include "domain_x64.h"   // DomRecord, DomSlabPage, DomRecordOfName, DomDeadAtStart, DomSlotNumber, DomSlotAddress
#include "marker_dom_x64.h"  // KRAKEN_MARK_DOM_TIMER_WORD (macro only; no marker call)
#include "stack_x64.h"    // ThreadStackOf, DomBuildChain, kDomBuildMax
#endif
#include "gctab_x64.h"    // SccGcFindUnit, SccGcChooseEntry, SccGcRootWords, SccGcDecodeRoot, SccGcDecodeSave,
                          // SccGcEntryPairs
#include "heal_x64.h"     // heal_mark_x64.h: gHealMark, HealMarkTag, HealMarkBitsOf, HealMarkCycleStartOf, HealLoad64
#include "heap_x64.h"     // HeapSBase, HeapMappedBytes, HeapRegionState, kBlockBytes
#include "line_x64.h"     // LineSlot, LineSlotCount, LineSlotAt
#include "ord_x64.h"      // OrdLoad64, OrdStore64, OrdFetchOr64, Xadd64, Cas64
#include "runtime_x64.h"  // SccTcb, kSaved*, kThread*
#include "windows_x64.h"  // kSlotWindowBase, kSlotStride, kTcbPrefix, kColourMask
#include "x64.h"          // Load16, rdtsc
#include "x64_mmu.h"      // AllocatePages
#if defined(KRAKEN_LOS) && KRAKEN_LOS
#include "los_geom_x64.h"  // LosHolds, LosSlotOfAddr, LosFirstOfSlot: L's objects by slot
#endif

#if !defined(KRAKEN_HEAL_MARK) || !KRAKEN_HEAL_MARK
#error "GC_CLOSURE_CHECK needs the heal's mark mode (build.sh)"
#endif

extern "C" uint64_t SlotWindowMark();  // ord_x64.asm
extern uint64_t gTicksPerSecond;      // stub_x64.cc

namespace {

constexpr uint64_t kCkptScan = uint64_t{1} << 63;  // marker_roots_x64.h kCkptScanning: a walker's claim
constexpr uint64_t kHdrTag = 7, kHdrFloor = 256;   // the header's tag and floor (runtime_x64.cc's layout)
constexpr unsigned kHdrN = 8, kHdrM = 22, kHdrLen = 36;
constexpr uint64_t kF14 = (uint64_t{1} << 14) - 1, kF28 = (uint64_t{1} << 28) - 1;
constexpr uint64_t kMaxSlots = 4096;   // the coverage record; a slot past it is counted, not judged
constexpr uint64_t kMaxFrames = 1 << 16;
constexpr uint64_t kPage = 4096;

struct CcCounts {
  uint64_t terms, clean, incomplete, refusals, bad_headers, slots_over, young_late, late_walks, doubles, walks, roots,
      marked, young, words, young_groups, ticks_roots, ticks_copy, ticks_scan, max_term, neg_dropped, neg_none, rbits,
      pairs_read, pairs_followed, pairs_dead, pairs_refused, records_checked, records_missing, heap_dead;
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  uint64_t lreached;
#endif
};
CcCounts gC;  // Xadd64 (CcRoots, any CPU) or the flipper's own (CcTerm)

uint64_t* gR;  // the lever's roots for the generation being marked: one bit per header word of S
uint64_t* gM;  // M': the marker's bits copied at the term
uint64_t* gY;  // Y': the heal's young table copied at the term
uint64_t gS, gBytes, gWords, gGroups;
uint64_t gRec[kMaxSlots];  // per slot: the generation of its last recorded walk
uint64_t gReady;           // 0, 1 (allocating), 2 (ready)
uint64_t gJudged;          // the last generation CcTerm judged (a walk for it or below is late)
uint64_t gInflight;        // CcRoots calls running
uint64_t gIncGen;          // the last generation a walk of was refused
uint64_t gIncomplete;      // cumulative: refused walks and unjudgeable terms (reclaim's gate word)
#if defined(KRAKEN_LOS) && KRAKEN_LOS
// L (LOS=1), one entry per slot, fixed: the lever's L roots, the marker's L bits copied at the term, the heal's
// lyoung words copied at the term (CcCounts::lreached counts the L objects scanned at terms, marked or young).
constexpr uint64_t kLW = (kLosSlots + 63) / 64;
uint64_t gRL[kLW];
uint64_t gML[kLW];
uint64_t gYL[kLosSlots];
// The slot of an L header h (HdrOf's: a Live slot's recorded header).
uint64_t LSlot(uint64_t h) {
  unsigned j = 0;
  uint64_t first = 0;
  return LosSlotOfAddr(h, &j, &first);
}
#endif
#if defined(KRAKEN_GC_CLOSURE_CHECK_NEG) && KRAKEN_GC_CLOSURE_CHECK_NEG != 0 && KRAKEN_GC_CLOSURE_CHECK_NEG != 4
uint64_t gNegDone;  // drop_root, drop_pair, drop_heap_pair, drop_l: the header whose bit was cleared; drop_name: the name
#endif
#if defined(KRAKEN_GC_CLOSURE_CHECK_NEG) && KRAKEN_GC_CLOSURE_CHECK_NEG == 2
uint64_t gNegPair;  // drop_pair: the first followed pair target's header of the generation being marked
#endif
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
constexpr uint64_t kRecPages = uint64_t{kDomMaxFrames} * kDomPagesPerFrame;  // the record space's slab pages, at most
constexpr uint64_t kAllSlots = (uint64_t{1} << kDomSlots) - 1;
enum RootKind : uint8_t { kNotInR, kFrame, kHeap, kTcb, kKernel, kSpawn, kYield };
const char* const kRootKindNames[] = {"none", "frame", "heap", "tcb", "kernel", "spawn", "yield"};
uint8_t* gRk;         // R: per record slot number (DomSlotNumber), the root kind that first put it in R
uint64_t* gBorn;      // per slab page: its slots word at the cycle start of the generation being marked (CcStart)
uint64_t gBornPages;  // the pages CcStart read
uint64_t gStart;      // the cycle start of the generation CcTerm judges
#endif

void Add(uint64_t CcCounts::*f, uint64_t d) { Xadd64(&(gC.*f), d); }

void Init() {
  if (OrdLoad64(&gReady) == 2) return;
  if (Cas64(&gReady, 0, 1) == 0) {
    gS = HeapSBase();
    gBytes = HeapMappedBytes();
    if (gS == 0 || gBytes == 0 || gBytes % kBlockBytes != 0) PANIC("closure: before HeapSetup, or S not whole groups");
    gWords = gBytes / 512;
    gGroups = gBytes / kBlockBytes;
    // AllocatePages PANICs when its block is exhausted (x64_mmu.cc); it never returns 0.
    gR = reinterpret_cast<uint64_t*>(AllocatePages((gWords * 8 + kPage - 1) / kPage));
    gM = reinterpret_cast<uint64_t*>(AllocatePages((gWords * 8 + kPage - 1) / kPage));
    gY = reinterpret_cast<uint64_t*>(AllocatePages((gGroups * 8 + kPage - 1) / kPage));
    for (uint64_t i = 0; i < gWords; ++i) gR[i] = 0;
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
    gRk = reinterpret_cast<uint8_t*>(AllocatePages((kRecPages * kDomSlots + kPage - 1) / kPage));
    gBorn = reinterpret_cast<uint64_t*>(AllocatePages((kRecPages * 8 + kPage - 1) / kPage));
    for (uint64_t i = 0; i < kRecPages * kDomSlots; ++i) gRk[i] = 0;
#endif
    OrdStore64(&gReady, 2);
    return;
  }
  const uint64_t bound = rdtsc() + gTicksPerSecond;
  while (OrdLoad64(&gReady) != 2) {
    if (rdtsc() > bound) PANIC("closure: the lever's setup took a second");
    __asm__ volatile("pause");
  }
}

bool IsHdr(uint64_t w) { return (w & kHdrTag) == kHdrTag && w >= kHdrFloor; }

// The header word of the object v refers to, or 0 (null, a niche, outside S, not a base).
uint64_t HdrOf(uint64_t v) {
  const uint64_t b = (v >> 47) == 0 ? v & ~kColourMask : v;
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  if (LosHolds(b)) return b % 8 == 0 && HeapLosHeaderOf(b - 8) == b - 8 ? b - 8 : 0;  // L: a Live slot's exact base
#endif
  if (b < kHdrFloor || b < gS + 8 || b - gS >= gBytes || b % 8 != 0) return 0;
  return IsHdr(OrdLoad64(reinterpret_cast<const uint64_t*>(b - 8))) ? b - 8 : 0;
}

bool BitOf(const uint64_t* m, uint64_t h) {
  const uint64_t i = (h - gS) / 8;
  return (m[i / 64] >> (i % 64)) & 1;
}

void Root(uint64_t v) {
  const uint64_t h = HdrOf(v);
  if (h == 0) return;
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  if (LosHolds(h)) {
    const uint64_t s = LSlot(h);
    OrdFetchOr64(&gRL[s / 64], uint64_t{1} << (s % 64));
    Add(&CcCounts::roots, 1);
    return;
  }
#endif
  const uint64_t i = (h - gS) / 8;
  OrdFetchOr64(&gR[i / 64], uint64_t{1} << (i % 64));
  Add(&CcCounts::roots, 1);
}

bool YoungBy(uint64_t y, uint64_t h, uint64_t tag) { return (y >> 48) == tag && h >= (y & kHealMarkThrMask); }
#if defined(KRAKEN_LOS) && KRAKEN_LOS  // an L header's young word is its slot's lyoung word (no threshold: 0)
bool YoungCopy(uint64_t h, uint64_t tag) { return YoungBy(LosHolds(h) ? gYL[LSlot(h)] : gY[(h - gS) / kBlockBytes], h, tag); }
uint64_t YthrLive(uint64_t h) {
  return LosHolds(h) ? HealLoad64(&gHealMark.lyoung[LSlot(h)]) : HealLoad64(&gHealMark.ythr[(h - gS) / kBlockBytes]);
}
// Whether the marker's term copy has h marked (S's bitmap, or L's slot bit).
bool MarkedCopy(uint64_t h) { return LosHolds(h) ? (gML[LSlot(h) / 64] >> (LSlot(h) % 64)) & 1 : BitOf(gM, h); }
#else
bool YoungCopy(uint64_t h, uint64_t tag) { return YoungBy(gY[(h - gS) / kBlockBytes], h, tag); }
uint64_t YthrLive(uint64_t h) { return HealLoad64(&gHealMark.ythr[(h - gS) / kBlockBytes]); }
#define MarkedCopy(h) BitOf(gM, h)
#endif

bool InStk(const SccTcb* t, uint64_t a, uint64_t bytes) {
  return a % 8 == 0 && a >= t->stack_base && a <= t->stack_top && bytes <= t->stack_top - a;
}

bool AtMsCall(uint64_t pc) {
  SccGcUnit u = {};
  if (SccGcFindUnit(pc, &u) < 0 || u.ms_start == 0) return false;
  return pc == u.ms_start + 15 || pc == u.ms_ret - 1;
}

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
// The slab pages of the record frames taken now (frames are taken in order; DomSlotAddress is 0 past them).
uint64_t RecPages() {
  uint64_t f = 0;
  while (f < kDomMaxFrames && DomSlotAddress(static_cast<uint32_t>(f * kDomPagesPerFrame * kDomSlots)) != 0) ++f;
  return f * kDomPagesPerFrame;
}

const DomSlabPage* PageAt(uint64_t p) {
  return reinterpret_cast<const DomSlabPage*>(DomSlotAddress(static_cast<uint32_t>(p * kDomSlots)) - kDomPageHeaderBytes);
}

// c into R with root kind k (the first kind wins), then its parent chain as NameEdge walks it: up to a record
// dead at the cycle start, which is in R while its parent is not by this root. A record already in R ends the
// walk: whoever put it there walks its chain.
void RecReach(const DomRecord* c, RootKind k, uint64_t start) {
  while (c != nullptr) {
    uint8_t none = kNotInR;
    if (!__atomic_compare_exchange_n(&gRk[DomSlotNumber(c)], &none, k, false, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST)) return;
    if (DomDeadAtStart(c, start)) return;
    const uint64_t p = OrdLoad64(&c->parent);
    c = p == 0 ? nullptr : DomRecordOfName(p);
  }
}

// t's HOME, ACTING and build chain (marker_dom_x64.cc MarkDomThreadRec; Phase2 for a victim).
void RecThread(const SccTcb* t, uint64_t start) {
  RecReach(DomRecordOfName(OrdLoad64(&t->home)), kTcb, start);
  RecReach(DomRecordOfName(OrdLoad64(&t->acting)), kTcb, start);
  const DomBuildChain& b = ThreadStackOf(const_cast<SccTcb*>(t))->build;
  uint32_t d = *reinterpret_cast<const volatile uint32_t*>(&b.depth);
  if (d > kDomBuildMax) d = kDomBuildMax;
  for (uint32_t i = 0; i < d; ++i) RecReach(DomRecordOfName(OrdLoad64(&b.name[i])), kTcb, start);
}

bool HomeDead(const SccTcb* t, uint64_t start) {
  const DomRecord* h = DomRecordOfName(OrdLoad64(&t->home));
  return h != nullptr && DomDeadAtStart(h, start);
}

// A victim: its HOME dead at the start and not in its kill, so the marker does not walk it (MarkDomWalk).
bool Victim(const SccTcb* t, uint64_t start) {
  return HomeDead(t, start) && (OrdLoad64(&t->kernel_spare2[kDomFlagsWord]) & kDomInKill) == 0;
}

void KernelWord(uint64_t name) { RecReach(DomRecordOfName(name), kKernel, gStart); }

// The term's roots of R (marker_dom_x64.cc Phase2): each victim's thread words, never run or not; every TCB's
// tier-2 stack-charge word and slot charge word, whatever its state; DomK7bChargeWords'; and, with the alarm
// slots, the timer domain's word.
void RecTermRoots() {
  const uint64_t hi = SlotWindowMark();
  for (uint64_t s = kSlotWindowBase; s < hi; s += kSlotStride) {
    const SccTcb* t = reinterpret_cast<const SccTcb*>(s + kTcbPrefix);
    const uint64_t st = OrdLoad64(reinterpret_cast<const uint64_t*>(&t->state));
    if (st >= kThreadAllocated && st <= kThreadBlocked && HomeDead(t, gStart)) RecThread(t, gStart);
    KernelWord(OrdLoad64(&t->kernel_spare2[kDomStackWord]) & kDomRecordAddrMask);
    KernelWord(OrdLoad64(&t->kernel_spare2[kDomSlotWord]) & kDomRecordAddrMask);
  }
  DomK7bChargeWords(&KernelWord);
  KRAKEN_MARK_DOM_TIMER_WORD(KernelWord)
}

// Word v of an object of K, one that may start a pair (a word follows it): 0 if it is no record's name; else the
// next word is the pair's target (marker_dom_x64.cc MarkDomTraceWord): 1 for a pair alive at the start (its record
// into R when names), 2 for one dead at the start, whose target the marker does not follow.
uint64_t HeapPair(uint64_t v, bool names) {
  const DomRecord* const r = (v >> 47) != 0 ? nullptr : DomRecordOfName(v);
  if (r == nullptr) return 0;
  if (DomDeadAtStart(r, gStart)) return 2;
  if (names) RecReach(r, kHeap, gStart);
  return 1;
}

// Every record of R in use at the cycle start must be reached in gen: a miss is a line, then a PANIC.
void RecCheck(uint64_t gen) {
  uint64_t missing = 0; KRAKEN_CC_NAME_OVERFLOW_SKIP(gen)
  for (uint64_t p = 0; p < gBornPages; ++p) {
    if (gBorn[p] == 0) continue;
    uint64_t reached = 0, ep = 0;
    Load16(reinterpret_cast<uint64_t>(&PageAt(p)->reached), &reached, &ep);  // one 16-byte load, as NameEdge's CAS
    if (ep != gStart + 1) reached = 0;  // another cycle's bits
    for (uint64_t m = gBorn[p]; m != 0; m &= m - 1) {
      const uint64_t k = static_cast<uint64_t>(__builtin_ctzll(m)), n = p * kDomSlots + k;
      const uint8_t kind = gRk[n];
      if (kind == kNotInR) continue;
      ++gC.records_checked;
#if defined(KRAKEN_GC_CLOSURE_CHECK_NEG) && KRAKEN_GC_CLOSURE_CHECK_NEG == 3  // drop_name: the record arm's teeth
      if (gNegDone == 0 && ((reached >> k) & 1) != 0) {
        reached &= ~(uint64_t{1} << k);
        gNegDone = DomSlotAddress(static_cast<uint32_t>(n));
        Add(&CcCounts::neg_dropped, 1);
        DisplayString("closure: neg drop_name: cleared ");
        DisplayUint64(gNegDone);
        DisplayString("\n");
      }
#endif
      if (((reached >> k) & 1) != 0) continue;
      ++missing;
      DisplayString("closure: record ");
      DisplayUint64(DomSlotAddress(static_cast<uint32_t>(n)));
      DisplayString(" (root kind ");
      DisplayString(kRootKindNames[kind]);
      DisplayString(", generation ");
      DisplayUint64(gen);
      DisplayString(") not reached\n");
    }
  }
#if defined(KRAKEN_GC_CLOSURE_CHECK_NEG) && KRAKEN_GC_CLOSURE_CHECK_NEG == 3
  if (gNegDone == 0) Add(&CcCounts::neg_none, 1);
#endif
  gC.records_missing += missing;
  if (missing != 0) PANIC("closure: a record the closure names is not reached at the term");
  for (uint64_t i = 0, e = RecPages() * kDomSlots; i < e; ++i) gRk[i] = 0;
}

// Where pair word w of entry e's frame is, by the walk's own rules for a root word: 1 with *where, 0 for a
// register this entry does not read (a call entry's caller-saved one), -1 refused. *tag: its bit 0.
int PairWord(const SccTcb* t, const SccGcMapEntry* e, bool so, uint64_t base, uint64_t* const* loc, int64_t w,
             uint64_t** where, int* tag) {
  SccGcRootWord rw;
  SccGcDecodeRoot(w, &rw);
  *tag = rw.tag;
  if (rw.is_slot) {
    if ((e->kind & kSccGcKindMask) == kSccGcRet || ((e->kind & kSccGcFramelessBit) != 0 && rw.off < 16)) return -1;
    const uint64_t a = base + static_cast<uint64_t>(rw.off);
    if (!InStk(t, a, 8)) return -1;
    *where = reinterpret_cast<uint64_t*>(a);
    return 1;
  }
  if (!rw.reg_ok) return -1;
  if (so && !SccGcCalleeSaved(rw.reg) && !KRAKEN_CC_RESULT_AT(t, loc, rw.reg)) return 0;  // a yield's result: read
  if (rw.reg >= 16) return -1;  // a vector register: none is saved
  *where = loc[rw.reg];
  return 1;
}

// Entry e's pair records into gR: false if the walk must be refused (the entry's records refused, a word
// refused, one word in a register the entry does not read). A pair with both words in such registers is
// skipped, as a call entry's result roots are. Unlike gcroots (ResolvePair), it keeps no record of a register
// already dealt with: it only reads, so a register word is read where loc[] says, as the root words are. The
// target is a root unless the name is a record's dead at generation gen's cycle start and the pair is not
// scoped (the name's tag bit); a null name, a name outside record space or one that is no record's: an
// ordinary root. A record's name goes into R, dead or not, with root kind kind or PairKind's (kNotInR: a
// victim's walk, none).
// Read before the frame's save words move loc.
// A frame pair's root kind: a never-run thread's (its spawn words) `spawn`; a pair whose name a yielded thread's
// result register holds `yield`; any other `frame`.
RootKind PairKind(const SccTcb* t, const uint64_t* name_at, RootKind kind) {
  if (t->saved == kSavedFull) return kSpawn;
  const GprBlock& g = t->gprs;
  if (t->saved == kSavedAtYield && (name_at == &g.rax || name_at == &g.rcx || name_at == &g.rdx)) return kYield;
  return kind;
}

bool FramePairs(const SccTcb* t, const SccGcUnit& u, const SccGcMapEntry* e, bool so, uint64_t base,
                uint64_t* const* loc, uint64_t gen, RootKind kind) {
  const uint64_t start = HealMarkCycleStartOf(gen + 1);
  uint64_t n = 0;
  const int64_t* w = nullptr;
  if (SccGcEntryPairs(&u, e, &n, &w) != 0) {
    Add(&CcCounts::pairs_refused, 1);
    return false;
  }
  for (uint64_t i = 0; i < n; ++i) {
    uint64_t *name_at = nullptr, *target_at = nullptr;
    int scoped = 0, target_tag = 0;
    const int cn = PairWord(t, e, so, base, loc, w[2 * i], &name_at, &scoped);
    const int ct = PairWord(t, e, so, base, loc, w[2 * i + 1], &target_at, &target_tag);
    if (cn < 0 || ct < 0 || (cn == 0) != (ct == 0)) {
      Add(&CcCounts::pairs_refused, 1);
      return false;
    }
    if (cn == 0) continue;
    Add(&CcCounts::pairs_read, 1);
    const uint64_t name = *name_at;
    if (name != 0 && (name >> 47) == 0) {
      const DomRecord* r = DomRecordOfName(name);
      if (r != nullptr && kind != kNotInR) RecReach(r, PairKind(t, name_at, kind), start);
      if (r != nullptr && scoped == 0 && DomDeadAtStart(r, start)) {
        Add(&CcCounts::pairs_dead, 1);
        continue;
      }
    }
    Add(&CcCounts::pairs_followed, 1);
    const uint64_t v = *target_at;
    Root(v);
#if defined(KRAKEN_GC_CLOSURE_CHECK_NEG) && KRAKEN_GC_CLOSURE_CHECK_NEG == 2
    if (const uint64_t h = HdrOf(v); h != 0 && h >= gS && h - gS < gBytes) Cas64(&gNegPair, 0, h);  // an S target
#endif
  }
  return true;
}
#endif

// t's roots into gR by the lever's own walk for generation gen: false if it cannot (a refusal, counted by the
// caller). names: its frame pairs' records go into R.
bool Walk(const SccTcb* t, uint64_t gen, bool names) {
#if !defined(KRAKEN_DOMAINS) || !KRAKEN_DOMAINS
  (void)gen, (void)names;
#endif
  SccGcThreadRegs r = {};
  const GprBlock& g = t->gprs;
  switch (t->saved) {
    case kSavedFull: { KRAKEN_CC_FULL(t, r)  // never run: its spawn words (DOMAINS: a unit thread's entry, below)
      const uint64_t w[6] = {g.rdi, g.rsi, g.rdx, g.rcx, g.r8, g.r9};
      for (uint64_t v : w) Root(v);
      return true;
    }
    case kSavedPreempted:
      if ((t->drive_flags & 1) == 0) return false;  // mid-block: no exact maps
      SccGcRegsFromTcb(t, &r);
      break;
    case kSavedAtYield:
    case kSavedAtCall:
      if (t->saved == kSavedAtYield) {  // the routine had returned: its results
        const uint64_t w[3] = {g.rax, g.rdx, g.rcx};
        KRAKEN_CC_RESULTS(t, w)  // DOMAINS: those no result pair names (FramePairs reads the pairs)
      }
      r.gpr[3] = g.rbx, r.gpr[5] = g.rbp, r.gpr[12] = g.r12, r.gpr[13] = g.r13, r.gpr[14] = g.r14, r.gpr[15] = g.r15;
      if (!InStk(t, g.rsp, 8)) return false;
      r.pc = *reinterpret_cast<const uint64_t*>(g.rsp);
      r.gpr[4] = g.rsp + 8;
      r.blocked = true;
      if (AtMsCall(r.pc)) {  // in a routine morestack called: the stub's frame, through morestack's record
        if (!InStk(t, g.rbp, 16)) return false;
        const uint64_t* rec = reinterpret_cast<const uint64_t*>(g.rbp);
        r.gpr[5] = rec[0];
        r.pc = rec[1];
        r.gpr[4] = g.rbp + 16;
      }
      break;
    default:
      return false;
  }
  uint64_t* loc[16];
  for (int i = 0; i < 16; ++i) loc[i] = &r.gpr[i]; KRAKEN_CC_RESULT_LOCS(t, loc)
  SccGcUnit u = {};
  if (SccGcFindUnit(r.pc, &u) < 0) return false;
  const uint64_t pc = r.pc, sp = r.gpr[4];
  uint64_t fp = r.gpr[5], up_fp = 0, up_ra = 0, base = 0;
  bool blocked_next = false, so = false;
  const SccGcMapEntry* e = nullptr;
  auto up = [&](uint64_t f) {
    if (!InStk(t, f, 8)) return false;
    up_fp = reinterpret_cast<const uint64_t*>(f)[0];
    if (up_fp == 0) return true;
    if (!InStk(t, f, 16)) return false;
    up_ra = reinterpret_cast<const uint64_t*>(f)[1];
    return true;
  };
  if (r.blocked) {
    up_fp = fp, up_ra = pc, blocked_next = true;
  } else {
    const int ms = SccGcInMorestack(&u, pc, fp, sp);
    if (ms < 0 || (ms != 0 && pc != u.ms_ret)) return false;
    if (SccGcChooseEntry(&u, pc, kSccGcAtOwnPc, &e, &so) != 1) return false;
    if ((e->kind & kSccGcFramelessBit) != 0) {
      base = sp - 8;
      up_fp = fp;
      if (fp != 0) {
        if (!InStk(t, sp, 8)) return false;
        up_ra = *reinterpret_cast<const uint64_t*>(sp);
      }
    } else {
      base = fp;
      if (!up(fp)) return false;
    }
  }
  for (uint64_t frames = 0;; ++frames) {
    if (frames > kMaxFrames) return false;
    if (e != nullptr) {
      const int64_t* w = SccGcRootWords(&u) + e->first_root;
      const bool frameless = (e->kind & kSccGcFramelessBit) != 0;
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
      if (!FramePairs(t, u, e, so, base, loc, gen, names ? kFrame : kNotInR)) return false;
#endif
      for (uint64_t i = 0; i < e->n_roots; ++i) {
        SccGcRootWord rw;
        SccGcDecodeRoot(w[i], &rw);
        uint64_t* where;
        if (rw.is_slot) {
          if ((e->kind & kSccGcKindMask) == kSccGcRet || (frameless && rw.off < 16)) return false;
          const uint64_t a = base + static_cast<uint64_t>(rw.off);
          if (!InStk(t, a, 8)) return false;
          where = reinterpret_cast<uint64_t*>(a);
        } else {
          if (!rw.reg_ok) return false;
          if (so && !SccGcCalleeSaved(rw.reg)) continue;  // a call entry reads its callee-saved registers only
          if (rw.reg >= 16) return false;                 // a vector register: none is saved
          where = loc[rw.reg];
        }
        if (rw.tag == 1) continue;  // a stack address
        KRAKEN_CC_HANDLE_REACH(*where, names, PairKind(t, where, kFrame)) Root(*where);
      }
      // Derived pairs: each base is among the entry's roots. Then the save words: where the caller's
      // callee-saved registers are.
      for (uint64_t j = 0; j < e->n_saves; ++j) {
        int64_t reg, off;
        SccGcDecodeSave(w[e->n_roots + 2 * e->n_derived + j], &reg, &off);
        const uint64_t a = fp + static_cast<uint64_t>(off);
        if (reg < 0 || reg >= 16 || !InStk(t, a, 8)) return false;
        loc[reg] = reinterpret_cast<uint64_t*>(a);
      }
      e = nullptr; KRAKEN_CC_RESULT_LOCS_END(loc, r)
    }
    if (up_fp == 0) return true;
    fp = up_fp;
    const uint64_t ra = up_ra;
    if (!InStk(t, fp, 8)) return false;
    const bool blocked = blocked_next;
    blocked_next = false;
    if (!SccPcInUnitCode(ra)) return false;
    if (SccGcChooseEntry(&u, ra, blocked ? kSccGcBlockedInRoutine : kSccGcCallerFrame, &e, &so) != 1) return false;
    base = fp;
    if (!up(fp)) return false;
  }
}

void NoteIncomplete(uint64_t gen) {
  Xadd64(&gIncomplete, 1);
  for (uint64_t m = OrdLoad64(&gIncGen); m < gen;) {
    const uint64_t was = Cas64(&gIncGen, m, gen);
    if (was == m) break;
    m = was;
  }
}

void Violation(char cause, uint64_t src, uint64_t i, uint64_t tgt, uint64_t gen) {
  DisplayString("closure: edge ");
  DisplayUint64(src);
  DisplayString("+");
  DisplayUint64(i);
  DisplayString(" -> ");
  DisplayUint64(tgt);
  DisplayString(" (generation ");
  DisplayUint64(gen);
  if (cause != 'C') {
    DisplayString(", ythr word ");
    DisplayUint64(YthrLive(tgt));
  }
  DisplayString(cause == 'R' ? ", cause R)\n" : cause == 'F' ? ", cause F)\n" : ", cause C)\n");
  if (cause == 'C') PANIC("closure: a unit thread reached the generation without a walk (cause C)");
  PANIC("closure: an object the closure reaches is neither marked nor young");
}

// names: the object is one the marker traced (marked), so its live pairs' records go into R as the marker's trace
// edged them; a young object is not traced by the marker, and its pairs put nothing into R.
void ScanObj(uint64_t h, uint64_t hd, uint64_t tag, uint64_t gen, bool names) {
  const uint64_t m = (hd >> kHdrM) & kF14, len = (hd >> kHdrLen) & kF28, trace = len * m;
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  uint64_t floor = gS;
  if (LosHolds(h)) {  // an L object's trace words lie in its slot
    unsigned j = 0;
    LosSlotOfAddr(h, &j, &floor);
  }
  if (8 * trace > h - floor) {
#else
  if (8 * trace > h - gS) {
#endif
    Add(&CcCounts::bad_headers, 1);
    return;
  }
  Add(&CcCounts::words, trace);
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  uint64_t pair = 0;  // HeapPair of word j - 1 when it is a pair's name (so word j is the pair's target), else 0
#else
  (void)names;
#endif
  for (uint64_t j = 0; j < trace; ++j) {
    const uint64_t v = OrdLoad64(reinterpret_cast<const uint64_t*>(h - 8 - 8 * j));
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
    const uint64_t was = pair;
    pair = was == 0 && j + 1 < trace ? HeapPair(v, names) : 0;
    if (was == 2) {  // a dead pair's target is not followed, as the marker's (marker_dom_x64.cc MarkDomTraceWord),
      Add(&CcCounts::heap_dead, 1);  // gcverify's (gcmark_x64.cc SccGcDomPair) and FramePairs' rule
      continue;
    } KRAKEN_CC_HANDLE_REACH(v, names, kHeap)  // after the skip: refused releases aside, no dead target is edged
#endif
    const uint64_t tgt = HdrOf(v);
#if defined(KRAKEN_GC_CLOSURE_CHECK_NEG) && KRAKEN_GC_CLOSURE_CHECK_NEG == 5  // drop_heap_pair: the heap arm's teeth
    if (was == 1 && names && gNegDone == 0 && tgt != 0 && BitOf(gM, tgt) && !YoungCopy(tgt, tag) &&
        !YoungBy(YthrLive(tgt), tgt, tag)) {
      const uint64_t i = (tgt - gS) / 8;
      gM[i / 64] &= ~(uint64_t{1} << (i % 64));
      gNegDone = tgt;
      Add(&CcCounts::neg_dropped, 1);
      DisplayString("closure: neg drop_heap_pair: cleared ");
      DisplayUint64(tgt);
      DisplayString("\n");
    }
#endif
    if (tgt == 0 || MarkedCopy(tgt) || YoungCopy(tgt, tag)) continue;
    if (YoungBy(YthrLive(tgt), tgt, tag)) {
      Add(&CcCounts::young_late, 1);
      continue;
    }
    Violation('F', h, j, tgt, gen);
  }
}

bool HoldsObjects(HeapRegion r) {
  return r == kRegAllocating || r == kRegAllocated || r == kRegRunHead;
}

}  // namespace

void CcRoots(const SccTcb* t) {
  if (t->kernel_code != 0) return;
  Init();
  const uint64_t gen = OrdLoad64(&t->ckpt) & ~kCkptScan;
  const uint64_t slot = (reinterpret_cast<uint64_t>(t) - kTcbPrefix - kSlotWindowBase) / kSlotStride;
  Xadd64(&gInflight, 1);  // locked: ordered before the gJudged load (CcTerm's side is a locked exchange)
  if (gen <= OrdLoad64(&gJudged)) {  // after its term (a late checkpoint, legal): coverage recorded, not judged
    if (slot < kMaxSlots) __atomic_exchange_n(&gRec[slot], gen, __ATOMIC_SEQ_CST);
    Add(&CcCounts::late_walks, 1);
    Xadd64(&gInflight, ~uint64_t{0});
    return;
  }
  if (slot >= kMaxSlots) {
    Add(&CcCounts::slots_over, 1);
    NoteIncomplete(gen);
  } else if (__atomic_exchange_n(&gRec[slot], gen, __ATOMIC_SEQ_CST) == gen) {
    Add(&CcCounts::doubles, 1);  // a rewalk at the same generation: legal, counted
  }
  const uint64_t t0 = rdtsc();
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  const uint64_t start = HealMarkCycleStartOf(gen + 1);
  const bool names = !Victim(t, start);  // the marker walks no victim, so a victim's walk names no record
  if (names) RecThread(t, start);
#else
  const bool names = false;
#endif
  if (!Walk(t, gen, names)) {
    Add(&CcCounts::refusals, 1);
    NoteIncomplete(gen);
  }
  Add(&CcCounts::walks, 1);
  Add(&CcCounts::ticks_roots, rdtsc() - t0);
  Xadd64(&gInflight, ~uint64_t{0});
}

void CcTerm(uint64_t gen) {
  Init();
  const uint64_t t0 = rdtsc();
  // A walk that starts now is late. A locked exchange, so the gInflight load below cannot pass it (TSO lets a
  // plain store's later load go first): with CcRoots' locked increment before its gJudged load, either side
  // sees the other (a walk is waited for, or it reads gJudged and stays out of gR).
  __atomic_exchange_n(&gJudged, gen, __ATOMIC_SEQ_CST);
  const uint64_t bound = t0 + gTicksPerSecond;
  while (OrdLoad64(&gInflight) != 0) {
    if (rdtsc() > bound) PANIC("closure: a walk ran a second past the term");
    __asm__ volatile("pause");
  }
  const uint64_t hg = gen + 1, tag = HealMarkTag(hg);  // the heal's generation during marker cycle gen
  if (gHealMark.groups != gGroups) PANIC("closure: the heal's young table is not S's groups");
  const uint64_t* bits = HealMarkBitsOf(hg);  // the marker's bitmap (bound to it at MarkHealFlip); PANICs otherwise
  for (uint64_t i = 0; i < gWords; ++i) gM[i] = OrdLoad64(&bits[i]);
  for (uint64_t i = 0; i < gGroups; ++i) gY[i] = HealLoad64(&gHealMark.ythr[i]);
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  const uint64_t* lbits = HealMarkLosBitsOf(hg);  // the marker's L bitmap (bound with the S one)
  for (uint64_t i = 0; i < kLW; ++i) gML[i] = OrdLoad64(&lbits[i]);
  for (uint64_t i = 0; i < kLosSlots; ++i) gYL[i] = HealLoad64(&gHealMark.lyoung[i]);
#endif
  for (uint64_t i = 0, n = LineSlotCount(); i < n; ++i) {  // the kernel's roots: the line closures' envs (one 16-byte load)
    LineSlot* s = LineSlotAt(i);
    if (s == nullptr) break;
    uint64_t code = 0, env = 0;
    Load16(reinterpret_cast<uint64_t>(s->closure), &code, &env);
    if (code != 0) Root(env);
  }
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  gStart = HealMarkCycleStartOf(hg);
  RecTermRoots();
#endif
  const uint64_t t1 = rdtsc();
  Add(&CcCounts::ticks_copy, t1 - t0);
#if defined(KRAKEN_GC_CLOSURE_CHECK_NEG) && KRAKEN_GC_CLOSURE_CHECK_NEG == 1  // drop_root: the teeth
  if (gNegDone == 0) {
    for (uint64_t w = 0; w < gWords && gNegDone == 0; ++w) {
      for (uint64_t m = gR[w] & gM[w]; m != 0; m &= m - 1) {
        const uint64_t b = static_cast<uint64_t>(__builtin_ctzll(m)), h = gS + 8 * (64 * w + b);
        if (YoungCopy(h, tag) || YoungBy(YthrLive(h), h, tag)) continue;
        gM[w] &= ~(uint64_t{1} << b);
        gNegDone = h;
        Add(&CcCounts::neg_dropped, 1);
        DisplayString("closure: neg drop_root: cleared ");
        DisplayUint64(h);
        DisplayString("\n");
        break;
      }
    }
    if (gNegDone == 0) Add(&CcCounts::neg_none, 1);
  }
#elif defined(KRAKEN_GC_CLOSURE_CHECK_NEG) && KRAKEN_GC_CLOSURE_CHECK_NEG == 2  // drop_pair: the pair arm's teeth
  if (gNegDone == 0) {
    const uint64_t h = OrdLoad64(&gNegPair);
    if (h != 0 && BitOf(gM, h) && !YoungCopy(h, tag) && !YoungBy(YthrLive(h), h, tag)) {
      const uint64_t i = (h - gS) / 8;
      gM[i / 64] &= ~(uint64_t{1} << (i % 64));
      gNegDone = h;
      Add(&CcCounts::neg_dropped, 1);
      DisplayString("closure: neg drop_pair: cleared ");
      DisplayUint64(h);
      DisplayString("\n");
    } else {
      Add(&CcCounts::neg_none, 1);
    }
  }
#endif
#if defined(KRAKEN_GC_CLOSURE_CHECK_NEG) && KRAKEN_GC_CLOSURE_CHECK_NEG == 6 && defined(KRAKEN_LOS) && KRAKEN_LOS
  if (gNegDone == 0) {  // drop_l: the L arm's teeth, one rooted, marked, non-young L slot's bit cleared in the copy
    for (uint64_t w = 0; w < kLW && gNegDone == 0; ++w) {
      for (uint64_t m = gRL[w] & gML[w]; m != 0; m &= m - 1) {
        const uint64_t b = static_cast<uint64_t>(__builtin_ctzll(m));
        unsigned j = 0;
        const uint64_t h = HeapLosHeaderOf(LosFirstOfSlot(64 * w + b, &j));
        if (h == 0 || YoungCopy(h, tag) || YoungBy(YthrLive(h), h, tag)) continue;
        gML[w] &= ~(uint64_t{1} << b);
        gNegDone = h;
        Add(&CcCounts::neg_dropped, 1);
        DisplayString("closure: neg drop_l: cleared ");
        DisplayUint64(h);
        DisplayString("\n");
        break;
      }
    }
    if (gNegDone == 0) Add(&CcCounts::neg_none, 1);
  }
#endif
  // (R): every root in K.
  for (uint64_t w = 0; w < gWords; ++w) {
    Add(&CcCounts::rbits, static_cast<uint64_t>(__builtin_popcountll(gR[w])));
    for (uint64_t m = gR[w] & ~gM[w]; m != 0; m &= m - 1) {
      const uint64_t h = gS + 8 * (64 * w + static_cast<uint64_t>(__builtin_ctzll(m)));
      if (YoungCopy(h, tag)) continue;
      if (YoungBy(YthrLive(h), h, tag)) {
        Add(&CcCounts::young_late, 1);
        continue;
      }
      Violation('R', 0, 0, h, gen);
    }
  }
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  // (R) over L: every rooted L slot marked or young. A rooted slot with no header at the term can only be a
  // defect: a slot rooted in g is not released before g's term, as the reclaim releases only slots g - 1 left
  // unmarked; it is reported at its first byte.
  for (uint64_t w = 0; w < kLW; ++w) {
    for (uint64_t m = gRL[w] & ~gML[w]; m != 0; m &= m - 1) {
      unsigned j = 0;
      const uint64_t first = LosFirstOfSlot(64 * w + static_cast<uint64_t>(__builtin_ctzll(m)), &j);
      const uint64_t h = HeapLosHeaderOf(first);
      if (h != 0 && YoungCopy(h, tag)) continue;
      if (h != 0 && YoungBy(YthrLive(h), h, tag)) {
        Add(&CcCounts::young_late, 1);
        continue;
      }
      Violation('R', 0, 0, h != 0 ? h : first, gen);
    }
  }
#endif
  // (F): every trace word of a marked object, then of each young object, in K.
  for (uint64_t w = 0; w < gWords; ++w) {
    for (uint64_t m = gM[w]; m != 0; m &= m - 1) {
      const uint64_t h = gS + 8 * (64 * w + static_cast<uint64_t>(__builtin_ctzll(m)));
      const uint64_t hd = OrdLoad64(reinterpret_cast<const uint64_t*>(h));
      if (!IsHdr(hd)) {
        Add(&CcCounts::bad_headers, 1);
        continue;
      }
      Add(&CcCounts::marked, 1);
      ScanObj(h, hd, tag, gen, true);
    }
  }
  for (uint64_t gi = 0; gi < gGroups; ++gi) {
    const uint64_t y = gY[gi];
    if ((y >> 48) != tag) continue;
    const uint64_t g0 = gS + gi * kBlockBytes;
    const HeapRegion st = HeapRegionState(g0);
    if (!HoldsObjects(st)) continue;  // a run's tail is parsed from its head
    Add(&CcCounts::young_groups, 1);
    uint64_t end = g0 + kBlockBytes;
    if (st == kRegRunHead) {
      while (end < gS + gBytes && HeapRegionState(end) == kRegRunTail) end += kBlockBytes;
    }
    const uint64_t thr = y & kHealMarkThrMask;
    // Objects from the threshold (an object boundary: a TAMS or the group's start): trace words, then a
    // header, then its scalars. A trace word or a zero is never a header (low bits 0); scalars are hopped.
    for (uint64_t p = thr > g0 ? thr : g0; p + 8 <= end;) {
      const uint64_t hd = OrdLoad64(reinterpret_cast<const uint64_t*>(p));
      if (!IsHdr(hd)) {
        p += 8;
        continue;
      }
      if (!BitOf(gM, p)) {
        Add(&CcCounts::young, 1);
        ScanObj(p, hd, tag, gen, false);
      }
      const uint64_t scal = 8 * ((hd >> kHdrLen) & kF28) * ((hd >> kHdrN) & kF14);
      if (scal > end - p) break;
      p += 8 + scal;
    }
  }
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  for (uint64_t s = 0; s < kLosSlots; ++s) {  // (F) over L: each marked L object, then each young one
    const bool marked = (gML[s / 64] >> (s % 64)) & 1;
    if (!marked && (gYL[s] >> 48) != tag) continue;
    unsigned j = 0;
    const uint64_t h = HeapLosHeaderOf(LosFirstOfSlot(s, &j));
    const uint64_t hd = h != 0 ? OrdLoad64(reinterpret_cast<const uint64_t*>(h)) : 0;
    if (!IsHdr(hd)) {
      if (marked) Add(&CcCounts::bad_headers, 1);  // a young slot taken but not yet published is no object yet
      continue;
    }
    Add(&CcCounts::lreached, 1);
    ScanObj(h, hd, tag, gen, marked);
  }
#endif
#if defined(KRAKEN_GC_CLOSURE_CHECK_NEG) && KRAKEN_GC_CLOSURE_CHECK_NEG == 5
  if (gNegDone == 0) Add(&CcCounts::neg_none, 1);  // no live heap pair with an old marked target this term
#endif
  // Coverage: every unit thread whose ckpt reached gen had a walk recorded for gen.
  const uint64_t hi = SlotWindowMark();
  for (uint64_t a = kSlotWindowBase; a < hi; a += kSlotStride) {
    const SccTcb* t = reinterpret_cast<const SccTcb*>(a + kTcbPrefix);
    if (t->kernel_code != 0) continue;
    const uint64_t st = OrdLoad64(reinterpret_cast<const uint64_t*>(&t->state));
    if (st != kThreadRunnable && st != kThreadBlocked && st != kThreadRunning) continue;
    if ((OrdLoad64(&t->ckpt) & ~kCkptScan) < gen) continue;  // pending: the marker's own PANIC before the term
    const uint64_t slot = (a - kSlotWindowBase) / kSlotStride;
    if (slot >= kMaxSlots) continue;  // counted at its walk
    // A dispatch or switch-out that flipped ckpt to gen after the term records its late walk just after its CAS
    // (phase_x64.cc PhaseCkptFlip, interrupts masked): a miss is waited for, 100 ms, before it is cause C.
    const uint64_t until = rdtsc() + gTicksPerSecond / 10;  // 100 ms: a descheduled vCPU under TCG
    while (OrdLoad64(&gRec[slot]) != gen && rdtsc() < until) __asm__ volatile("pause");
    if (OrdLoad64(&gRec[slot]) != gen) Violation('C', reinterpret_cast<uint64_t>(t), st, OrdLoad64(&t->ckpt), gen);
  }
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  RecCheck(gen);
#endif
  const uint64_t t2 = rdtsc();
  Add(&CcCounts::ticks_scan, t2 - t1);
  if (t2 - t0 > gC.max_term) gC.max_term = t2 - t0;
  ++gC.terms;
  if (OrdLoad64(&gIncGen) == gen || gC.bad_headers != 0) {
    ++gC.incomplete;
  } else {
    ++gC.clean;
  }
  for (uint64_t i = 0; i < gWords; ++i) gR[i] = 0;  // the next generation's walks start after MarkFlip(gen + 1)
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  for (uint64_t i = 0; i < kLW; ++i) gRL[i] = 0;
#endif
#if defined(KRAKEN_GC_CLOSURE_CHECK_NEG) && KRAKEN_GC_CLOSURE_CHECK_NEG == 2
  OrdStore64(&gNegPair, 0);
#endif
}

void CcReport() {
  const uint64_t v[] = {gC.terms,       gC.clean,      gC.incomplete,   gC.refusals,   gC.bad_headers, gC.slots_over,
                        gC.young_late,  gC.late_walks, gC.doubles,      gC.walks,      gC.roots,       gC.rbits,
                        gC.marked,      gC.young,      gC.words,        gC.young_groups, gC.ticks_roots, gC.ticks_copy,
                        gC.ticks_scan,  gC.max_term,   gC.neg_dropped,  gC.neg_none,   gC.records_checked,
                        gC.records_missing};
  static const char* const kLabels[] = {
      "closure: terms ", ", clean ", ", incomplete ", " (walks refused ", ", bad headers ", ", slots over ",
      "), violations 0, young-late ", ", late walks ", ", doubles ", "; walks ", ", roots ", " (bits ",
      "); objects marked ", " young ", ", words tested ", ", young groups ", "; ticks roots ", " copy ",
      " scan ", ", max term ", "; neg dropped ", " none ", "; records checked ", " missing "};
  for (uint64_t i = 0; i < sizeof(v) / sizeof(v[0]); ++i) {
    DisplayString(kLabels[i]);
    DisplayUint64(v[i]);
  }
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  const uint64_t pv[] = {gC.pairs_read, gC.pairs_followed, gC.pairs_dead, gC.pairs_refused};
  static const char* const kPairLabels[] = {"; pairs read ", " followed ", " dead skipped ", " refused "};
  for (uint64_t i = 0; i < sizeof(pv) / sizeof(pv[0]); ++i) {
    DisplayString(kPairLabels[i]);
    DisplayUint64(pv[i]);
  }
  DisplayString("; heap pairs dead ");
  DisplayUint64(gC.heap_dead);
  DisplayString("; records skipped ");
  DisplayUint64(CcRecordsSkipped());
#endif
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  DisplayString("; L reached ");
  DisplayUint64(gC.lreached);
#endif
  DisplayString("\n");
}

uint64_t CcIncomplete() { return OrdLoad64(&gIncomplete); }

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
namespace {
// The result registers (bits 0 rax, 1 rcx, 2 rdx: root-word numbering) that a pair word of the call entry at
// a yielded thread's return address names; 0 for none, a return into morestack, or an entry the walk refuses.
uint64_t CcResultPairRegs(const SccTcb* t) {
  if (!InStk(t, t->gprs.rsp, 8)) return 0;
  const uint64_t ra = *reinterpret_cast<const uint64_t*>(t->gprs.rsp);
  SccGcUnit u = {};
  const SccGcMapEntry* e = nullptr;
  bool so = false;
  uint64_t n = 0;
  const int64_t* w = nullptr;
  if (AtMsCall(ra) || SccGcFindUnit(ra, &u) < 0 || SccGcChooseEntry(&u, ra, kSccGcBlockedInRoutine, &e, &so) != 1 ||
      SccGcEntryPairs(&u, e, &n, &w) != 0) {
    return 0;
  }
  uint64_t named = 0;
  for (uint64_t i = 0; i < 2 * n; ++i) {
    SccGcRootWord rw;
    SccGcDecodeRoot(w[i], &rw);
    if (!rw.is_slot && rw.reg_ok && rw.reg >= 0 && rw.reg < 3) named |= uint64_t{1} << rw.reg;
  }
  return named;
}
}  // namespace

void CcResultLocs(const SccTcb* t, uint64_t** loc) {
  if (t->saved != kSavedAtYield || !InStk(t, t->gprs.rsp, 8) || AtMsCall(*reinterpret_cast<const uint64_t*>(t->gprs.rsp))) {
    return;  // results are read at a yield's own call entry only, never at the stub's (a routine morestack called)
  }
  GprBlock& g = const_cast<SccTcb*>(t)->gprs;
  loc[0] = &g.rax;
  loc[1] = &g.rcx;
  loc[2] = &g.rdx;
}

void CcUnlistedResults(const SccTcb* t, const uint64_t (&w)[3], bool names) {
  const uint64_t named = CcResultPairRegs(t);
  const int64_t reg[3] = {0, 2, 1};  // w's rax, rdx, rcx
  for (int i = 0; i < 3; ++i) {
    if (((named >> reg[i]) & 1) != 0) continue;
    KRAKEN_CC_HANDLE_REACH(w[i], names, kYield)
    Root(w[i]);
  }
}

void CcStart() {
  Init();
  const uint64_t n = RecPages();
  for (uint64_t p = 0; p < n; ++p) {
    const DomSlabPage* pg = PageAt(p);
    // The creator first: a page's set-up stores it last (domain_x64.cc, RecordAt's order).
    const bool up = OrdLoad64(&pg->creator) != 0 && OrdLoad64(&pg->magic) == kDomPageMagic;
    gBorn[p] = up ? OrdLoad64(&pg->slots) & kAllSlots : 0;
  }
  gBornPages = n;
}
#endif

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
// A generation whose heal set lost a name to a full log (heal_mark_x64.h HealMarkNameOverflowOf): that
// name's record may be unreached at the term by construction (the generation is INEXACT and publishes
// nothing), so R is not judged there. The records R holds are counted as skipped and R is cleared, as
// after a judged generation. The heal generation of gen is gen + 1 (MarkHealFlip's rollover).
namespace {
uint64_t gRecSkipped = 0;  // the flipper's
}  // namespace

bool CcNameOverflowSkip(uint64_t gen) {
#if defined(KRAKEN_GC_CLOSURE_CHECK_NEG) && KRAKEN_GC_CLOSURE_CHECK_NEG == 4  // judge_overflow: judged anyway
  (void)gen;
  return false;
#else
  if (!HealMarkNameOverflowOf(gen + 1)) return false;
  uint64_t n = 0;
  for (uint64_t p = 0; p < gBornPages; ++p) {
    for (uint64_t m = gBorn[p]; m != 0; m &= m - 1) {
      if (gRk[p * kDomSlots + static_cast<uint64_t>(__builtin_ctzll(m))] != kNotInR) ++n;
    }
  }
  DisplayString("closure: generation ");
  DisplayUint64(gen);
  DisplayString(" name overflow: records not judged ");
  DisplayUint64(n);
  DisplayString("\n");
  gRecSkipped += n;
  for (uint64_t i = 0, e = RecPages() * kDomSlots; i < e; ++i) gRk[i] = 0;
  return true;
#endif
}

uint64_t CcRecordsSkipped() { return gRecSkipped; }
#endif
