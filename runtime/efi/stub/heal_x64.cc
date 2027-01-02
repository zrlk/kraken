// Kraken EFI stub, x86-64: slot 38's heal leaf (heal_x64.h), with DOMAINS or COLOURS.

#include "heal_x64.h"

#include <stddef.h>  // offsetof

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
#include "domain_x64.h"
#include "frame_alloc_x64.h"  // kFrameBytes
#endif
#if defined(KRAKEN_HEAL_NEG_PROTO) || (defined(KRAKEN_LOS) && KRAKEN_LOS)
#include "heap_x64.h"  // HEAL_NEG=writes_proto: HeapSBase; LOS=1: L's geometry (constexpr) and LosRecord
#include "x64_mmu.h"   // HEAL_NEG=writes_proto: Map4kPage
#endif
#include "debug.h"  // PANIC (HealCycleBegin only; build.sh checks HealLeaf calls nothing but UnitFault and heal_ord)
#include "heal_ord_x64.h"  // the shared accesses (no C++ atomic or inline asm here)
#include "runtime_x64.h"  // SccTcb, UnitFault, gGcPhase, kPhaseOpen
#include "windows_x64.h"  // kColourMask
#include "x64.h"          // Cpu, readgsqword

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
// domain_x64.cc's frame list: a slot is written before the CAS that moves the count past it;
// each read here is one MOV (HealLoad32, HealLoad64), as domain_x64.cc's own reads.
extern "C" {
extern uint64_t gDomFrames[kDomMaxFrames];  // domain_x64.cc (extern "C"; dom_x64.asm reads them by name)
extern uint32_t gDomFrameCount;
}
extern "C" const uint64_t gIsrStackBytes;  // stub_x64.cc

// The words the leaf and its inline copies read are pinned where they are defined:
// Cpu::isr_stack_top at gs:16 (runtime_x64.cc), SccTcb::acting 152 (runtime_x64.h) and home 448
// (domain_x64.cc), DomRecord's hdr 0 and epochs 8 (domain_x64.h), DomSlabPage's magic 0,
// creator 8 and slots 16 (domain_x64.cc, for dom_x64.asm).
#endif
static_assert(sizeof(HealLogEntry) == 16 &&
                  (kPhasePrevMask & kColourMask) == 0 && (kPhaseCycleMask & (kPhasePrevMask | kColourMask)) == 0 &&
                  (kPhaseOpen & (kColourMask | kPhasePrevMask | kPhaseCycleMask)) == 0,
              "a log entry is two words; the phase word's fields are disjoint");

#if !(defined(KRAKEN_COLOURS) && KRAKEN_COLOURS)
// DOMAINS without COLOURS: the phase word's definition (with COLOURS it is colours_x64.cc's).
// 0 = no cycle; HealCycleBegin stores good | kPhaseOpen, HealCycleEnd 0.
uint64_t gGcPhase;
#endif

namespace {

// The published cycle. The phase word's open bit is set last (release) and read first (acquire).
uint64_t gLo, gHi, gStart, gPush;
#if defined(KRAKEN_HEAL_T20) && KRAKEN_HEAL_T20
uint64_t gT20Mixed;  // t20: bodies that saw the lower bound change under them
#endif
uint64_t gHealBeginRefused;  // HealCycleBegin's refusals (the producer's word)
uint64_t gHealEnds, gHealQuiet;  // HealCycleEnd's count; the count HealRoundWitness last recorded (the producer's words)
// The counts, one row per CPU by the dense index (Cpu::index, as the logs), each row on its own
// cache line. Only its own CPU writes its row, so a count is one INC without LOCK (HealIncLocal64:
// one instruction, so no handler on that CPU, NMI included, sees it half done; never torn for a
// reader), with no lock and no line shared between CPUs. An index at or past kHealCpus (none: the MADT walk takes
// no more CPUs) counts in the shared spill row by a locked increment, never in another CPU's row.
struct alignas(64) HealCountsRow {
  HealCounts c;
};
HealCountsRow gCntCpu[kHealCpus];
HealCounts gCntSpill;

// Field f of this CPU's row (one gs load per count).
__attribute__((always_inline)) inline void Bump(uint64_t HealCounts::*f) {
#if defined(KRAKEN_HEAL_NEG) && KRAKEN_HEAL_NEG == 6
  const uint64_t c = 0;  // HEAL_NEG=cnt_row0: every CPU counts in row 0, unlocked (t24 must FAIL)
#else
  const uint64_t c = readgsdword(offsetof(Cpu, index));
#endif
  if (c < kHealCpus) {
    HealIncLocal64(&(gCntCpu[c].c.*f));
  } else {
    HealInc64(&(gCntSpill.*f));
  }
}

#if defined(KRAKEN_LOS) && KRAKEN_LOS
// L's words, the heal's own copy (HealLosSetup's, once, before the APs run; 0 until then): L's base
// and size, its state bytes and its records (heap_x64.cc's tables, only read here, each by HealLoad64).
uint64_t gLBase, gLBytes;
const uint8_t* gLState;
const LosRecord* gLRec;

// The slot whose bytes hold a (gLBase <= a < gLBase + gLBytes), by heap_x64.h's geometry, and its first
// byte in *first; kLosSlots past the last class. Shifts and a loop over at most kLosClasses classes: no call.
__attribute__((always_inline)) inline uint64_t LosSlotHolding(uint64_t a, uint64_t* first) {
  const uint64_t off = a - gLBase, j = off >> kLosRegionShift;
  if (j >= kLosClasses) return kLosSlots;
  uint64_t below = 0;
  for (uint64_t k = 0; k < j; ++k) below += kLosRegionBytes >> (21 + k);
  const uint64_t in = (off & (kLosRegionBytes - 1)) >> (21 + j);
  *first = gLBase + j * kLosRegionBytes + (in << (21 + j));
  return below + in;
}
// Slot s's state byte, from one load of the aligned word that holds it (as heap_x64.cc's LosState).
__attribute__((always_inline)) inline uint64_t LosStateOf(uint64_t s) {
  return HealLoad64(reinterpret_cast<const uint64_t*>(gLState + (s & ~uint64_t{7}))) >> ((s & 7) * 8) & 0xFF;
}
// The slot test's L arm: [slot, slot + width) inside L, in a Live slot, below the end of the pages
// taken for its object. Live is read once, before the write (heal_x64.h: a release racing the write).
__attribute__((always_inline)) inline bool LosSlotOk(uint64_t slot, uint64_t width) {
#if defined(KRAKEN_HEAL_NEG) && KRAKEN_HEAL_NEG == 7
  (void)slot;  // HEAL_NEG=heal_outside: no L arm, so a heal inside a Live L object faults (hl1)
  (void)width;
  return false;
#else
  if (gLBase == 0 || slot < gLBase || slot - gLBase >= gLBytes || gLBytes - (slot - gLBase) < width) return false;
  uint64_t first = 0;
  const uint64_t s = LosSlotHolding(slot, &first);
  if (s == kLosSlots || LosStateOf(s) != kLosLive) return false;
  return slot + width <= first + HealLoad64(&gLRec[s].pages) * kHeapPageBytes;
#endif
}
// The push of an L base a (8-aligned, gLBase < a <= gLBase + gLBytes): h = a - 8 is the header of the
// Live slot holding it only if the slot's recorded header is h. Count mode: pushes if so, else outside.
// Mark mode: heal_mark_x64.h's L push (KRAKEN_HEAL_MARK_PUSH_L), given the slot and both tests; with
// DOMAINS, into the set HealBody chose, its log entry {a, rec} (KRAKEN_HEAL_MARK_PUSH_L_SET), as S's Push.
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
__attribute__((always_inline)) inline void PushL(uint64_t a, uint64_t rec, HealMarkSet* set) {
#else
__attribute__((always_inline)) inline void PushL(uint64_t a) {
#endif
  const uint64_t h = a - 8;
  uint64_t first = 0;
  const uint64_t s = LosSlotHolding(h, &first);
  const bool live = s != kLosSlots && LosStateOf(s) == kLosLive;
  const bool is_hdr = live && HealLoad64(&gLRec[s].hdr) == h;  // read only for a Live slot
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS && defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK
  if (gPush == kHealPushMark) {
    KRAKEN_HEAL_MARK_PUSH_L_SET(a, s, live, is_hdr, rec, set);
    return;
  }
#elif defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  (void)rec;
  (void)set;
#endif
  KRAKEN_HEAL_MARK_PUSH_L(a, s, live, is_hdr, gPush, &HealCounts::pushes);
}
#endif  // KRAKEN_LOS

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS

// ---- inline copies (the leaf calls nothing): domain_x64.cc's DomInRecordSpace, RecordAt (the base
// check always on), NotALink, DomRecordOfName; domain_x64.h's DomDeadAtStart. t15 compares them. ----
__attribute__((always_inline)) inline bool InRecordSpace(uint64_t a) {
  uint32_t n = HealLoad32(&gDomFrameCount);
  for (uint32_t i = 0; i < n && i < kDomMaxFrames; ++i)
    if (a - HealLoad64(&gDomFrames[i]) < kFrameBytes) return true;
  return false;
}
__attribute__((always_inline)) inline const DomRecord* RecordOfName(uint64_t w) {
  if ((w & kDomHandleBit) != 0) return nullptr;
  uint64_t a = w & ~kDomNicheMask & ~kColourMask;
  if (!InRecordSpace(a)) return nullptr;
  uint64_t off = a & (kDomPageBytes - 1);
  if (off < kDomPageHeaderBytes) return nullptr;
  uint64_t k = (off - kDomPageHeaderBytes) / kDomRecordBytes;  // a constant divisor: a multiply, no divide (DomSlotDiv)
  if (k * kDomRecordBytes != off - kDomPageHeaderBytes) return nullptr;
  if (k >= kDomSlots) return nullptr;
  const auto* h = reinterpret_cast<const DomSlabPage*>(a & ~(kDomPageBytes - 1));
  if (HealLoad64(&h->creator) == 0) return nullptr;
  if (h->magic != kDomPageMagic) return nullptr;
  if ((HealLoad64(&h->slots) >> k & 1) == 0) return nullptr;
  const auto* r = reinterpret_cast<const DomRecord*>(a);
  if ((HealLoad64(&r->hdr) & 0xFF) == kDomLink) return nullptr;
  return r;
}
__attribute__((always_inline)) inline bool DeadAtStart(const DomRecord* r, uint64_t start) {
  uint64_t s = HealLoad64(&r->epochs) & 0xFFFFFFFFu;
  return s != 0 && s - 1 < (start & 0xFFFFFFFFu);
}
#endif  // KRAKEN_DOMAINS

// The push of a under the record name word rec. Count mode: the count. Mark mode: heal_mark_x64's
// only (KRAKEN_HEAL_MARK; HealCycleBegin admits no other mark descriptor), with DOMAINS into the set
// the body chose before its dead tests, the entry {a, rec}.
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
__attribute__((always_inline)) inline void Push(uint64_t a, uint64_t rec, HealMarkSet* set) {
#else
__attribute__((always_inline)) inline void Push(uint64_t a, uint64_t rec) {
#endif
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  if ((a & 7) == 0 && gLBase != 0 && a > gLBase && a - gLBase <= gLBytes) {  // an L base: before S's range test
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
    PushL(a, rec, set);
#else
    PushL(a);
#endif
    return;
  }
#endif
  if ((a & 7) != 0 || !(a > gLo && a <= gHi)) {  // a base is 8-aligned: a misaligned word is no base
    if (!KRAKEN_HEAL_RECORD_EDGE(a, set)) Bump(&HealCounts::outside);  // a domain handle: its record's edge (heal_x64.h)
    return;
  }
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  if (gPush == kHealPushCount) {
    Bump(&HealCounts::pushes);  // an upper bound on objects: no bases test
    return;
  }
  KRAKEN_HEAL_MARK_PUSH_SET(a, rec, set, &HealCounts::pushes);  // mark mode with DOMAINS (heal_mark_x64.h)
#else
  (void)rec;
  KRAKEN_HEAL_MARK_PUSH(a, gPush, &HealCounts::pushes);  // mark mode without DOMAINS: GC_MARKER_TEST=2 only (heal_mark_x64.h)
#endif
}

}  // namespace

// The leaf's body (HealLeaf below runs it with interrupts masked), inlined into HealLeaf.
__attribute__((always_inline)) static inline SccRtPair HealBody(uint64_t kind, uint64_t base, uint64_t disp, uint64_t w0,
                                                                uint64_t w1, uint64_t ret) {
  constexpr uint64_t kSlot = kHealSlot;
  if (kind > 2) UnitFault(kSlot, ret, "heal: bad kind");
  // One acquire load: the open bit and the colour come from the same word (never from %fs).
  const uint64_t phase = HealLoad64(&gGcPhase);
#if defined(KRAKEN_HEAL_NEG) && KRAKEN_HEAL_NEG == 2
  // HEAL_NEG=fs_colour (a test build): the colour from the running thread's bad mask (%fs:48).
  const SccTcb* self;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(self));
  uint64_t good = ~self->bad_mask & kColourMask;
#else
  uint64_t good = phase & kColourMask;
#endif
#if defined(KRAKEN_HEAL_T20) && KRAKEN_HEAL_T20
  // t20 (DOM_SELFTEST=7 HEAL_T20=1, a test build): CPU 1 heals across End and Begin, so a
  // closed phase returns the words as they came instead of the fault.
  if ((phase & kPhaseOpen) == 0) return SccRtPair{w0, w1};
#endif
#if defined(KRAKEN_HEAL_NEG) && KRAKEN_HEAL_NEG == 3
  if (good == 0) UnitFault(kSlot, ret, "heal: no cycle published");  // HEAL_NEG=open_ignored
#else
  if ((phase & kPhaseOpen) == 0 || good == 0) UnitFault(kSlot, ret, "heal: no cycle published");
#endif
#if !(defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS)
  // TRUSTED: new branch (heal_x64.h): no records without DOMAINS.
  if (kind != 0) UnitFault(kSlot, ret, "heal: dom heal kind without DOMAINS");
  if (w1 != 0) UnitFault(kSlot, ret, "heal: record argument without DOMAINS");
#endif
  Bump(&HealCounts::calls);
  uint64_t slot = (base & ~kColourMask) - disp;
  // The slot must lie in the published heap's bytes [lo, hi) (hi is the allocation end, as in the
  // marker's object-extent test), so a heal can never write outside the heap whatever base and disp are.
  const uint64_t width = kind == 2 ? 16 : 8;
  // LOS=1: or inside a Live L object's pages (LosSlotOk).
  if (slot < gLo || slot > gHi || gHi - slot < width)
#if defined(KRAKEN_LOS) && KRAKEN_LOS
    if (!LosSlotOk(slot, width))
#endif
      UnitFault(kSlot, ret, "heal: slot outside the heap");
#if defined(KRAKEN_HEAL_NEG_PROTO)
  // HEAL_NEG=writes_proto (a negative control that must not build): the heal rewrites a page-table
  // entry of the small-object space S. The page-table writer-site gate (with this NEG defined) must
  // find the new writer site, and build.sh's heal_check the callee.
  Map4kPage(HeapSBase(), HeapSBase(), PageType::kWriteBack);
#endif
#if defined(KRAKEN_HEAL_T20) && KRAKEN_HEAL_T20
  {
    // t20: the body stays here for kHealT20Spin TSC ticks; the lower bound it checked against
    // must be the descriptor's still (HealCycleBegin rewrites it only after a round).
    const uint64_t lo0 = gLo, t0 = rdtsc();
    while (rdtsc() - t0 < kHealT20Spin) {
    }
    if (HealLoad64(&gLo) != lo0) HealInc64(&gT20Mixed);
  }
#endif
#if !(defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS)
  // kind 0, rec 0: no record test, nothing from %fs (so allowed in handler context), the count
  // push, then the one-attempt write-back.
  if ((slot & 7) != 0) UnitFault(kSlot, ret, "heal: slot misaligned");
  const uint64_t a0 = w0 & ~kColourMask, healed0 = a0 != 0 ? a0 | good : 0;
  if (a0 != 0) Push(a0, 0);
  const uint64_t expect0 = HealCas64(reinterpret_cast<uint64_t*>(slot), w0, healed0);
  if (expect0 != w0) {
    Bump(&HealCounts::cas_lost);
    return SccRtPair{expect0, 0};
  }
  Bump(&HealCounts::writes);
  return SccRtPair{healed0, 0};
#else
  uint64_t rsp;
  __asm__ volatile("movq %%rsp, %0" : "=r"(rsp));
  uint64_t ist = readgsqword(offsetof(Cpu, isr_stack_top));
  bool handler = rsp < ist && rsp >= ist - gIsrStackBytes;
  // Mark mode: the set for the phase colour, chosen once from a phase load after the one above (so
  // never older than the colour healed to). Its cycle-start count is every dead test's below and it
  // is the set the push marks in, so the leaf and the marker test against the same start
  // (heal_mark_x64.h). No set for the colour: recorded (noset) and a fault, never a dead test against
  // a start no generation owns. Count mode: the descriptor's start.
  HealMarkSet* const set = gPush == kHealPushCount ? nullptr : KRAKEN_HEAL_MARK_SET_NOW();
  if (gPush != kHealPushCount && set == nullptr) UnitFault(kSlot, ret, "heal: no mark set for the phase colour");
  const uint64_t start = set != nullptr ? KRAKEN_HEAL_MARK_CSTART(set) : gStart;
  if (kind == 2) {
    const uint64_t name = w0, tgt = w1;
    if ((slot & 15) != 0) UnitFault(kSlot, ret, "heal: pair misaligned");
    if (name == 0) return SccRtPair{name, tgt};  // the null dptr
    if ((name & (kColourMask | 0xFFFF000000000000ull)) != 0) UnitFault(kSlot, ret, "heal: bad record argument");
    const DomRecord* r = RecordOfName(name);
    if (r == nullptr) UnitFault(kSlot, ret, "heal: bad record argument");
    uint64_t a = tgt & ~kColourMask;
#if defined(KRAKEN_HEAL_NEG) && KRAKEN_HEAL_NEG == 1
    Push(a, name, set);  // HEAL_NEG=pair_push_before_dead_test: the push before the dead test
#endif
    if (DeadAtStart(r, start)) {  // the dead test before anything of tgt
      Bump(&HealCounts::dead_no_write); KRAKEN_HEAL_MARK_NAME(name, set);  // the name logged (heal_mark_x64.h)
      return KRAKEN_HEAL_DEAD_PAIR(name, tgt, a, good);  // the target in the phase colour, nothing written (heal_x64.h)
    }
#if !defined(KRAKEN_HEAL_NEG) || KRAKEN_HEAL_NEG != 1
    Push(a, name, set);
#endif
    uint64_t nlo = a != 0 ? a | good : 0, nhi = name;
    const HealPair old = HealCas128(reinterpret_cast<void*>(slot), tgt, name, nlo, nhi);
    if (old.lo != tgt || old.hi != name) {
      Bump(&HealCounts::cas_lost);
      return SccRtPair{old.hi, old.lo};  // the slot's current pair
    }
    Bump(&HealCounts::writes);
    return SccRtPair{name, nlo};
  }
  const uint64_t v = kind == 0 ? w0 : w1, rec = kind == 0 ? w1 : w0;
  if ((slot & 7) != 0) UnitFault(kSlot, ret, "heal: slot misaligned");
  uint64_t a = v & ~kColourMask;
  uint64_t healed = a != 0 ? a | good : 0;
  uint64_t r_name;
  bool dead;
  if (rec != 0) {  // through a scope: R = rec, even when dead_at_start (the scope's record is R)
    if ((rec & (kColourMask | 0xFFFF000000000000ull)) != 0) UnitFault(kSlot, ret, "heal: bad record argument");
    const DomRecord* r = RecordOfName(rec);
    if (r == nullptr) UnitFault(kSlot, ret, "heal: bad record argument");
    r_name = rec;
    dead = DeadAtStart(r, start);
  } else {
    if (kind == 1) UnitFault(kSlot, ret, "heal: scoped heal without a record");
    if (handler) {  // a line handler: the binder's record, through this CPU's running slot (entry.asm)
      // The slot address and its record word are untrusted (line_x64.cc): the address is bounded by
      // the published base and count before any load through it, the word is checked as a record;
      // anything else, and a record dead_at_start, is the root's (never a return without a push).
      const uint64_t idx = readgsdword(offsetof(Cpu, index));
      const uint64_t sp =  // an index at or past kHealCpus (none, as Bump) has no slot: the root's
          idx < kHealCpus ? HealLoad64(&gLineCpu[idx * (kLineCpuStride / 8) + kLineCpuSlot / 8]) : 0;
      const uint64_t base = HealLoad64(&gLineSlotsBase), off = sp - base;
      const bool ok = sp != 0 && base != 0 && off % kLineSlotBytes == 0 &&
                      off / kLineSlotBytes < HealLoad64(&gLineSlotsCount);
      if (sp != 0 && !ok) Bump(&HealCounts::handler_badslot);
      const uint64_t bn = ok ? HealLoad64(reinterpret_cast<const uint64_t*>(sp + kLineSlotRec)) : 0;
      const DomRecord* br = bn != 0 ? RecordOfName(bn) : nullptr;
      const bool brdead = br != nullptr && DeadAtStart(br, start);
      if (br != nullptr && !brdead) {
        r_name = DomNameOf(br);
        Bump(&HealCounts::handler_rec);
      } else {
        if (brdead) Bump(&HealCounts::handler_dead);
        r_name = HealLoad64(&gHealRootName);
        if (RecordOfName(r_name) == nullptr) UnitFault(kSlot, ret, "heal: no root record");
        Bump(&HealCounts::handler_root);
      }
      dead = false;
    } else {
      const SccTcb* t;
      __asm__ volatile("movq %%fs:0, %0" : "=r"(t));  // read only (thread context)
      uint64_t home = HealLoad64(&t->home);
      uint64_t acting = HealLoad64(&t->acting);
      const DomRecord* h = RecordOfName(home);
      if (h == nullptr) UnitFault(kSlot, ret, "heal: the thread has no HOME");
      const DomRecord* ar = acting != 0 ? RecordOfName(acting) : h;
      if (ar == nullptr) UnitFault(kSlot, ret, "heal: the thread's ACTING is no record");
      if (!DeadAtStart(ar, start)) {
        r_name = DomNameOf(ar);
        dead = false;
      } else {  // ACTING dead_at_start: HOME; never a push under a dead record
        r_name = home;
        dead = DeadAtStart(h, start);
        if (dead) {
          Bump(&HealCounts::dead_no_write);
          return SccRtPair{healed, 0};
        }
      }
    }
  }
  if (a != 0) Push(a, r_name, set);
  if (dead) {  // the scoped case under a dead record: the field is not written. The push above is
    // kept: a scope names its record, which keeps the record's objects reachable to the marker even
    // when dead_at_start, unlike a dead pair name (whose target is never read) or ACTING (-> HOME).
    Bump(&HealCounts::dead_no_write);
    return kind == 0 ? SccRtPair{healed, 0} : SccRtPair{rec, healed};
  }
  const uint64_t expect = HealCas64(reinterpret_cast<uint64_t*>(slot), v, healed);
  if (expect != v) {
    Bump(&HealCounts::cas_lost);
    return kind == 0 ? SccRtPair{expect, 0} : SccRtPair{rec, expect};
  }
  Bump(&HealCounts::writes);
  return kind == 0 ? SccRtPair{healed, 0} : SccRtPair{rec, healed};
#endif  // KRAKEN_DOMAINS
}

// The leaf's C body, reached by SccKabiLeaf38's tail jump with the unit's return address in r9
// (the TCB's saved rsp is stale in a leaf): on the unit's stack, its return is the unit's. Never calls UnitReturnAddress.
// Quiescence (HealCycleBegin): the whole body, from the phase load to the result, runs with interrupts
// masked (one HealIrqSave, one HealIrqRestore before the one return; in a handler they are masked
// already). So a CPU that answers a round (in its handler, so with interrupts enabled where it was
// interrupted) is in no heal body, and no thread is preempted inside one: after End and a round no
// heal of the ended cycle runs, and Begin may rewrite the descriptor. A fault path ends the unit in
// UnitFault and never comes back here with interrupts masked.
extern "C" KRAKEN_SCC_ABI SccRtPair HealLeaf(uint64_t kind, uint64_t base, uint64_t disp, uint64_t w0,
                                             uint64_t w1, uint64_t ret) {
  const uint64_t flags = HealIrqSave();
  const SccRtPair r = HealBody(kind, base, disp, w0, w1, ret);
  HealIrqRestore(flags);
  return r;
}

extern "C" uint64_t HealLineEnv(uint64_t* closure) {
  const uint64_t fl = HealIrqSave();  // the caller's flags (masking again changes nothing when IF was 0)
  HealIrqRestore(fl);
  if ((fl & 0x200) != 0) PANIC("heal: line env heal with interrupts enabled");
  const uint64_t p = reinterpret_cast<uint64_t>(closure);
  const uint64_t base = HealLoad64(&gLineSlotsBase);
  const uint64_t off = p - kLineSlotClosure - base;  // wraps (and so fails the count) below base
  if (base == 0 || (p & 15) != 0 || off % kLineSlotBytes != 0 || off / kLineSlotBytes >= HealLoad64(&gLineSlotsCount) ||
      HealLoad64(reinterpret_cast<const uint64_t*>(p - kLineSlotClosure)) != kHealLineSlotMagic) {
    PANIC("heal: line env heal of a word that is no line slot's closure");
  }
  const uint64_t phase = HealLoad64(&gGcPhase);
  const uint64_t c = phase & kColourMask;
  if ((phase & kPhaseOpen) == 0 || c == 0) return kHealLineNoWrite;
  const HealPair cur = HealCas128(closure, 0, 0, 0, 0);  // one atomic read: writes {0, 0} only over {0, 0}
  const uint64_t code = cur.lo, env = cur.hi, a = env & ~kColourMask, vc = env & kColourMask;
  if (code == 0 || a == 0 || vc == 0 || vc == c) return kHealLineNoWrite;
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  HealMarkSet* const set = gPush == kHealPushCount ? nullptr : KRAKEN_HEAL_MARK_SET_NOW();
  if (gPush != kHealPushCount && set == nullptr) PANIC("heal: line env heal with no mark set for the phase colour");
  const uint64_t start = set != nullptr ? KRAKEN_HEAL_MARK_CSTART(set) : gStart;
  const uint64_t bn = HealLoad64(reinterpret_cast<const uint64_t*>(p - kLineSlotClosure + kLineSlotRec));
  const DomRecord* br = bn != 0 ? RecordOfName(bn) : nullptr;
  uint64_t r_name = br != nullptr && !DeadAtStart(br, start) ? DomNameOf(br) : HealLoad64(&gHealRootName);
  if (RecordOfName(r_name) == nullptr) PANIC("heal: line env heal with no root record");
#if !(defined(KRAKEN_LINE_HEAL_DRILL) && KRAKEN_LINE_HEAL_DRILL == 3)  // LINE_HEAL_DRILL=3: the push skipped (the mark check's negative control)
  Push(a, r_name, set);
#endif
#else
#if !(defined(KRAKEN_LINE_HEAL_DRILL) && KRAKEN_LINE_HEAL_DRILL == 3)
  Push(a, 0);
#endif
#endif
#if defined(KRAKEN_LINE_HEAL_DRILL) && KRAKEN_LINE_HEAL_DRILL == 1
  (void)HealCas128(closure, code, env, code, a | c);  // the drill: the walk's write, first
#endif
  const HealPair old = HealCas128(closure, code, env, code, a | c);
  return old.lo == code && old.hi == env ? kHealLineRecoloured : kHealLineLost;
}

// Slot 38's routine word: the return address into the unit, then the body on the unit's stack.
__asm__(".text\n.globl SccKabiLeaf38\nSccKabiLeaf38:\n  movq (%rsp), %r9\n  jmp HealLeaf\n");

bool HealCycleBegin(const HealCycleDesc& d) {
  // The open bit says a descriptor is published; after an End, the descriptor's words are
  // rewritten only once a round has been witnessed (heal_x64.h, HealRoundWitness).
  const uint64_t p = HealLoad64(&gGcPhase);
  if ((p & kPhaseOpen) != 0 || gHealEnds != gHealQuiet) PANIC("heal: cycle begun while open or with no round since the last end");
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  // Mark mode with DOMAINS: heal_mark_x64's descriptor only (the leaf has no other mark mode).
  if (d.push != kHealPushCount && !KRAKEN_HEAL_MARK_ADMIT(d)) {
    gHealBeginRefused = gHealBeginRefused + 1;
    return false;
  }
#endif
#if defined(KRAKEN_COLOURS) && KRAKEN_COLOURS
  // The phase word is never NO_CYCLE here (rule C0).
  // A descriptor the phase word cannot serve is refused, counted, and nothing is published (the
  // producer handles the false).
  if (d.good != (p & kColourMask)) {
    gHealBeginRefused = gHealBeginRefused + 1;
    return false;
  }
#if !(defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS)
  if (d.push != kHealPushCount && !KRAKEN_HEAL_MARK_ADMIT(d)) {  // mark: heal_mark_x64.h's own words only
    gHealBeginRefused = gHealBeginRefused + 1;
    return false;
  }
#endif
#else
  HealStore64(&gGcPhase, 0);
#endif
  gLo = d.lo;
  gHi = d.hi;
  gStart = d.start;
  gPush = d.push;
  for (uint64_t c = 0; c < kHealCpus; ++c) gCntCpu[c].c = HealCounts{};  // no body runs (the witness)
  gCntSpill = HealCounts{};
#if defined(KRAKEN_COLOURS) && KRAKEN_COLOURS
  HealOr64(&gGcPhase, kPhaseOpen);
#else
  HealStore64(&gGcPhase, (d.good & kColourMask) | kPhaseOpen);
#endif
  return true;
}

uint64_t HealBeginRefusals() { return gHealBeginRefused; }

#if defined(KRAKEN_LOS) && KRAKEN_LOS
bool HealLosSetup(uint64_t lbase, uint64_t lbytes, const uint8_t* state, const LosRecord* rec) {
  if (gLBase != 0 || lbase == 0 || lbytes == 0 || state == nullptr || rec == nullptr) return false;
  gLBytes = lbytes;
  gLState = state;
  gLRec = rec;
  gLBase = lbase;  // last: the words are set once gLBase is (the APs start after this)
  return true;
}
#endif

void HealCycleEnd() {
#if defined(KRAKEN_COLOURS) && KRAKEN_COLOURS
  HealAnd64(&gGcPhase, ~kPhaseOpen);
#else
  HealStore64(&gGcPhase, 0);
#endif
  gHealEnds = gHealEnds + 1;
}

void HealRoundWitness() { gHealQuiet = gHealEnds; }
#if defined(KRAKEN_HEAL_T20) && KRAKEN_HEAL_T20
uint64_t HealT20Mixed() { return HealLoad64(&gT20Mixed); }
#endif

namespace {
// Adds row r into c, each field by one MOV (HealLoad64).
__attribute__((always_inline)) inline void AddRow(HealCounts* c, const HealCounts& r) {
  c->calls += HealLoad64(&r.calls);
  c->pushes += HealLoad64(&r.pushes);
  c->dups += HealLoad64(&r.dups);
  c->outside += HealLoad64(&r.outside);
  c->overflow += HealLoad64(&r.overflow);
  c->writes += HealLoad64(&r.writes);
  c->cas_lost += HealLoad64(&r.cas_lost);
  c->dead_no_write += HealLoad64(&r.dead_no_write);
  c->handler_rec += HealLoad64(&r.handler_rec);
  c->handler_root += HealLoad64(&r.handler_root);
  c->handler_dead += HealLoad64(&r.handler_dead);
  c->handler_badslot += HealLoad64(&r.handler_badslot);
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  c->names += HealLoad64(&r.names);
  c->record_edges += HealLoad64(&r.record_edges);
#endif
}
}  // namespace

HealCounts HealCountsNow() {
  HealCounts c{};
  for (uint64_t k = 0; k < kHealCpus; ++k) AddRow(&c, gCntCpu[k].c);
  AddRow(&c, gCntSpill);
  return c;
}

HealCounts HealCountsCpu(uint64_t c) {
  HealCounts r{};
  if (c < kHealCpus) AddRow(&r, gCntCpu[c].c);
  return r;
}

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
const DomRecord* HealTestRecordOfName(uint64_t w) { return RecordOfName(w); }
bool HealTestDeadAtStart(const DomRecord* r, uint64_t start) { return DeadAtStart(r, start); }
#endif

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
// The root record's name, a line handler's fallback (heal_x64.h): written once by DomainInit
// (domain_x64.cc) before any unit runs, checked as a record at each use.
extern "C" uint64_t gHealRootName = 0;
#endif
