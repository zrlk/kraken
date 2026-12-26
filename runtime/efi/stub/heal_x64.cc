// Kraken EFI stub, x86-64: slot 38's heal leaf (heal_x64.h), with DOMAINS or COLOURS.

#include "heal_x64.h"

#include <stddef.h>  // offsetof

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
#include "domain_x64.h"
#include "frame_alloc_x64.h"  // kFrameBytes
#endif
#if defined(KRAKEN_HEAL_NEG_PROTO)
#include "heap_x64.h"  // HEAL_NEG=writes_proto: HeapSBase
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
uint64_t gLo, gHi, gStart, gCap, gPush;
#if defined(KRAKEN_HEAL_T20) && KRAKEN_HEAL_T20
uint64_t gT20Mixed;  // t20: bodies that saw the lower bound change under them
#endif
uint64_t gHealBeginRefused;  // HealCycleBegin's refusals (the producer's word)
uint64_t gHealEnds, gHealQuiet;  // HealCycleEnd's count; the count HealRoundWitness last recorded (the producer's words)
const uint64_t* gBases;
uint64_t* gMarks;
uint64_t* gGrey;
HealLogEntry* gLogs[kHealCpus];
uint64_t gLogN[kHealCpus];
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

// lock bts on bit k of the bitmap m: the bit's old value.
__attribute__((always_inline)) inline bool TestAndSet(uint64_t* m, uint64_t k) { return HealBts64(m, k) != 0; }

// The push of a under the record name word rec. Count mode (always without DOMAINS): the count.
// Mark mode: the mark bit, then this CPU's log under pushfq; cli, or the grey bitmap.
__attribute__((always_inline)) inline void Push(uint64_t a, uint64_t rec) {
  if ((a & 7) != 0 || !(a > gLo && a <= gHi)) {  // a base is 8-aligned: a misaligned word is no base
    Bump(&HealCounts::outside);
    return;
  }
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  if (gPush == kHealPushCount) {
    Bump(&HealCounts::pushes);  // an upper bound on objects: no bases test
    return;
  }
#else
  (void)rec;
  KRAKEN_HEAL_MARK_PUSH(a, gPush, &HealCounts::pushes);  // mark mode without DOMAINS: GC_MARKER_TEST=2 only (heal_mark_x64.h)
#endif
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  uint64_t k = (a - gLo) / 8;
  if ((gBases[k / 64] >> (k % 64) & 1) == 0) {
    Bump(&HealCounts::outside);
    return;
  }
  if (TestAndSet(gMarks, k)) {
    Bump(&HealCounts::dups);
    return;
  }
  // HealLeaf's body runs with interrupts masked: no migration between this read and the append.
  // The dense CPU index (Cpu::index, below kMaxCpus = kHealCpus: the MADT walk takes no more CPUs),
  // one gs load and no call; an index out of range would find no log (the grey bit), never another's.
  const uint64_t c = readgsdword(offsetof(Cpu, index));
  HealLogEntry* log = c < kHealCpus ? gLogs[c] : nullptr;
  uint64_t i = c < kHealCpus ? gLogN[c] : 0;
  bool logged = log != nullptr && i < gCap;
  if (logged) {
    log[i].a = a;
    log[i].rec = rec;
    gLogN[c] = i + 1;
  }
  if (logged) {
    Bump(&HealCounts::pushes);
  } else {
    TestAndSet(gGrey, k);
    Bump(&HealCounts::overflow);
  }
#endif  // KRAKEN_DOMAINS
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
  if (slot < gLo || slot > gHi || gHi - slot < width) UnitFault(kSlot, ret, "heal: slot outside the heap");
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
  const uint64_t start = gStart;
  if (kind == 2) {
    const uint64_t name = w0, tgt = w1;
    if ((slot & 15) != 0) UnitFault(kSlot, ret, "heal: pair misaligned");
    if (name == 0) return SccRtPair{name, tgt};  // the null dptr
    if ((name & (kColourMask | 0xFFFF000000000000ull)) != 0) UnitFault(kSlot, ret, "heal: bad record argument");
    const DomRecord* r = RecordOfName(name);
    if (r == nullptr) UnitFault(kSlot, ret, "heal: bad record argument");
    uint64_t a = tgt & ~kColourMask;
#if defined(KRAKEN_HEAL_NEG) && KRAKEN_HEAL_NEG == 1
    Push(a, name);  // HEAL_NEG=pair_push_before_dead_test: the push before the dead test
#endif
    if (DeadAtStart(r, start)) {  // the dead test before anything of tgt
      Bump(&HealCounts::dead_no_write);
      return SccRtPair{name, tgt};
    }
#if !defined(KRAKEN_HEAL_NEG) || KRAKEN_HEAL_NEG != 1
    Push(a, name);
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
    if (handler) UnitFault(kSlot, ret, "heal: rec=0 in handler");  // scc refuses it there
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
  if (a != 0) Push(a, r_name);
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

// Slot 38's routine word: the return address into the unit, then the body on the unit's stack.
__asm__(".text\n.globl SccKabiLeaf38\nSccKabiLeaf38:\n  movq (%rsp), %r9\n  jmp HealLeaf\n");

bool HealCycleBegin(const HealCycleDesc& d) {
  // The open bit says a descriptor is published; after an End, the descriptor's words are
  // rewritten only once a round has been witnessed (heal_x64.h, HealRoundWitness).
  const uint64_t p = HealLoad64(&gGcPhase);
  if ((p & kPhaseOpen) != 0 || gHealEnds != gHealQuiet) PANIC("heal: cycle begun while open or with no round since the last end");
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
  gBases = d.bases;
  gMarks = d.marks;
  gGrey = d.grey;
  gStart = d.start;
  gPush = d.push;
  gCap = d.cap < kHealLogEntries ? d.cap : kHealLogEntries;
  for (uint64_t c = 0; c < kHealCpus; ++c) {
    gLogs[c] = d.logs != nullptr ? d.logs[c] : nullptr;  // count mode may give no logs (heal_x64.h)
    gLogN[c] = 0;
  }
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

uint64_t HealLogCount(uint64_t c) { return c < kHealCpus ? gLogN[c] : 0; }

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
