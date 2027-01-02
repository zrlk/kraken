/*
 * Kraken EFI stub, x86-64: the DOMAINS K7 marker core (domgc_x64.h).
 */
#include "domgc_x64.h"

#include "debug.h"
#include "devmem_x64.h"   // DevMemPoolRange
#include "ord_x64.h"  // Cas128
#include "stub.h"         // memset
#include "windows_x64.h"  // kColourMask
#include "x64.h"          // Load16
#include "page_alloc_x64.h"  // PageAllocForUnit

// The self-test's probe (domgc_x64.h): called with a pair's cell between
// Scan's classifying read of the name and its 16-byte load of the pair.
void (*gDomGcPairProbe)(uint64_t cell) = nullptr;

namespace {

// The scc object header (Scc/LAYOUT.md section 2; gcmark_x64.cc): tag 111 in bits 2:0, n (scalar
// words per element) at 8, m (trace words per element) at 22, len at 36. Trace word j lies at
// base - 16 - 8j, scalar i at base + 8i; the header at base - 8.
constexpr unsigned kHdrNShift = 8, kHdrMShift = 22, kHdrLenShift = 36;
constexpr uint64_t kField14 = (uint64_t{1} << 14) - 1, kField28 = (uint64_t{1} << 28) - 1;
bool IsHeader(uint64_t w) { return (w & 7) == 7 && w >= (uint64_t{1} << kHdrNShift); }

constexpr uint64_t kPktEntries = 509;
struct Packet {
  DomRecord* rec;
  Packet* next;
  uint64_t n;
  uint64_t e[kPktEntries];
};
static_assert(sizeof(Packet) == 4096, "one packet per page");

DomGcHeap* gHeap = nullptr;
bool gRelease = true;
uint64_t gStart = 0;
DomGcStats gSt;
Packet* gTop = nullptr;    // the worker's stack of packets
Packet* gFree = nullptr;   // the pool
uint64_t gPages = 0, gInUse = 0;
uint64_t gTouchedHead = 0;  // the worker's touched list: a name word, linked through touched_link
uint64_t gNTouched = 0;
DomRecord* gCountRec = nullptr;  // the worker's (record, count)
uint64_t gCount = 0;
bool gPhase2 = false;  // the second phase (victim and stack-charge roots) has begun
DomRecord* gVictimOnly[kDomGcVictimOnlyCap];
#if defined(KRAKEN_K7B) && KRAKEN_K7B
uint64_t gOwner = 0;  // 1: a cycle runs (DomGcTryBegin)
uint64_t gBusy = 0;   // tries refused
#endif

void Fail(const char* what, uint64_t v) {
  ++gSt.errors;
  if (gSt.errors <= 6) {
    DisplayString("domgc: FAIL ");
    DisplayString(what);
    DisplayString(" ");
    DisplayHex(v, 16);
    DisplayString("\n");
  }
}

uint64_t Bit(uint64_t base) { return (base - gHeap->lo) / 8; }
bool InHeap(uint64_t v) { KRAKEN_IRM_CHECK(v); return v > gHeap->lo && v <= gHeap->hi; }
bool IsBase(uint64_t v) {
  if ((v & 7) != 0 || !InHeap(v)) return false;
  uint64_t b = Bit(v);
  return (gHeap->bases[b / 64] >> (b % 64) & 1) != 0;
}
bool InDevMem(uint64_t v) {
  uint64_t lo, hi;
  DevMemPoolRange(&lo, &hi);
  return v >= lo && v < hi;
}

// The object at base b: its size in bytes (16-rounded, as scc allocates) and its trace count; false
// if its header is not one or it leaves the heap.
bool Shape(uint64_t b, uint64_t* bytes, uint64_t* trace) {
  uint64_t h = reinterpret_cast<const uint64_t*>(b)[-1];
  if (!IsHeader(h)) return false;
  uint64_t n = (h >> kHdrNShift) & kField14, m = (h >> kHdrMShift) & kField14;
  uint64_t len = (h >> kHdrLenShift) & kField28;
  uint64_t lo = b - 8 - 8 * len * m, hi = b + 8 * len * n;
  if (lo < gHeap->lo || hi > gHeap->hi) return false;
  *trace = len * m;
  *bytes = (hi - lo + 15) & ~uint64_t{15};
  return true;
}

// The lazy reset: cepoch holds the cycle that last claimed the record for the touched list, + 1.
// W = 1 ONLY: the CAS, the zeroing and the add are three steps, so a second
// concurrent charger (a parallel worker, a mutator-buffer flush, a handler) would lose adds and push the
// record twice. The concurrent marker replaces this by K8's copy-then-zero at publication; until
// then `gInCharge` FAILs any re-entry, so the lazy reset cannot silently survive into a parallel marker.
uint8_t gInCharge = 0;
void Charge(DomRecord* r, uint64_t bytes) {
  if (r == nullptr || bytes == 0) return;
  if (Xchg8(&gInCharge, 1)) {
    Fail("a second concurrent charger (the lazy reset is W = 1 only): record", DomNameOf(r));
    return;
  }
  uint64_t ce = OrdLoad64(&r->cepoch);
  // The claim: one CAS, no retry; only its winner resets the charge and pushes the record.
  if (ce != gStart + 1 &&
      Cas64(&r->cepoch, ce, gStart + 1) == ce) {
    OrdStore64(&r->charge_cur, 0);
    OrdStore64(&r->touched_link, gTouchedHead);
    gTouchedHead = DomNameOf(r);
    ++gNTouched;
  }
  Xadd64(&r->charge_cur, bytes);
  Xchg8(&gInCharge, 0);
}
void Flush() {
  Charge(gCountRec, gCount);
  gCountRec = nullptr;
  gCount = 0;
}
void Count(DomRecord* r, uint64_t bytes) {
  if (r != gCountRec) {
    Flush();
    gCountRec = r;
  }
  gCount += bytes;
}

// A fresh packet's page: from the page allocator (unit room), 0 when it refuses. DOMGC_BUMP_NEG=refuse (build.sh,
// test only): every take refused.
#if defined(KRAKEN_DOMGC_BUMP_NEG) && KRAKEN_DOMGC_BUMP_NEG
#define KRAKEN_DOMGC_PACKET_PAGE() uint64_t{0}
#else
#define KRAKEN_DOMGC_PACKET_PAGE() PageAllocForUnit()
#endif
Packet* NewPacket() {
  Packet* p = gFree;
  if (p != nullptr) {
    gFree = p->next;
  } else {
    if (gPages == kDomGcPacketCap) return nullptr;
    p = reinterpret_cast<Packet*>(KRAKEN_DOMGC_PACKET_PAGE());  // 0 when the unit room refuses: the cap's refusal below
    if (p == nullptr) return nullptr;
    ++gPages;
  }
  if (++gInUse > gSt.packets_max) gSt.packets_max = gInUse;
  return p;
}

// Marks b under record r: wins the mark bit, charges r its size, pushes it into a packet of r.
// `scoped`: the exception (a scoped frame pair's target under a dead record).
void Mark(uint64_t b, DomRecord* r, bool scoped) {
  uint64_t k = Bit(b);
  uint64_t* w = &gHeap->marks[k / 64];
  if ((*w >> (k % 64) & 1) != 0) {
    if (gHeap->owner != nullptr && gHeap->owner[k] != r) ++gSt.collisions;
    return;
  }
  uint64_t bytes, trace;
  if (!Shape(b, &bytes, &trace)) {
    Fail("the word at base - 8 is not a header (or the object leaves the heap): base", b);
    return;
  }
  *w |= uint64_t{1} << (k % 64);
  if (gHeap->owner != nullptr) gHeap->owner[k] = r;
  ++gSt.objects;
  gSt.bytes += bytes;
  Count(r, bytes);
  if (gTop == nullptr || gTop->rec != r || gTop->n == kPktEntries) {
    if (r != nullptr && DomDeadAtStart(r, gStart) && !scoped) ++gSt.s6;
    Packet* p = NewPacket();
    if (p == nullptr) {
      Fail("mark stack: the packet pool is at its cap (fail closed); base", b);
      return;
    }
    p->rec = r;
    p->n = 0;
    p->next = gTop;
    gTop = p;
  }
  gTop->e[gTop->n++] = b;
}

// The second phase reached c first: c is held only by record-only roots (bounded list).
void ListVictimOnly(DomRecord* c) {
  if (gSt.victim_only == kDomGcVictimOnlyCap) {
    Fail("more records held only by victims than the list holds: record", DomNameOf(c));
    return;
  }
  gVictimOnly[gSt.victim_only++] = c;
}

// A name word's record: lives (uncharged edge); its slab page charged whole to its creator once.
// Then the record's parent lives too (a child keeps its parent alive),
// upward only (the parent's children list is no root), and not from a dead_at_start child
// (a dead child names no one). The walk is bounded by the tree's depth, and it stops at the first record
// already reached this cycle (the page header's reached bit; whoever set it walked on from there),
// so a cycle visits each record once in total.
// In the second phase, a record reached for the first time this cycle (the named record or a
// parent on its walk) is held only by record-only roots: it is listed (DomGcVictimOnly).
DomRecord* NameEdge(uint64_t name) {
  DomRecord* r = DomRecordOfName(name);
  if (r == nullptr) return nullptr;
  for (DomRecord* c = r; c != nullptr;) {
    DomSlabPage* pg = reinterpret_cast<DomSlabPage*>(DomNameOf(c) & ~(kDomPageBytes - 1));
    if (pg->reached_ep != gStart + 1) {  // +1: 0 means never reached
      pg->reached = 0;
      pg->reached_ep = gStart + 1;
    }
    uint64_t bit = uint64_t{1} << ((DomNameOf(c) & (kDomPageBytes - 1)) - kDomPageHeaderBytes) / kDomRecordBytes;
    if ((pg->reached & bit) != 0) break;  // reached this cycle: its ancestors were too
    pg->reached |= bit;  // a plain OR at W = 1
    ++gSt.record_edges;
#if !defined(KRAKEN_K7_NEG) || KRAKEN_K7_NEG != 4  // K7_NEG=victims_in_phase1: never listed
    if (gPhase2) ListVictimOnly(c);
#endif
    if (pg->charged_epoch != gStart + 1) {  // +1: 0 means never charged
      pg->charged_epoch = gStart + 1;
      ++gSt.pages_charged;
      Charge(DomRecordOfName(pg->creator), kDomPageBytes);
    }
    if (DomDeadAtStart(c, gStart)) break;
    uint64_t p = OrdLoad64(&c->parent);
    c = p == 0 ? nullptr : DomRecordOfName(p);
  }
  return r;
}

// 4c: null the heap cell whose granule is g (target at [g], name at [g + 8]) if it still holds
// the pair just read.
void Release(uint64_t g, uint64_t name, uint64_t target) {
  const Cas128Old was = Cas128(reinterpret_cast<void*>(g), target, name, 0, 0);
  bool ok = was.lo == target && was.hi == name;
  if (ok) {
    ++gSt.released;
  } else {
    ++gSt.release_lost;  // a fresh store won: never overwritten
  }
}

// One pair (name at trace j of the object at b, or a root when b == 0), under the barrier's order.
// `raw`: the name word as read (colour bits included): the release CAS expects exactly it.
void Pair(uint64_t b, uint64_t j, uint64_t name, uint64_t raw, uint64_t target, bool scoped) {
  DomRecord* r = NameEdge(name);
  if (r == nullptr) {
    Fail("a record-space word that is no record's name: word", name);
    return;
  }
  bool dead = DomDeadAtStart(r, gStart);  // tested BEFORE any read of the target
#if defined(KRAKEN_FR_NEG) && KRAKEN_FR_NEG
  // FR_NEG=heal_before_dead_test: the target is followed (its header read) before the test.
  if (target != 0 && IsBase(KRAKEN_IRM(target))) Mark(KRAKEN_IRM(target), r, false);
#endif
  if (!dead) {
    ++gSt.pairs_live;
    if (target == 0) return;
    if (!IsBase(KRAKEN_IRM(target))) {
      Fail("a live pair's target is not a recorded base: target", target);
      return;
    }
    Mark(KRAKEN_IRM(target), r, false);
    return;
  }
  ++gSt.pairs_dead;
  if (b == 0) {  // a frame pair: SCOPED read only now
    if (scoped && target != 0) {
      if (!IsBase(KRAKEN_IRM(target))) {
        Fail("a scoped dead pair's target is not a recorded base: target", target);
        return;
      }
      Mark(KRAKEN_IRM(target), r, true);
    }
    return;
  }
  // a heap cell: never followed; record release nulls it (heap cells only)
  uint64_t g = b - 16 - 8 * (j + 1);
  if ((g & 15) != 0) {
    Fail("a dead pair whose cell is not 16-byte aligned: object", b);
    return;
  }
  if (gRelease) Release(g, raw, target);
}

void Scan(uint64_t b, DomRecord* r) {
  uint64_t bytes, trace;
  if (!Shape(b, &bytes, &trace)) {
    Fail("scan: not an object: base", b);
    return;
  }
  for (uint64_t j = 0; j < trace; ++j) {
    uint64_t t = reinterpret_cast<const uint64_t*>(b - 16)[-static_cast<int64_t>(j)];
    if (t == 0) continue;
    uint64_t a = t & ~kColourMask;
    KRAKEN_DOMGC_HANDLE(t, continue) if (DomInRecordSpace(a)) {
      if (j + 1 == trace) {
        Fail("a pair's name is the object's last trace word: object", b);
        continue;
      }
      uint64_t tg, tn, g = b - 16 - 8 * (j + 1);  // the pair's cell: target at g, name at g + 8
      if ((g & 15) != 0) { Fail("a dead pair whose cell is not 16-byte aligned: object", b); ++j; continue; }
      if (gDomGcPairProbe != nullptr) gDomGcPairProbe(g);  // the self-test's writer between the two reads
      Load16(g, &tg, &tn);  // the pair in one 16-byte load (movdqa), never as two 8-byte loads
#if !(defined(KRAKEN_PAIR_NEG) && KRAKEN_PAIR_NEG)  // PAIR_NEG=name_unchecked: the refusal left out
      if (tn != t) { Fail("a pair's name changed under the marker: object", b); ++j; continue; }
#endif
      Pair(b, j, a, tn, tg, false);
      ++j;  // the target word is the pair's
      continue;
    }
    if (!IsBase(a) && InDevMem(a)) {  // colour masked first
      ++gSt.devmem;
      continue;
    }
    if (!IsBase(a)) {
      Fail("a trace word that is neither 0, a record name, device memory nor a base: object", b);
      continue;
    }
    Mark(a, r, false);
  }
}

// An ordinary root word under record r.
void RootWord(uint64_t w, DomRecord* r) {
  if (w == 0) return;
  uint64_t a = w & ~kColourMask;
  KRAKEN_DOMGC_HANDLE(w, return) if (DomInRecordSpace(a)) {
    Fail("a root word in record space outside a frame pair: word", w);
    return;
  }
  if (!IsBase(a)) {  // colour masked first
    if (InDevMem(a)) {
      ++gSt.devmem;
      return;
    }
    Fail("a root word that is not a recorded base: word", w);
    return;
  }
  Mark(a, r, false);
}

// The TCB slot and stack class of t, charged once per cycle (not if spawned this cycle).
void ChargeSlot(DomGcThread* t, DomRecord* to) {
  if (t->slot_epoch == gStart + 1 || t->spawned_epoch == gStart + 1) return;
  t->slot_epoch = gStart + 1;
  ++gSt.slots_charged;
  Charge(to, t->slot_bytes + t->stack_bytes);
}

}  // namespace

void DomGcBegin(DomGcHeap* heap, bool release) {
#if defined(KRAKEN_K7B) && KRAKEN_K7B
  if (OrdLoad64(&gOwner) != 1) PANIC("domgc: a cycle begun without the owner word (DomGcTryBegin)");
#endif
  gHeap = heap;
  gRelease = release;
  memset(&gSt, 0, sizeof(gSt));
  uint64_t words = (heap->hi - heap->lo) / 8 / 64 + 1;
  memset(heap->marks, 0, words * 8);
  gNTouched = 0;
  gTouchedHead = 0;
  gCountRec = nullptr;
  gCount = 0;
  gPhase2 = false;
  gStart = DomCycleBeginRead();  // DomCycleBegin, then the count: one LOCK XADD (dom_ord_x64.asm)
  gSt.start = gStart;
}

void DomGcAddRoot(const DomGcRoot& r) {
  ++gSt.roots;
  // The phase contract: record-only roots only in the second phase, every other root before it
  // (a later ordinary root could reach a record the second phase already listed). A root on the
  // wrong side is a FAIL and is not taken.
  const bool record_only = r.kind == kDomGcVictim || r.kind == kDomGcStackCharge;
#if !defined(KRAKEN_K7_NEG) || KRAKEN_K7_NEG != 5  // K7_NEG=early_record_only: taken in the first phase
  if (record_only && !gPhase2) {
    Fail("a victim or stack-charge root before the second phase: kind", r.kind);
    return;
  }
#endif
#if !defined(KRAKEN_K7_NEG) || KRAKEN_K7_NEG != 6  // K7_NEG=late_ordinary: taken in the second phase
  if (!record_only && gPhase2) {
    Fail("an ordinary root in the second phase: kind", r.kind);
    return;
  }
#endif
  switch (r.kind) {
    case kDomGcThread: {
      DomGcThread* t = r.thread;
      if (DomDeadAtStart(t->home, gStart)) {  // tests HOME, never ACTING
        ++gSt.roots_skipped;
        return;
      }
      DomRecord* to = (t->acting != nullptr && !DomDeadAtStart(t->acting, gStart)) ? t->acting : t->home;
      // a live thread keeps its HOME (and ACTING) record alive; K7_NEG=1,
      // the negative control, drops the HOME edge
#if !defined(KRAKEN_K7_NEG) || KRAKEN_K7_NEG != 1
      NameEdge(DomNameOf(t->home));
#endif
      if (t->acting != nullptr && t->acting != t->home) NameEdge(DomNameOf(t->acting));
      ChargeSlot(t, t->home);
      for (uint64_t i = 0; i < t->n_words; ++i) RootWord(t->words[i], to);
      return;
    }
    case kDomGcThreadId: {
      DomGcThread* t = r.thread;
      if (DomDeadAtStart(t->home, gStart)) {  // E2: the committed slot to the holder, no stack
        if (t->slot_epoch != gStart + 1) {
          t->slot_epoch = gStart + 1;
          ++gSt.slots_to_holder;
          Charge(r.holder, t->slot_bytes);
        }
        return;
      }
#if !defined(KRAKEN_K7_NEG) || KRAKEN_K7_NEG != 1
      NameEdge(DomNameOf(t->home));  // the HOME record lives
#endif
      ChargeSlot(t, t->home);
      return;
    }
    case kDomGcLineEnv:
    case kDomGcSpawnEnv:
    case kDomGcFinalizer:
      if (r.rec == nullptr || DomDeadAtStart(r.rec, gStart)) {
        ++gSt.roots_skipped;
        return;
      }
      NameEdge(DomNameOf(r.rec));  // a kernel root's record lives
      RootWord(r.word, r.rec);
      return;
    case kDomGcLineOwner:  // r4, STRONG: the bound line's owner record lives
      if (r.rec == nullptr) {
        Fail("a line-owner root with no record: word", r.word);
        return;
      }
      NameEdge(DomNameOf(r.rec));
      return;
    case kDomGcStatic:
      RootWord(r.word, DomRoot());
      return;
    case kDomGcLent:
    case kDomGcHandle: {
      DomRecord* rec = r.kind == kDomGcHandle ? DomRecordOfHandle(r.word) : DomRecordOfName(r.word);
      if (rec == nullptr) {
        Fail("a handle or lent-record root that names no record: word", r.word);
        return;
      }
      NameEdge(DomNameOf(rec));
      return;
    }
    case kDomGcFramePair:
      Pair(0, 0, r.name & ~kColourMask, r.name, r.target, r.scoped != 0);
      return;
    case kDomGcVictim:
    case kDomGcStackCharge: {  // record-only: the name edge, nothing traced, nothing charged
      if (r.kind == kDomGcVictim) {
        ++gSt.victim_roots;
      } else {
        ++gSt.charge_roots;
      }
      if (r.word == 0) return;  // a cleared charge word
      DomRecord* rec = DomRecordOfName(r.word);
      if (rec == nullptr) {
        Fail("a victim or stack-charge root that names no record: word", r.word);
        return;
      }
#if defined(KRAKEN_K7_NEG) && KRAKEN_K7_NEG == 3
      // K7_NEG=victim_words: a victim's stack words traced under its record
      if (r.kind == kDomGcVictim && r.thread != nullptr)
        for (uint64_t i = 0; i < r.thread->n_words; ++i) RootWord(r.thread->words[i], rec);
#endif
#if !defined(KRAKEN_K7_NEG) || KRAKEN_K7_NEG != 2  // K7_NEG=no_victim_edge: the edge left out
      NameEdge(DomNameOf(rec));  // in the second phase: lists what it reaches first
#endif
      return;
    }
  }
  Fail("an unknown root kind", r.kind);
}

void DomGcDrain() {
  while (gTop != nullptr) {
    Packet* p = gTop;
    if (p->n == 0) {
      gTop = p->next;
      p->next = gFree;
      gFree = p;
      --gInUse;
      continue;
    }
    uint64_t b = p->e[--p->n];
    Scan(b, p->rec);
  }
}

void DomGcPhase2() {
  DomGcDrain();
  gPhase2 = true;
}

uint64_t DomGcVictimOnly(DomRecord** out, uint64_t cap) {
  uint64_t n = 0;
  for (; n < cap && n < gSt.victim_only; ++n) out[n] = gVictimOnly[n];
  return n;
}

DomGcStats DomGcEnd() {
  Flush();
  gSt.touched = gNTouched;
  DomCycleEnd();
#if defined(KRAKEN_K7B) && KRAKEN_K7B
  OrdStore64(&gOwner, 0);  // after the cycle-end count
#endif
  return gSt;
}

uint64_t DomGcCharge(const DomRecord* r, uint64_t start) {
  if (OrdLoad64(&r->cepoch) != start + 1) return 0;
  return OrdLoad64(&r->charge_cur);
}

uint64_t DomGcTouched(DomRecord** out, uint64_t cap) {
  uint64_t n = 0;
  for (uint64_t w = gTouchedHead; w != 0 && n < cap && n < gNTouched;) {
    DomRecord* r = reinterpret_cast<DomRecord*>(w);
    out[n++] = r;
    w = OrdLoad64(&r->touched_link);
  }
  return n;
}

#if defined(KRAKEN_K7B) && KRAKEN_K7B
bool DomGcTryBegin(DomGcHeap* heap, bool release) {
#if KRAKEN_K7B == 10  // K7B=nested: no owner test, so a nested try runs (the self-test must FAIL)
  OrdStore64(&gOwner, 1);
#else
  if (Cas64(&gOwner, 0, 1) != 0) {
    Xadd64(&gBusy, 1);
    return false;
  }
#endif
  DomGcBegin(heap, release);
  return true;
}
uint64_t DomGcBusy() { return OrdLoad64(&gBusy); }
#endif
