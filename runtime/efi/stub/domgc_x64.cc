/*
 * Kraken EFI stub, x86-64: the DOMAINS K7 marker core (domgc_x64.h).
 */
#include "domgc_x64.h"

#include "debug.h"
#include "devmem_x64.h"   // DevMemPoolRange
#include "stub.h"         // memset
#include "windows_x64.h"  // kColourMask
#include "x64.h"          // Load16
#include "x64_mmu.h"      // AllocatePages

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
bool InHeap(uint64_t v) { return v > gHeap->lo && v <= gHeap->hi; }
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
// concurrent charger (a concurrent worker, a mutator-buffer flush, a handler) would lose adds and push the
// record twice. The concurrent marker replaces this by a copy-then-zero at publication; until
// then `gInCharge` FAILs any re-entry, so the lazy reset cannot silently survive into the concurrent marker.
bool gInCharge = false;
void Charge(DomRecord* r, uint64_t bytes) {
  if (r == nullptr || bytes == 0) return;
  if (__atomic_exchange_n(&gInCharge, true, __ATOMIC_ACQ_REL)) {
    Fail("a second concurrent charger (the lazy reset is W = 1 only): record", DomNameOf(r));
    return;
  }
  uint64_t ce = __atomic_load_n(&r->cepoch, __ATOMIC_ACQUIRE);
  // The claim: one CAS, no retry; only its winner resets the charge and pushes the record.
  if (ce != gStart + 1 &&
      __atomic_compare_exchange_n(&r->cepoch, &ce, gStart + 1, false, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) {
    __atomic_store_n(&r->charge_cur, 0, __ATOMIC_RELEASE);
    __atomic_store_n(&r->touched_link, gTouchedHead, __ATOMIC_RELEASE);
    gTouchedHead = DomNameOf(r);
    ++gNTouched;
  }
  __atomic_fetch_add(&r->charge_cur, bytes, __ATOMIC_ACQ_REL);
  __atomic_store_n(&gInCharge, false, __ATOMIC_RELEASE);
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

Packet* NewPacket() {
  Packet* p = gFree;
  if (p != nullptr) {
    gFree = p->next;
  } else {
    if (gPages == kDomGcPacketCap) return nullptr;
    p = reinterpret_cast<Packet*>(AllocatePages(1));
    if (p == nullptr) return nullptr;
    ++gPages;
  }
  if (++gInUse > gSt.packets_max) gSt.packets_max = gInUse;
  return p;
}

// Marks b under record r: wins the mark bit, charges r its size, pushes it into a packet of r.
// `scoped`: the scoped exception (a scoped frame pair's target under a dead record).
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

// A name word's record: lives (uncharged edge); its slab page charged whole to its creator once.
// Then the record's parent lives too (a child keeps its parent alive),
// upward only (the parent's children list is no root), and not from a dead_at_start child
// (a dead child names no one). The walk is bounded by the tree's depth, and it stops at the first record
// already reached this cycle (the page header's reached bit; whoever set it walked on from there),
// so a cycle visits each record once in total.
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
    if (pg->charged_epoch != gStart + 1) {  // +1: 0 means never charged
      pg->charged_epoch = gStart + 1;
      ++gSt.pages_charged;
      Charge(DomRecordOfName(pg->creator), kDomPageBytes);
    }
    if (DomDeadAtStart(c, gStart)) break;
    uint64_t p = __atomic_load_n(&c->parent, __ATOMIC_ACQUIRE);
    c = p == 0 ? nullptr : DomRecordOfName(p);
  }
  return r;
}

// 4c: null the heap cell whose granule is g (target at [g], name at [g + 8]) if it still holds
// the pair just read.
void Release(uint64_t g, uint64_t name, uint64_t target) {
  uint64_t lo = target, hi = name, nlo = 0, nhi = 0;
  bool ok;
  __asm__ volatile("lock cmpxchg16b %1"
                   : "=@ccz"(ok), "+m"(*reinterpret_cast<volatile __int128*>(g)), "+a"(lo), "+d"(hi)
                   : "b"(nlo), "c"(nhi)
                   : "memory");
  if (ok) {
    ++gSt.released;
  } else {
    ++gSt.release_lost;  // a fresh store won: never overwritten
  }
}

// One pair (name at trace j of the object at b, or a root when b == 0), name tested before target.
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
  if (target != 0 && IsBase(target)) Mark(target, r, false);
#endif
  if (!dead) {
    ++gSt.pairs_live;
    if (target == 0) return;
    if (!IsBase(target)) {
      Fail("a live pair's target is not a recorded base: target", target);
      return;
    }
    Mark(target, r, false);
    return;
  }
  ++gSt.pairs_dead;
  if (b == 0) {  // a frame pair: SCOPED read only now
    if (scoped && target != 0) {
      if (!IsBase(target)) {
        Fail("a scoped dead pair's target is not a recorded base: target", target);
        return;
      }
      Mark(target, r, true);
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
    if (DomInRecordSpace(a)) {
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
  if (DomInRecordSpace(a)) {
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
  gHeap = heap;
  gRelease = release;
  memset(&gSt, 0, sizeof(gSt));
  uint64_t words = (heap->hi - heap->lo) / 8 / 64 + 1;
  memset(heap->marks, 0, words * 8);
  gNTouched = 0;
  gTouchedHead = 0;
  gCountRec = nullptr;
  gCount = 0;
  DomCycleBegin();
  gStart = DomCycleStarts();
  gSt.start = gStart;
}

void DomGcAddRoot(const DomGcRoot& r) {
  ++gSt.roots;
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
      NameEdge(DomNameOf(t->home));  // record liveness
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

DomGcStats DomGcEnd() {
  Flush();
  gSt.touched = gNTouched;
  DomCycleEnd();
  return gSt;
}

uint64_t DomGcCharge(const DomRecord* r, uint64_t start) {
  if (__atomic_load_n(&r->cepoch, __ATOMIC_ACQUIRE) != start + 1) return 0;
  return __atomic_load_n(&r->charge_cur, __ATOMIC_ACQUIRE);
}

uint64_t DomGcTouched(DomRecord** out, uint64_t cap) {
  uint64_t n = 0;
  for (uint64_t w = gTouchedHead; w != 0 && n < cap && n < gNTouched;) {
    DomRecord* r = reinterpret_cast<DomRecord*>(w);
    out[n++] = r;
    w = __atomic_load_n(&r->touched_link, __ATOMIC_ACQUIRE);
  }
  return n;
}
