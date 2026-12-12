// Kraken EFI stub, x86-64: memory domains (domain_x64.h).

#include "domain_x64.h"

#include "debug.h"
#include "runtime_x64.h"    // SccTcb (TCB v2: acting, home)
#include "thread_x64.h"     // the HOME/ACTING hooks
#include "frame_alloc_x64.h"  // FrameAlloc, FrameFreeChecked, kFrameBytes
#include "stub.h"             // memset
#include "windows_x64.h"      // kColourMask

namespace {

uint64_t gDomFrames[kDomMaxFrames];                     // frame bases, [0, gDomFrameCount)
uint32_t gDomFrameCount = 0;                            // published by CAS (release)
uint64_t gDomPageMap[kDomMaxFrames][kDomPagesPerFrame / 64];  // bit: page handed out
DomRecord* gDomRoot = nullptr;
constexpr uint64_t kAllSlots = (uint64_t{1} << kDomSlots) - 1;

DomSlabPage* PageOf(uint64_t a) { return reinterpret_cast<DomSlabPage*>(a & ~(kDomPageBytes - 1)); }

uint32_t DomFrameCount() { return __atomic_load_n(&gDomFrameCount, __ATOMIC_ACQUIRE); }

// Adds a frame to the record space; false if the list is full or no frame
// is free. A CPU that loses the publication race gives its frame back.
bool AddFrame() {
  for (;;) {
    uint32_t n = DomFrameCount();
    if (n >= kDomMaxFrames) return false;
    uint64_t f = FrameAlloc();
    if (f == 0) return false;
    // The slot gDomFrames[n] is written before the count passes it; a
    // racing CPU writing the same slot loses the CAS below and frees.
    uint64_t expect = 0;
    if (!__atomic_compare_exchange_n(&gDomFrames[n], &expect, f, false, __ATOMIC_ACQ_REL,
                                     __ATOMIC_ACQUIRE)) {
      if (!FrameFreeChecked(f)) PANIC("domains: a frame taken for the record space would not go back");
      continue;
    }
    uint32_t want = n;
    if (!__atomic_compare_exchange_n(&gDomFrameCount, &want, n + 1, false, __ATOMIC_RELEASE,
                                     __ATOMIC_ACQUIRE))
      PANIC("domains: frame count moved under a claimed slot");
    return true;
  }
}

// Claims a fresh page in some frame and sets it up for `creator` (a name
// word; 0 = the page's own slot 0, the root's case) with slot 0 taken;
// returns slot 0's record, or nullptr when the record space is full.
DomRecord* NewPage(uint64_t creator) {
  for (;;) {
    uint32_t n = DomFrameCount();
    for (uint32_t i = 0; i < n; ++i) {
      for (uint64_t w = 0; w < kDomPagesPerFrame / 64; ++w) {
        uint64_t m = __atomic_load_n(&gDomPageMap[i][w], __ATOMIC_RELAXED);
        while (m != ~uint64_t{0}) {
          uint64_t b = static_cast<uint64_t>(__builtin_ctzll(~m));
          uint64_t old = __atomic_fetch_or(&gDomPageMap[i][w], uint64_t{1} << b, __ATOMIC_ACQ_REL);
          if ((old >> b & 1) == 0) {
            uint64_t page = gDomFrames[i] + (w * 64 + b) * kDomPageBytes;
            memset(reinterpret_cast<void*>(page), 0, kDomPageBytes);  // frames are not zeroed
            auto* h = reinterpret_cast<DomSlabPage*>(page);
            h->magic = kDomPageMagic;
            h->slots = 1;  // slot 0 is ours
            auto* r = reinterpret_cast<DomRecord*>(page + kDomPageHeaderBytes);
            r->hdr = kDomAlive;
            // Last: the creator word makes the page visible to the scans.
            __atomic_store_n(&h->creator, creator != 0 ? creator : DomNameOf(r), __ATOMIC_RELEASE);
            return r;
          }
          m = old | (uint64_t{1} << b);
        }
      }
    }
    if (!AddFrame()) return nullptr;
  }
}

// Rule 4 after the bit-3 test: the record at address a (niche bits and
// colour already cleared), or nullptr.
// x / 96 for x < 4096 - 64 without a hardware divide:
// x / 96 = (x >> 5) / 3, and y / 3 = (y * 171) >> 9 for y < 128.
constexpr uint64_t DomSlotDiv(uint64_t x) { return ((x >> 5) * 171) >> 9; }
constexpr bool DomSlotDivExact() {
  for (uint64_t x = 0; x < kDomPageBytes - kDomPageHeaderBytes; ++x)
    if (DomSlotDiv(x) != x / kDomRecordBytes) return false;
  return true;
}
static_assert(kDomRecordBytes == 96 && DomSlotDivExact(), "DomSlotDiv must equal x / 96");

DomRecord* RecordAt(uint64_t a) {
  if (!DomInRecordSpace(a)) return nullptr;
  uint64_t off = a & (kDomPageBytes - 1);
  if (off < kDomPageHeaderBytes) return nullptr;
  uint64_t k = DomSlotDiv(off - kDomPageHeaderBytes);
#if KRAKEN_DOM_SELFTEST != 2
  if (k * kDomRecordBytes != off - kDomPageHeaderBytes) return nullptr;  // not a base
#endif
  // (DOM_SELFTEST=2, the negative control: the base check is skipped and an
  // interior address maps to the slot it lies in.)
  if (k >= kDomSlots) return nullptr;
  DomSlabPage* h = PageOf(a);
  if (__atomic_load_n(&h->creator, __ATOMIC_ACQUIRE) == 0) return nullptr;  // not set up
  if (h->magic != kDomPageMagic) return nullptr;
  if ((__atomic_load_n(&h->slots, __ATOMIC_ACQUIRE) >> k & 1) == 0) return nullptr;  // free slot
  return reinterpret_cast<DomRecord*>(a);
}

}  // namespace

bool DomInRecordSpace(uint64_t a) {
  uint32_t n = DomFrameCount();
  for (uint32_t i = 0; i < n; ++i)
    if (a - gDomFrames[i] < kFrameBytes) return true;
  return false;
}

namespace {
// A give-link slot is not a domain: no handle or name word names it.
DomRecord* NotALink(DomRecord* r) {
  if (r != nullptr && (__atomic_load_n(&r->hdr, __ATOMIC_ACQUIRE) & 0xFF) == kDomLink) return nullptr;
  return r;
}
}  // namespace

DomRecord* DomRecordOfHandle(uint64_t w) {
  if ((w & kDomHandleBit) == 0) return nullptr;  // rule 3: bit 3 alone
  return NotALink(RecordAt(w & ~uint64_t{0xF} & ~kColourMask));
}

DomRecord* DomRecordOfName(uint64_t w) {
  if ((w & kDomHandleBit) != 0) return nullptr;
  return NotALink(RecordAt(w & ~kDomNicheMask & ~kColourMask));
}

namespace {
// A free slot in one of the creator's existing pages, or nullptr.
DomRecord* TakeFreeSlot(uint64_t c) {
  uint32_t n = DomFrameCount();
  for (uint32_t i = 0; i < n; ++i) {
    for (uint64_t p = 0; p < kDomPagesPerFrame; ++p) {
      if ((__atomic_load_n(&gDomPageMap[i][p / 64], __ATOMIC_ACQUIRE) >> (p % 64) & 1) == 0) continue;
      auto* h = reinterpret_cast<DomSlabPage*>(gDomFrames[i] + p * kDomPageBytes);
      if (__atomic_load_n(&h->creator, __ATOMIC_ACQUIRE) != c) continue;
      uint64_t s = __atomic_load_n(&h->slots, __ATOMIC_ACQUIRE);
      while ((~s & kAllSlots) != 0) {
        uint64_t k = static_cast<uint64_t>(__builtin_ctzll(~s & kAllSlots));
        if (__atomic_compare_exchange_n(&h->slots, &s, s | uint64_t{1} << k, false,
                                        __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) {
          auto* r = reinterpret_cast<DomRecord*>(reinterpret_cast<uint64_t>(h) +
                                                 kDomPageHeaderBytes + k * kDomRecordBytes);
          memset(r, 0, sizeof(*r));
          r->hdr = kDomAlive;
          return r;
        }
      }
    }
  }
  return nullptr;
}
}  // namespace

DomRecord* DomRecordAlloc(const DomRecord* creator) {
  if (creator == nullptr) PANIC("DomRecordAlloc: no creator");
  uint64_t c = DomNameOf(creator);
  DomRecord* r = TakeFreeSlot(c);
  return r != nullptr ? r : NewPage(c);
}

DomRecord* DomRoot() { return gDomRoot; }

namespace {
void PrintRecordSpace() {
  DisplayString("domains: record space frames ");
  DisplayUint64(DomFrameCount());
  for (uint32_t i = 0; i < DomFrameCount(); ++i) {
    DisplayString(i == 0 ? " [" : ", ");
    DisplayUint64(gDomFrames[i]);
  }
  DisplayString("]\n");
}
}  // namespace

void DomainInit() {
  if (gDomRoot != nullptr) PANIC("DomainInit: twice");
  DomRecord* r = NewPage(0);  // the root: its own creator, slot 0 of the first page
  if (r == nullptr) PANIC("DomainInit: no frame for the record space");
  r->hdr = kDomAlive | (uint64_t{1} << 8);  // ALIVE, strict (the root is strict)
  r->group = DomNameOf(r);
  // The root's budget (root domain): with θ = 1/2, half of
  // the frames free now; the T-K reserve and exempt reserves are later steps.
  r->budget = FramesFree() * kFrameBytes / 2;
  gDomRoot = r;
  DisplayString("domains: root record ");
  DisplayUint64(DomNameOf(r));
  DisplayString(", handle ");
  DisplayUint64(DomHandleOf(r));
  DisplayString(", slab page ");
  DisplayUint64(reinterpret_cast<uint64_t>(PageOf(DomNameOf(r))));
  DisplayString(" (creator ");
  DisplayUint64(PageOf(DomNameOf(r))->creator);
  DisplayString(", slots 42 of 96 B), record space ");
  DisplayString(DomInRecordSpace(DomNameOf(r)) ? "yes" : "NO");
  DisplayString("\n");
  DisplayString("domains: root budget ");
  DisplayUint64(r->budget);
  DisplayString(" bytes\n");
  PrintRecordSpace();
#if defined(KRAKEN_DOM_SELFTEST) && KRAKEN_DOM_SELFTEST
  DomSelfTest();
#endif
}

// ---- Carving (domain_x64.h): carving, newDomain, grow, give ----
namespace {
uint32_t gGiveMutex = 0;
// A walk's bound: the record capacity (a large creator may
// have more than 2^20 children), so only a corrupt list or chain reaches it.
constexpr uint64_t kWalkBound = uint64_t{kDomMaxFrames} * kDomPagesPerFrame * kDomSlots;
#if KRAKEN_DOM_SELFTEST == 2
bool gNegNoCycleCheck = false;  // the carving negative control: give's subtree test off
#endif

uint8_t StateOf(const DomRecord* r) { return __atomic_load_n(&r->hdr, __ATOMIC_ACQUIRE) & 0xFF; }
bool IsStrict(const DomRecord* r) { return (__atomic_load_n(&r->hdr, __ATOMIC_ACQUIRE) & kDomStrictBit) != 0; }
uint64_t AcctOf(const DomRecord* r) { return __atomic_load_n(&r->group, __ATOMIC_ACQUIRE); }
DomRecord* ParentOf(const DomRecord* r) {
  return reinterpret_cast<DomRecord*>(__atomic_load_n(&r->parent, __ATOMIC_ACQUIRE));
}
DomRecord* At(uint64_t name) { return reinterpret_cast<DomRecord*>(name); }

// Room(P) for a given reserved(P): budget - brake sum - reserved, or 0.
uint64_t Room(const DomRecord* p, uint64_t reserved) {
  uint64_t b = __atomic_load_n(&p->budget, __ATOMIC_ACQUIRE);
  uint64_t s = DomBrakeSum(p);
  return s <= b && reserved <= b - s ? b - s - reserved : 0;
}
void Unreserve(DomRecord* p, uint64_t n) { __atomic_fetch_sub(&p->reserved, n, __ATOMIC_ACQ_REL); }
/* Room: CAS reserved(P) += n with the room test inline; then a full fence and
   the re-test against a fresh brake sum (the counters: alloc[e] is another word, and
   a refill does the same store-fence-retest, so of a refill and a carve
   racing at least one sees the other's store and backs out). */
bool Reserve(DomRecord* p, uint64_t n) {
  uint64_t r = __atomic_load_n(&p->reserved, __ATOMIC_ACQUIRE);
  do {
    if (n > Room(p, r)) return false;
  } while (!__atomic_compare_exchange_n(&p->reserved, &r, r + n, false, __ATOMIC_ACQ_REL,
                                        __ATOMIC_ACQUIRE));
  __atomic_thread_fence(__ATOMIC_SEQ_CST);
  uint64_t b = __atomic_load_n(&p->budget, __ATOMIC_ACQUIRE), s = DomBrakeSum(p);
  uint64_t now = __atomic_load_n(&p->reserved, __ATOMIC_ACQUIRE);
  if (n != 0 && (s > b || now > b - s)) {
    Unreserve(p, n);
    return false;
  }
  return true;
}
void BumpGrowEpoch(DomRecord* r) { __atomic_fetch_add(&r->epochs, uint64_t{1} << 32, __ATOMIC_ACQ_REL); }
// Children list: lock-free push; c's sibling word is written once, here.
void PushChild(DomRecord* p, DomRecord* c) {
  uint64_t old = __atomic_load_n(&p->children, __ATOMIC_ACQUIRE);
  do {
    __atomic_store_n(&c->sibling, old, __ATOMIC_RELAXED);
  } while (!__atomic_compare_exchange_n(&p->children, &old, DomNameOf(c), false, __ATOMIC_RELEASE,
                                        __ATOMIC_ACQUIRE));
}
// x == a, or a is an ancestor of x (parent links).
bool AncestorOrSelf(const DomRecord* a, const DomRecord* x) {
  for (uint64_t i = 0; x != nullptr; ++i, x = ParentOf(x)) {
    if (i > kWalkBound) PANIC("domains: a parent chain does not end");
    if (x == a) return true;
  }
  return false;
}
// x or an ancestor of x is not ALIVE.
bool ChainNotAlive(const DomRecord* x) {
  for (uint64_t i = 0; x != nullptr; ++i, x = ParentOf(x)) {
    if (i > kWalkBound) PANIC("domains: a parent chain does not end");
    if (StateOf(x) != kDomAlive) return true;
  }
  return false;
}
bool Usable(const DomRecord* r) { return r != nullptr && StateOf(r) != kDomLink; }
void GiveLock() {
  while (__atomic_exchange_n(&gGiveMutex, 1, __ATOMIC_ACQUIRE) != 0) cpu_relax();
}
void GiveUnlock() { __atomic_store_n(&gGiveMutex, 0, __ATOMIC_RELEASE); }
uint64_t gK5Stamped = 0;  // step-1 CASes ALIVE -> DYING that won (kill report)
#if defined(KRAKEN_DOM_SELFTEST) && KRAKEN_DOM_SELFTEST
void (*gGiveMidHook)(DomRecord* b) = nullptr;  // self-test: runs between the link push and parent(M) := B
#endif
uint64_t CreatorOf(const DomRecord* r) {
  return __atomic_load_n(&PageOf(DomNameOf(r))->creator, __ATOMIC_ACQUIRE);
}
// A slot for a record the creator makes (newDomain, a give-link). A NEW
// slab page is admitted against the creator's room, 4 KiB into
// reserved(creator): the stand-in for the brake's admission,
// so the record space a creator holds is bounded by its budget
// (the creation-bomb bound: ≤ budget / 4 KiB pages × 42 slots,
// links included). Pages are not returned before collection.
DomRecord* AllocAdmitted(DomRecord* creator, DomResult* res) {
  DomRecord* r = TakeFreeSlot(DomNameOf(creator));
  if (r != nullptr) return r;
  if (!Reserve(creator, kDomPageBytes)) {
    *res = kDomNoRoom;
    return nullptr;
  }
  r = NewPage(DomNameOf(creator));
  if (r == nullptr) {
    Unreserve(creator, kDomPageBytes);
    *res = kDomNoSpace;
  }
  return r;
}
// The walks of r's subtree (kill steps 1 and 4): fn on r, then on
// every descendant, in DFS order, ITERATIVE and STACKLESS:
// the walk keeps only (cur, next) and climbs through parent
// links, so it writes nothing but what fn writes (the st CAS, the epoch
// stamp) and two walks never share a word. The caller holds the give mutex
// = the one kill mutex: give and grow take it too, so parent links and
// links do not move under a walk, and step-1 walks of nested subtrees
// (kill D and kill C, C inside D) are serialised (the self-test calls it on
// one CPU at boot). newDomain does not take it: its push is the other half
// of the kill's Dekker pair (fn stamps, fences, then the walk reads the list).
DomRecord* LinkTarget(const DomRecord* l);
DomRecord* Visit(uint64_t on, DomRecord* e);
// From list entry e onward (e included): the first entry the walk of the
// record named pn visits; the domain, with *at = that entry; nullptr at the
// list's end.
DomRecord* NextVisit(uint64_t pn, uint64_t e, uint64_t* at) {
  for (uint64_t i = 0; e != 0; ++i) {
    if (i > kWalkBound) PANIC("domains: a children list does not end");
    DomRecord* r = At(e);
    if (DomRecord* t = Visit(pn, r)) {
      *at = e;
      return t;
    }
    e = __atomic_load_n(&r->sibling, __ATOMIC_ACQUIRE);
  }
  return nullptr;
}
// The entry of p's list through which the walk of p visits its child c:
// c itself when c is physically on p's list (p is c's creator), else the
// link on p's list that targets c (found from the list's head; links on p
// are at most p's given-in children).
uint64_t EntryOf(DomRecord* p, DomRecord* c) {
  uint64_t pn = DomNameOf(p);
  if (CreatorOf(c) == pn) return DomNameOf(c);
  uint64_t e = __atomic_load_n(&p->children, __ATOMIC_ACQUIRE), at = 0;
  for (uint64_t i = 0; e != 0; ++i) {
    if (i > kWalkBound) PANIC("domains: a children list does not end");
    if (NextVisit(pn, e, &at) == c) return at;
    if (at == 0) break;
    e = __atomic_load_n(&At(at)->sibling, __ATOMIC_ACQUIRE);
    at = 0;
  }
  PANIC("domains: a walked child is not on its parent's walk");
  return 0;
}
void WalkSubtree(DomRecord* top, void (*fn)(DomRecord*)) {
  fn(top);
  uint64_t at = 0;
  DomRecord* cur = top;
  DomRecord* next = NextVisit(DomNameOf(cur), __atomic_load_n(&cur->children, __ATOMIC_ACQUIRE), &at);
  for (uint64_t i = 0;; ++i) {
    if (i > 2 * kWalkBound) PANIC("domains: a subtree walk does not end");
    if (next != nullptr) {  // down
      fn(next);
      cur = next;
      next = NextVisit(DomNameOf(cur), __atomic_load_n(&cur->children, __ATOMIC_ACQUIRE), &at);
      continue;
    }
    if (cur == top) return;  // cur's children are done: up, to the entry after cur's
    DomRecord* p = ParentOf(cur);
    if (p == nullptr) PANIC("domains: a walk climbed past the root");
    next = NextVisit(DomNameOf(p), __atomic_load_n(&At(EntryOf(p, cur))->sibling, __ATOMIC_ACQUIRE), &at);
    cur = p;
  }
}
// Step 1's stamp of one record: CAS ALIVE -> DYING (idempotent; strict
// and the other hdr bits kept), then a full fence before its list is read.
void StampOne(DomRecord* r) {
  uint64_t h = __atomic_load_n(&r->hdr, __ATOMIC_ACQUIRE);
  while ((h & 0xFF) == kDomAlive) {
    if (__atomic_compare_exchange_n(&r->hdr, &h, (h & ~uint64_t{0xFF}) | kDomDying, false,
                                    __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) {
      __atomic_fetch_add(&gK5Stamped, 1, __ATOMIC_RELAXED);
      break;
    }
  }
  __atomic_thread_fence(__ATOMIC_SEQ_CST);
}
// CAS ALIVE -> DYING on r and on every descendant: step 1's walk.
// Under the give mutex, or on one CPU (the carving self-test).
void StampSubtree(DomRecord* r) { WalkSubtree(r, StampOne); }
DomRecord* LinkTarget(const DomRecord* l) { return At(__atomic_load_n(&l->children, __ATOMIC_ACQUIRE)); }
// Whether a walk of o visits list entry e, and which domain (DomForEachChild):
// a physical entry when its parent is o; a link when its target's parent is
// o and the target is NOT physically on o's list (its page's creator is not
// o), so a domain given back to its creator is visited once (dedupe).
DomRecord* Visit(uint64_t on, DomRecord* e) {
  if (StateOf(e) != kDomLink)
    return __atomic_load_n(&e->parent, __ATOMIC_ACQUIRE) == on ? e : nullptr;
  DomRecord* t = LinkTarget(e);
  if (__atomic_load_n(&t->parent, __ATOMIC_ACQUIRE) != on || CreatorOf(t) == on) return nullptr;
  return t;
}
// Under the give mutex: a link on b's list to reuse for m, preferring one
// that already targets m, else a stale one (Visit refuses it), else nullptr.
DomRecord* FindLink(DomRecord* b, DomRecord* m) {
  uint64_t bn = DomNameOf(b), stale = 0;
  uint64_t e = __atomic_load_n(&b->children, __ATOMIC_ACQUIRE);
  for (uint64_t i = 0; e != 0; ++i) {
    if (i > kWalkBound) PANIC("domains: a children list does not end");
    DomRecord* r = At(e);
    if (StateOf(r) == kDomLink) {
      if (LinkTarget(r) == m) return r;
      if (stale == 0 && Visit(bn, r) == nullptr) stale = e;
    }
    e = __atomic_load_n(&r->sibling, __ATOMIC_ACQUIRE);
  }
  return stale != 0 ? At(stale) : nullptr;
}
}  // namespace

DomResult DomNew(DomRecord* p, bool strict, uint64_t budget, DomRecord** out) {
  *out = nullptr;
  if (!Usable(p)) return kDomRefused;
  if (StateOf(p) != kDomAlive) return kDomRDying;
  if (!Reserve(p, budget)) return kDomNoRoom;
  DomResult res = kDomOk;
  DomRecord* c = AllocAdmitted(p, &res);  // the creator is p (option B: p's slab pages)
  if (c == nullptr) {
    Unreserve(p, budget);
    return res;
  }
  c->parent = DomNameOf(p);
  c->group = strict ? DomNameOf(c) : AcctOf(p);  // acct: the nearest strict ancestor
  c->budget = budget;
  __atomic_store_n(&c->hdr, kDomAlive | (strict ? kDomStrictBit : 0), __ATOMIC_RELEASE);
  PushChild(p, c);
  // The newDomain side of the kill Dekker pair: push, fence, re-read st.
  __atomic_thread_fence(__ATOMIC_SEQ_CST);
  if (StateOf(p) != kDomAlive) {
    // Undo. c never ran and holds nothing: DEAD, its carve returned
    // (not a zombie); it stays on p's list until collected.
    __atomic_store_n(&c->hdr, kDomDead | (strict ? kDomStrictBit : 0), __ATOMIC_RELEASE);
    Unreserve(p, budget);
    return kDomRDying;
  }
  *out = c;
  return kDomOk;
}

DomResult DomGrow(DomRecord* auth, DomRecord* d, uint64_t n) {
  if (!Usable(auth) || !Usable(d)) return kDomRefused;
  GiveLock();  // parent(d) and budget(d) do not move under give
  DomResult res = kDomRefused;
  DomRecord* p = ParentOf(d);
  if (p == nullptr) goto out;                  // the root does not grow
  if (!AncestorOrSelf(auth, p)) goto out;      // the parent's authority
  if (ChainNotAlive(d)) {  // d, p or an ancestor not ALIVE
    res = kDomRDying;
    goto out;
  }
  if (!Reserve(p, n)) {
    res = kDomNoRoom;
    goto out;
  }
  // CAS reserved(parent), then the budget (release), then the epoch.
  __atomic_fetch_add(&d->budget, n, __ATOMIC_RELEASE);
  BumpGrowEpoch(d);
  res = kDomOk;
out:
  GiveUnlock();
  return res;
}

DomResult DomGive(DomRecord* auth, DomRecord* m, DomRecord* b) {
  if (!Usable(auth) || !Usable(m) || !Usable(b)) return kDomRefused;
  GiveLock();
  DomResult res = kDomRefused;
  DomRecord* p = ParentOf(m);
  uint64_t carve;
  DomRecord* l;
  if (p == nullptr) goto out;              // the root has no parent
  if (!AncestorOrSelf(auth, p)) goto out;  // the power to kill P
  // (1) B = M or B inside M's subtree: the give cycle (the kill walk would loop).
#if KRAKEN_DOM_SELFTEST == 2
  if (!gNegNoCycleCheck)
#endif
    if (AncestorOrSelf(m, b)) goto out;
  if (ChainNotAlive(m) || ChainNotAlive(b)) {
    res = kDomRDying;
    goto out;
  }
  // A lax M only within its group (acct under B = acct(B)).
  if (!IsStrict(m) && AcctOf(m) != AcctOf(b)) goto out;
  // (2) B's room.
  carve = __atomic_load_n(&m->budget, __ATOMIC_ACQUIRE);
  if (!Reserve(b, carve)) {
    res = kDomNoRoom;
    goto out;
  }
  // (3) a give-link on B's list (none when B is M's creator: M is
  // physically on B's list), reusing B's link to M or a stale one (bounded:
  // a give loop between two domains keeps one link each); then parent(M) := B.
  if (CreatorOf(m) != DomNameOf(b)) {
    l = FindLink(b, m);
    if (l != nullptr) {
      __atomic_store_n(&l->children, DomNameOf(m), __ATOMIC_RELEASE);  // retarget (a walker sees old or new)
    } else {
      l = AllocAdmitted(b, &res);
      if (l == nullptr) {
        Unreserve(b, carve);
        goto out;
      }
      l->parent = DomNameOf(b);
      l->children = DomNameOf(m);  // the target
      __atomic_store_n(&l->hdr, uint64_t{kDomLink}, __ATOMIC_RELEASE);
      PushChild(b, l);
    }
  }
#if defined(KRAKEN_DOM_SELFTEST) && KRAKEN_DOM_SELFTEST
  if (gGiveMidHook != nullptr) gGiveMidHook(b);
#endif
  __atomic_store_n(&m->parent, DomNameOf(b), __ATOMIC_RELEASE);
  // (3b) The give side of a Dekker pair with kill's step 1
  // (kill: stamp DYING, fence, walk): store parent(M), fence, re-read B's
  // chain. A kill of B (or an ancestor) whose walk read parent(M) before
  // the store is seen here, and give stamps M's subtree itself; the move
  // stands (M dies as B's child).
  __atomic_thread_fence(__ATOMIC_SEQ_CST);
  if (ChainNotAlive(b)) StampSubtree(m);
  // (4) P's reservation LAST (the transient double reservation is conservative).
  Unreserve(p, carve);
  // (5)
  BumpGrowEpoch(p);
  BumpGrowEpoch(b);
  res = kDomOk;
out:
  GiveUnlock();
  return res;
}

void DomForEachChild(DomRecord* p, void (*fn)(void*, DomRecord*), void* ctx) {
  uint64_t pn = DomNameOf(p);
  uint64_t e = __atomic_load_n(&p->children, __ATOMIC_ACQUIRE);
  for (uint64_t i = 0; e != 0; ++i) {
    if (i > kWalkBound) PANIC("domains: a children list does not end");
    DomRecord* r = At(e);
    if (DomRecord* t = Visit(pn, r)) fn(ctx, t);
    e = __atomic_load_n(&r->sibling, __ATOMIC_ACQUIRE);  // skip and continue, never stop
  }
}

// ---- Kill (domain_x64.h, "kill") ----
namespace {
uint64_t gDomCycleStarts = 0, gDomCycleEnds = 0;  // the marker will bump them
uint64_t gK5Kills = 0, gK5Dead = 0, gK5Epochs = 0, gK5SelfKills = 0;
uint64_t gK5Epoch = 0;  // the count step 4 stamps, under the give mutex
// Step 4's store of one record: CAS DYING -> DEAD (release; the other hdr
// bits kept). A record that is not DYING is left: DEAD already (a nested
// kill's step 4, or newDomain's undo), never ALIVE in a stamped subtree.
void DeadOne(DomRecord* r) {
  uint64_t h = __atomic_load_n(&r->hdr, __ATOMIC_ACQUIRE);
  while ((h & 0xFF) == kDomDying) {
    if (__atomic_compare_exchange_n(&r->hdr, &h, (h & ~uint64_t{0xFF}) | kDomDead, false,
                                    __ATOMIC_RELEASE, __ATOMIC_ACQUIRE)) {
      __atomic_fetch_add(&gK5Dead, 1, __ATOMIC_RELAXED);
      return;
    }
  }
  if ((h & 0xFF) == kDomAlive) PANIC("K5: an ALIVE record inside a subtree step 1 stamped");
}
// Step 4's death epoch (epochs bits 31:0) of one DEAD record: the
// cycle-start count read after the DEAD stores and a full fence, plus 1
// (0 = not stamped yet), set once: a nested kill that comes later keeps
// the earlier (smaller) epoch. The grow epoch (bits 63:32) is kept.
void EpochOne(DomRecord* r) {
  if (StateOf(r) != kDomDead) return;
  uint64_t e = __atomic_load_n(&r->epochs, __ATOMIC_ACQUIRE);
  while ((e & 0xFFFFFFFFu) == 0) {
    uint64_t want = (e & ~uint64_t{0xFFFFFFFFu}) | ((gK5Epoch + 1) & 0xFFFFFFFFu);
    if (__atomic_compare_exchange_n(&r->epochs, &e, want, false, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) {
      __atomic_fetch_add(&gK5Epochs, 1, __ATOMIC_RELAXED);
      return;
    }
  }
}
}  // namespace

#if defined(KRAKEN_DOM_SELFTEST) && KRAKEN_DOM_SELFTEST
void (*gDomKillPreStep3Hook)(DomRecord* d) = nullptr;
#endif

uint64_t DomCycleStarts() { return __atomic_load_n(&gDomCycleStarts, __ATOMIC_ACQUIRE); }
void DomCycleBegin() { __atomic_fetch_add(&gDomCycleStarts, 1, __ATOMIC_ACQ_REL); }
void DomCycleEnd() { __atomic_fetch_add(&gDomCycleEnds, 1, __ATOMIC_ACQ_REL); }
bool DomCycleEndedSince(uint64_t starts) {
  return __atomic_load_n(&gDomCycleEnds, __ATOMIC_ACQUIRE) >= starts;
}

DomResult DomKill(DomRecord* auth, DomRecord* d, SccTcb* self) {
  if (!Usable(auth) || !Usable(d)) return kDomRefused;
  if (ParentOf(d) == nullptr) return kDomRefused;  // the root is never killed
  if (!AncestorOrSelf(auth, d)) return kDomRefused;  // the power to kill d: d or an ancestor
  if (self != nullptr) __atomic_fetch_or(&self->kernel_spare2[kDomInKillWord], kDomInKill, __ATOMIC_ACQ_REL);
  // 1. DYING on d and every descendant, finished before step 3 (the kill
  //    side of the pair: stamp, fence, read the list; give's re-test).
  GiveLock();
  StampSubtree(d);
  GiveUnlock();
  __atomic_thread_fence(__ATOMIC_SEQ_CST);
  // 2. Devices: later (masks the subtree's lines, BME off, IOTLB wait, unbinds).
#if defined(KRAKEN_DOM_SELFTEST) && KRAKEN_DOM_SELFTEST
  if (gDomKillPreStep3Hook != nullptr) gDomKillPreStep3Hook(d);
#endif
  // 3. Stop running victims and see it (thread_x64.cc: running[]).
  DomStopVictims(self);
  // 4. DEAD on the subtree (store-release), a full fence, THEN the
  //    cycle-start count, stamped as each death epoch.
  GiveLock();
  WalkSubtree(d, DeadOne);
  __atomic_thread_fence(__ATOMIC_SEQ_CST);
  gK5Epoch = DomCycleStarts();
  WalkSubtree(d, EpochOne);
  GiveUnlock();
  __atomic_fetch_add(&gK5Kills, 1, __ATOMIC_RELAXED);
  if (self != nullptr) __atomic_fetch_and(&self->kernel_spare2[kDomInKillWord], ~kDomInKill, __ATOMIC_ACQ_REL);
  // 5 is lazy (thread_x64.cc). Self-kill, or a killer inside the
  // subtree: the caller parks as a victim and never returns.
  if (self != nullptr && DomDoomed(self)) {
    __atomic_fetch_add(&gK5SelfKills, 1, __ATOMIC_RELAXED);
    DomParkKilled(self);
  }
  return kDomOk;
}

bool DomDoomed(const SccTcb* t) {
  uint64_t h = __atomic_load_n(&t->home, __ATOMIC_ACQUIRE);
  return h != 0 && (__atomic_load_n(&At(h)->hdr, __ATOMIC_ACQUIRE) & 0xFF) != kDomAlive;
}

bool DomDoomedRunnable(const SccTcb* t) {
  return DomDoomed(t) && (__atomic_load_n(&t->kernel_spare2[kDomInKillWord], __ATOMIC_ACQUIRE) & kDomInKill) == 0;
}

#if KRAKEN_DOM_SELFTEST >= 3
void DomTestStep1(DomRecord* d) {
  GiveLock();
  StampSubtree(d);
  GiveUnlock();
}
namespace {
uint8_t gCountSt = 0;
uint64_t gCountN = 0;
void CountOne(DomRecord* r) {
  if (StateOf(r) == gCountSt) ++gCountN;
}
}  // namespace
uint64_t DomTestCountState(DomRecord* d, uint8_t st) {
  GiveLock();
  gCountSt = st;
  gCountN = 0;
  WalkSubtree(d, CountOne);
  uint64_t n = gCountN;
  GiveUnlock();
  return n;
}
#endif

void DomKillReport() {
  if (gK5Kills == 0) return;
  DisplayString("domains: K5 kills ");
  DisplayUint64(gK5Kills);
  DisplayString(", stamped DYING ");
  DisplayUint64(gK5Stamped);
  DisplayString(", DEAD ");
  DisplayUint64(gK5Dead);
  DisplayString(", epochs ");
  DisplayUint64(gK5Epochs);
  DisplayString(", self-kills ");
  DisplayUint64(gK5SelfKills);
  DisplayString("\n");
  DomThreadKillReport();
}

#if defined(KRAKEN_DOM_SELFTEST) && KRAKEN_DOM_SELFTEST
bool DomRecordFree(DomRecord* r) {
  uint64_t a = DomNameOf(r);
  if (RecordAt(a) == nullptr) return false;
  uint64_t k = DomSlotDiv((a & (kDomPageBytes - 1)) - kDomPageHeaderBytes);
  memset(r, 0, sizeof(*r));
  uint64_t old = __atomic_fetch_and(&PageOf(a)->slots, ~(uint64_t{1} << k), __ATOMIC_ACQ_REL);
  return (old >> k & 1) != 0;
}

namespace {
uint32_t gFailed = 0;
void Check(const char* what, bool ok) {
  DisplayString("domains: ");
  DisplayString(what);
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
  if (!ok) ++gFailed;
}
uint64_t gNotARecord[8];  // a kernel global: outside record space
DomRecord* gMany[300];

// ---- Carving self-test (random newDomain/grow/give with the Σ
// invariant; the give rules g1-g6; give-link cases; negative control: give into
// the giver's own subtree, DOM_SELFTEST=2) ----
constexpr uint32_t kK2Max = 480;
DomRecord* gK2[kK2Max];  // the test domains under T (T itself excluded)
uint32_t gK2N = 0;
uint32_t gVisits[kK2Max];
uint64_t gRng = 0x9E3779B97F4A7C15ull;
uint64_t Rand() {
  gRng ^= gRng << 13;
  gRng ^= gRng >> 7;
  gRng ^= gRng << 17;
  return gRng;
}
int32_t K2Index(const DomRecord* d) {
  for (uint32_t i = 0; i < gK2N; ++i)
    if (gK2[i] == d) return static_cast<int32_t>(i);
  return -1;
}
uint64_t PagesOf(const DomRecord* d) {  // slab pages whose creator is d
  uint64_t n = 0, dn = DomNameOf(d);
  for (uint32_t i = 0; i < DomFrameCount(); ++i)
    for (uint64_t p = 0; p < kDomPagesPerFrame; ++p)
      if ((__atomic_load_n(&gDomPageMap[i][p / 64], __ATOMIC_ACQUIRE) >> (p % 64) & 1) != 0 &&
          reinterpret_cast<DomSlabPage*>(gDomFrames[i] + p * kDomPageBytes)->creator == dn)
        ++n;
  return n;
}
struct SumCtx {
  uint64_t sum;
  uint32_t foreign;
};
void SumChild(void* ctx, DomRecord* c) {
  auto* s = static_cast<SumCtx*>(ctx);
  s->sum += c->budget;
  int32_t i = K2Index(c);
  if (i < 0) ++s->foreign; else ++gVisits[i];
}
// The Σ invariant over T and the test domains: reserved(D) = Σ carves of
// the children D's walk visits + 4 KiB × D's admitted slab pages, and
// reserved(D) ≤ budget(D); and every test domain is visited by exactly one
// walk (its parent's), exactly once.
bool K2Invariant(DomRecord* t) {
  for (uint32_t i = 0; i < gK2N; ++i) gVisits[i] = 0;
  bool ok = true;
  for (int32_t i = -1; i < static_cast<int32_t>(gK2N); ++i) {
    DomRecord* d = i < 0 ? t : gK2[i];
    SumCtx s{0, 0};
    DomForEachChild(d, SumChild, &s);
    if (s.foreign != 0) ok = false;
    if (d->reserved != s.sum + kDomPageBytes * PagesOf(d) || d->reserved > d->budget) ok = false;
  }
  for (uint32_t i = 0; i < gK2N; ++i)
    if (gVisits[i] != 1) ok = false;
  return ok;
}
DomRecord* K2Pick() { return gK2N == 0 ? nullptr : gK2[Rand() % gK2N]; }
// After the random phase: every test domain under a non-ALIVE chain is
// itself not ALIVE once stamped (kills stamp whole subtrees; a give into a
// dying B stamps M's), and newDomain/grow on one take else (dying).
bool K3NoOpUnderDead(DomRecord* t) {
  uint32_t dead = 0;
  for (uint32_t i = 0; i < gK2N; ++i) {
    DomRecord* d = gK2[i];
    if (!ChainNotAlive(d)) continue;
    ++dead;
    if (StateOf(d) == kDomAlive) return false;
    DomRecord* c = nullptr;
    if (DomNew(d, true, 0, &c) != kDomRDying || c != nullptr) return false;
    if (DomGrow(t, d, 0) != kDomRDying) return false;
  }
  return dead > 0;
}
uint32_t LinksOn(DomRecord* b) {
  uint32_t n = 0;
  for (uint64_t e = b->children; e != 0; e = At(e)->sibling)
    if (StateOf(At(e)) == kDomLink) ++n;
  return n;
}
struct HasCtx {
  DomRecord* want;
  uint32_t seen;
};
void HasChild(void* ctx, DomRecord* c) {
  auto* h = static_cast<HasCtx*>(ctx);
  if (c == h->want) ++h->seen;
}
uint32_t Seen(DomRecord* p, DomRecord* c) {
  HasCtx h{c, 0};
  DomForEachChild(p, HasChild, &h);
  return h.seen;
}

SccTcb gK3Tcb;  // a TCB-shaped kernel global (zeroed), never run
void SelfTestK3(DomRecord* root);
void SelfTestK2(DomRecord* root) {
  DomRecord* t = nullptr;
  Check("K2: newDomain T under the root (strict, 8 MiB)",
        DomNew(root, true, uint64_t{8} << 20, &t) == kDomOk && t != nullptr && t->parent == DomNameOf(root) &&
            t->group == DomNameOf(t) && IsStrict(t) && DomRecordOfHandle(DomHandleOf(t)) == t);
  if (t == nullptr) return;
  // (A) 10^4 random operations.
  uint32_t counts[3][5] = {};
  uint32_t kills = 0;
  bool inv = true;
  for (uint32_t op = 0; op < 10000; ++op) {
    // Kill fold, kills among the ops: about one op in 250 kills a random test
    // domain (the stand-in stamp, StampSubtree), so later ops on its
    // subtree must take else (kDomRDying).
    if (gK2N >= 4 && Rand() % 250 == 0) {
      StampSubtree(K2Pick());
      ++kills;
      continue;
    }
    uint32_t kind = static_cast<uint32_t>(Rand() % 3);
    DomResult r;
    if (gK2N >= kK2Max && kind == 0) kind = 1 + static_cast<uint32_t>(Rand() % 2);  // the table is full
    if (kind == 0 || gK2N < 4) {
      kind = 0;
      DomRecord* p = (gK2N == 0 || Rand() % 4 == 0) ? t : K2Pick();
      DomRecord* c = nullptr;
      r = DomNew(p, Rand() % 2 == 0, (Rand() % 17) * 1024, &c);
      if (r == kDomOk) gK2[gK2N++] = c;
    } else if (kind == 1) {
      DomRecord* d = K2Pick();
      DomRecord* auth = ParentOf(d);
      if (Rand() % 3 == 0 && auth != t) auth = ParentOf(auth);
      r = DomGrow(auth, d, (Rand() % 9) * 1024);
    } else {
      DomRecord* m = K2Pick();
      DomRecord* b = Rand() % 5 == 0 ? t : K2Pick();
      r = DomGive(ParentOf(m), m, b);
    }
    ++counts[kind][r];
    if (op % 1000 == 999 && !K2Invariant(t)) inv = false;
  }
  DisplayString("domains: K2 random ops (ok/noroom/dying/refused/nospace): new ");
  for (uint32_t k = 0; k < 3; ++k) {
    if (k == 1) DisplayString(" grow ");
    if (k == 2) DisplayString(" give ");
    for (uint32_t j = 0; j < 5; ++j) {
      if (j != 0) DisplayString("/");
      DisplayUint64(counts[k][j]);
    }
  }
  DisplayString(", domains ");
  DisplayUint64(gK2N);
  DisplayString(", kills ");
  DisplayUint64(kills);
  DisplayString("\n");
  Check("K2: 10^4 random newDomain/grow/give keep the sum invariant, each child visited once",
        inv && K2Invariant(t) && counts[0][0] > 0 && counts[1][0] > 0 && counts[2][0] > 0 &&
            counts[0][1] + counts[1][1] + counts[2][1] > 0 && counts[2][3] > 0);
  Check("K3 fold: kills mixed into the random ops; ops under a killed domain take else (dying)",
        kills > 0 && counts[0][2] > 0 && counts[1][2] > 0 && counts[2][2] > 0 && K3NoOpUnderDead(t));
  // (B) fixed cases on a fresh strict subtree S under the root (T may be full).
  DomRecord *s = nullptr, *p = nullptr, *b = nullptr, *m = nullptr, *o1 = nullptr, *o2 = nullptr;
  bool made = DomNew(root, true, 1 << 20, &s) == kDomOk && DomNew(s, true, 256 << 10, &p) == kDomOk &&
              DomNew(s, true, 256 << 10, &b) == kDomOk && DomNew(p, true, 16 << 10, &o1) == kDomOk &&
              DomNew(p, true, 16 << 10, &m) == kDomOk && DomNew(p, true, 16 << 10, &o2) == kDomOk;
  if (!made) {
    Check("K2: fixed-case domains made", false);
    return;
  }
  // Give-link case: after give M P->B, P's older and younger children stay on P's walk.
  uint64_t rp = p->reserved, rb = b->reserved, pb = PagesOf(b);
  DomResult g = DomGive(p, m, b);
  Check("K2 give: M re-parented to B, carve moved, P keeps its other children",
        g == kDomOk && m->parent == DomNameOf(b) && Seen(p, o1) == 1 && Seen(p, o2) == 1 && Seen(p, m) == 0 &&
            Seen(b, m) == 1 && p->reserved == rp - (16 << 10) &&
            b->reserved == rb + (16 << 10) + kDomPageBytes * (PagesOf(b) - pb) &&
            LinksOn(b) == 1);
  // Give back to the creator: no new link, visited once (dedupe), B's link stale.
  g = DomGive(b, m, p);
  Check("K2 give back to the creator: visited exactly once, no link on P, B's link stale",
        g == kDomOk && Seen(p, m) == 1 && LinksOn(p) == 0 && Seen(b, m) == 0 && LinksOn(b) == 1);
  // A give loop P<->B reuses B's one link.
  bool loop = true;
  for (uint32_t i = 0; i < 20; ++i)
    loop = loop && DomGive(p, m, b) == kDomOk && DomGive(b, m, p) == kDomOk;
  DomRecord* q = nullptr;
  bool q_ok = DomNew(s, true, 64 << 10, &q) == kDomOk;
  // A stale link of B's is reused for another domain.
  loop = loop && q_ok && DomGive(p, o1, b) == kDomOk && LinksOn(b) == 1 && Seen(b, o1) == 1 && Seen(b, m) == 0;
  Check("K2 give loop: 20 round trips and a second domain reuse B's one link", loop);
  // g2: the give cycle: B = M, or B inside M's subtree.
  DomRecord* mc = nullptr;
  bool g2a = DomNew(m, true, 4 << 10, &mc) == kDomOk;
  // g3: no room in B.
  Check("K2 g3: give with no room in B -> else, nothing moved",
        DomGive(p, o2, q) == kDomOk && DomGive(q, o2, m) == kDomNoRoom && o2->parent == DomNameOf(q));
  // g1 (carving part): P DYING, or an ancestor of B DYING -> else.
  uint64_t ph = p->hdr;
  __atomic_store_n(&p->hdr, (ph & ~uint64_t{0xFF}) | kDomDying, __ATOMIC_RELEASE);
  bool g1 = DomGive(s, m, b) == kDomRDying && m->parent == DomNameOf(p);
  DomRecord* nd = nullptr;
  g1 = g1 && DomNew(p, true, 0, &nd) == kDomRDying && nd == nullptr && DomGrow(s, m, 1024) == kDomRDying;
  __atomic_store_n(&p->hdr, ph, __ATOMIC_RELEASE);
  Check("K2 g1: P DYING -> give, newDomain and grow under P take else", g1);
  // g4: after a give, kill(B)'s walk reaches M (and M's subtree).
  bool g4 = DomGive(p, m, b) == kDomOk && Seen(b, m) == 1 && Seen(m, mc) == 1;
  Check("K2 g4: after a give, B's walk reaches M and M's children", g4);
  // g5: M's creator P dies while M (given to B) lives: M's record stays valid.
  __atomic_store_n(&p->hdr, (ph & ~uint64_t{0xFF}) | kDomDead, __ATOMIC_RELEASE);
  bool g5 = DomRecordOfHandle(DomHandleOf(m)) == m && StateOf(m) == kDomAlive && Seen(b, m) == 1 &&
            Seen(p, o1) == 0 && CreatorOf(m) == DomNameOf(p);
  __atomic_store_n(&p->hdr, ph, __ATOMIC_RELEASE);
  Check("K2 g5: the creator dead, a given M stays valid and on B's walk", g5);
  // g6: a lax M only within its group.
  DomRecord *lx = nullptr, *other = nullptr;
  bool g6 = DomNew(b, false, 4 << 10, &lx) == kDomOk && lx->group == DomNameOf(b) &&
            DomNew(root, true, 64 << 10, &other) == kDomOk && DomGive(b, lx, other) == kDomRefused &&
            lx->parent == DomNameOf(b);
  Check("K2 g6: a lax M given across groups -> else", g6);
  // Grow needs the parent's authority; a sibling's is not enough.
  Check("K2 F0: grow refused without the parent's authority, OK with an ancestor's",
        DomGrow(o2, m, 1024) == kDomRefused && DomGrow(m, m, 1024) == kDomRefused &&
            DomGrow(s, m, 1024) == kDomOk && m->budget == (16 << 10) + 1024);
  Check("K2 link slots are refused as handles and names",
        LinksOn(b) >= 1 && [&] {
          for (uint64_t e = b->children; e != 0; e = At(e)->sibling)
            if (StateOf(At(e)) == kDomLink)
              return DomRecordOfHandle(e | 8) == nullptr && DomRecordOfName(e) == nullptr;
          return false;
        }());
  // Kill(B) vs give M to B, both orders. (i) The kill's
  // stamp lands between the link push and parent(M) := B (its walk missed
  // M): give stamps M and M's child. (ii) kill after the give: B's walk
  // stamps M. (iii) kill before: give refused (g1). Fresh domains under s2.
  {
    DomRecord *s2 = nullptr, *p2 = nullptr, *b2 = nullptr, *b3 = nullptr, *m2 = nullptr, *m3 = nullptr,
              *k2 = nullptr, *k3 = nullptr;
    bool mk = DomNew(root, true, 256 << 10, &s2) == kDomOk && DomNew(s2, true, 64 << 10, &p2) == kDomOk &&
              DomNew(s2, true, 64 << 10, &b2) == kDomOk && DomNew(s2, true, 64 << 10, &b3) == kDomOk &&
              DomNew(p2, true, 8 << 10, &m2) == kDomOk && DomNew(m2, true, 0, &k2) == kDomOk &&
              DomNew(p2, true, 8 << 10, &m3) == kDomOk && DomNew(m3, true, 0, &k3) == kDomOk;
    gGiveMidHook = [](DomRecord* bb) {  // the kill's stamp of B only; its walk has already passed
      uint64_t hh = bb->hdr;
      __atomic_store_n(&bb->hdr, (hh & ~uint64_t{0xFF}) | kDomDying, __ATOMIC_RELEASE);
    };
    DomResult r1 = mk ? DomGive(p2, m2, b2) : kDomRefused;
    gGiveMidHook = nullptr;
    bool i1 = mk && r1 == kDomOk && m2->parent == DomNameOf(b2) && StateOf(m2) == kDomDying &&
              StateOf(k2) == kDomDying && StateOf(p2) == kDomAlive;
    bool i2 = mk && DomGive(p2, m3, b3) == kDomOk && StateOf(m3) == kDomAlive;
    if (i2) StampSubtree(b3);  // kill(b3)'s step-1 stamp + walk
    i2 = i2 && StateOf(m3) == kDomDying && StateOf(k3) == kDomDying && StateOf(p2) == kDomAlive;
    DomRecord* m4 = nullptr;
    bool i3 = mk && DomNew(p2, true, 8 << 10, &m4) == kDomOk && DomGive(p2, m4, b3) == kDomRDying &&
              m4->parent == DomNameOf(p2) && StateOf(m4) == kDomAlive;
    Check("K2 give vs kill(B): mid-give stamp, kill after, kill before: M's subtree dies with B exactly when moved",
          i1 && i2 && i3);
  }
  // Creation bomb: a domain with budget b0 makes at most b0 / 4 KiB pages.
  DomRecord* bomb = nullptr;
  uint32_t made_n = 0;
  if (DomNew(root, true, 3 * kDomPageBytes, &bomb) == kDomOk) {
    DomRecord* x = nullptr;
    while (made_n < 1000 && DomNew(bomb, false, 0, &x) == kDomOk) ++made_n;
  }
  Check("K2 creation bomb: budget 12 KiB -> 3 pages, 126 records, then else",
        bomb != nullptr && made_n == 3 * kDomSlots && PagesOf(bomb) == 3 && bomb->reserved == 3 * kDomPageBytes);
  // g2 last (the negative control would leave a cycle; it is undone below).
#if KRAKEN_DOM_SELFTEST == 2
  gNegNoCycleCheck = true;
#endif
  uint64_t mp = m->parent;
  DomResult g2r = DomGive(b, m, mc), g2s = DomGive(b, m, m);
  if (m->parent != mp) __atomic_store_n(&m->parent, mp, __ATOMIC_RELEASE);  // undo the cycle
  Check("K2 g2: give M into its own subtree (or to itself) refused",
        g2a && g2r == kDomRefused && g2s == kDomRefused && m->parent == mp);
}
// The TCB v2 layout, read back at run time too, and HOME/ACTING's
// reading rule on a TCB-shaped global (no thread exists yet at DomainInit;
// the spawn side is the "domains: K3 threads" line at the unit's end).
void SelfTestK3(DomRecord* root) {
  Check("K3: TCB v2: ACTING 152 = scc prefix's last word (160), HOME 448, drive_flags 456, 512 B",
        offsetof(SccTcb, acting) == 152 && kSccTcbCompilerBytes == 160 && offsetof(SccTcb, home) == 448 &&
            offsetof(SccTcb, drive_flags) == 456 && sizeof(SccTcb) == 512 && offsetof(SccTcb, gpr) == 160);
  SccTcb* t = &gK3Tcb;
  DomRecord* d = nullptr;
  bool made = DomNew(root, true, 64 << 10, &d) == kDomOk;
  DomTcbHomeRoot(t);
  bool r1 = t->acting == 0 && DomHomeOf(t) == root && DomActingOf(t) == root;
  t->acting = DomNameOf(d);  // as a build will
  bool r2 = made && DomActingOf(t) == d && DomHomeOf(t) == root;
  t->acting = 0;
  bool r3 = DomActingOf(t) == root;
  t->home = 0;
  Check("K3: HOME root for a kernel thread; ACTING 0 reads as HOME, a set ACTING overrides, HOME unchanged",
        r1 && r2 && r3);
}
}  // namespace

void DomSelfTest() {
  DomRecord* root = gDomRoot;
  uint64_t h = DomHandleOf(root), nm = DomNameOf(root);
  // (a) encodings.
  Check("root: 32-aligned base, record space, its own creator",
        (nm & 0x1F) == 0 && DomInRecordSpace(nm) && PageOf(nm)->creator == nm);
  Check("handle: bit 3 set, accepted, names the root", (h & 8) != 0 && DomRecordOfHandle(h) == root);
  Check("handle: accepted with any niche bits 2:0 (bit 3 read alone)",
        DomRecordOfHandle(h | 1) == root && DomRecordOfHandle(h | 7) == root);
  Check("handle: accepted in every colour",
        DomRecordOfHandle(h | (uint64_t{3} << 44)) == root && DomRecordOfHandle(h | (uint64_t{7} << 44)) == root);
  Check("name: bit 3 clear, accepted as a name, names the root", DomRecordOfName(nm) == root);
  // (b) refusals.
  Check("refuses a name word as a handle", DomRecordOfHandle(nm) == nullptr);
  Check("refuses a handle as a name word", DomRecordOfName(h) == nullptr);
  Check("refuses 0 and a word outside record space",
        DomRecordOfHandle(0) == nullptr && DomRecordOfHandle(8) == nullptr &&
            DomRecordOfHandle(reinterpret_cast<uint64_t>(&gNotARecord[0]) | 8) == nullptr);
  Check("refuses the page header (offset < 64)",
        DomRecordOfHandle(reinterpret_cast<uint64_t>(PageOf(nm)) | 8) == nullptr &&
            DomRecordOfHandle(reinterpret_cast<uint64_t>(PageOf(nm)) + 32 + 8) == nullptr);
  // An interior, 32-aligned offset: root + 32 and root + 64 lie inside slot 0.
  Check("refuses an interior offset (32-aligned, not a record base)",
        DomRecordOfHandle((nm + 32) | 8) == nullptr && DomRecordOfHandle((nm + 64) | 8) == nullptr);
  // (c) many records under one creator: per-creator pages.
  bool all = true;
  for (uint32_t i = 0; i < 300; ++i) {
    gMany[i] = DomRecordAlloc(root);
    if (gMany[i] == nullptr) { all = false; break; }
  }
  bool distinct = all;
  for (uint32_t i = 0; all && i < 300; ++i) {
    uint64_t a = DomNameOf(gMany[i]);
    if ((a & 0x1F) != 0 || !DomInRecordSpace(a) || PageOf(a)->creator != nm ||
        DomRecordOfHandle(DomHandleOf(gMany[i])) != gMany[i] || (gMany[i]->hdr & 0xFF) != kDomAlive)
      distinct = false;
    for (uint32_t j = 0; j < i && distinct; ++j)
      if (gMany[j] == gMany[i]) distinct = false;
  }
  Check("300 records under the root: distinct, aligned, ALIVE, in the root's pages", distinct);
  uint64_t pages = 0;
  for (uint32_t i = 0; all && i < 300; ++i) {
    bool first = true;
    for (uint32_t j = 0; j < i && first; ++j)
      if (PageOf(DomNameOf(gMany[j])) == PageOf(DomNameOf(gMany[i]))) first = false;
    if (first) ++pages;
  }
  // 300 records + the root = 301 = 7 x 42 + 7: 8 pages, one of them the root's first.
  Check("they fill whole pages first: 8 pages for root + 300", all && pages + (PageOf(DomNameOf(gMany[0])) == PageOf(nm) ? 0 : 1) == 8);
  // (d) a second creator gets pages of its own.
  DomRecord* a = gMany[0];
  DomRecord* ca = all ? DomRecordAlloc(a) : nullptr;
  DomRecord* cb = all ? DomRecordAlloc(a) : nullptr;
  Check("a child's children go to the child's own page",
        ca != nullptr && cb != nullptr && PageOf(DomNameOf(ca)) == PageOf(DomNameOf(cb)) &&
            PageOf(DomNameOf(ca))->creator == DomNameOf(a) && PageOf(DomNameOf(ca)) != PageOf(nm));
  // (e) free and reuse (self-test only; collection frees).
  DomRecord* v = gMany[5];
  uint64_t vh = DomHandleOf(v);
  bool freed = DomRecordFree(v);
  Check("a freed slot: its handle is refused, a second free is refused",
        freed && DomRecordOfHandle(vh) == nullptr && !DomRecordFree(v));
  DomRecord* again = DomRecordAlloc(root);
  Check("the freed slot is the next one handed out", again == v && DomRecordOfHandle(vh) == v);
  SelfTestK2(root);
  SelfTestK3(root);
  PrintRecordSpace();
  if (gFailed == 0) {
    DisplayString("domains: self-test ok\n");
  } else {
    DisplayString("domains: self-test FAILED (");
    DisplayUint64(gFailed);
    DisplayString(")\n");
  }
}
#endif

// ---- HOME/ACTING (domain_x64.h, "TCB words"; thread_x64.h hooks) ----
namespace {
uint64_t gK3Spawns = 0, gK3HomeInherited = 0, gK3Acting0 = 0, gK3RootSet = 0, gK3RootOk = 0;
}  // namespace

DomRecord* DomHomeOf(const SccTcb* t) { return DomRecordOfName(__atomic_load_n(&t->home, __ATOMIC_ACQUIRE)); }
DomRecord* DomActingOf(const SccTcb* t) {
  uint64_t a = __atomic_load_n(&t->acting, __ATOMIC_ACQUIRE);
  return a != 0 ? DomRecordOfName(a) : DomHomeOf(t);
}

void DomTcbHomeRoot(SccTcb* t) {
  __atomic_store_n(&t->home, DomNameOf(gDomRoot), __ATOMIC_RELEASE);
  __atomic_fetch_add(&gK3RootSet, 1, __ATOMIC_RELAXED);
  if (t->acting == 0 && DomHomeOf(t) == gDomRoot && DomActingOf(t) == gDomRoot)
    __atomic_fetch_add(&gK3RootOk, 1, __ATOMIC_RELAXED);
}

void DomTcbHomeSpawn(SccTcb* t, const SccTcb* spawner) {
  __atomic_fetch_add(&gK3Spawns, 1, __ATOMIC_RELAXED);
  // c1: the unit has written its TCB object (at most offsetof(acting) bytes,
  // SccRtAllocTcb); ACTING must still be 0.
  if (__atomic_load_n(&t->acting, __ATOMIC_ACQUIRE) == 0) __atomic_fetch_add(&gK3Acting0, 1, __ATOMIC_RELAXED);
#if KRAKEN_DOM_SELFTEST != 2  // the HOME negative control: HOME not inherited
  __atomic_store_n(&t->home, __atomic_load_n(&spawner->home, __ATOMIC_ACQUIRE), __ATOMIC_RELEASE);
#endif
  if (t->home != 0 && t->home == spawner->home && DomHomeOf(t) != nullptr && DomActingOf(t) == DomHomeOf(t))
    __atomic_fetch_add(&gK3HomeInherited, 1, __ATOMIC_RELAXED);
}

void DomThreadReport() {
  DisplayString("domains: K3 threads: HOME root set ");
  DisplayUint64(gK3RootSet);
  DisplayString(" (ok ");
  DisplayUint64(gK3RootOk);
  DisplayString("), spawns ");
  DisplayUint64(gK3Spawns);
  DisplayString(", HOME inherited ");
  DisplayUint64(gK3HomeInherited);
  DisplayString(", ACTING 0 at spawn ");
  DisplayUint64(gK3Acting0);
  DisplayString("\n");
  DomKillReport();  // kill (none when nothing was killed)
  DomAllocReport();  // allocation counters
}
