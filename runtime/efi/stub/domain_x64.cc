// Kraken EFI stub, x86-64: memory domains, step K1 (domain_x64.h).

#include "domain_x64.h"

#include "debug.h"
#include "dom_k10_x64.h"    // K10: the spawn target word
#include "runtime_x64.h"    // SccTcb (TCB v2: acting, home)
#include "thread_x64.h"     // the K3 hooks
#include "stack_x64.h"      // StackFreeRec: a reclaim's tier-2 reservations (KRAKEN_DOM_RECLAIM_STACK_FREE)
#include "frame_alloc_x64.h"  // FrameAlloc, FrameFreeChecked, kFrameBytes
#include "stub.h"             // memset
#include "stat_x64.h"         // the K3 spawn counts, per CPU
#include "windows_x64.h"      // kColourMask
#include "ord_x64.h"          // SpinAcquire32, SpinRelease32: the give mutex's instructions
#include "dom_ord_x64.h"      // the pairs' routines: Reserve, the pushes, give 3b, step 4
#include "smp_ord_x64.h"      // SpinAcquireCounted32, SpinReleaseCounted32: the give mutex's instructions

// The kill's ordering instructions, the routines of dom_x64.asm (NASM; each
// one's instructions and their SDM cites are there).
extern "C" {
KRAKEN_SCC_ABI uint64_t DomHdrLoad(const uint64_t* p);
KRAKEN_SCC_ABI uint64_t DomStampCas(uint64_t* p, uint64_t* expected, uint64_t now);
KRAKEN_SCC_ABI void DomMfence();
// RecordAt's loads (frames, page header, hdr), Microsoft x64.
DomRecord* DomRecordAtAsm(uint64_t a, uint64_t k, uint64_t refuse_link);
// The record frames, read by name in DomRecordAtAsm as well as here.
uint64_t gDomFrames[kDomMaxFrames];                     // frame bases, [0, gDomFrameCount)
uint32_t gDomFrameCount = 0;                            // published by CAS (release)
}  // extern "C"
// The side frames (domain_x64.h, DomSide): side frame j holds record frames j x kDomSideFramesPer and up; 0 until
// AddFrame maps it, then never changed.
uint64_t gDomSide[kDomSideFrames];
static_assert(__builtin_offsetof(SccTcb, home) == 448 && __builtin_offsetof(SccTcb, kernel_spare2) + 8 * kDomFlagsWord == 472 && kDomAlive == 1 && kDomInKill == 1, "dom_x64.asm's TCB_HOME, TCB_FLAGS, DOM_ALIVE, IN_KILL");
static_assert(kDomDispatchVictim == 1 && kDomDispatchDeferred == 2, "dom_x64.asm's DISPATCH_VICTIM, DISPATCH_DEFERRED");
static_assert(kFrameBytes == 0x200000 && kDomPageBytes == 4096 && kDomPageMagic == 0x3147415042534D44ull && kDomLink == 4 &&
                  __builtin_offsetof(DomSlabPage, magic) == 0 && __builtin_offsetof(DomSlabPage, creator) == 8 &&
                  __builtin_offsetof(DomSlabPage, slots) == 16 && __builtin_offsetof(DomRecord, hdr) == 0 &&
                  sizeof(gDomFrames[0]) == 8 && sizeof(gDomFrameCount) == 4 && kDomSlots == 21 && kDomRecordBytes == 192,
              "dom_x64.asm's FRAME_BYTES, PAGE_MASK, PAGE_MAGIC, DOM_LINK, PG_*, the hdr at 0, the frame table's widths");

namespace {

uint64_t gDomPageMap[kDomMaxFrames][kDomPagesPerFrame / 64];  // bit: page handed out
DomRecord* gDomRoot = nullptr;
constexpr uint64_t kAllSlots = (uint64_t{1} << kDomSlots) - 1;

DomSlabPage* PageOf(uint64_t a) { return reinterpret_cast<DomSlabPage*>(a & ~(kDomPageBytes - 1)); }

// Zeroes every word of r. Its list of stack reservations must be empty: an entry still on it would keep a word
// naming a record that is gone (stack_x64.cc, ResSetWord). A reclaim empties it first (StackFreeRec) and PANICs
// if a word still names the record (DomChargeNames); a free slot was zeroed when it was freed.
void DomRecordZero(DomRecord* r) {
  static_assert(sizeof(DomRecord) % 8 == 0, "quadword record words");
  if (OrdLoad64(&r->res_head) != 0) PANIC("a record zeroed while its stack reservations list is not empty");
  DomZero(r, sizeof(DomRecord) / 8);
}

/* The record space's words are written by routines (dom_ord_x64.asm,
   dom_x64.asm) and read by routines (OrdLoad32, OrdLoad64, DomHdrLoad: one
   MOV each; DomDoomedAsm / DomDoomedRunnableAsm: dispatch's loads, and
   DomRecordAtAsm: decode's, one call each) on every path, the hot decode and dispatch's DomDoomed included:
   a writer may run on another CPU at the same time, and each
   load is then one instruction at its place in program order, so x86's
   load-load order (Intel SDM Vol. 3A (253668-090US) §11.2.2) matches the writers' store order. */
uint32_t DomFrameCount() { return OrdLoad32(&gDomFrameCount); }
// Frame i's base (i below DomFrameCount()).
uint64_t DomFrameBase(uint32_t i) { return OrdLoad64(&gDomFrames[i]); }

// The side frame record frame n's entries go in, mapped if it is not yet (a CPU that loses the CAS gives its
// frame back); false if no frame is free. A side frame mapped for a record frame that is then not taken stays
// mapped for the next AddFrame.
bool SideFrameFor(uint32_t n) {
  uint64_t* const w = &gDomSide[n / kDomSideFramesPer];
  if (OrdLoad64(w) != 0) return true;
#if defined(KRAKEN_DOM_WAIT_NEG) && KRAKEN_DOM_WAIT_NEG == 1
  if (n / kDomSideFramesPer == 1) return false;  // DOM_WAIT_NEG=side_fail (a test build): the second side frame refused
#endif
  const uint64_t s = FrameAlloc();
  if (s == 0) return false;
#if defined(KRAKEN_DOM_SIDE_TEST) && KRAKEN_DOM_SIDE_TEST
  memset(reinterpret_cast<void*>(s), 0xA5, kFrameBytes);  // DOM_SIDE_TEST=1: poisoned; only NewPage's zeroing reads 0
#endif
  uint64_t none = 0;
  if (DomCas64(w, &none, s) == 0 && !FrameFreeChecked(s)) {
    PANIC("domains: a side frame that lost its slot would not go back");
  }
  return true;
}

// Adds a frame to the record space; false if the list is full or no frame
// is free (for the frame or for its side frame). A CPU that loses the
// publication race gives its frame back.
bool AddFrame() {
  for (;;) {
    uint32_t n = DomFrameCount();
    if (n >= kDomMaxFrames) return false;
    if (!SideFrameFor(n)) return false;
    uint64_t f = FrameAlloc();
    if (f == 0) return false;
    // Record addresses carry no colour: every record frame lies below 2^44
    // (windows_x64.h). And the slot number (DomSlotNumber) of the frame's
    // last slot fits in 32 bits.
    if (f + kFrameBytes > (uint64_t{1} << 44)) PANIC("domains: a record frame at or above 2^44");
    if ((uint64_t{n} + 1) * kDomPagesPerFrame * kDomSlots - 1 > 0xFFFFFFFFull)
      PANIC("domains: record space past the 32-bit slot number");
    // The slot gDomFrames[n] is written before the count passes it; a
    // racing CPU writing the same slot loses the CAS below and frees.
    uint64_t expect = 0;
    if (DomCas64(&gDomFrames[n], &expect, f) == 0) {
      if (!FrameFreeChecked(f)) PANIC("domains: a frame taken for the record space would not go back");
      continue;
    }
    uint32_t want = n;
    if (DomCas32(&gDomFrameCount, &want, n + 1) == 0)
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
        uint64_t m = OrdLoad64(&gDomPageMap[i][w]);
        while (m != ~uint64_t{0}) {
          uint64_t b = static_cast<uint64_t>(__builtin_ctzll(~m));
          uint64_t old = DomFetchOr64(&gDomPageMap[i][w], uint64_t{1} << b);
          if ((old >> b & 1) == 0) {
            uint64_t page = DomFrameBase(i) + (w * 64 + b) * kDomPageBytes;
            DomZero(reinterpret_cast<void*>(page), kDomPageBytes / 8);  // frames are not zeroed
            // and the page's side entries with it (side frames are not zeroed either): 21 x 32 bytes, contiguous
#if !(defined(KRAKEN_DOM_WAIT_NEG) && KRAKEN_DOM_WAIT_NEG == 16)  // DOM_WAIT_NEG=side_nozero (a test build): not zeroed
            DomZero(DomSideOf(reinterpret_cast<const DomRecord*>(page + kDomPageHeaderBytes)),
                    kDomSlots * sizeof(DomSide) / 8);
#endif
            auto* h = reinterpret_cast<DomSlabPage*>(page);
            DomStore64(&h->magic, kDomPageMagic);
            DomStore64(&h->slots, 1);  // slot 0 is ours
            auto* r = reinterpret_cast<DomRecord*>(page + kDomPageHeaderBytes);
            DomStore64(&r->hdr, kDomAlive);
            // Last: the creator word makes the page visible to the scans
            // (each store a MOV, in this order: stores are not reordered with other stores).
            DomStore64(&h->creator, creator != 0 ? creator : DomNameOf(r));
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
// x / 192 for x < 4096 - 64 without a hardware divide:
// x / 192 = (x >> 6) / 3, and y / 3 = (y * 171) >> 9 for y < 128.
constexpr uint64_t DomSlotDiv(uint64_t x) { return ((x >> 6) * 171) >> 9; }
constexpr bool DomSlotDivExact() {
  for (uint64_t x = 0; x < kDomPageBytes - kDomPageHeaderBytes; ++x)
    if (DomSlotDiv(x) != x / kDomRecordBytes) return false;
  return true;
}
static_assert(kDomRecordBytes == 192 && DomSlotDivExact(), "DomSlotDiv must equal x / 192");

// a's record if a is a record's base in record space, its page set up and
// its slot in use (and, refuse_link != 0, not a give link), else nullptr:
// the offset arithmetic here (no memory), every load in DomRecordAtAsm.
DomRecord* RecordAt(uint64_t a, uint64_t refuse_link) {
  uint64_t off = a & (kDomPageBytes - 1);
  if (off < kDomPageHeaderBytes) return nullptr;
  uint64_t k = DomSlotDiv(off - kDomPageHeaderBytes);
#if KRAKEN_DOM_SELFTEST != 2
  if (k * kDomRecordBytes != off - kDomPageHeaderBytes) return nullptr;  // not a base
#endif
  // (DOM_SELFTEST=2, the negative control: the base check is skipped and an
  // interior address maps to the slot it lies in.)
  if (k >= kDomSlots) return nullptr;
  // The frame, then creator first (NewPage stores it last: the page's
  // publication), magic, the slot's bit, the hdr (dom_x64.asm).
  return DomRecordAtAsm(a, k, refuse_link);
}

}  // namespace

bool DomInRecordSpace(uint64_t a) {
  uint32_t n = DomFrameCount();
  for (uint32_t i = 0; i < n; ++i)
    if (a - DomFrameBase(i) < kFrameBytes) return true;
  return false;
}

uint32_t DomSlotNumber(const DomRecord* r) {
  uint64_t a = DomNameOf(r);
  uint32_t n = DomFrameCount();
  for (uint32_t i = 0; i < n; ++i) {
    uint64_t off = a - DomFrameBase(i);
    if (off >= kFrameBytes) continue;
    uint64_t page = uint64_t{i} * kDomPagesPerFrame + off / kDomPageBytes;
    uint64_t k = DomSlotDiv((off & (kDomPageBytes - 1)) - kDomPageHeaderBytes);
    return static_cast<uint32_t>(page * kDomSlots + k);
  }
  PANIC("DomSlotNumber: not in record space");
  return 0;
}

DomSide* DomSideOf(const DomRecord* r) {
  const uint64_t num = DomSlotNumber(r), i = num / kDomSlotsPerFrame;
  const uint64_t k = (i % kDomSideFramesPer) * kDomSlotsPerFrame + num % kDomSlotsPerFrame;
  return reinterpret_cast<DomSide*>(OrdLoad64(&gDomSide[i / kDomSideFramesPer]) + k * sizeof(DomSide));
}

uint64_t DomSlotAddress(uint32_t num) {
  uint64_t page = num / kDomSlots, k = num % kDomSlots;
  uint64_t i = page / kDomPagesPerFrame;
  if (i >= DomFrameCount()) return 0;
  return DomFrameBase(static_cast<uint32_t>(i)) + (page % kDomPagesPerFrame) * kDomPageBytes + kDomPageHeaderBytes + k * kDomRecordBytes;
}

// A give-link slot (K2) is not a domain: no handle or name word names it
// (RecordAt's refuse_link = 1).
DomRecord* DomRecordOfHandle(uint64_t w) {
  if ((w & kDomHandleBit) == 0) return nullptr;  // rule 3: bit 3 alone
  return RecordAt(w & ~uint64_t{0xF} & ~kColourMask, 1);
}

DomRecord* DomRecordOfName(uint64_t w) {
  if ((w & kDomHandleBit) != 0) return nullptr;
  return RecordAt(w & ~kDomNicheMask & ~kColourMask, 1);
}

namespace {
// A free slot in one of the creator's existing pages, or nullptr.
DomRecord* TakeFreeSlot(uint64_t c) {
  uint32_t n = DomFrameCount();
  for (uint32_t i = 0; i < n; ++i) {
    for (uint64_t p = 0; p < kDomPagesPerFrame; ++p) {
      if ((OrdLoad64(&gDomPageMap[i][p / 64]) >> (p % 64) & 1) == 0) continue;
      auto* h = reinterpret_cast<DomSlabPage*>(DomFrameBase(i) + p * kDomPageBytes);
      if (OrdLoad64(&h->creator) != c) continue;
      uint64_t s = OrdLoad64(&h->slots);
      while ((~s & kAllSlots) != 0) {
        uint64_t k = static_cast<uint64_t>(__builtin_ctzll(~s & kAllSlots));
        if (DomCas64(&h->slots, &s, s | uint64_t{1} << k) != 0) {
          auto* r = reinterpret_cast<DomRecord*>(reinterpret_cast<uint64_t>(h) +
                                                 kDomPageHeaderBytes + k * kDomRecordBytes);
          DomRecordZero(r);
          DomStore64(&r->hdr, kDomAlive);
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
    DisplayUint64(DomFrameBase(i));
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
  // The root's budget: the heap's budget (HEAP_MB) for heap bytes, plus half of the frames free
  // now (θ = 1/2) for what comes from frames (stacks, TCB slots and record pages).
  r->budget = (uint64_t{KRAKEN_HEAP_MB} << 20) + FramesFree() * kFrameBytes / 2;
  gDomRoot = r; KRAKEN_DOM_HEAL_ROOT(r) KRAKEN_ALLOC_FAST_WINDOW_INIT()
  DisplayString("domains: root record ");
  DisplayUint64(DomNameOf(r));
  DisplayString(", handle ");
  DisplayUint64(DomHandleOf(r));
  DisplayString(", slab page ");
  DisplayUint64(reinterpret_cast<uint64_t>(PageOf(DomNameOf(r))));
  DisplayString(" (creator ");
  DisplayUint64(PageOf(DomNameOf(r))->creator);
  DisplayString(", slots 21 of 192 B), record space ");
  DisplayString(DomInRecordSpace(DomNameOf(r)) ? "yes" : "NO");
  DisplayString("\n");
  DisplayString("domains: root budget ");
  DisplayUint64(r->budget);
  DisplayString(" bytes\n");
  PrintRecordSpace();
#if defined(KRAKEN_DOM_SELFTEST) && KRAKEN_DOM_SELFTEST
  DomSelfTest(); KRAKEN_DOM_K7A_HOOK();
#endif
}

// ---- K2 (domain_x64.h): carving, newDomain, grow, give ----
namespace {
uint32_t gGiveMutex = 0;
// A walk's bound: the record capacity (a large creator may
// have more than 2^20 children), so only a corrupt list or chain reaches it.
constexpr uint64_t kWalkBound = uint64_t{kDomMaxFrames} * kDomPagesPerFrame * kDomSlots;
#if KRAKEN_DOM_SELFTEST == 2
bool gNegNoCycleCheck = false;  // the K2 negative control: give's subtree test off
#endif

uint8_t StateOf(const DomRecord* r) { return OrdLoad64(&r->hdr) & 0xFF; }
bool IsStrict(const DomRecord* r) { return (OrdLoad64(&r->hdr) & kDomStrictBit) != 0; }
uint64_t AcctOf(const DomRecord* r) { return OrdLoad64(&r->group); }
DomRecord* ParentOf(const DomRecord* r) {
  return reinterpret_cast<DomRecord*>(OrdLoad64(&r->parent));
}
DomRecord* At(uint64_t name) { return reinterpret_cast<DomRecord*>(name); }

// Room(P) for a given reserved(P): budget - brake sum (K4) - reserved, or 0.
uint64_t Room(const DomRecord* p, uint64_t reserved) {
  uint64_t b = OrdLoad64(&p->budget);
  uint64_t s = DomBrakeSum(p);
  return s <= b && reserved <= b - s ? b - s - reserved : 0;
}
void Unreserve(DomRecord* p, uint64_t n) { DomXadd64(&p->reserved, 0 - n); }
/* reserved(P) += n by LOCK CMPXCHG with the room test inline, then the
   re-test against a fresh brake sum, read after the locked write in the
   same routine (DomReserveCommit; K4: alloc[e] is another word, and a
   refill does the same locked add then re-test, so of a refill and a carve
   racing at least one sees the other's write and backs out). */
bool Reserve(DomRecord* p, uint64_t n) {
  uint64_t r = OrdLoad64(&p->reserved);
  uint32_t got;
  do {
    if (n > Room(p, r)) return false;
  } while ((got = DomReserveCommit(p, &r, n)) == 0);
  if (n != 0 && got == 2) {
    Unreserve(p, n);
    return false;
  }
  return true;
}
void BumpGrowEpoch(DomRecord* r) { DomXadd64(&r->epochs, uint64_t{1} << 32); }
// Lock-free push (DomPushChild); c's sibling word is written once, here.
void PushChild(DomRecord* p, DomRecord* c) { DomPushChild(&p->children, DomNameOf(c), &c->sibling); }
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
void GiveLock() { SpinAcquireCounted32(&gGiveMutex); }
void GiveUnlock() { SpinReleaseCounted32(&gGiveMutex); }
struct alignas(64) K5KillStat { uint64_t stamped, dead, epochs, kills, self_kills; }; K5KillStat gK5KillStat[kMaxCpus];  // the K5 report's counts, per CPU (stat_x64.h; Xadd64 on the naming CPU's block); stamped: step-1 CASes ALIVE -> DYING that won
#if defined(KRAKEN_DOM_SELFTEST) && KRAKEN_DOM_SELFTEST
void (*gGiveMidHook)(DomRecord* b) = nullptr;  // self-test: runs between the link push and parent(M) := B
#endif
uint64_t CreatorOf(const DomRecord* r) {
  return OrdLoad64(&PageOf(DomNameOf(r))->creator);
}
// A slot for a record the creator makes (newDomain, a give-link). A NEW
// slab page is admitted against the creator's room, 4 KiB into
// reserved(creator): the K2 stand-in for K4's brake admission,
// so the record space a creator holds is bounded by its budget
// (the creation-bomb bound: ≤ budget / 4 KiB pages × 21 slots,
// links included). Pages are not returned before K7.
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
// The walks of r's subtree (K5, kill steps 1 and 4): fn on r, then on
// every descendant, in DFS order, ITERATIVE and STACKLESS
// (no recursion): the walk keeps only (cur, next) and climbs through parent
// links, so it writes nothing but what fn writes (the st CAS, the epoch
// stamp) and two walks never share a word. The caller holds the give mutex
// (also the kill mutex): give and grow take it too, so parent links and
// links do not move under a walk, and step-1 walks of nested subtrees
// (kill D and kill C, C inside D) are serialised (the self-test calls it on
// one CPU at boot). newDomain does not take it: its push is the other half
// of the kill Dekker pair (fn stamps, fences, then the walk reads the list).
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
    e = OrdLoad64(&r->sibling);
  }
  return nullptr;
}
// The entry of p's list through which the walk of p visits its child c:
// c itself when c is physically on p's list (p is c's creator), else the
// link on p's list that targets c (found from the list's head; links on p
// are at most p's given-in children, K2).
uint64_t EntryOf(DomRecord* p, DomRecord* c) {
  uint64_t pn = DomNameOf(p);
  if (CreatorOf(c) == pn) return DomNameOf(c);
  uint64_t e = OrdLoad64(&p->children), at = 0;
  for (uint64_t i = 0; e != 0; ++i) {
    if (i > kWalkBound) PANIC("domains: a children list does not end");
    if (NextVisit(pn, e, &at) == c) return at;
    if (at == 0) break;
    e = OrdLoad64(&At(at)->sibling);
    at = 0;
  }
  PANIC("domains: a walked child is not on its parent's walk");
  return 0;
}
void WalkSubtree(DomRecord* top, void (*fn)(DomRecord*)) {
  fn(top);
  uint64_t at = 0;
  DomRecord* cur = top;
  DomRecord* next = NextVisit(DomNameOf(cur), OrdLoad64(&cur->children), &at);
  for (uint64_t i = 0;; ++i) {
    if (i > 2 * kWalkBound) PANIC("domains: a subtree walk does not end");
    if (next != nullptr) {  // down
      fn(next);
      cur = next;
      next = NextVisit(DomNameOf(cur), OrdLoad64(&cur->children), &at);
      continue;
    }
    if (cur == top) return;  // cur's children are done: up, to the entry after cur's
    DomRecord* p = ParentOf(cur);
    if (p == nullptr) PANIC("domains: a walk climbed past the root");
    next = NextVisit(DomNameOf(p), OrdLoad64(&At(EntryOf(p, cur))->sibling), &at);
    cur = p;
  }
}
}  // namespace
namespace {
static_assert(__builtin_offsetof(DomRecord, hdr) == 0 && sizeof(DomRecord::hdr) == 8 && alignof(DomRecord) >= 8,
              "hdr is a record's first word, an aligned quadword (dom_x64.asm)");
// Step 1's stamp of one record: ALIVE -> DYING by LOCK CMPXCHG
// (idempotent; strict and the other hdr bits kept), then MFENCE before its
// list is read. The pass routines' pair rests on this order: pass_n
// publishes with a locked swap and then reads hdr; the kill stamps, fences,
// and its sweep then reads the pass state (devmem_x64.cc, pass_n).
void StampOne(DomRecord* r) {
  uint64_t h = DomHdrLoad(&r->hdr);
  while ((h & 0xFF) == kDomAlive) {
    if (DomStampCas(&r->hdr, &h, (h & ~uint64_t{0xFF}) | kDomDying) != 0) {
      Xadd64(&gK5KillStat[StatCpu()].stamped, 1);
      break;
    }
  }
  DomMfence();
}
// CAS ALIVE -> DYING on r and on every descendant: step 1's walk (K5).
// Under the give mutex, or on one CPU (the K2 self-test).
void StampSubtree(DomRecord* r) { WalkSubtree(r, StampOne); }
DomRecord* LinkTarget(const DomRecord* l) { return At(OrdLoad64(&l->children)); }
// Whether a walk of o visits list entry e, and which domain (DomForEachChild):
// a physical entry when its parent is o; a link when its target's parent is
// o and the target is NOT physically on o's list (its page's creator is not
// o), so a domain given back to its creator is visited once (dedupe).
DomRecord* Visit(uint64_t on, DomRecord* e) {
  if (StateOf(e) != kDomLink)
    return OrdLoad64(&e->parent) == on ? e : nullptr;
  DomRecord* t = LinkTarget(e);
  if (OrdLoad64(&t->parent) != on || CreatorOf(t) == on) return nullptr;
  return t;
}
// Under the give mutex: a link on b's list to reuse for m, preferring one
// that already targets m, else a stale one (Visit refuses it), else nullptr.
DomRecord* FindLink(DomRecord* b, DomRecord* m) {
  uint64_t bn = DomNameOf(b), stale = 0;
  uint64_t e = OrdLoad64(&b->children);
  for (uint64_t i = 0; e != 0; ++i) {
    if (i > kWalkBound) PANIC("domains: a children list does not end");
    DomRecord* r = At(e);
    if (StateOf(r) == kDomLink) {
      if (LinkTarget(r) == m) return r;
      if (stale == 0 && Visit(bn, r) == nullptr) stale = e;
    }
    e = OrdLoad64(&r->sibling);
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
  DomStore64(&c->parent, DomNameOf(p));
  DomStore64(&c->group, strict ? DomNameOf(c) : AcctOf(p));  // acct: the nearest strict ancestor
  DomStore64(&c->budget, budget);
  DomStore64(&c->hdr, kDomAlive | (strict ? kDomStrictBit : 0));
  // The newDomain side of the kill Dekker pair: push, then re-read st,
  // one routine (DomPushChildTest: the read is after the locked push). The
  // hdr store above is a separate routine called first; it is before the
  // locked push (x86 keeps stores and locked ops in order) because the calls are made in this order.
  if ((DomPushChildTest(&p->children, DomNameOf(c), &c->sibling, &p->hdr) & 0xFF) != kDomAlive) {
    // Undo. c never ran and holds nothing: DEAD, its carve returned
    // (zombie(c) = budget(c), so no carve return gives it again); it stays on p's list until collected (K7).
    DomStore64(&c->zombie, budget); DomStore64(&c->hdr, DomDeadHdr(strict ? kDomStrictBit : 0));  // the stamp in 63:32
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
  // CAS reserved(parent), then the budget, then the epoch (each a
  // locked add, in this order).
  DomXadd64(&d->budget, n);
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
  // (1) B = M or B inside M's subtree: the K2 STAR (the kill walk would loop).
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
  carve = OrdLoad64(&m->budget);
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
      DomStore64(&l->children, DomNameOf(m));  // retarget (a walker sees old or new)
    } else {
      l = AllocAdmitted(b, &res);
      if (l == nullptr) {
        Unreserve(b, carve);
        goto out;
      }
      DomStore64(&l->parent, DomNameOf(b));
      DomStore64(&l->children, DomNameOf(m));  // the target
      DomStore64(&l->hdr, uint64_t{kDomLink});
      PushChild(b, l);
    }
  }
#if defined(KRAKEN_DOM_SELFTEST) && KRAKEN_DOM_SELFTEST
  if (gGiveMidHook != nullptr) gGiveMidHook(b);
#endif
  // (3b) The give side of a Dekker pair with kill's step 1
  // (kill: stamp DYING, fence, walk): store parent(M) by XCHG, then re-read
  // B's chain, one routine (DomGiveRetest). A kill of B (or an ancestor)
  // whose walk read parent(M) before the store is seen here, and give
  // stamps M's subtree itself; the move stands (M dies as B's child, as when
  // the give and the kill race).
  switch (DomGiveRetest(&m->parent, DomNameOf(b), kWalkBound)) {
    case 0: break;
    case 1: StampSubtree(m); break;
    default: PANIC("domains: a parent chain does not end");
  }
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
  uint64_t e = OrdLoad64(&p->children);
  for (uint64_t i = 0; e != 0; ++i) {
    if (i > kWalkBound) PANIC("domains: a children list does not end");
    DomRecord* r = At(e);
    if (DomRecord* t = Visit(pn, r)) fn(ctx, t);
    e = OrdLoad64(&r->sibling);  // skip and continue, never stop
  }
}

// ---- K5: kill (domain_x64.h, "K5") ----
namespace {
uint64_t gDomCycleStarts = 0, gDomCycleEnds = 0;  // K7 wires the marker to them
uint64_t K5KillSum(uint64_t K5KillStat::*f) { return StatSum(gK5KillStat, f); }  // the K5 report's counts (K5KillStat, above)
uint64_t gK5Epoch = 0;  // the count step 4 stamps, under the give mutex
// Step 4's store of one record: DYING -> DEAD by LOCK CMPXCHG (the other
// hdr bits kept). A record that is not DYING is left: DEAD already (a nested
// kill's step 4, or newDomain's undo), never ALIVE in a stamped subtree.
void DeadOne(DomRecord* r) {
  uint64_t h = OrdLoad64(&r->hdr);
  while ((h & 0xFF) == kDomDying) {
    if (DomCas64(&r->hdr, &h, DomDeadHdr(h)) != 0) {  // DEAD, the epoch's stamp in 63:32
      Xadd64(&gK5KillStat[StatCpu()].dead, 1);
      return;
    }
  }
  if ((h & 0xFF) == kDomAlive) PANIC("K5: an ALIVE record inside a subtree step 1 stamped");
}
// Step 4's death epoch (epochs bits 31:0) of one DEAD record: the
// cycle-start count read after the DEAD stores (locked), plus 1
// (0 = not stamped yet), set once: a nested kill that comes later keeps
// the earlier (smaller) epoch. The grow epoch (bits 63:32) is kept.
void EpochOne(DomRecord* r) {
  if (StateOf(r) != kDomDead) return;
  uint64_t e = OrdLoad64(&r->epochs);
  while ((e & 0xFFFFFFFFu) == 0) {
    uint64_t want = (e & ~uint64_t{0xFFFFFFFFu}) | ((gK5Epoch + 1) & 0xFFFFFFFFu);
    if (DomCas64(&r->epochs, &e, want) != 0) {
      Xadd64(&gK5KillStat[StatCpu()].epochs, 1);
      return;
    }
  }
}
}  // namespace

#if defined(KRAKEN_DOM_SELFTEST) && KRAKEN_DOM_SELFTEST
void (*gDomKillPreStep3Hook)(DomRecord* d) = nullptr;
#endif

uint64_t DomCycleStarts() { return OrdLoad64(&gDomCycleStarts); }
// One cycle driver at a time: a begin while a cycle is in progress (ends behind starts) would let the
// deferred stack free (DomCycleEndedSince) see another cycle's end as this one's, and free a stack
// this cycle may still walk. So a begin PANICs unless every begun cycle has ended, and an end PANICs
// unless a cycle is in progress. Plain loads: the image's one driver is the only writer.
namespace {
void DomCycleBeginCheck() {
#if !(defined(KRAKEN_DOM_CYCLE_NEG) && KRAKEN_DOM_CYCLE_NEG == 1)  // DOM_CYCLE_NEG=overlap: the check is not made
  if (OrdLoad64(&gDomCycleEnds) != OrdLoad64(&gDomCycleStarts)) PANIC("domains: a cycle begun while one is in progress");
#endif
}
}  // namespace
void DomCycleBegin() {
  DomCycleBeginCheck();
  DomCycleBeginStart(&gDomCycleStarts);
}
uint64_t DomCycleBeginRead() {
  DomCycleBeginCheck();
  return DomCycleBeginStart(&gDomCycleStarts);
}
/* The cycle-end count and its test (the deferred stack free, thread_x64.cc):
   a cycle's reads of the stacks come before its LOCK XADD of the count, and
   the free's writes come after its read of the count (one MOV): reads are
   not reordered with a later locked instruction, and writes are
   not reordered with older reads, so a free that sees the count
   never overtakes the cycle's reads. */
void DomCycleEnd() {
  if (OrdLoad64(&gDomCycleEnds) >= OrdLoad64(&gDomCycleStarts)) PANIC("domains: a cycle ended with none in progress");
  DomXadd64(&gDomCycleEnds, 1);
}
bool DomCycleEndedSince(uint64_t starts) { return OrdLoad64(&gDomCycleEnds) >= starts; }

uint32_t DomFrameCountNow() { return DomFrameCount(); }

bool DomBudgetKill(DomRecord* d, SccTcb* self, void (*announce)(DomRecord*)) {
  GiveLock();
  uint64_t h = DomHdrLoad(&d->hdr);
  bool won = false;
  while ((h & 0xFF) == kDomAlive) {
    if (DomStampCas(&d->hdr, &h, (h & ~uint64_t{0xFF}) | kDomDying) != 0) {
      Xadd64(&gK5KillStat[StatCpu()].stamped, 1);
      won = true;
      break;
    }
  }
  DomMfence();
  GiveUnlock();
#if defined(KRAKEN_DOM_WAIT_NEG) && KRAKEN_DOM_WAIT_NEG == 8
  won = true;  // DOM_WAIT_NEG=winner_skip (a test build): every caller prints, counts and kills
#endif
  if (!won) return false;
  announce(d);
  DomKill(d, d, self);  // steps 1-4 (step 1 finds d DYING already and stamps its subtree); may not return
  return true;
}

void LineKillSweep(const DomRecord* d);  // line_x64.cc
DomResult DomKill(DomRecord* auth, DomRecord* d, SccTcb* self) {
  if (!Usable(auth) || !Usable(d)) return kDomRefused;
  if (ParentOf(d) == nullptr) return kDomRefused;  // the root is never killed
  if (!AncestorOrSelf(auth, d)) return kDomRefused;  // the power to kill d: d or an ancestor
  if (self != nullptr && (DomFetchOr64(&self->kernel_spare2[kDomFlagsWord], kDomInKill) & kDomFlagsReserved) != 0) PANIC("DomKill: a reserved kernel flag bit is set");
  // 1. DYING on d and every descendant, finished before step 3 (the kill
  //    side of the Dekker pair: stamp, fence, read the list; give's re-test).
  GiveLock();
  StampSubtree(d);
  GiveUnlock();
  // MFENCE: the stamps and the give mutex's release before every read of
  // step 2 and after, the pass sweep's included.
  DomMfence();
  KRAKEN_K6_KILL_TEARDOWN(d)  // 2. Devices: K6 (masks the subtree's lines, BME off, IOTLB wait, unbinds).
  LineKillSweep(d);  // and every line slot's record word naming the subtree cleared (line_x64.h, LineSlot::rec)
#if defined(KRAKEN_DOM_SELFTEST) && KRAKEN_DOM_SELFTEST
  if (gDomKillPreStep3Hook != nullptr) gDomKillPreStep3Hook(d);
#endif
  // 3. Stop running victims and see it (thread_x64.cc: running[], K1).
  KRAKEN_LEAF_RACE_STEP3(DomStopVictims(self));
  // 4. DEAD on the subtree, THEN the cycle-start count, stamped as each
  //    death epoch. Every DEAD store is DeadOne's LOCK CMPXCHG,
  //    and no read is performed before a locked instruction ahead of it
  //    (DomCycleStarts reads with one MOV after the last of them).
  GiveLock();
  WalkSubtree(d, DeadOne);
  gK5Epoch = DomCycleStarts();
  WalkSubtree(d, EpochOne);
  GiveUnlock();
  Xadd64(&gK5KillStat[StatCpu()].kills, 1); KRAKEN_K6_KILL_RETURN(d)
#if KRAKEN_DOM_WAIT
  DomWaitKilled();  // the waits on the subtree's records ended (their blocks cleared, the counts lowered)
#if !(defined(KRAKEN_DOM_WAIT_NEG) && KRAKEN_DOM_WAIT_NEG == 5)
  // The domain waiters: d's re-enter and park killed, or go on charged to HOME (DOM_WAIT_NEG=no_wake: not woken).
  WaitWakeDom();
#endif
#endif
  if (self != nullptr) DomFetchAnd64(&self->kernel_spare2[kDomFlagsWord], ~kDomInKill); DomKillHandOffWalk(self);  // unconditional
  // 5 is lazy (thread_x64.cc). Self-kill, or a killer inside the
  // subtree: the caller parks as a victim and never returns.
  if (self != nullptr && DomDoomed(self)) {
    Xadd64(&gK5KillStat[StatCpu()].self_kills, 1);
    DomParkKilled(self);
  }
  return kDomOk;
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
  if (K5KillSum(&K5KillStat::kills) == 0) return;
  DisplayString("domains: K5 kills ");
  DisplayUint64(K5KillSum(&K5KillStat::kills));
  DisplayString(", stamped DYING ");
  DisplayUint64(K5KillSum(&K5KillStat::stamped));
  DisplayString(", DEAD ");
  DisplayUint64(K5KillSum(&K5KillStat::dead));
  DisplayString(", epochs ");
  DisplayUint64(K5KillSum(&K5KillStat::epochs));
  DisplayString(", self-kills ");
  DisplayUint64(K5KillSum(&K5KillStat::self_kills));
  DisplayString("\n");
  DomThreadKillReport(); DomKillWalkReport();
}

#if defined(KRAKEN_DOM_SELFTEST) && KRAKEN_DOM_SELFTEST
bool DomRecordFree(DomRecord* r) {
  uint64_t a = DomNameOf(r);
  if (RecordAt(a, 0) == nullptr) return false;
  uint64_t k = DomSlotDiv((a & (kDomPageBytes - 1)) - kDomPageHeaderBytes); KRAKEN_DOM_FREE_NAMED(a)
  if (OrdLoad64(&r->res_head) != 0) PANIC("a record freed while its stack reservations list is not empty");
#if !(defined(KRAKEN_DOM_WAIT_NEG) && KRAKEN_DOM_WAIT_NEG == 2)
  DomZero(DomSideOf(r), sizeof(DomSide) / 8);  // its side entry, before the slot goes back (side_keep: kept)
#endif
  memset(r, 0, sizeof(*r));
  uint64_t old = DomFetchAnd64(&PageOf(a)->slots, ~(uint64_t{1} << k));
  return (old >> k & 1) != 0;
}

namespace {
uint32_t gFailed = 0;
// Whether hdr bits 9 and 63:32 are zero in r and in n records of v.
bool DomHdrBitsZero(const DomRecord* r, DomRecord* const* v, uint32_t n) {
  if ((OrdLoad64(&r->hdr) & kDomHdrZeroBits) != 0) return false;
  for (uint32_t i = 0; i < n; ++i)
    if (v[i] != nullptr && (OrdLoad64(&v[i]->hdr) & kDomHdrZeroBits) != 0) return false;
  return true;
}
void Check(const char* what, bool ok) {
  DisplayString("domains: ");
  DisplayString(what);
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
  if (!ok) ++gFailed;
}
uint64_t gNotARecord[8];  // a kernel global: outside record space
DomRecord* gMany[300];

// ---- K2 self-test (random newDomain/grow/give with the Σ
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
      if ((OrdLoad64(&gDomPageMap[i][p / 64]) >> (p % 64) & 1) != 0 &&
          OrdLoad64(&reinterpret_cast<DomSlabPage*>(DomFrameBase(i) + p * kDomPageBytes)->creator) == dn)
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
    // K3 fold: about one op in 250 kills a random test
    // domain (the K2 stand-in stamp, StampSubtree), so later ops on its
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
  // After give M P->B, P's older and younger children stay on P's walk.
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
  // g2: the K2 STAR: B = M, or B inside M's subtree.
  DomRecord* mc = nullptr;
  bool g2a = DomNew(m, true, 4 << 10, &mc) == kDomOk;
  // g3: no room in B.
  Check("K2 g3: give with no room in B -> else, nothing moved",
        DomGive(p, o2, q) == kDomOk && DomGive(q, o2, m) == kDomNoRoom && o2->parent == DomNameOf(q));
  // g1 (K2 part): P DYING, or an ancestor of B DYING -> else.
  uint64_t ph = p->hdr;
  DomStore64(&p->hdr, (ph & ~uint64_t{0xFF}) | kDomDying);
  bool g1 = DomGive(s, m, b) == kDomRDying && m->parent == DomNameOf(p);
  DomRecord* nd = nullptr;
  g1 = g1 && DomNew(p, true, 0, &nd) == kDomRDying && nd == nullptr && DomGrow(s, m, 1024) == kDomRDying;
  DomStore64(&p->hdr, ph);
  Check("K2 g1: P DYING -> give, newDomain and grow under P take else", g1);
  // g4: after a give, kill(B)'s walk reaches M (and M's subtree).
  bool g4 = DomGive(p, m, b) == kDomOk && Seen(b, m) == 1 && Seen(m, mc) == 1;
  Check("K2 g4: after a give, B's walk reaches M and M's children", g4);
  // g5: M's creator P dies while M (given to B) lives: M's record stays valid.
  DomStore64(&p->hdr, (ph & ~uint64_t{0xFF}) | kDomDead);
  bool g5 = DomRecordOfHandle(DomHandleOf(m)) == m && StateOf(m) == kDomAlive && Seen(b, m) == 1 &&
            Seen(p, o1) == 0 && CreatorOf(m) == DomNameOf(p);
  DomStore64(&p->hdr, ph);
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
      DomStore64(&bb->hdr, (hh & ~uint64_t{0xFF}) | kDomDying);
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
  Check("K2 creation bomb: budget 12 KiB -> 3 pages, 63 records, then else",
        bomb != nullptr && made_n == 3 * kDomSlots && PagesOf(bomb) == 3 && bomb->reserved == 3 * kDomPageBytes);
  // g2 last (the negative control would leave a cycle; it is undone below).
#if KRAKEN_DOM_SELFTEST == 2
  gNegNoCycleCheck = true;
#endif
  uint64_t mp = m->parent;
  DomResult g2r = DomGive(b, m, mc), g2s = DomGive(b, m, m);
  if (m->parent != mp) DomStore64(&m->parent, mp);  // undo the cycle
  Check("K2 g2: give M into its own subtree (or to itself) refused",
        g2a && g2r == kDomRefused && g2s == kDomRefused && m->parent == mp);
}
// K3: the TCB v2 layout, read back at run time too, and HOME/ACTING's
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
  t->acting = DomNameOf(d);  // as K10's build will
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
  // 300 records + the root = 301 = 14 x 21 + 7: 15 pages, one of them the root's first.
  Check("they fill whole pages first: 15 pages for root + 300", all && pages + (PageOf(DomNameOf(gMany[0])) == PageOf(nm) ? 0 : 1) == 15);
  // (d) a second creator gets pages of its own.
  DomRecord* a = gMany[0];
  DomRecord* ca = all ? DomRecordAlloc(a) : nullptr;
  DomRecord* cb = all ? DomRecordAlloc(a) : nullptr;
  Check("a child's children go to the child's own page",
        ca != nullptr && cb != nullptr && PageOf(DomNameOf(ca)) == PageOf(DomNameOf(cb)) &&
            PageOf(DomNameOf(ca))->creator == DomNameOf(a) && PageOf(DomNameOf(ca)) != PageOf(nm));
  // (e) free and reuse (self-test only; K7 frees by collection).
  DomRecord* v = gMany[5];
  uint64_t vh = DomHandleOf(v);
  bool freed = DomRecordFree(v);
  Check("a freed slot: its handle is refused, a second free is refused",
        freed && DomRecordOfHandle(vh) == nullptr && !DomRecordFree(v));
  DomRecord* again = DomRecordAlloc(root);
  Check("the freed slot is the next one handed out", again == v && DomRecordOfHandle(vh) == v);
  {
    // Free and reuse: every word zero but hdr.
    bool zero = true;
    bool fr = DomRecordFree(v);
    DomRecord* re = fr ? DomRecordAlloc(root) : nullptr;
    const uint64_t* w = reinterpret_cast<const uint64_t*>(re);
    for (uint64_t i = 0; re != nullptr && i < kDomRecordBytes / 8; ++i)
      if (i != 0 && w[i] != 0) zero = false;
    Check("a reused slot: every word zero but hdr (ALIVE)", re == v && zero && v->hdr == kDomAlive);
    // Its side entry: set, freed with the record, zero when the slot is taken again (DOM_WAIT_NEG=side_keep: FAILED).
    DomSide* const se = DomSideOf(v);
    se->waits = 3;
    se->held_cycles = 2;
    se->gate_kills = 1;
    const bool fr2 = DomRecordFree(v);
    DomRecord* const re2 = fr2 ? DomRecordAlloc(root) : nullptr;
    Check("side: a freed record's entry reads 0 when its slot is taken again",
          re2 == v && se->waits == 0 && se->held_cycles == 0 && se->gate_kills == 0 && se->zero == 0);
    // The slot number and its inverse: the first and last slot of the first 3 pages.
    bool sn = true;
    for (uint64_t pg = 0; pg < 3 && sn; ++pg) {
      for (uint64_t k = 0; k < kDomSlots; k += kDomSlots - 1) {
        uint64_t a = DomFrameBase(0) + pg * kDomPageBytes + kDomPageHeaderBytes + k * kDomRecordBytes;
        uint32_t num = DomSlotNumber(reinterpret_cast<const DomRecord*>(a));
        if (num != pg * kDomSlots + k || DomSlotAddress(num) != a) sn = false;
      }
    }
    Check("slot numbers: page x 21 + slot, and back, for the first and last slot of 3 pages", sn);
    // hdr bits 9 and 63:32 stay zero (rc and the cycle epoch have their own words).
    Check("hdr: bits 9 and 63:32 zero in the root and the 300 records", DomHdrBitsZero(root, gMany, 300));
  }
  SelfTestK2(root);
  SelfTestK3(root);
  PrintRecordSpace();
#if defined(KRAKEN_DOM_SIDE_TEST) && KRAKEN_DOM_SIDE_TEST
  DomTestSideLine();  // DOM_SIDE_TEST=1: the record space filled, then the side table's row
#endif
  if (gFailed == 0) {
    DisplayString("domains: self-test ok\n");
  } else {
    DisplayString("domains: self-test FAILED (");
    DisplayUint64(gFailed);
    DisplayString(")\n");
  }
}
#endif

// ---- K3: HOME/ACTING (domain_x64.h, "K3"; thread_x64.h hooks) ----
namespace {
// root_set, root_ok: DomTcbHomeRoot's HOME root stores and its check (Xadd64 on the naming CPU's block).
// Per spawn, per CPU (stat_x64.h): spawns, HOME inherited, ACTING 0 at spawn.
struct alignas(64) K3Stat {
  uint64_t spawns, home_inherited, acting0, root_set, root_ok;
};
K3Stat gK3Stat[kMaxCpus];
uint64_t K3Sum(uint64_t K3Stat::*f) {
  uint64_t n = 0;
  for (uint32_t i = 0; i < kStatCpus; ++i) n += StatLoad(&(gK3Stat[i].*f));
  return n;
}
}  // namespace

DomRecord* DomHomeOf(const SccTcb* t) { return DomRecordOfName(OrdLoad64(&t->home)); }
DomRecord* DomActingOf(const SccTcb* t) {
  uint64_t a = OrdLoad64(&t->acting);
  return a != 0 ? DomRecordOfName(a) : DomHomeOf(t);
}

void DomTcbHomeRoot(SccTcb* t) {
  DomStore64(&t->home, DomNameOf(gDomRoot));
  Xadd64(&gK3Stat[StatCpu()].root_set, 1);
  if (t->acting == 0 && DomHomeOf(t) == gDomRoot && DomActingOf(t) == gDomRoot)
    Xadd64(&gK3Stat[StatCpu()].root_ok, 1);
}

void DomTcbHomeSpawn(SccTcb* t, const SccTcb* spawner) {
  // K10b-1: NO-BUILD is inherited (thread_init zeroed t's chain); in-build
  // spawns are counted apart.
  DomBuildInherit(t, const_cast<SccTcb*>(spawner));
  // K10 spawn h_D (DomKSpawn): HOME = the target D, not the spawner's HOME
  // (K10's rule); counted apart from K3's inherited spawns.
  if (uint64_t target = DomK10SpawnTarget(spawner); target != 0) {
#if KRAKEN_DOM_NEG != 2  // DOM_NEG=spawn_home_self: the spawner's HOME (t5 must FAIL)
    DomStore64(&t->home, target);
#else
    DomStore64(&t->home, OrdLoad64(&spawner->home));
#endif
    DomK10CountSpawn(OrdLoad64(&t->home) == target &&
                     OrdLoad64(&t->acting) == 0);
    return;
  }
  StatAdd(&gK3Stat[StatCpu()].spawns, 1);
  // c1: the unit has written its TCB object (at most offsetof(acting) bytes,
  // SccRtAllocTcb); ACTING must still be 0.
  if (OrdLoad64(&t->acting) == 0) StatAdd(&gK3Stat[StatCpu()].acting0, 1);
  // K10b-1: inside build h_D the new thread is a D thread (the chain top,
  // DomNewThreadHome); else the spawner's HOME (K3).
  uint64_t nh = DomNewThreadHome(spawner);
#if KRAKEN_DOM_SELFTEST != 2  // the K3 negative control: HOME not inherited
  DomStore64(&t->home, nh);
#endif
  if (t->home != 0 && t->home == nh && DomHomeOf(t) != nullptr && DomActingOf(t) == DomHomeOf(t))
    StatAdd(&gK3Stat[StatCpu()].home_inherited, 1);
}

void DomThreadReport() {
  DisplayString("domains: K3 threads: HOME root set ");
  DisplayUint64(K3Sum(&K3Stat::root_set));
  DisplayString(" (ok ");
  DisplayUint64(K3Sum(&K3Stat::root_ok));
  DisplayString("), spawns ");
  DisplayUint64(K3Sum(&K3Stat::spawns));
  DisplayString(", HOME inherited ");
  DisplayUint64(K3Sum(&K3Stat::home_inherited));
  DisplayString(", ACTING 0 at spawn ");
  DisplayUint64(K3Sum(&K3Stat::acting0));
  DisplayString("\n");
  DomKillReport(); DomCarveReport();  // K5 (none when nothing was killed); the carve return's line
  DomAllocReport();  // K4
  DomK10Report();   // K10 (none when no K10 routine ran)
}

bool DomInSubtree(const DomRecord* d, uint64_t name) {
  const DomRecord* x = DomRecordOfName(name);
  return x != nullptr && AncestorOrSelf(d, x);
}

#if defined(KRAKEN_DOMAINS_K6) && KRAKEN_DOMAINS_K6
/* The give mutex and tree queries for device memory (domain_x64.h). */
void DomK6Lock() { GiveLock(); }
void DomK6Unlock() { GiveUnlock(); }
bool DomK6InSubtree(const DomRecord* d, uint64_t name) { return name != 0 && AncestorOrSelf(d, At(name)); }
bool DomK6Alive(uint64_t name) { return name != 0 && StateOf(At(name)) == kDomAlive; }
bool DomK6StrictDescendant(uint64_t anc, uint64_t name) {
  return anc != 0 && name != 0 && anc != name && AncestorOrSelf(At(anc), At(name));
}
uint64_t DomK6NearestAlive(const DomRecord* d) {
  uint64_t i = 0;
  for (const DomRecord* x = d; x != nullptr; x = ParentOf(x), ++i) {
    if (i > kWalkBound) PANIC("domains: a parent chain does not end");
    if (StateOf(x) == kDomAlive) return DomNameOf(x);
  }
  PANIC("K6: no living ancestor (the root is never killed)");
  return 0;
}
#endif

#if defined(KRAKEN_DOMAINS_OPASS) && KRAKEN_DOMAINS_OPASS
static_assert(kDomMaxFrames * kDomPagesPerFrame * kDomSlots <= 0xFFFFFFFF, "a record index fits 32 bits");
uint64_t DomRecordIndex(uint64_t name) {
  const uint32_t n = DomFrameCount();
  for (uint32_t i = 0; i < n; ++i) {
    const uint64_t off = name - DomFrameBase(i);
    if (off >= kFrameBytes) continue;
    const uint64_t in_page = off % kDomPageBytes;
    if (in_page < kDomPageHeaderBytes || (in_page - kDomPageHeaderBytes) % kDomRecordBytes != 0) break;
    return (i * kDomPagesPerFrame + off / kDomPageBytes) * kDomSlots +
           (in_page - kDomPageHeaderBytes) / kDomRecordBytes;
  }
  return ~uint64_t{0};
}
uint64_t DomRecordName(uint64_t index) {
  const uint64_t per_frame = kDomPagesPerFrame * kDomSlots, frame = index / per_frame, rest = index % per_frame;
  if (frame >= DomFrameCount()) return 0;
  return DomFrameBase(static_cast<uint32_t>(frame)) + rest / kDomSlots * kDomPageBytes + kDomPageHeaderBytes +
         rest % kDomSlots * kDomRecordBytes;
}
#endif

#if defined(KRAKEN_DOM_RECLAIM) && KRAKEN_DOM_RECLAIM
/* Record reclaim (domain_x64.h, DomRecordReclaim). */
// Where the r7 queue's kill and device return of a device-naming record will
// run; until it exists, reclaiming such a record is a PANIC.
#ifndef KRAKEN_DOM_RECLAIM_R7
#define KRAKEN_DOM_RECLAIM_R7(r) PANIC("reclaim: a device still names the record (no r7 queue)")
#endif
namespace {
uint64_t gReclaimed = 0;  // under the give mutex
// Whether name is an entry of p's children list: every entry, visited or not.
bool OnChain(const DomRecord* p, uint64_t name) {
  uint64_t e = OrdLoad64(&p->children);
  for (uint64_t i = 0; e != 0; ++i) {
    if (i > kWalkBound) PANIC("domains: a children list does not end");
    if (e == name) return true;
    e = OrdLoad64(&At(e)->sibling);
  }
  return false;
}
// Whether a give-link in any taken slot targets name (a link keeps its
// target in its children word).
bool LinkTargets(uint64_t name) {
  const uint32_t n = DomFrameCount();
  for (uint32_t i = 0; i < n; ++i) {
    for (uint64_t p = 0; p < kDomPagesPerFrame; ++p) {
      if ((OrdLoad64(&gDomPageMap[i][p / 64]) >> (p % 64) & 1) == 0) continue;
      auto* h = reinterpret_cast<DomSlabPage*>(OrdLoad64(&gDomFrames[i]) + p * kDomPageBytes);
      if (OrdLoad64(&h->creator) == 0) continue;
      const uint64_t s = OrdLoad64(&h->slots);
      for (uint64_t k = 0; k < kDomSlots; ++k) {
        if ((s >> k & 1) == 0) continue;
        auto* r = reinterpret_cast<const DomRecord*>(reinterpret_cast<uint64_t>(h) + kDomPageHeaderBytes +
                                                     k * kDomRecordBytes);
        if (StateOf(r) == kDomLink && OrdLoad64(&r->children) == name) return true;
      }
    }
  }
  return false;
}
}  // namespace

void DomRecordReclaim(DomRecord* r) {
  if (r == nullptr) PANIC("reclaim: no record");
  if (r == gDomRoot) PANIC("reclaim: the root");
  const uint64_t a = DomNameOf(r);
  KRAKEN_DOM_RECLAIM_STACK_FREE(a)  // its free tier-2 reservations' pages and charge first (stack_x64.h, StackFreeRec)
  GiveLock();
  if (RecordAt(a, 0) != r) PANIC("reclaim: not a record in use");
  if (StateOf(r) != kDomDead) PANIC("reclaim: the record is not DEAD");
  if (!DomDeadAtStart(r, DomCycleStarts())) PANIC("reclaim: no cycle began after the record's death");
  if (OrdLoad64(&r->children) != 0) PANIC("reclaim: the record's children list is not empty");
  if (OnChain(At(CreatorOf(r)), a)) PANIC("reclaim: the record is still on its creator's children list");
  if (LinkTargets(a)) PANIC("reclaim: a give-link still targets the record");
  if (DevMemPassNames(DomRecordIndex(a))) PANIC("reclaim: a freed record still named by a pass");
  if (DomChargeNames(r)) PANIC("reclaim: a stack charge word still names the record");
  if (OrdLoad64(&r->waiters) != 0) PANIC("reclaim: a domain waiter still names the record");
  if (DevMemNamesDomain(a)) KRAKEN_DOM_RECLAIM_R7(r);
  const uint64_t k = DomSlotDiv((a & (kDomPageBytes - 1)) - kDomPageHeaderBytes);
#if !(defined(KRAKEN_DOM_WAIT_NEG) && KRAKEN_DOM_WAIT_NEG == 2)
  DomZero(DomSideOf(r), sizeof(DomSide) / 8);  // its side entry, before the slot goes back (side_keep: kept)
#endif
  DomRecordZero(r);
  const uint64_t old = DomFetchAnd64(&PageOf(a)->slots, ~(uint64_t{1} << k));
  if ((old >> k & 1) == 0) PANIC("reclaim: the slot was free already");
  ++gReclaimed;
  GiveUnlock();
}
uint64_t DomReclaimCount() { return OrdLoad64(&gReclaimed); }
#if defined(KRAKEN_DEVMEM_SELFTEST) && KRAKEN_DEVMEM_SELFTEST
bool DomTestUnlink(DomRecord* r) {
  const uint64_t a = DomNameOf(r);
  if (r == gDomRoot) return false;
  DomRecord* c = At(CreatorOf(r));
  GiveLock();
  const uint64_t next = OrdLoad64(&r->sibling);
  uint64_t e = a;
  bool done = DomCas64(&c->children, &e, next) != 0;
  for (uint64_t i = 0; !done && e != 0; ++i) {
    if (i > kWalkBound) PANIC("domains: a children list does not end");
    DomRecord* x = At(e);
    e = OrdLoad64(&x->sibling);
    if (e == a) {
      DomStore64(&x->sibling, next);
      done = true;
    }
  }
  GiveUnlock();
  return done;
}
#endif
#endif  // KRAKEN_DOM_RECLAIM

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
#endif

#if defined(KRAKEN_DOM_SELFTEST) && KRAKEN_DOM_SELFTEST >= 3
// At the end of the file, so that no line above it moves (the images without the self-test are unchanged).
uint32_t DomTestFillFrames() {
  while (AddFrame()) {
  }
  return DomFrameCount();
}

void DomTestSideLine() {
  const uint32_t frames = DomTestFillFrames();
  uint32_t parts = 0;
  uint64_t pages = 0, zero = 0;
  for (uint32_t j = 0; j < kDomSideFrames; ++j) parts += OrdLoad64(&gDomSide[j]) != 0 ? 1 : 0;  // side frames mapped
  for (uint32_t i = 0; i < frames; ++i) {
    // Every handed-out page's side entries read 0 (the self-test's records have no waits).
    for (uint64_t pg = 0; pg < kDomPagesPerFrame; ++pg) {
      if ((OrdLoad64(&gDomPageMap[i][pg / 64]) >> (pg % 64) & 1) == 0) continue;
      ++pages;
      const auto* e = reinterpret_cast<const uint64_t*>(
          DomSideOf(reinterpret_cast<const DomRecord*>(DomFrameBase(i) + pg * kDomPageBytes + kDomPageHeaderBytes)));
      bool z = true;
      for (uint64_t w = 0; w < kDomSlots * sizeof(DomSide) / 8 && z; ++w) z = e[w] == 0;
      if (z) ++zero;
    }
  }
  DisplayString("domains: side: frames ");
  DisplayUint64(frames);
  DisplayString(" parts ");
  DisplayUint64(parts);
  DisplayString(" pages ");
  DisplayUint64(pages);
  DisplayString(" zero ");
  DisplayUint64(zero);
  DisplayString("\n");
}

#if defined(KRAKEN_HEAL_TIMING) && KRAKEN_HEAL_TIMING
// NewPage takes the first free page in frame order, so the earlier frames' page maps are marked
// full for this one call and then put back (the self-test is the only thread using records here).
// Not safe beside another NewPage: the put-back would erase a page bit taken in that window.
DomRecord* DomTestRecordInLastFrame(uint64_t creator) {
  const uint32_t n = DomTestFillFrames();
  if (n != kDomMaxFrames) return nullptr;
  uint64_t saved[kDomMaxFrames - 1][kDomPagesPerFrame / 64];
  for (uint32_t i = 0; i + 1 < n; ++i) {
    for (uint64_t w = 0; w < kDomPagesPerFrame / 64; ++w) {
      saved[i][w] = OrdLoad64(&gDomPageMap[i][w]);
      DomStore64(&gDomPageMap[i][w], ~uint64_t{0});
    }
  }
  DomRecord* r = NewPage(creator);
  for (uint32_t i = 0; i + 1 < n; ++i) {
    for (uint64_t w = 0; w < kDomPagesPerFrame / 64; ++w) DomStore64(&gDomPageMap[i][w], saved[i][w]);
  }
  const uint64_t a = reinterpret_cast<uint64_t>(r);
  return r != nullptr && a - DomFrameBase(n - 1) < kFrameBytes ? r : nullptr;
}
#endif
#endif

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
/* The kill's hand-off walk (domain_x64.h). At the file's end, so that no line above moves. The mark is
   read by the one asm reader (SlotWindowMark: one MOV, so the TCB reads below come after it: x86 does not
   reorder reads with other reads; its writer SlotChunkPublish raises it after the chunk is mapped, so every slot below it is
   mapped); the base is the constant kSlotWindowBase. Counts per CPU (stat_x64.h: a locked add on the
   caller's CPU's block; a migration only moves a count to another block). */
extern "C" uint64_t SlotWindowMark();  // ord_x64.asm
namespace {
struct alignas(64) DomKillWalkStat { uint64_t walks, slots, handed, spare[5]; };
DomKillWalkStat gDomKillWalk[kMaxCpus];
}  // namespace
// None handed (the walk only counts the victims it would hand off): GLIVE_NEG=no_kill_handoff (row a
// hangs); K5_HANDOFF and K7B, whose self-tests hand the victims off themselves (both build only with
// DOM_SELFTEST=3, build.sh; the K7B clause goes when K7b leaves DOM_SELFTEST=3).
#if (!defined(KRAKEN_GLIVE_NEG) || KRAKEN_GLIVE_NEG != 3) && !(defined(KRAKEN_K5_HANDOFF) && KRAKEN_K5_HANDOFF) && \
    !(defined(KRAKEN_K7B) && KRAKEN_K7B)
#define KRAKEN_DOM_WALK_HANDS 1
#else
#define KRAKEN_DOM_WALK_HANDS 0
#endif
void DomKillHandOffWalk(const SccTcb* self) {
  const uint64_t hi = SlotWindowMark();
  uint64_t handed = 0;
  for (uint64_t s = kSlotWindowBase; s < hi; s += kSlotStride) {
    SccTcb* const t = reinterpret_cast<SccTcb*>(s + kTcbPrefix);
    if (t == self) continue;
    const uint64_t st = OrdLoad64(reinterpret_cast<const uint64_t*>(&t->state));
    if (st < kThreadInit || st > kThreadBlocked || !DomDoomed(t)) continue;
#if KRAKEN_DOM_WALK_HANDS
    DomHandOffVictim(t);
#endif
    ++handed;
  }
  DomKillWalkStat& w = gDomKillWalk[StatCpu()];
  Xadd64(&w.walks, 1);
  Xadd64(&w.slots, (hi - kSlotWindowBase) / kSlotStride);
  Xadd64(&w.handed, handed);
}
void DomKillWalkCounts(uint64_t out[3]) {
  out[0] = StatSum(gDomKillWalk, &DomKillWalkStat::walks);
  out[1] = StatSum(gDomKillWalk, &DomKillWalkStat::slots);
  out[2] = StatSum(gDomKillWalk, &DomKillWalkStat::handed);
}
void DomKillWalkReport() {
  uint64_t c[3];
  DomKillWalkCounts(c);
  DisplayString("domains: K5 kill walks ");
  DisplayUint64(c[0]);
  DisplayString(", slots read ");
  DisplayUint64(c[1]);
  DisplayString(KRAKEN_DOM_WALK_HANDS ? ", handed off " : ", would hand off ");
  DisplayUint64(c[2]);
  DisplayString("\n");
}
#endif

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
/* Carve return (domain_x64.h, DomReturnCarves). At the file's end, so that no line above moves. */
namespace {
uint64_t gCarvesReturned = 0, gCarveBytes = 0;  // under the give mutex (DomXadd64)
uint64_t gCarveWalks = 0, gCarvePages = 0;  // walks run and record-space pages read by them (the walk's cost)
// Whether alloc[] half p of r holds no admission a generation has yet to cover: 0, or decided with
// E_p + 2 <= g (mod 2^31; the half stores E_p + 1 in bits 30:0, decided in bit 31).
bool AllocHalfClosed(const DomRecord* r, uint64_t p, uint64_t g) {
  if (OrdLoad64(&r->alloc[p]) == 0) return true;
  const uint32_t h = static_cast<uint32_t>(OrdLoad64(&r->alloc_ep) >> (32 * p));
  if ((h & 0x80000000u) == 0) return false;  // a claim in flight
  const uint32_t d = (static_cast<uint32_t>(g) - (h & 0x7FFFFFFFu)) & 0x7FFFFFFFu;  // g - (E_p + 1)
  return d >= 1 && d < 0x40000000u;
}
#if defined(KRAKEN_DOM_FREE) && KRAKEN_DOM_FREE
struct FreeCounts { uint64_t freed, carve, children, link, pass, epoch, steps; };
FreeCounts gFree;  // under the give mutex (the walk's)
#endif
bool Returnable(const DomRecord* r, const DomSlabPage* h, uint64_t bit, uint64_t tag, uint64_t g) {
#if defined(KRAKEN_DOM_RETURN_NEG) && KRAKEN_DOM_RETURN_NEG == 5  // DOM_RETURN_NEG=never_return: nothing returned
  return false;
#endif
  if (StateOf(r) != kDomDead || ParentOf(r) == nullptr) return false;
  if (!DomDeadAtStart(r, tag - 1)) return false;
#if !(defined(KRAKEN_DOM_RETURN_NEG) && KRAKEN_DOM_RETURN_NEG == 1) && \
    !(defined(KRAKEN_DOM_FREE_NEG) && KRAKEN_DOM_FREE_NEG == 3)  // return_early, free_reached: not tested
  if (OrdLoad64(&h->reached_ep) == tag && (OrdLoad64(&h->reached) & bit) != 0) return false;
#else
  (void)h, (void)bit;
#endif
  if (OrdLoad64(&r->cepoch) == tag) return false;
#if !(defined(KRAKEN_DOM_RETURN_NEG) && KRAKEN_DOM_RETURN_NEG == 1)
  if (OrdLoad64(&r->held) != 0) return false;
#endif
  if (OrdLoad64(&r->pin) != 0) return false;
#if !(defined(KRAKEN_DOM_RETURN_NEG) && KRAKEN_DOM_RETURN_NEG == 4)  // DOM_RETURN_NEG=alloc_open_ignored: not tested
  if (!AllocHalfClosed(r, 0, g) || !AllocHalfClosed(r, 1, g)) return false;
#else
  (void)g;
#endif
  return !DevMemNamesDomain(DomNameOf(r));
}
}  // namespace
void DomReturnCarves(uint64_t tag) {
  if (tag == 0) {
    KRAKEN_DOM_RET_WALK_END();
    return;
  }
  uint64_t pc[6];
  DomPubCounts(pc);  // pc[0]: the allocation epoch, after this generation's DomPublishEnd
  const uint64_t g = pc[0];
  GiveLock();
  const uint32_t n = DomFrameCount();
  for (uint32_t i = 0; i < n; ++i) {
    for (uint64_t p = 0; p < kDomPagesPerFrame; ++p) {
      if ((OrdLoad64(&gDomPageMap[i][p / 64]) >> (p % 64) & 1) == 0) continue;
      auto* h = reinterpret_cast<DomSlabPage*>(DomFrameBase(i) + p * kDomPageBytes);
      if (OrdLoad64(&h->creator) == 0) continue;
      DomXadd64(&gCarvePages, 1);
      const uint64_t s = OrdLoad64(&h->slots);
      for (uint64_t k = 0; k < kDomSlots; ++k) {
        if ((s >> k & 1) == 0) continue;
        auto* r = reinterpret_cast<DomRecord*>(reinterpret_cast<uint64_t>(h) + kDomPageHeaderBytes + k * kDomRecordBytes);
        if (!Returnable(r, h, uint64_t{1} << k, tag, g)) continue;
        const uint64_t b = OrdLoad64(&r->budget), res = OrdLoad64(&r->reserved), z = OrdLoad64(&r->zombie);
        if (res > b || z > b - res) PANIC("domains: a record's zombie and reserved exceed its budget");
#if defined(KRAKEN_DOM_RETURN_NEG) && KRAKEN_DOM_RETURN_NEG == 2  // DOM_RETURN_NEG=no_reserved_check: reserved not subtracted
        const uint64_t amt = b - z;
#else
        const uint64_t amt = b - res - z;
#endif
        if (amt != 0) {
          Unreserve(ParentOf(r), amt);
          DomXadd64(&r->zombie, amt);
          DomXadd64(&gCarvesReturned, 1);
          DomXadd64(&gCarveBytes, amt);
          KRAKEN_DOM_RET_RETURNED(r, amt, g);
        }
        KRAKEN_DOM_FREE_ONE(r, h, k, g)
      }
    }
  }
  DomXadd64(&gCarveWalks, 1);
  GiveUnlock();
  KRAKEN_DOM_FREE_VETO_AFTER(g, reinterpret_cast<uint64_t>(__builtin_frame_address(0)) + 16)  // above this frame
  KRAKEN_DOM_RET_WALK_END();
}
void DomCarveReport() {
  DisplayString("domains: carves returned ");
  DisplayUint64(OrdLoad64(&gCarvesReturned));
  DisplayString(", bytes 0x");
  DisplayHex(OrdLoad64(&gCarveBytes), 16);
  DisplayString(", walks ");
  DisplayUint64(OrdLoad64(&gCarveWalks));
  DisplayString(", pages read ");
  DisplayUint64(OrdLoad64(&gCarvePages));
#if defined(KRAKEN_DOM_RETURN_TEST) && KRAKEN_DOM_RETURN_TEST
  DisplayString(", returned charged ");
  DisplayUint64(DomRetTestCharged());
#endif
  DisplayString("\n");
  KRAKEN_DOM_FREE_REPORT()
  KRAKEN_DOM_FREE_VETO_REPORT()
}
#endif

#if defined(KRAKEN_DOM_FREE) && KRAKEN_DOM_FREE
/* The record free (domain_x64.h, DOM_FREE), called in the carve return's walk under the give mutex. */
namespace {
// Whether a give-link in any taken slot targets name (a link keeps its target in its children word).
// O(taken slots), run only for a record that passed every cheaper test.
bool LinkTo(uint64_t name) {
  const uint32_t n = DomFrameCount();
  for (uint32_t i = 0; i < n; ++i) {
    for (uint64_t p = 0; p < kDomPagesPerFrame; ++p) {
      if ((OrdLoad64(&gDomPageMap[i][p / 64]) >> (p % 64) & 1) == 0) continue;
      auto* h = reinterpret_cast<const DomSlabPage*>(DomFrameBase(i) + p * kDomPageBytes);
      if (OrdLoad64(&h->creator) == 0) continue;
      const uint64_t s = OrdLoad64(&h->slots);
      for (uint64_t k = 0; k < kDomSlots; ++k) {
        if ((s >> k & 1) == 0) continue;
        auto* r = reinterpret_cast<const DomRecord*>(reinterpret_cast<uint64_t>(h) + kDomPageHeaderBytes +
                                                     k * kDomRecordBytes);
        if (StateOf(r) == kDomLink && OrdLoad64(&r->children) == name) return true;
      }
    }
  }
  return false;
}
// Whether r, just walked by the carve return, may be freed now; a failed test is counted by cause.
bool Freeable(const DomRecord* r, uint64_t g) {
  const uint64_t a = DomNameOf(r);
  if (OrdLoad64(&r->reserved) != 0 || OrdLoad64(&r->zombie) != OrdLoad64(&r->budget)) return ++gFree.carve, false;
  if (OrdLoad64(&r->children) != 0) return ++gFree.children, false;
#if !(defined(KRAKEN_DOM_FREE_NEG) && KRAKEN_DOM_FREE_NEG == 2)  // DOM_FREE_NEG=no_epoch_check: not tested
  if (!DomFreeEpochOk(g, OrdLoad64(&r->hdr))) return ++gFree.epoch, false;
#else
  static_cast<void>(g);
#endif
  if (LinkTo(a)) return ++gFree.link, false;
#if defined(KRAKEN_DOMAINS_OPASS) && KRAKEN_DOMAINS_OPASS
  if (DevMemPassNames(DomRecordIndex(a))) return ++gFree.pass, false;
#endif
  return true;
}
// r off its creator's children list: true if it was on it. The walker counts its steps.
bool Unlink(DomRecord* r) {
  const uint64_t a = DomNameOf(r);
  DomRecord* c = At(CreatorOf(r));
  const uint64_t next = OrdLoad64(&r->sibling);
  uint64_t e = a;
  if (DomCas64(&c->children, &e, next) != 0) return true;
  for (uint64_t i = 0; e != 0; ++i) {
    if (i > kWalkBound) PANIC("domains: a children list does not end");
    ++gFree.steps;
    DomRecord* x = At(e);
    e = OrdLoad64(&x->sibling);
    if (e == a) {
      DomStore64(&x->sibling, next);
      return true;
    }
  }
  return false;
}
}  // namespace
#if defined(KRAKEN_DOM_FREE_VETO) && KRAKEN_DOM_FREE_VETO
/* DOM_FREE_VETO (dom_free_veto_x64.cc): the walk lists each record it would free (one word per taken slot at
   most, on a frame of the kernel's taken once: the record space's slots, 16 frames x 512 pages x 21 slots x 8 B
   = 1.3 MiB, fit one 2 MiB frame);
   DomFreeVetoAfterWalk scans for them with every CPU stopped, then frees each one the scan saw that still passes. */
void DomFreeVetoScan(const uint64_t* names, uint64_t n, uint64_t from);  // dom_free_veto_x64.cc
constexpr uint64_t kVetoPerFrame = (uint64_t{1} << 21) / 8;
uint64_t* gVetoFrame = nullptr;  // the walk's list, one frame taken at the first listing (it holds every slot)
uint64_t gVetoN = 0;  // under the give mutex, then the flipper's alone after the walk
uint64_t* VetoAt(uint64_t i) {
  if (gVetoFrame == nullptr) {
    const uint64_t a = FrameAlloc();
    if (a == 0) PANIC("domains: no frame for the free veto's list");
    gVetoFrame = reinterpret_cast<uint64_t*>(a);
  }
  return &gVetoFrame[i];
}
uint64_t* gVetoList = nullptr;  // the scan's copy, read with the mutex released (another frame, taken once)
#endif
void DomFreeOne(DomRecord* r, DomSlabPage* h, uint64_t k, uint64_t g) {
  if (!Freeable(r, g)) return;
#if defined(KRAKEN_DOM_FREE_VETO) && KRAKEN_DOM_FREE_VETO
  (void)h, (void)k;
  *VetoAt(gVetoN++) = DomNameOf(r);
  return;
#endif
  if (!Unlink(r)) PANIC("domains: a freed record is not on its creator's children list");
  KRAKEN_DOM_FREE_TEST_FREED(OrdLoad64(&r->hdr), g)
  DomRecordZero(r);
  const uint64_t old = DomFetchAnd64(&h->slots, ~(uint64_t{1} << k));
  if ((old >> k & 1) == 0) PANIC("domains: a freed record's slot was free already");
  ++gFree.freed;
}
#if defined(KRAKEN_DOM_FREE_VETO) && KRAKEN_DOM_FREE_VETO
// After the walk's unlock: the listed names scanned with every CPU stopped, then, under the mutex again, each one
// freed if it still passes (a record first passing after the walk waits for the next walk's scan).
void DomFreeVetoAfterWalk(uint64_t g, uint64_t from) {
  const uint64_t n = gVetoN;
  if (n == 0) return;
  if (gVetoList == nullptr) {
    const uint64_t a = FrameAlloc();
    if (a == 0) PANIC("domains: no frame for the free veto's scan list");
    gVetoList = reinterpret_cast<uint64_t*>(a);
  }
  static_assert(kDomMaxFrames * kDomPagesPerFrame * kDomSlots <= kVetoPerFrame, "one walk's list fits one frame");
  const uint64_t m = n;
  for (uint64_t i = 0; i < n; ++i) gVetoList[i] = *VetoAt(i);
  DomFreeVetoScan(gVetoList, m, from);
  GiveLock();
  for (uint64_t i = 0; i < m; ++i) {
    DomRecord* r = reinterpret_cast<DomRecord*>(gVetoList[i]);
    auto* h = reinterpret_cast<DomSlabPage*>(gVetoList[i] & ~(kDomPageBytes - 1));
    const uint64_t k = ((gVetoList[i] & (kDomPageBytes - 1)) - kDomPageHeaderBytes) / kDomRecordBytes;
    if ((OrdLoad64(&h->slots) >> k & 1) == 0 || StateOf(r) != kDomDead || !Freeable(r, g)) continue;
    if (!Unlink(r)) PANIC("domains: a freed record is not on its creator's children list");
    KRAKEN_DOM_FREE_TEST_FREED(OrdLoad64(&r->hdr), g)
    DomRecordZero(r);
    const uint64_t old = DomFetchAnd64(&h->slots, ~(uint64_t{1} << k));
    if ((old >> k & 1) == 0) PANIC("domains: a freed record's slot was free already");
    ++gFree.freed;
  }
  gVetoN = 0;
  GiveUnlock();
}
#endif
void DomFreeReport() {
  const FreeCounts& f = gFree;
  DisplayString("domains: records freed ");
  DisplayUint64(f.freed);
  DisplayString(", skips carve ");
  DisplayUint64(f.carve);
  DisplayString(", children ");
  DisplayUint64(f.children);
  DisplayString(", link ");
  DisplayUint64(f.link);
  DisplayString(", pass ");
  DisplayUint64(f.pass);
  DisplayString(", epoch ");
  DisplayUint64(f.epoch);
  DisplayString(", list steps ");
  DisplayUint64(f.steps);
  DisplayString("\n");
}
#endif

#if defined(KRAKEN_DOM_FREE_TEST) && KRAKEN_DOM_FREE_TEST
/* DOM_FREE_TEST's entry points (dom_free_selftest_x64.cc), each under the give mutex. */
void DomFreeTestCounts(uint64_t out[7]) {
  GiveLock();
  const FreeCounts f = gFree;
  GiveUnlock();
  out[0] = f.freed, out[1] = f.carve, out[2] = f.children, out[3] = f.link, out[4] = f.pass, out[5] = f.epoch;
  out[6] = f.steps;
}
uint64_t DomFreeTestWalks() {
  GiveLock();
  const uint64_t w = OrdLoad64(&gCarveWalks);
  GiveUnlock();
  return w;
}
// Taken record slots in every slab page (links included).
uint64_t DomFreeTestTaken() {
  GiveLock();
  uint64_t n = 0;
  for (uint32_t i = 0; i < DomFrameCount(); ++i)
    for (uint64_t p = 0; p < kDomPagesPerFrame; ++p)
      if ((OrdLoad64(&gDomPageMap[i][p / 64]) >> (p % 64) & 1) != 0)
        n += static_cast<uint64_t>(
            __builtin_popcountll(OrdLoad64(&reinterpret_cast<DomSlabPage*>(DomFrameBase(i) + p * kDomPageBytes)->slots)));
  GiveUnlock();
  return n;
}
#endif

#if defined(KRAKEN_DOM_RETURN_TEST) && KRAKEN_DOM_RETURN_TEST
/* DOM_RETURN_TEST's entry points (dom_return_selftest_x64.cc), each under the give mutex, so that no
   carve return moves a word it reads. */
// The slab pages whose creator is d.
uint64_t DomRetTestPages(const DomRecord* d) {
  GiveLock();
  uint64_t n = 0;
  const uint64_t dn = DomNameOf(d);
  for (uint32_t i = 0; i < DomFrameCount(); ++i)
    for (uint64_t p = 0; p < kDomPagesPerFrame; ++p)
      if ((OrdLoad64(&gDomPageMap[i][p / 64]) >> (p % 64) & 1) != 0 &&
          OrdLoad64(&reinterpret_cast<DomSlabPage*>(DomFrameBase(i) + p * kDomPageBytes)->creator) == dn)
        ++n;
  GiveUnlock();
  return n;
}
namespace {
void SumCarve(void* ctx, DomRecord* c) { *static_cast<uint64_t*>(ctx) += OrdLoad64(&c->budget) - OrdLoad64(&c->zombie); }
}  // namespace
// Both invariants of the carve return at d: reserved(d) = the sum over d's children c of
// (budget(c) - zombie(c)) + 4 KiB x pages(d), reserved(d) <= budget(d), and zombie(d) + reserved(d)
// <= budget(d). out: reserved(d), the sum, pages(d).
bool DomRetTestK2(DomRecord* d, uint64_t out[3]) {
  const uint64_t pages = DomRetTestPages(d);
  GiveLock();
  uint64_t sum = 0;
  DomForEachChild(d, SumCarve, &sum);
  const uint64_t res = OrdLoad64(&d->reserved), b = OrdLoad64(&d->budget), z = OrdLoad64(&d->zombie);
  GiveUnlock();
  out[0] = res, out[1] = sum, out[2] = pages;
  return res == sum + kDomPageBytes * pages && res <= b && z <= b - res;
}
#endif
