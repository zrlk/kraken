/*
 * Kraken EFI stub, x86-64: the DOMAINS K7a self-test (build.sh DOMAINS=1 DOM_SELFTEST=6):
 * the marker core (domgc_x64.h) over C-built heaps, at boot after
 * the K1 self-test (DomainInit). Each check prints "domains: K7a: <check>: ok" or ": FAILED", then
 * "domains: K7a self-test ok" or "... FAILED (n)".
 *
 * The heaps are arenas of scc-format objects (header 111 | n << 8 | m << 22 | len << 36, trace word
 * j at base - 16 - 8j) with a bases bitmap, and C-built roots and threads (DomGcThread): no scc
 * program, no frame pairs from maps (K7b). A killed domain's objects are overwritten with a trap
 * pattern (kPoison, no header, no base, no record name), the harness's stand-in for POISON_FREED:
 * a marker that reads a dead target (FR_NEG=heal_before_dead_test) meets the pattern and FAILs.
 */
#include "dom_gc_selftest_x64.h"

#include "debug.h"
#include "devmem_x64.h"   // DevMemPoolRange
#include "domain_x64.h"
#include "domgc_x64.h"
#include "stub.h"     // memset
#include "windows_x64.h"  // kColours, kColourShift
#include "x64_mmu.h"  // AllocatePages

namespace {

constexpr uint64_t kPoison = 0xDEADDEADDEADDEA8ull;
constexpr uint64_t kArenaPages = 8;
uint32_t gFailed = 0;

// 2b's writer (domgc_x64.h, gDomGcPairProbe): once, the pair's name word
// (at cell + 8) changed to another record's name.
uint64_t gNameWriterRan = 0, gNameWriterTo = 0;
void NameWriter(uint64_t cell) {
  if (gNameWriterRan++ == 0) *reinterpret_cast<uint64_t*>(cell + 8) = gNameWriterTo;
}

void Check(const char* what, bool ok) {
  DisplayString("domains: K7a: ");
  DisplayString(what);
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
  if (!ok) ++gFailed;
}

struct Arena {
  DomGcHeap h;
  uint64_t cur;
};

void NewArena(Arena* a) {
  uint64_t bytes = kArenaPages * 4096;
  a->h.lo = AllocatePages(kArenaPages);
  a->h.hi = a->h.lo + bytes;
  uint64_t bits = bytes / 8, words = bits / 64 + 1;
  uint64_t meta = (2 * words * 8 + (bits + 1) * 8 + 4095) / 4096;
  uint64_t m = AllocatePages(meta);
  memset(reinterpret_cast<void*>(m), 0, meta * 4096);
  memset(reinterpret_cast<void*>(a->h.lo), 0, bytes);
  a->h.bases = reinterpret_cast<uint64_t*>(m);
  a->h.marks = a->h.bases + words;
  a->h.owner = reinterpret_cast<DomRecord**>(a->h.marks + words);
  a->cur = a->h.lo;
}

// An object with m trace words and n scalar words (len 1): its base. Its size in *bytes.
uint64_t Obj(Arena* a, uint64_t m, uint64_t n, uint64_t* bytes = nullptr) {
  uint64_t sz = (8 * (1 + m + n) + 15) & ~uint64_t{15};
  uint64_t p = a->cur;
  a->cur += sz;
  if (a->cur > a->h.hi) PANIC("K7a self-test: arena full");
  uint64_t b = p + 8 * m + 8;
  reinterpret_cast<uint64_t*>(b)[-1] = 7 | (n << 8) | (m << 22) | (uint64_t{1} << 36);
  uint64_t k = (b - a->h.lo) / 8;
  a->h.bases[k / 64] |= uint64_t{1} << (k % 64);
  if (bytes != nullptr) *bytes = sz;
  return b;
}
void SetT(uint64_t b, uint64_t j, uint64_t v) { reinterpret_cast<uint64_t*>(b - 16)[-static_cast<int64_t>(j)] = v; }
uint64_t GetT(uint64_t b, uint64_t j) { return reinterpret_cast<uint64_t*>(b - 16)[-static_cast<int64_t>(j)]; }
// A DCell (header after the trace region): (0, 3), name at trace 1, target at trace 2.
uint64_t Cell(Arena* a, uint64_t name, uint64_t target, uint64_t* bytes = nullptr) {
  uint64_t b = Obj(a, 3, 0, bytes);
  SetT(b, 1, name);
  SetT(b, 2, target);
  return b;
}
void Poison(uint64_t b) {
  uint64_t h = reinterpret_cast<uint64_t*>(b)[-1];
  uint64_t n = (h >> 8) & 0x3FFF, m = (h >> 22) & 0x3FFF;
  uint64_t* lo = reinterpret_cast<uint64_t*>(b - 8 - 8 * m);
  for (uint64_t i = 0; i < 1 + m + n; ++i) lo[i] = kPoison;
}
bool Marked(const Arena& a, uint64_t b) {
  uint64_t k = (b - a.h.lo) / 8;
  return (a.h.marks[k / 64] >> (k % 64) & 1) != 0;
}
DomRecord* Owner(const Arena& a, uint64_t b) { return a.h.owner[(b - a.h.lo) / 8]; }

DomGcThread Thread(DomRecord* home, DomRecord* acting, const uint64_t* words, uint64_t n) {
  DomGcThread t;
  memset(&t, 0, sizeof(t));
  t.home = home;
  t.acting = acting;
  t.slot_bytes = 4096;
  t.stack_bytes = 16384;
  t.words = words;
  t.n_words = n;
  return t;
}
DomGcRoot ThreadRoot(DomGcThread* t) {
  DomGcRoot r;
  memset(&r, 0, sizeof(r));
  r.kind = kDomGcThread;
  r.thread = t;
  return r;
}
DomGcRoot WordRoot(DomGcRootKind k, uint64_t w, DomRecord* rec = nullptr) {
  DomGcRoot r;
  memset(&r, 0, sizeof(r));
  r.kind = k;
  r.word = w;
  r.rec = rec;
  return r;
}
DomGcRoot PairRoot(DomRecord* d, uint64_t target, bool scoped) {
  DomGcRoot r;
  memset(&r, 0, sizeof(r));
  r.kind = kDomGcFramePair;
  r.name = DomNameOf(d);
  r.target = target;
  r.scoped = scoped ? 1 : 0;
  return r;
}
// The slab pages of the records rs (distinct), and the bytes those pages charge to `creator`.
uint64_t PageOfRec(const DomRecord* r) { return DomNameOf(r) & ~(kDomPageBytes - 1); }
void PagesOf(DomRecord* const* rs, uint64_t n, const DomRecord* creator, uint64_t* pages, uint64_t* bytes) {
  *pages = 0;
  *bytes = 0;
  for (uint64_t i = 0; i < n; ++i) {
    bool seen = false;
    for (uint64_t j = 0; j < i; ++j) seen |= PageOfRec(rs[j]) == PageOfRec(rs[i]);
    if (seen) continue;
    ++*pages;
    const DomSlabPage* pg = reinterpret_cast<const DomSlabPage*>(PageOfRec(rs[i]));
    if (pg->creator == DomNameOf(creator)) *bytes += kDomPageBytes;
  }
}
DomRecord* New(uint64_t budget) {
  DomRecord* d = nullptr;
  if (DomNew(DomRoot(), true, budget, &d) != kDomOk) PANIC("K7a self-test: newDomain");
  return d;
}

}  // namespace

void DomGcSelfTest() {
  DomRecord* root = DomRoot();
  DomRecord* A = New(1 << 20);
  DomRecord* B = New(1 << 20);
  DomRecord* C = New(1 << 20);
  DomRecord* D = New(1 << 20);
  DomRecord* E = New(1 << 20);
  constexpr uint64_t kSlot = 4096 + 16384;

  // ---- 1. a live pair, the touched list ----
  Arena h1;
  NewArena(&h1);
  uint64_t sb2, sb1, sc, sh;
  uint64_t b2 = Obj(&h1, 0, 1, &sb2);
  uint64_t b1 = Obj(&h1, 1, 0, &sb1);
  SetT(b1, 0, b2);
  uint64_t cA = Cell(&h1, DomNameOf(B), b1, &sc);
  uint64_t hA = Obj(&h1, 1, 0, &sh);
  SetT(hA, 0, cA);
  uint64_t w1[1] = {hA};
  DomGcThread t1 = Thread(A, nullptr, w1, 1);
  DomGcBegin(&h1.h, true);
  DomGcAddRoot(ThreadRoot(&t1));
  DomGcDrain();
  DomGcStats s = DomGcEnd();
  Check("live pair: the holder graph under HOME, the target graph under the named record (S2 order)",
        s.errors == 0 && s.pairs_live == 1 && Owner(h1, hA) == A && Owner(h1, cA) == A &&
            Owner(h1, b1) == B && Owner(h1, b2) == B &&
            DomGcCharge(A, s.start) == sh + sc + kSlot && DomGcCharge(B, s.start) == sb1 + sb2);
  // K7a c2: the thread root edges A (and A's parent, the root), the pair edges B
  DomRecord* r1[3] = {A, B, root};
  uint64_t p1, by1;
  PagesOf(r1, 3, root, &p1, &by1);
  Check("record edges: the name's slab page charged whole to its creator once per cycle",
        s.pages_charged == p1 && DomGcCharge(root, s.start) == by1);
  DomRecord* tl[8];
  uint64_t nt = DomGcTouched(tl, 8);
  bool hasA = false, hasB = false, hasR = false;
  for (uint64_t i = 0; i < nt; ++i) {
    hasA |= tl[i] == A;
    hasB |= tl[i] == B;
    hasR |= tl[i] == root;
  }
  Check("touched list: each charged record once (A, B, the root)", nt == 3 && hasA && hasB && hasR);
  Check("collisions: none", s.collisions == 0);

  // ---- 2. kill C: dead pairs, release, the read-only oracle ----
  Arena h2;
  NewArena(&h2);
  uint64_t c2 = Obj(&h2, 0, 1);
  uint64_t c1 = Obj(&h2, 1, 0);
  SetT(c1, 0, c2);
  uint64_t c3 = Obj(&h2, 0, 1);
  uint64_t cell1 = Cell(&h2, DomNameOf(C), c1);
  uint64_t cell2 = Cell(&h2, DomNameOf(C), c3);
  uint64_t hold = Obj(&h2, 2, 0);
  SetT(hold, 0, cell1);
  SetT(hold, 1, cell2);
  Check("kill C: kDomOk", DomKill(root, C, nullptr) == kDomOk);
  Poison(c1);
  Poison(c2);
  Poison(c3);
  uint64_t w2[1] = {hold};
  DomGcThread t2 = Thread(A, nullptr, w2, 1);
  DomGcBegin(&h2.h, false);
  Check("dead_at_start: C dead at the first cycle starting after its kill; A alive",
        DomDeadAtStart(C, DomCycleStarts()) && !DomDeadAtStart(A, DomCycleStarts()));
  DomGcAddRoot(ThreadRoot(&t2));
  DomGcDrain();
  s = DomGcEnd();
  Check("DOM_RELEASE=0, the read-only oracle: dead pairs' targets unmarked, cells untouched",
        s.errors == 0 && s.pairs_dead == 2 && s.released == 0 && !Marked(h2, c1) && !Marked(h2, c2) &&
            !Marked(h2, c3) && GetT(cell1, 1) == DomNameOf(C) && GetT(cell1, 2) == c1);
  DomGcBegin(&h2.h, true);
  DomGcAddRoot(ThreadRoot(&t2));
  DomGcDrain();
  s = DomGcEnd();
  Check("dead pair: the target never followed, no packet under the dead record (S3, S6)",
        s.errors == 0 && s.s6 == 0 && !Marked(h2, c1) && !Marked(h2, c2) && !Marked(h2, c3));
  Check("record release (4c): both heap cells nulled by cmpxchg16b ({0, 0})",
        s.released == 2 && GetT(cell1, 1) == 0 && GetT(cell1, 2) == 0 && GetT(cell2, 1) == 0 &&
            GetT(cell2, 2) == 0);

  // ---- 2b. a pair's name changed between Scan's read of it and the pair's load ----
  Arena h2b;
  NewArena(&h2b);
  uint64_t tg2b = Obj(&h2b, 0, 1);
  uint64_t cell2b = Cell(&h2b, DomNameOf(C), tg2b);
  gNameWriterRan = 0;
  gNameWriterTo = DomNameOf(A);
  gDomGcPairProbe = &NameWriter;
  DomGcBegin(&h2b.h, false);
  DomGcAddRoot(WordRoot(kDomGcStatic, cell2b));
  DomGcDrain();
  s = DomGcEnd();
  gDomGcPairProbe = nullptr;
  Check("a pair whose name changes between the classifying read and the 16-byte load: FAIL, not followed (negative)",
        gNameWriterRan == 1 && s.errors == 1 && s.pairs_dead == 0 && s.pairs_live == 0 &&
            GetT(cell2b, 1) == DomNameOf(A) && !Marked(h2b, tg2b));

  // ---- 3. FAILs: a misaligned dead pair, a name as the last trace word ----
  Arena h3;
  NewArena(&h3);
  uint64_t mis = Obj(&h3, 3, 0);  // name at trace 0, target at trace 1: granule base - 24
  SetT(mis, 0, DomNameOf(C));
  SetT(mis, 1, 0);
  DomGcBegin(&h3.h, true);
  DomGcAddRoot(WordRoot(kDomGcStatic, mis));
  DomGcDrain();
  s = DomGcEnd();
  Check("a dead pair whose cell is not 16-byte aligned: FAIL, never skipped (negative)",
        s.errors == 1 && s.released == 0 && GetT(mis, 0) == DomNameOf(C));
  Arena h4;
  NewArena(&h4);
  uint64_t last = Obj(&h4, 1, 0);
  SetT(last, 0, DomNameOf(B));
  DomGcBegin(&h4.h, true);
  DomGcAddRoot(WordRoot(kDomGcStatic, last));
  DomGcDrain();
  s = DomGcEnd();
  Check("a pair's name as the object's last trace word: FAIL (M1', negative)", s.errors == 1);

  // ---- 4. roots: ACTING/HOME, a dead HOME, slots, ThreadId, frame pairs ----
  Arena h5;
  NewArena(&h5);
  uint64_t x1 = Obj(&h5, 0, 1), x2 = Obj(&h5, 0, 1), x3 = Obj(&h5, 0, 1), x4 = Obj(&h5, 0, 1);
  uint64_t y1 = Obj(&h5, 0, 1), y2 = Obj(&h5, 0, 1), y3 = Obj(&h5, 0, 1);
  uint64_t wa[1] = {x1}, wb[1] = {x2}, wc[1] = {x3}, wd[1] = {x4};
  DomGcThread tb = Thread(A, B, wa, 1);   // mid-build of B
  DomGcThread td = Thread(A, C, wb, 1);   // mid-build of the dead C
  DomGcThread tc = Thread(C, nullptr, wc, 1);  // a thread of the dead C
  DomGcThread tdd = Thread(D, nullptr, wd, 1);
  DomGcThread tsp = Thread(D, nullptr, nullptr, 0);
  tsp.spawned_epoch = DomCycleStarts() + 2;  // spawned in the coming cycle (start + 1)
  DomGcThread tdead = Thread(C, nullptr, nullptr, 0);
  DomGcRoot idr = WordRoot(kDomGcThreadId, 0);
  idr.thread = &tdd;
  idr.holder = B;
  DomGcRoot idd = WordRoot(kDomGcThreadId, 0);
  idd.thread = &tdead;
  idd.holder = E;
  DomGcBegin(&h5.h, true);
  DomGcAddRoot(ThreadRoot(&tb));
  DomGcAddRoot(ThreadRoot(&td));
  DomGcAddRoot(ThreadRoot(&tc));
  DomGcAddRoot(ThreadRoot(&tdd));
  DomGcAddRoot(idr);  // a ThreadId of a live thread already charged: no second charge
  DomGcAddRoot(ThreadRoot(&tsp));
  DomGcAddRoot(idd);
  DomGcAddRoot(WordRoot(kDomGcSpawnEnv, y2, C));  // an r5 env of the dead C: skipped
  DomGcAddRoot(PairRoot(C, y1, true));
  DomGcAddRoot(PairRoot(C, y2, false));
  DomGcAddRoot(PairRoot(B, y3, false));
  DomGcDrain();
  s = DomGcEnd();
  Check("mid-build: frames charged to ACTING; with ACTING dead_at_start, to HOME (no packet under it)",
        s.errors == 0 && Owner(h5, x1) == B && Owner(h5, x2) == A && s.s6 == 0);
  Check("HOME dead_at_start: the thread and an r5 env of its domain are skipped (S1)",
        !Marked(h5, x3) && s.roots_skipped == 2);
  Check("TCB slot and stack class: charged once per cycle; not for a thread spawned this cycle",
        s.slots_charged == 3 && tsp.slot_epoch == 0 && DomGcCharge(D, s.start) == kSlot + 16);
  Check("ThreadId of a dead domain's thread: the committed slot charged to the holder (E2)",
        s.slots_to_holder == 1 && DomGcCharge(E, s.start) == 4096);
  Check("frame pairs: dead + scoped -> the target under the dead record (S6 exception); dead + "
        "unscoped -> name only; live -> the target under its record",
        Marked(h5, y1) && Owner(h5, y1) == C && !Marked(h5, y2) && Owner(h5, y3) == B);

  // ---- 5. 100 cycles x 3 domains, lazy reset, collisions ----
  Arena h6;
  NewArena(&h6);
  uint64_t tally[3] = {0, 0, 0};
  uint64_t wq[3][4];
  DomRecord* dom3[3] = {A, B, D};
  DomGcThread tq[3];
  for (int d = 0; d < 3; ++d) {
    uint64_t prev = 0;
    for (int i = 0; i < 4; ++i) {  // a chain of 4 per domain, plus the root words
      uint64_t sz;
      uint64_t o = Obj(&h6, 1, (uint64_t)(d + i), &sz);
      SetT(o, 0, prev);
      prev = o;
      tally[d] += sz;
      wq[d][i] = 0;
    }
    wq[d][0] = prev;
    tq[d] = Thread(dom3[d], nullptr, wq[d], 4);
  }
  bool exact = true;
  uint64_t worst = 0;
  for (int c = 0; c < 100; ++c) {
    DomGcBegin(&h6.h, true);
    for (int d = 0; d < 3; ++d) DomGcAddRoot(ThreadRoot(&tq[d]));
    DomGcDrain();
    s = DomGcEnd();
    for (int d = 0; d < 3; ++d) {
      uint64_t ch = DomGcCharge(dom3[d], s.start), want = tally[d] + kSlot;
      uint64_t diff = ch > want ? ch - want : want - ch;
      if (diff > worst) worst = diff;
      exact = exact && diff == 0 && s.errors == 0 && s.collisions == 0;
    }
  }
  Check("100 cycles x 3 domains: |charge(D) - admitted(D)| <= A_cyc(D) = 0 (W = 1, B_pkt = 0, no "
        "allocation during a cycle)",
        exact && worst == 0);
  Check("lazy reset: a record charged earlier but untouched this cycle reads 0",
        DomGcCharge(E, s.start) == 0 && OrdLoad64(&E->charge_cur) != 0);
  Arena h7;
  NewArena(&h7);
  uint64_t z = Obj(&h7, 0, 1);
  uint64_t wz[1] = {z};
  DomGcThread za = Thread(A, nullptr, wz, 1), zb = Thread(B, nullptr, wz, 1);
  DomGcBegin(&h7.h, true);
  DomGcAddRoot(ThreadRoot(&za));
  DomGcAddRoot(ThreadRoot(&zb));
  DomGcDrain();
  s = DomGcEnd();
  Check("collision counter: 1 for an object reached under two records (its positive control)",
        s.collisions == 1);

  // ---- 6. K7a c2: record liveness from every root, the parent edge, r4 ----
  // F is reached ONLY by its own thread (no handle, no pair): its record lives and its slab page is
  // charged to its creator once; with K7_NEG=1 (the HOME edge dropped) neither holds.
  DomRecord* F = New(1 << 20);
  DomRecord* G = nullptr;
  if (DomNew(F, true, 1 << 16, &G) != kDomOk) PANIC("K7a self-test: newDomain under F");
  Arena h8;
  NewArena(&h8);
  uint64_t fo = Obj(&h8, 0, 1);
  uint64_t wf[1] = {fo};
  DomGcThread tf = Thread(F, nullptr, wf, 1);
  DomGcBegin(&h8.h, true);
  DomGcAddRoot(ThreadRoot(&tf));
  DomGcDrain();
  s = DomGcEnd();
  DomRecord* r6[2] = {F, root};
  uint64_t p6, by6;
  PagesOf(r6, 2, root, &p6, &by6);
  Check("liveness: a domain reached only by its thread: its record edge taken, its creator's page "
        "charged once (X1, audit A1)",
        s.errors == 0 && s.record_edges == 2 && s.pages_charged == p6 && DomGcCharge(root, s.start) == by6);
  // G (a child of F) reached only by a handle: G lives and so does its parent F; the root
  // (F's parent) too, so the edge walk takes 3 records; F's and G's pages are charged to their creators
  DomGcBegin(&h8.h, true);
  DomGcAddRoot(WordRoot(kDomGcHandle, DomHandleOf(G)));
  DomGcDrain();
  s = DomGcEnd();
  DomRecord* r7[3] = {G, F, root};
  uint64_t p7, byr, byf;
  PagesOf(r7, 3, root, &p7, &byr);
  PagesOf(r7, 3, F, &p7, &byf);
  Check("liveness: a child keeps its parent alive: G -> F -> the root, each page once",
        s.errors == 0 && s.record_edges == 3 && s.pages_charged == p7 && byf == kDomPageBytes &&
            DomGcCharge(root, s.start) == byr && DomGcCharge(F, s.start) == byf);
  // r4: a bound line's owner record lives (STRONG); no heap charge to it
  DomGcRoot lo = WordRoot(kDomGcLineOwner, 0, D);
  DomGcBegin(&h8.h, true);
  DomGcAddRoot(lo);
  DomGcDrain();
  s = DomGcEnd();
  Check("liveness: r4, a line's owner record lives (strong), no heap charge to it",
        s.errors == 0 && s.record_edges == 2 && DomGcCharge(D, s.start) == 0);
  // a dead_at_start child does not keep its parent alive: C was killed in part 2
  DomGcBegin(&h8.h, true);
  DomGcAddRoot(WordRoot(kDomGcHandle, DomHandleOf(C)));
  DomGcDrain();
  s = DomGcEnd();
  Check("liveness: a dead_at_start record's edge stops at it (no parent edge)",
        s.errors == 0 && s.record_edges == 1);

  // The edge walk stops at a record already reached this cycle: a chain of depth 48 under the root
  // and 100 pairs into its leaf visit each of the 49 records once (the leaf and its 47 ancestors
  // below the root, and the root), the same as one pair would.
  {
    DomRecord* ch[48];
    DomRecord* p = root;
    bool made = true;
    for (int i = 0; i < 48 && made; ++i) {
      made = DomNew(p, true, (uint64_t{48} - i) * kDomPageBytes * 2, &ch[i]) == kDomOk;
      p = ch[i];
    }
    Arena hc;
    NewArena(&hc);
    uint64_t one = Obj(&hc, 0, 1);
    uint64_t holder = Obj(&hc, 100, 0);
    for (uint64_t j = 0; j < 100; ++j) SetT(holder, j, Cell(&hc, DomNameOf(ch[47]), one));
    DomGcBegin(&hc.h, true);
    DomGcAddRoot(WordRoot(kDomGcStatic, holder));
    DomGcDrain();
    s = DomGcEnd();
    Check("edge walk: 100 pairs into the leaf of a depth-48 chain: each record visited once (49)",
          made && s.errors == 0 && s.pairs_live == 100 && s.record_edges == 49);
  }

  // Device-memory words: a pool address in EVERY colour, as a heap trace
  // word and as an ordinary root word, is device memory (counted, never followed, never a FAIL); one
  // word just past the pool is not (the negative control: FAIL).
  {
    uint64_t plo, phi;
    DevMemPoolRange(&plo, &phi);
    Arena hd;
    NewArena(&hd);
    uint64_t ob = Obj(&hd, kColours, 0);
    for (uint64_t c = 0; c < kColours; ++c) SetT(ob, c, (plo + 64 * c) | (c << kColourShift));
    DomGcBegin(&hd.h, true);
    DomGcAddRoot(WordRoot(kDomGcStatic, ob));
    for (uint64_t c = 0; c < kColours; ++c) DomGcAddRoot(WordRoot(kDomGcStatic, (phi - 8) | (c << kColourShift)));
    DomGcDrain();
    s = DomGcEnd();
    Check("device memory: a pool word in each of the 8 colours, heap trace word and root word: counted, "
          "never followed, no FAIL",
          plo < phi && s.errors == 0 && s.devmem == 2 * kColours && Marked(hd, ob));
    DomGcBegin(&hd.h, true);
    DomGcAddRoot(WordRoot(kDomGcStatic, phi | (uint64_t{5} << kColourShift)));
    DomGcDrain();
    s = DomGcEnd();
    Check("device memory: the word just past the pool is not device memory: FAIL (negative)",
          (phi < hd.h.lo || phi >= hd.h.hi) && s.errors == 1 && s.devmem == 0);
  }

  // ---- 7. record-only roots: victims and stack charges, in the second phase ----
  // V is killed and held only by a victim's HOME word; W is live and named only by a stack-charge
  // word; X is reached in the first phase (a handle) and named again by a charge word; a cleared
  // charge word names nothing. The victim's stack word (vo) must not be traced.
  {
    DomRecord* V = New(1 << 20);
    DomRecord* W = New(1 << 20);
    DomRecord* X = New(1 << 20);
    bool killed = DomKill(root, V, nullptr) == kDomOk;
    Arena hv;
    NewArena(&hv);
    uint64_t vo = Obj(&hv, 0, 1);
    uint64_t wv[1] = {vo};
    DomGcThread tv = Thread(V, nullptr, wv, 1);
    DomGcBegin(&hv.h, true);
    DomGcAddRoot(WordRoot(kDomGcHandle, DomHandleOf(X)));
    DomGcPhase2();
    DomGcRoot vr = WordRoot(kDomGcVictim, DomNameOf(V));
    vr.thread = &tv;
    DomGcAddRoot(vr);
    DomGcAddRoot(WordRoot(kDomGcStackCharge, DomNameOf(W)));
    DomGcAddRoot(WordRoot(kDomGcStackCharge, DomNameOf(X)));
    DomGcAddRoot(WordRoot(kDomGcStackCharge, 0));
    DomGcDrain();
    s = DomGcEnd();
    DomRecord* vl[4];
    uint64_t nv = DomGcVictimOnly(vl, 4);
    bool hasV = false, hasW = false, hasX = false;
    for (uint64_t i = 0; i < nv; ++i) {
      hasV |= vl[i] == V;
      hasW |= vl[i] == W;
      hasX |= vl[i] == X;
    }
    Check("record-only victim root: a killed record held only by a victim's HOME lives and is listed as "
          "held only by victims; the victim's words are not traced, nothing is charged to it",
          killed && hasV && !Marked(hv, vo) && DomGcCharge(V, s.start) == 0 && s.victim_roots == 1 &&
              s.errors == 0);
    Check("record-only stack-charge root: a record named only by a charge word lives and is listed; one "
          "reached in the first phase is not; a cleared word names none",
          hasW && !hasX && nv == 2 && s.charge_roots == 3 && s.record_edges == 4 &&
              DomGcCharge(W, s.start) == 0 && s.errors == 0);
    // record_edges 4: X and its parent root (first phase), V, W (root already reached).
  }

  // ---- 8. the second phase's parent walk: P (a child of root) and Q (a child of P) ----
  // The first phase reaches only U and root; a charge word on Q reaches Q and then P, which
  // nothing else holds: both are listed.
  {
    DomRecord* U = New(1 << 20);
    DomRecord* P = New(1 << 20);
    DomRecord* Q = nullptr;
    bool made = DomNew(P, true, 1 << 16, &Q) == kDomOk && Q != nullptr;
    Arena hp;
    NewArena(&hp);
    DomGcBegin(&hp.h, true);
    DomGcAddRoot(WordRoot(kDomGcHandle, DomHandleOf(U)));
    DomGcPhase2();
    if (made) DomGcAddRoot(WordRoot(kDomGcStackCharge, DomNameOf(Q)));
    DomGcDrain();
    s = DomGcEnd();
    DomRecord* pl[4];
    uint64_t np = DomGcVictimOnly(pl, 4);
    bool hasP = false, hasQ = false;
    for (uint64_t i = 0; i < np; ++i) {
      hasP |= pl[i] == P;
      hasQ |= pl[i] == Q;
    }
    Check("record-only parent walk: a charge word on W, whose parent P nothing reached in the first "
          "phase, lists W and P",
          made && hasP && hasQ && np == 2 && s.victim_only == 2 && s.record_edges == 4 && s.errors == 0);
  }

  // ---- 9, 10. the phase contract: a record-only root before the second phase, and an ordinary
  // root in it, are refused (a FAIL each, counted in errors) and not taken ----
  {
    DomRecord* Z = New(1 << 20);
    Arena hz;
    NewArena(&hz);
    DomGcBegin(&hz.h, true);
    DomGcAddRoot(WordRoot(kDomGcStackCharge, DomNameOf(Z)));
    DomGcPhase2();
    DomGcDrain();
    s = DomGcEnd();
    Check("phase contract: a victim or stack-charge root before the second phase is refused (a FAIL), "
          "not taken",
          s.errors == 1 && s.charge_roots == 0 && s.record_edges == 0 && s.victim_only == 0);
    DomRecord* Y = New(1 << 20);
    DomGcBegin(&hz.h, true);
    DomGcPhase2();
    DomGcAddRoot(WordRoot(kDomGcHandle, DomHandleOf(Y)));
    DomGcDrain();
    s = DomGcEnd();
    Check("phase contract: an ordinary root in the second phase is refused (a FAIL), its record not "
          "reached",
          s.errors == 1 && s.record_edges == 0 && s.victim_only == 0);
  }

  if (gFailed == 0) {
    DisplayString("domains: K7a self-test ok\n");
  } else {
    DisplayString("domains: K7a self-test FAILED (");
    DisplayUint64(gFailed);
    DisplayString(")\n");
  }
}
