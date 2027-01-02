/*
 * Kraken EFI stub, x86-64: the record free self-test (build.sh DOM_FREE_TEST=1, with DOM_FREE=1, only in the
 * DOMAINS marker image; qemu_smoke.py --dom-free-test), in place of the raw unit's main thread. The marker drives
 * every cycle and each walk of the carve return frees what DOM_FREE allows (domain_x64.cc, DomFreeOne); this file
 * begins and ends none. Every domain it makes runs no thread. One line per check, "dom free test: <row>: ok" or
 * ": FAILED", info lines "dom free test info: ...", then "dom free test: done, failures <n>", and the unit exits
 * with 0. The hooks (debug.h, KRAKEN_DOM_FREE_TEST_*) log each free's epoch margin, name the test's root words for
 * the marker's phase 2 and mark generations overflowed for the reach tag.
 */
#include "debug.h"
#include "dom_alloc_x64.h"
#include "domain_x64.h"
#include "marker_dom_x64.h"
#include "ord_x64.h"
#include "runtime_x64.h"
#include "thread_x64.h"
#include "x64.h"

extern uint64_t gTicksPerSecond;  // stub_x64.cc
[[noreturn]] KRAKEN_SCC_ABI void SccRtExitProcess(uint64_t status);  // runtime_x64.cc
// domain_x64.cc's test entry points (DOM_FREE_TEST), each under the give mutex.
void DomFreeTestCounts(uint64_t out[7]);  // freed, skips carve, children, link, pass, epoch, list steps
uint64_t DomFreeTestWalks();              // the carve return's walks run
uint64_t DomFreeTestTaken();              // taken record slots in every slab page

namespace {
uint32_t gFailed = 0;
void Check(const char* what, bool ok) {
  DisplayString("dom free test: ");
  DisplayString(what);
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
  if (!ok) ++gFailed;
}
void Info(const char* what, uint64_t a, uint64_t b) {
  DisplayString("dom free test info: ");
  DisplayString(what);
  DisplayString(" ");
  DisplayUint64(a);
  DisplayString(" ");
  DisplayUint64(b);
  DisplayString("\n");
}
uint64_t Ld(const uint64_t* p) { return OrdLoad64(p); }
uint64_t Ms(uint64_t ms) { return gTicksPerSecond / 1000 * ms; }
void BusyMs(uint64_t ms) {
  const uint64_t end = rdtsc() + Ms(ms);
  while (rdtsc() < end) cpu_relax();
}
uint64_t Freed() {
  uint64_t c[7];
  DomFreeTestCounts(c);
  return c[0];
}
uint64_t Skips(uint32_t i) {
  uint64_t c[7];
  DomFreeTestCounts(c);
  return c[i];
}
// Waits until k more walks have run (60 s bound); false on the bound.
bool WaitWalks(uint64_t k) {
  const uint64_t want = DomFreeTestWalks() + k, end = rdtsc() + Ms(60000);
  while (DomFreeTestWalks() < want) {
    if (rdtsc() > end) return false;
    BusyMs(1);
  }
  return true;
}
// Waits until the free count reaches n, at most k walks; whether it did.
bool WaitFreed(uint64_t n, uint64_t k) {
  for (uint64_t i = 0; i < k && Freed() < n; ++i)
    if (!WaitWalks(1)) return false;
  return Freed() >= n;
}

// ---- The hooks' state ----
uint64_t gWord[4] = {};      // the test's root words (phase 2 names each)
uint64_t gMarginMin = ~uint64_t{0};  // the least (epoch - death stamp) at a free, 32-bit
uint64_t gMarginN = 0;       // frees logged
uint64_t gForceOverflow = 0;  // the overflow arm's mark
}  // namespace

void DomFreeTestFreed(uint64_t hdr, uint64_t g) {
  const uint64_t m = static_cast<uint32_t>(static_cast<uint32_t>(g) - static_cast<uint32_t>(hdr >> 32));
  if (m < Ld(&gMarginMin)) OrdStore64(&gMarginMin, m);
  OrdStore64(&gMarginN, Ld(&gMarginN) + 1);
}
bool DomFreeTestOverflow() { return Ld(&gForceOverflow) != 0; }
void DomFreeTestWords(void (*f)(uint64_t name)) {
  for (uint64_t& w : gWord)
    if (const uint64_t v = Ld(&w)) f(v);
}

namespace {
SccTcb* gMe = nullptr;  // the test's thread (DomFreeTestSelf)
DomRecord* gRoot = nullptr;
bool New(DomRecord* p, uint64_t b, DomRecord** c) { return DomNew(p, true, b, c) == kDomOk; }
bool Kill(DomRecord* c) { return DomKill(c, c, gMe) == kDomOk; }

// churn: 64 rounds of a thread-free child made, killed and freed; the taken slots stay flat (the missed-release
// tooth: a record never freed adds a slot a round).
void ArmChurn() {
  DomRecord* p = nullptr;
  bool ok = New(gRoot, 1 << 20, &p);
  uint64_t at8 = 0, rounds = 0;
  const uint64_t f0 = Freed();
  for (; ok && rounds < 64; ++rounds) {
    DomRecord* d = nullptr;
    const uint64_t f = Freed();
    ok = New(p, 64 << 10, &d) && Kill(d) && WaitFreed(f + 1, 8);
    if (rounds == 7) at8 = DomFreeTestTaken();
  }
  const uint64_t at64 = ok ? DomFreeTestTaken() : 0;
  Info("churn: rounds, records freed", rounds, Freed() - f0);
  Info("churn: taken slots at round 8, at round 64", at8, at64);
  Check("churn: 64 children freed, taken slots at round 64 equal to round 8",
        ok && rounds == 64 && Freed() - f0 >= 64 && at8 != 0 && at64 == at8);
}

// nested: A (child of P), B (child of A), C (child of B), thread-free; kill A. C, which made no page, is freed. B
// made a slab page for C, so reserved(B) keeps its 4 KiB and B's carve return leaves that residue; A keeps B's
// page's 4 KiB (B's budget - zombie) and its own page's. Until the page return, both are held (a carve skip each
// walk: the stated limit).
void ArmNested() {
  DomRecord *p = nullptr, *a = nullptr, *b = nullptr, *c = nullptr;
  bool ok = New(gRoot, 1 << 20, &p) && New(p, 512 << 10, &a) && New(a, 128 << 10, &b) && New(b, 32 << 10, &c);
  const uint64_t f0 = Freed();
  ok = ok && Kill(a) && WaitFreed(f0 + 1, 2 + 2);
  const uint64_t c0 = Skips(1), f1 = Freed();
  ok = ok && WaitWalks(4);
  Info("nested: records freed, carve skips in 4 walks after", f1 - f0, Skips(1) - c0);
  Info("nested: reserved(A), reserved(B)", ok ? Ld(&a->reserved) : 0, ok ? Ld(&b->reserved) : 0);
  Check("nested: C freed within 4 walks of the kill; A and B held by their pages' reservations",
        ok && f1 - f0 == 1 && Freed() == f1 && Skips(1) - c0 >= 2 * 4 && Ld(&a->reserved) == 2 * kDomPageBytes &&
            Ld(&b->reserved) == kDomPageBytes);
}

// handle: a root word names dead D; D is not freed while it is named, and is freed after.
void ArmHandle() {
  DomRecord *p = nullptr, *d = nullptr;
  bool ok = New(gRoot, 1 << 20, &p) && New(p, 64 << 10, &d);
  if (ok) OrdStore64(&gWord[0], DomNameOf(d));
  const uint64_t f0 = Freed();
  ok = ok && Kill(d) && WaitWalks(4);
  const bool held = Freed() == f0;
  OrdStore64(&gWord[0], 0);
  ok = ok && WaitFreed(f0 + 1, 2 + 2);
  Check("handle: not freed across 4 walks while a root word names it, freed within 4 after", ok && held);
}

// link: D given to B adds a give-link on B's list that names D; D, killed, is not freed while the link lives
// (a link is a record the collector does not free yet: stated, the link skip counted).
void ArmLink() {
  DomRecord *p = nullptr, *q = nullptr, *d = nullptr;
  bool ok = New(gRoot, 1 << 20, &p) && New(gRoot, 1 << 20, &q) && New(p, 64 << 10, &d) &&
            DomGive(gRoot, d, q) == kDomOk;
  const uint64_t f0 = Freed(), l0 = Skips(3);
  ok = ok && Kill(d) && WaitWalks(4);
  Info("link: records freed, link skips", Freed() - f0, Skips(3) - l0);
  Check("link: not freed across 4 walks while a give-link names it, the link skip counted",
        ok && Freed() == f0 && Skips(3) > l0);
}

// overflow: the test marks each generation's heal set as having lost a name (the reach tag's hook); D, otherwise
// freeable, is not freed in any of them (no walk runs), and is freed after the mark clears. The hook shows the
// gate's wiring; a real full log is not made here.
void ArmOverflow() {
  DomRecord *p = nullptr, *d = nullptr;
  bool ok = New(gRoot, 1 << 20, &p) && New(p, 64 << 10, &d);
  OrdStore64(&gForceOverflow, 1);
  const uint64_t f0 = Freed(), s0 = MarkDomStart();
  ok = ok && Kill(d);
  const uint64_t end = rdtsc() + Ms(60000);
  while (ok && MarkDomStart() < s0 + 5) {
    if (rdtsc() > end) ok = false;
    BusyMs(1);
  }
  const bool held = Freed() == f0;
  OrdStore64(&gForceOverflow, 0);
  ok = ok && WaitFreed(f0 + 1, 2 + 2);
  Check("overflow: not freed while 5 generations start marked overflowed, freed within 4 walks after", ok && held);
}

// epoch: kills at a walk's end, where a death can be dead at a start while the epoch is its stamp + 1; every free
// is at its stamp + 2 or later.
void ArmEpoch() {
  DomRecord* p = nullptr;
  bool ok = New(gRoot, 1 << 20, &p);
  const uint64_t e0 = Skips(5), n0 = Ld(&gMarginN);
  for (uint32_t i = 0; ok && i < 16; ++i) {
    DomRecord* d = nullptr;
    ok = New(p, 16 << 10, &d);
    const uint64_t w = DomFreeTestWalks(), end = rdtsc() + Ms(60000);
    while (ok && DomFreeTestWalks() == w) {
      if (rdtsc() > end) ok = false;
      cpu_relax();
    }
    const uint64_t f = Freed();
    ok = ok && Kill(d) && WaitFreed(f + 1, 6);
  }
  Info("epoch: frees logged, the least epoch margin at a free", Ld(&gMarginN) - n0, Ld(&gMarginMin));
  Info("epoch: epoch skips", Skips(5) - e0, 0);
  Check("epoch: every free at its death stamp + 2 or later, an epoch skip counted",
        ok && Ld(&gMarginN) > n0 && Ld(&gMarginMin) >= 2 && Skips(5) > e0);
}

// stamp: DomFreeEpochOk on DomDeadHdr-form words, no epoch moved (32-bit difference; a wrap never frees early).
void ArmStamp() {
  struct Row {
    uint64_t e_dead, e_now;
    bool free;
  };
  constexpr uint64_t k32 = uint64_t{1} << 32;
  const Row rows[] = {{5, 5, false},          {5, 6, false},           {5, 7, true},
                      {0xFFFFFFFF, 0xFFFFFFFF, false}, {0xFFFFFFFF, k32, false}, {0xFFFFFFFF, k32 + 1, true},
                      {0xFFFFFFFE, k32, true}, {0, k32, false},         {0, k32 + 1, false},
                      {0, k32 + 2, true}};
  bool ok = true;
  for (const Row& r : rows) {
    const uint64_t hdr = (r.e_dead & 0xFFFFFFFF) << 32 | kDomDead;
    if (DomFreeEpochOk(r.e_now, hdr) != r.free) {
      ok = false;
      Info("stamp: wrong at death, now", r.e_dead, r.e_now);
    }
  }
  Check("stamp: the 32-bit margin table", ok);
}
}  // namespace

const SccTcb* DomFreeTestSelf() { return gMe; }

KRAKEN_SCC_ABI void DomFreeSelfTestMain(SccTcb* me, const SccStartBlock*) {
  gMe = me;
  gRoot = DomRecordOfName(Ld(&me->home));
  const bool made = gRoot != nullptr && WaitWalks(2);
  Check("setup: the root and the marker's walks", made);
  if (made) {
    ArmStamp();
    ArmChurn();
    ArmNested();
    ArmHandle();
    ArmLink();
    ArmOverflow();
    ArmEpoch();
  }
  DisplayString("dom free test: done, failures ");
  DisplayUint64(gFailed);
  DisplayString("\n");
  SccRtExitProcess(0);
}
