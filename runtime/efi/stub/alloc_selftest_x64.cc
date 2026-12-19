// Kraken EFI stub, x86-64: the allocation fast path's self-test (build.sh
// ALLOC_SELFTEST=1; qemu_smoke.py --alloc-test). Untrusted test code.
//
// It runs at boot on the boot CPU, before the unit's thread runs, with
// interrupts off and a TCB of its own in %fs (so that SccRtAlloc's
// UnitReturnAddress has a word to read). In this image runtime.asm's
// SccRtAllocFast goes to AllocSelfTestSlow below where it would go to
// SccRtAlloc, so that the test sees the state at the moment of the
// fallback; outside a probe it goes on to SccRtAlloc as before.
//
// (1) Differential: for each case, the same object through SccRtAllocFast
//     and through SccRtAlloc, each into a slab region first filled with a
//     pattern: the same result offset, the same slab advance, the same
//     charge to the heap use, the same words (zeroes and the header), and
//     no fallback from the fast path.
// (2) Fallbacks: k >= 2^28, u >= 2^59, more than 16 bytes per unit, the
//     slab too small, and the budget refusing u: each reaches the fallback
//     with the slab and the heap use as they were.
// (3) HeapCharge: a charge within the budget adds exactly cells; a refused
//     one adds nothing; a use above the budget refuses even 0.
// One line per check, "alloc selftest: <check>: ok" or ": FAILED", then
// "alloc selftest: done, failures <n>"; then the unit runs as usual.

#include "debug.h"
#include "runtime_x64.h"
#include "stub.h"  // memset
#include "x64.h"
#include "x64_mmu.h"  // AllocatePages

namespace {

uint64_t gFailures = 0;

void Check(bool ok, const char* what) {
  DisplayString("alloc selftest: ");
  DisplayString(what);
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
  if (!ok) ++gFailures;
}

using AllocFn = KRAKEN_SCC_ABI uint64_t (*)(uint64_t, uint64_t, uint64_t);

// The fallback's record: while gProbe is set, a fallback is counted, the
// slab and the heap use are recorded, and it returns kSentinel.
bool gProbe = false;
uint64_t gFallbacks = 0, gSlabAtFallback = 0, gUseAtFallback = 0;
constexpr uint64_t kSentinel = 0x5A5A5A5A5A5A5A5AULL;
constexpr uint64_t kPattern = 0xA5A5A5A5A5A5A5A5ULL;

uint64_t Slab() { return readgsqword(offsetof(Cpu, small_alloc_slab)); }
uint64_t Limit() { return readgsqword(offsetof(Cpu, small_alloc_slab_limit)); }

constexpr uint64_t Header(uint64_t n, uint64_t m) { return 3 | n << 8 | m << 22; }
constexpr uint64_t Bytes(uint64_t n, uint64_t m, uint64_t k) {
  return (8 * (1 + k * (n + m)) + 15) & ~uint64_t{15};
}

struct Out {
  uint64_t off, advance, charged, fallbacks;
};

// One allocation through fn, its region first filled with kPattern; the
// region's words go to words[0 .. bytes/8).
Out Run(AllocFn fn, uint64_t h, uint64_t k, uint64_t u, uint64_t bytes, uint64_t* words) {
  uint64_t slab = Slab();
  for (uint64_t i = 0; i < bytes / 8 + 2; ++i) reinterpret_cast<uint64_t*>(slab)[i] = kPattern;
  uint64_t use = HeapUse(), f = gFallbacks;
  uint64_t r = fn(h, k, u);
  Out o = {r - slab, Slab() - slab, HeapUse() - use, gFallbacks - f};
  for (uint64_t i = 0; i < bytes / 8 + 2; ++i) words[i] = reinterpret_cast<uint64_t*>(slab)[i];
  return o;
}

// A fallback probe: fn must reach the fallback with nothing changed.
bool Falls(uint64_t h, uint64_t k, uint64_t u) {
  uint64_t slab = Slab(), use = HeapUse(), f = gFallbacks;
  gProbe = true;
  uint64_t r = SccRtAllocFast(h, k, u);
  gProbe = false;
  return r == kSentinel && gFallbacks == f + 1 && gSlabAtFallback == slab &&
         gUseAtFallback == use && Slab() == slab && HeapUse() == use;
}

}  // namespace

extern "C" KRAKEN_SCC_ABI uint64_t AllocSelfTestSlow(uint64_t h, uint64_t k, uint64_t u) {
  ++gFallbacks;
  gSlabAtFallback = Slab();
  gUseAtFallback = HeapUse();
  if (gProbe) return kSentinel;
  return SccRtAlloc(h, k, u);
}

void AllocSelfTest() {
  uint64_t rflags;
  __asm__ volatile("pushfq\n  popq %0\n  cli" : "=r"(rflags)::"memory");
  const uint64_t old_fs = rdmsr(kFsBaseMSR);
  auto* tcb = reinterpret_cast<SccTcb*>(AllocatePages(1));
  memset(tcb, 0, 4096);
  static uint64_t ret_word = 0;
  reinterpret_cast<uint64_t*>(tcb)[0] = reinterpret_cast<uint64_t>(tcb);  // SccTcb::self
  tcb->gprs.rsp = reinterpret_cast<uint64_t>(&ret_word);
  wrmsr(kFsBaseMSR, reinterpret_cast<uint64_t>(tcb));
  DisplayString("alloc selftest: start\n");

  // (1) The differential.
  struct Case {
    uint64_t n, m, k, extra;
  };
  static const Case cases[] = {{0, 0, 0, 0},   {1, 0, 1, 0},    {0, 1, 1, 0},     {2, 1, 1, 1},
                               {0, 3, 2, 0},   {5, 5, 7, 3},    {100, 20, 3, 0},  {1, 1, 1000, 0},
                               {7, 0, 0, 5},   {16383, 0, 1, 0}, {0, 16383, 1, 0}, {3, 4, 4096, 2}};
  static uint64_t wf[40000], ws[40000];
  bool same = true, nofall = true, header = true;
  uint64_t n_cases = 0;
  for (const Case& c : cases) {
    uint64_t bytes = Bytes(c.n, c.m, c.k), u = bytes / 16 + c.extra;
    uint64_t h = Header(c.n, c.m);
    if (bytes / 8 + 2 > sizeof wf / 8 || bytes + 32 > Limit() - Slab()) {
      same = false;
      continue;
    }
    Out of = Run(&SccRtAllocFast, h, c.k, u, bytes, wf);
    Out os = Run(&SccRtAlloc, h, c.k, u, bytes, ws);
    bool eq = of.off == os.off && of.advance == os.advance && of.charged == os.charged &&
              of.advance == bytes && of.charged == u;
    for (uint64_t i = 0; i < bytes / 8 + 2; ++i) eq = eq && wf[i] == ws[i];
    // The fast path's own words: zero but the header, the pattern after.
    uint64_t t = 8 * c.k * c.m;
    for (uint64_t i = 0; i < bytes / 8; ++i)
      header = header && wf[i] == (i == t / 8 ? (h | c.k << 36) : 0);
    header = header && wf[bytes / 8] == kPattern && of.off == t + 8;
    nofall = nofall && of.fallbacks == 0 && os.fallbacks == 0;
    same = same && eq;
    ++n_cases;
  }
  Check(n_cases == sizeof cases / sizeof cases[0], "differential: every case run");
  Check(same, "differential: fast and C++ paths: same offset, slab advance, charge and words");
  Check(header, "differential: zeroed bytes, the header after the k m trace words, nothing past");
  Check(nofall, "differential: the fast path took no fallback");

  // (2) The fallbacks, nothing charged or bumped before them.
  Check(Falls(Header(1, 0), uint64_t{1} << 28, 100), "fallback: k = 2^28");
  Check(Falls(Header(1, 0), 1, uint64_t{1} << 59), "fallback: u = 2^59");
  Check(Falls(Header(1, 0), 1, 0), "fallback: 16 bytes for 0 units");
  Check(Falls(Header(4, 0), 1, 2), "fallback: 48 bytes for 2 units");
  {
    uint64_t limit = Limit();
    writegsqword(offsetof(Cpu, small_alloc_slab_limit), Slab() + 32);
    bool ok = Falls(Header(4, 0), 1, 100);  // 48 bytes, 32 left
    bool fits = SccRtAllocFast(Header(2, 0), 1, 2) != kSentinel;  // 32 bytes: fits exactly
    writegsqword(offsetof(Cpu, small_alloc_slab_limit), limit);
    Check(ok, "fallback: the slab 16 bytes short");
    Check(fits, "fast path: an object that fills the slab exactly");
  }
  {
    uint64_t budget = HeapBudget(), use = HeapUse();
    HeapSetBudget(use + 5);
    bool refused = Falls(Header(1, 0), 1, 6);
    uint64_t f = gFallbacks;
    bool at = SccRtAllocFast(Header(1, 0), 1, 5) != kSentinel && HeapUse() == use + 5 &&
              gFallbacks == f;
    bool full = Falls(Header(1, 0), 1, 1);
    HeapSetBudget(use);  // use + 5 > budget now: the borrow case
    bool over = Falls(Header(0, 0), 0, 1);
    HeapSetBudget(budget);
    Check(refused, "fallback: the budget 1 unit short");
    Check(at, "fast path: a charge that reaches the budget exactly");
    Check(full, "fallback: the budget used up");
    Check(over, "fallback: the use above the budget");
  }

  // (3) HeapCharge.
  {
    uint64_t budget = HeapBudget(), use = HeapUse();
    HeapSetBudget(use + 10);
    bool a = HeapCharge(4) && HeapUse() == use + 4;
    bool b = !HeapCharge(7) && HeapUse() == use + 4;
    bool c = HeapCharge(6) && HeapUse() == use + 10;
    bool d = HeapCharge(0) && !HeapCharge(1) && HeapUse() == use + 10;
    HeapSetBudget(use);
    bool e = !HeapCharge(0) && HeapUse() == use + 10;
    HeapSetBudget(budget);
    Check(a && b && c && d && e, "HeapCharge: within the budget exactly cells, refused nothing");
  }

  DisplayString("alloc selftest: done, failures ");
  DisplayUint64(gFailures);
  DisplayString("\n");
  wrmsr(kFsBaseMSR, old_fs);
  __asm__ volatile("pushq %0\n  popfq" ::"r"(rflags) : "memory", "cc");
}
