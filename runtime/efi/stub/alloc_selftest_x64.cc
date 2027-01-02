// Kraken EFI stub, x86-64: the allocation fast path's self-test (build.sh
// ALLOC_SELFTEST=1; qemu_smoke.py --alloc-test). Untrusted test code.
//
// It runs at boot on the boot CPU, before the unit's thread runs, with
// interrupts off and a TCB of its own in %fs (so that SccRtAlloc's
// UnitReturnAddress has a word to read). In this image alloc_fast_x64.asm's
// SccRtAllocFast goes to AllocSelfTestSlow below where it would go to
// SccRtAlloc, so that the test sees the state at the moment of the
// fallback; outside a probe it goes on to SccRtAlloc as before.
//
// (1) Differential: for each case, the same object through SccRtAllocFast
//     and through SccRtAlloc, each into a slab region first filled with a
//     pattern: the same result offset, the same slab advance (the object's
//     16-rounded bytes, also when 16u is more: the slab is the heap budget,
//     runtime_x64.h), the same words (zeroes and the header), and no
//     fallback from the fast path.
// (2) Fallbacks: k >= 2^28, u >= 2^59, more than 16 bytes per unit, the
//     slab too small for the object, and the slab's limit (the budget)
//     16 bytes short of the object, reached or below the slab: each reaches
//     the fallback with the slab as it was; an object whose bytes reach the
//     budget exactly fits.
// One line per check, "alloc selftest: <check>: ok" or ": FAILED", then
// "alloc selftest: done, failures <n>"; then the unit runs as usual.

#include "debug.h"
#include "ord_x64.h"  // OrdLoad64, OrdStore64
#include "runtime_x64.h"
#include "stub.h"  // memset
#include "x64.h"
#include "x64_mmu.h"  // AllocatePages
#include "zero_x64.h"  // ZeroNewBlock, ZeroRun: the refills with the zero wait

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
// slab is recorded, and it returns kSentinel.
bool gProbe = false;
uint64_t gFallbacks = 0, gSlabAtFallback = 0;
constexpr uint64_t kSentinel = 0x5A5A5A5A5A5A5A5AULL;
constexpr uint64_t kPattern = 0xA5A5A5A5A5A5A5A5ULL;

// This CPU's block (x64.h, Cpu::alloc_block): the cursor the paths bump.
AllocBlock* Blk() { return reinterpret_cast<AllocBlock*>(readgsqword(offsetof(Cpu, alloc_block))); }
uint64_t Slab() { return OrdLoad64(&Blk()->cur); }
uint64_t Limit() { return OrdLoad64(&Blk()->lim); }
// A block with room for `bytes` (a new one if this one has less).
bool Room(uint64_t bytes) { return bytes <= Limit() - Slab() || (ZeroNewBlock(bytes) && bytes <= Limit() - Slab()); }

constexpr uint64_t Header(uint64_t n, uint64_t m) { return 3 | n << 8 | m << 22; }
constexpr uint64_t Bytes(uint64_t n, uint64_t m, uint64_t k) {
  return (8 * (1 + k * (n + m)) + 15) & ~uint64_t{15};
}

struct Out {
  uint64_t off, advance, fallbacks;
};

// One allocation through fn, its region first filled with kPattern; the
// region's words go to words[0 .. bytes/8).
Out Run(AllocFn fn, uint64_t h, uint64_t k, uint64_t u, uint64_t bytes, uint64_t* words) {
  uint64_t slab = Slab();
  for (uint64_t i = 0; i < bytes / 8 + 2; ++i) reinterpret_cast<uint64_t*>(slab)[i] = kPattern;
  uint64_t f = gFallbacks;
  uint64_t r = fn(h, k, u);
  Out o = {r - slab, Slab() - slab, gFallbacks - f};
  for (uint64_t i = 0; i < bytes / 8 + 2; ++i) words[i] = reinterpret_cast<uint64_t*>(slab)[i];
  return o;
}

// A fallback probe: fn must reach the fallback with nothing changed.
bool Falls(uint64_t h, uint64_t k, uint64_t u) {
  uint64_t slab = Slab(), f = gFallbacks;
  gProbe = true;
  uint64_t r = SccRtAllocFast(h, k, u);
  gProbe = false;
  return r == kSentinel && gFallbacks == f + 1 && gSlabAtFallback == slab && Slab() == slab;
}

}  // namespace

extern "C" KRAKEN_SCC_ABI uint64_t AllocSelfTestSlow(uint64_t h, uint64_t k, uint64_t u) {
  ++gFallbacks;
  gSlabAtFallback = Slab();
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
  // Interrupts are off for the whole test, so no interrupt entry finds a probe in the routine's window and
  // sends it to the window's exit (entry.asm, RSEQ_KWIN): that would read as one of the fallbacks below.
  // This CPU's window count (Cpu::rseq_kwin), the same before and after, shows it.
  const uint64_t kwin0 = readgsqword(offsetof(Cpu, rseq_kwin));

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
    if (bytes / 8 + 2 > sizeof wf / 8 || !Room(bytes + 32)) {
      same = false;
      continue;
    }
    Out of = Run(&SccRtAllocFast, h, c.k, u, bytes, wf);
    if (!Room(bytes + 32)) {  // each path's object in a block with room for it and the pattern after
      same = false;
      continue;
    }
    Out os = Run(&SccRtAlloc, h, c.k, u, bytes, ws);
    bool eq = of.off == os.off && of.advance == os.advance && of.advance == bytes;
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
  Check(same, "differential: fast and C++ paths: same offset, slab advance (the 16-rounded bytes) and words");
  Check(header, "differential: zeroed bytes, the header after the k m trace words, nothing past");
  Check(nofall, "differential: the fast path took no fallback");

  // (2) The fallbacks, nothing bumped before them.
  Check(Falls(Header(1, 0), uint64_t{1} << 28, 100), "fallback: k = 2^28");
  Check(Falls(Header(1, 0), 1, uint64_t{1} << 59), "fallback: u = 2^59");
  Check(Falls(Header(1, 0), 1, 0), "fallback: 16 bytes for 0 units");
  Check(Falls(Header(4, 0), 1, 2), "fallback: 48 bytes for 2 units");
  {
    bool room = Room(64);
    uint64_t limit = Limit();
    OrdStore64(&Blk()->lim, Slab() + 32);  // the block 32 bytes from its end, for the fast path only
    bool ok = room && Falls(Header(4, 0), 1, 3);  // 48 bytes, 3 units, 32 left
    bool fits = room && SccRtAllocFast(Header(2, 0), 1, 3) != kSentinel;  // 32 bytes, 3 units (48 at 16u): fits exactly
    OrdStore64(&Blk()->lim, limit);
    Check(ok, "fallback: the slab 16 bytes short");
    Check(fits, "fast path: an object that fills the slab exactly");
  }
  {
    // The block's end as the budget: 80 bytes left (the fast path only reads lim). One source unit
    // per word and the header, so 16u is twice the bytes: the budget is met in bytes.
    bool room = Room(96);
    uint64_t limit = Limit(), s0 = Slab();
    OrdStore64(&Blk()->lim, s0 + 80);
    bool refused = Falls(Header(11, 0), 1, 12);  // 96 bytes
    uint64_t f = gFallbacks;
    bool at = SccRtAllocFast(Header(9, 0), 1, 10) != kSentinel && Slab() == s0 + 80 &&  // 80 bytes
              gFallbacks == f;
    bool full = Falls(Header(1, 0), 1, 1);
    OrdStore64(&Blk()->lim, Slab() - 16);  // cur past lim: the borrow case
    bool over = Falls(Header(0, 0), 0, 1);
    OrdStore64(&Blk()->lim, limit);
    Check(room && refused, "fallback: the budget 16 bytes short of the object");
    Check(room && at, "fast path: an object whose bytes reach the budget exactly");
    Check(full, "fallback: the budget used up");
    Check(over, "fallback: the slab above its limit");
  }
  Check(readgsqword(offsetof(Cpu, rseq_kwin)) == kwin0, "no probe sent to the window's exit by an interrupt");

  DisplayString("alloc selftest: done, failures ");
  DisplayUint64(gFailures);
  DisplayString("\n");
  wrmsr(kFsBaseMSR, old_fs);
  __asm__ volatile("pushq %0\n  popfq" ::"r"(rflags) : "memory", "cc");
}
