/*
 * Kraken EFI stub, x86-64: the slice drill (build.sh MARKQ_SELFTEST=5, the DOMAINS collecting marker image
 * only), in place of the raw unit's main thread. One array of kElems elements of m = 6
 * trace words, each element holding one domain-pointer pair (the name at trace word 6k + 1, its target at
 * 6k + 2) whose name is a live test domain's and whose target is a small object charged to it. The array is
 * held by the marker's kernel roots (MarkqSliceTestRoots); its targets only by its pairs. Its 1200 trace words
 * are scanned as slices (marktrace_x64.cc, SliceStep), and every slice of it reports its range here
 * (MarkqSliceTestRange). At the term of the first generation that began after the array was built
 * (MarkqSliceTestTerm), the drill counts that generation's slices of the array, the pairs a cut fell inside,
 * the targets left unmarked, and whether the generation's publication was EXACT, and prints one line:
 *   markq selftest: slices across pairs: slices S, pairs split X, targets unmarked U, inexact I: ok|FAILED
 * ok iff S >= 2, X = 0, U = 0 and I = 0. Then the unit exits with 0.
 */
#include "debug.h"
#include "dom_alloc_x64.h"
#include "domain_x64.h"
#include "gc_driver_x64.h"
#include "marker_x64.h"
#include "marktrace_x64.h"
#include "ord_x64.h"
#include "runtime_x64.h"
#include "thread_x64.h"
#include "windows_x64.h"
#include "x64.h"

extern uint64_t gTicksPerSecond;  // stub_x64.cc
void DomTestDropAllowance();      // dom_alloc_x64.cc: this CPU's allowance back to its record
[[noreturn]] KRAKEN_SCC_ABI void SccRtExitProcess(uint64_t status);  // runtime_x64.cc

namespace {
constexpr uint64_t kElems = 200, kM = 6, kDoms = 4;
constexpr uint64_t kObjTag = 7, kArrayKind = uint64_t{1} << 3;
constexpr unsigned kHeaderNShift = 8, kHeaderMShift = 22;

uint64_t gArr = 0, gArrRec = 0;  // the array's base (colour stripped) and its record's name; the kernel roots' entry
uint64_t gTarget[kElems];
uint64_t gRanges = 0, gSplit = 0;  // this generation's slices of the array and pairs cut, Xadd64 from any scanner
uint64_t gArmed = 0;               // 1: built; 2: a term seen since, so the next generation began after the build
uint64_t gDone = 0, gS = 0, gX = 0, gU = 0, gI = 0;

uint64_t Ld(const uint64_t* p) { return OrdLoad64(p); }
SccTcb* Self() {
  SccTcb* t;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(t));
  return t;
}
void Wear(DomRecord* d) {  // ACTING := d (nullptr: back to HOME), the allowance given back: the next refill charges d
  OrdStore64(&Self()->acting, d != nullptr ? DomNameOf(d) : 0);
  DomTestDropAllowance();
}
uint64_t Strip(uint64_t v) { return (v >> 47) == 0 ? v & ~kColourMask : v; }
uint64_t* TraceWord(uint64_t b, uint64_t j) { return reinterpret_cast<uint64_t*>(b - 16 - 8 * j); }
void Line(uint64_t s, uint64_t x, uint64_t u, uint64_t i, bool ok) {
  DisplayString("markq selftest: slices across pairs: slices ");
  DisplayUint64(s);
  DisplayString(", pairs split ");
  DisplayUint64(x);
  DisplayString(", targets unmarked ");
  DisplayUint64(u);
  DisplayString(", inexact ");
  DisplayUint64(i);
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
}
}  // namespace

void MarkqSliceTestRoots() {
  const uint64_t a = Ld(&gArr);
  if (a != 0) MarkObjectUnder(a, Ld(&gArrRec));
}

void MarkqSliceTestRange(uint64_t b, uint64_t j0, uint64_t j1, uint64_t trace, uint64_t split) {
  (void)j0, (void)j1, (void)trace;
  if (b != Ld(&gArr)) return;
  Xadd64(&gRanges, 1);
  if (split != 0) Xadd64(&gSplit, split);
}

// The flipper, at generation gen's term (after its publication): nothing scans until the next flip.
void MarkqSliceTestTerm(uint64_t gen) {
  (void)gen;
  const uint64_t armed = Ld(&gArmed), s = Ld(&gRanges), x = Ld(&gSplit);
  OrdStore64(&gRanges, 0);
  OrdStore64(&gSplit, 0);
  if (armed == 1) {
    OrdStore64(&gArmed, 2);
    return;
  }
  if (armed != 2 || Ld(&gDone) != 0) return;
  uint64_t u = 0;
  for (uint64_t k = 0; k < kElems; ++k)
    if (!MarkTest(gTarget[k] - 8)) ++u;
  uint64_t c[6];
  DomPubCounts(c);  // c[0] the epoch, c[1] the last EXACT one's + 1: equal iff this publication was EXACT
  gS = s, gX = x, gU = u, gI = c[1] == c[0] ? 0 : 1;
  OrdStore64(&gDone, 1);
}

KRAKEN_SCC_ABI void MarkqSliceSelfTestMain(SccTcb* me, const SccStartBlock*) {
  DomRecord* root = DomRecordOfName(Ld(&me->home));
  DomRecord* dArr = nullptr;
  DomRecord* d[kDoms] = {};
  bool made = root != nullptr && DomNew(root, true, 1 << 20, &dArr) == kDomOk;
  for (uint64_t i = 0; made && i < kDoms; ++i) made = DomNew(root, true, 1 << 20, &d[i]) == kDomOk;
  if (made) {
    // Each object is made and placed in one masked section: this kernel-code thread holds no unit object across
    // an interrupt-enabled point, and kernel code allocates only with interrupts masked in a collecting image.
    Wear(dArr);
    uint64_t fl = IrqSaveCli();
    const uint64_t a = Strip(SccRtAlloc(kObjTag | kArrayKind | kM << kHeaderMShift, kElems, 1 + kElems * kM));
    for (uint64_t j = 0; j < kElems * kM; ++j) *TraceWord(a, j) = 0;
    OrdStore64(&gArrRec, DomNameOf(dArr));
    OrdStore64(&gArr, a);
    IrqRestore(fl);
    for (uint64_t k = 0; k < kElems; ++k) {
      DomRecord* const r = d[k % kDoms];
      Wear(r);
      fl = IrqSaveCli();
      const uint64_t t = SccRtAlloc(kObjTag | uint64_t{1} << kHeaderNShift, 1, 2);
      gTarget[k] = Strip(t);
      OrdStore64(TraceWord(a, kM * k + 2), t);          // the target first: a scan that sees the name reads it
      OrdStore64(TraceWord(a, kM * k + 1), DomNameOf(r));
      IrqRestore(fl);
    }
    Wear(nullptr);
    OrdStore64(&gArmed, 1);
  }
  // The drill's own allocations are too few to reach the driver's pace, so it asks for the cycles itself: one
  // raise every 10 ms until a generation that began after the build has ended (a raise while one is pending
  // coalesces).
  const uint64_t end = rdtsc() + 60 * gTicksPerSecond, gap = gTicksPerSecond / 100;
  uint64_t next = 0;
  while (made && Ld(&gDone) == 0 && rdtsc() < end) {
    if (rdtsc() >= next) {
      GcRaise(kGcRaisePace);
      next = rdtsc() + gap;
    }
    cpu_relax();
  }
  const bool done = made && Ld(&gDone) != 0;
  if (!made) DisplayString("markq selftest info: the test domains or objects were not made\n");
  if (made && !done) DisplayString("markq selftest info: no generation ended within 60 s of the build\n");
  Line(gS, gX, gU, gI, done && gS >= 2 && gX == 0 && gU == 0 && gI == 0);
  SccRtExitProcess(0);
}
