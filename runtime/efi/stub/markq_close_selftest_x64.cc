/*
 * Kraken EFI stub, x86-64: the close drills (markq_x64.cc's seal; build.sh MARKQ_SELFTEST=3 or 4, the DOMAINS
 * collecting marker image only; qemu_smoke.py --markq cla / clb / clbd), in place of the raw unit's main thread.
 * Untrusted, test builds only.
 *
 * The thread makes X, an object of one trace word, and Y, a small object X's word refers to, both charged to one
 * test domain. X is held by the marker's kernel roots (MarkqCloseTestRoots) and Y only through X. The thread is
 * kernel code, whose stack the marker does not walk (MarkCheckpoint), so X has no other root. In the first
 * generation that began after they were made (armed), the roots leave X alone, and the drill's point appends it
 * (MarkObjectUnder, on the flipper's CPU) once, so X and Y live only if that append is not lost:
 *   3 (close a): the append runs in MarkqTryTerminate, interrupts on (the push masks itself), after the count delta
 *       passed and before the seal round, so that CPU's queued count moved and its seal must read dirty. Prints
 *         markq selftest: close a: held H, seal dirty D, late L: ok|FAILED
 *       H: 1 if the append queued X; D: the seal rounds that read dirty from the append to the term; L: the late
 *       sum at the commit. ok iff H >= 1, D >= 1, L = 0, and X and Y marked at the term.
 *   4 (close b): the seal round reads every CPU but the flipper's dirty (forced) until the append is held; the
 *       append runs after that round, before the clearing round, masked, on the flipper's CPU, and only if that CPU
 *       reads sealed (else the next round retries), so it counts late there, and the clearing round must zero it.
 *       Prints
 *         markq selftest: close b: held H, scanned S, late L: ok|FAILED
 *       H: 1 if the append found its CPU sealed and queued X; S: 1 if Y is marked at the term (X was scanned); L:
 *       the late sum at the commit. ok iff H >= 1, S >= 1, L = 0, and X marked. With MARKQ_NEG=pool_dry (every
 *       spill finds no chunk) the append is also treated as finding its ring full, so it takes the spill path
 *       and goes to the backstop; the repair pushes X during or after the abort, and the line reads
 *       `close b (backstop)`.
 * Then the unit exits with 0. With one CPU the forced dirty has no CPU to use: 4 appends X before the seal round
 * (so X is kept) and reads H = 0.
 */
#include "debug.h"
#include "dom_alloc_x64.h"
#include "domain_x64.h"
#include "gc_driver_x64.h"
#include "marker_x64.h"
#include "markq_x64.h"
#include "marktrace_x64.h"
#include "ord_x64.h"
#include "runtime_x64.h"
#include "thread_x64.h"
#include "windows_x64.h"
#include "x64.h"

extern uint64_t gTicksPerSecond;  // stub_x64.cc
extern "C" uint32_t gCpuCount;    // stub_x64.cc
void DomTestDropAllowance();      // dom_alloc_x64.cc: this CPU's allowance back to its record
[[noreturn]] KRAKEN_SCC_ABI void SccRtExitProcess(uint64_t status);  // runtime_x64.cc

namespace {
constexpr uint64_t kObjTag = 7, kArrayKind = uint64_t{1} << 3;
constexpr unsigned kHeaderNShift = 8, kHeaderMShift = 22;
constexpr bool kCloseB = KRAKEN_MARKQ_SELFTEST == 4;
#if defined(KRAKEN_MARKQ_NEG_pool_dry) && KRAKEN_MARKQ_NEG_pool_dry
constexpr bool kBackstopArm = kCloseB;
#else
constexpr bool kBackstopArm = false;
#endif

uint64_t gX = 0, gY = 0, gXRec = 0;  // X's and Y's bases (colour stripped) and X's record's name
uint64_t gArmed = 0;                 // 1: made; 2: a term seen since, so this generation began after they were made
uint64_t gHeld = 0, gDirty = 0, gLate = 0, gFlipCpu = 0, gFull = 0, gKept = 0;
uint64_t gDone = 0, gXMarked = 0, gYMarked = 0;

uint64_t Ld(const uint64_t* p) { return OrdLoad64(p); }
bool Armed() { return Ld(&gArmed) == 2 && Ld(&gDone) == 0; }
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
bool Append() { return MarkObjectUnder(Ld(&gX), Ld(&gXRec)) == kTraceQueued; }
}  // namespace

void MarkqCloseTestRoots() {
  const uint64_t x = Ld(&gX);
  if (x != 0 && !Armed()) MarkObjectUnder(x, Ld(&gXRec));
}

void MarkqCloseTestBeforeSeal(uint64_t gen) {
  (void)gen;
  if (!Armed() || Ld(&gHeld) != 0) return;
  OrdStore64(&gFlipCpu, ThisCpuIndex() + uint64_t{1});
  if (!kCloseB) {
    if (Append()) OrdStore64(&gHeld, 1);
  } else if (gCpuCount < 2 && Ld(&gKept) == 0) {
    Append();  // no CPU to force dirty: X kept, H stays 0
    OrdStore64(&gKept, 1);
  }
}

bool MarkqCloseTestForceDirty(uint64_t gen, uint32_t c) {
  (void)gen;
  return kCloseB && Armed() && Ld(&gHeld) == 0 && c + uint64_t{1} != Ld(&gFlipCpu);
}

void MarkqCloseTestRound(uint64_t gen, uint64_t dirty) {
  (void)gen;
  if (Armed() && Ld(&gHeld) != 0 && dirty != 0) OrdStore64(&gDirty, Ld(&gDirty) + 1);  // the flipper only
}

// Appends only on a sealed CPU: X is marked once per generation, so the one append must be the late one. Otherwise
// nothing is appended, the seal stays forced dirty (no commit can pass X by), and the next round retries.
void MarkqCloseTestAfterSeal(uint64_t gen) {
  if (!kCloseB || !Armed() || Ld(&gHeld) != 0) return;
  const uint64_t fl = IrqSaveCli();
  bool queued = false;
  if (MarkqSealedHere(gen)) {
    OrdStore64(&gFull, 1);
    queued = Append();
    OrdStore64(&gFull, 0);
  }
  IrqRestore(fl);
  if (queued) OrdStore64(&gHeld, 1);
}

bool MarkqCloseTestRingFull(const MarkTask& t) {
  return kBackstopArm && Ld(&gFull) != 0 && (t.w0 & ~kMarkTaskKindMask) == Ld(&gX);
}

void MarkqCloseTestCommit(uint64_t gen, uint64_t late) {
  (void)gen;
  if (Armed()) OrdStore64(&gLate, late);
}

// The flipper, at generation gen's term (after its publication).
void MarkqCloseTestTerm(uint64_t gen) {
  (void)gen;
  const uint64_t armed = Ld(&gArmed);
  if (armed == 1) {
    OrdStore64(&gArmed, 2);
    return;
  }
  if (!Armed()) return;
  OrdStore64(&gXMarked, MarkTest(Ld(&gX) - 8) ? 1 : 0);
  OrdStore64(&gYMarked, MarkTest(Ld(&gY) - 8) ? 1 : 0);
  OrdStore64(&gDone, 1);
}

KRAKEN_SCC_ABI void MarkqCloseSelfTestMain(SccTcb* me, const SccStartBlock*) {
  DomRecord* root = DomRecordOfName(Ld(&me->home));
  DomRecord* d = nullptr;
  const bool made = root != nullptr && DomNew(root, true, 1 << 20, &d) == kDomOk;
  if (made) {
    // Both objects are made and placed in one masked section: this kernel-code thread holds no unit object across
    // an interrupt-enabled point, and kernel code allocates only with interrupts masked in a collecting image.
    Wear(d);
    const uint64_t fl = IrqSaveCli();
    const uint64_t y = SccRtAlloc(kObjTag | uint64_t{1} << kHeaderNShift, 1, 2);
    const uint64_t x = Strip(SccRtAlloc(kObjTag | kArrayKind | uint64_t{1} << kHeaderMShift, 1, 2));
    OrdStore64(TraceWord(x, 0), y);
    OrdStore64(&gY, Strip(y));
    OrdStore64(&gXRec, DomNameOf(d));
    OrdStore64(&gX, x);
    IrqRestore(fl);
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
  if (!made) DisplayString("markq selftest info: the test domain or objects were not made\n");
  if (made && !done) DisplayString("markq selftest info: no generation ended within 60 s of the build\n");
  const uint64_t h = Ld(&gHeld), l = Ld(&gLate), xm = Ld(&gXMarked), ym = Ld(&gYMarked);
  if (done && xm == 0) DisplayString("markq selftest info: X not marked at the drill's term\n");
  if (!kCloseB) {
    if (done && ym == 0) DisplayString("markq selftest info: Y not marked at the drill's term (X not scanned)\n");
    const uint64_t dd = Ld(&gDirty);
    DisplayString("markq selftest: close a: held ");
    DisplayUint64(h);
    DisplayString(", seal dirty ");
    DisplayUint64(dd);
    DisplayString(", late ");
    DisplayUint64(l);
    DisplayString(done && h >= 1 && dd >= 1 && l == 0 && xm != 0 && ym != 0 ? ": ok\n" : ": FAILED\n");
  } else {
    DisplayString(kBackstopArm ? "markq selftest: close b (backstop): held " : "markq selftest: close b: held ");
    DisplayUint64(h);
    DisplayString(", scanned ");
    DisplayUint64(ym);
    DisplayString(", late ");
    DisplayUint64(l);
    DisplayString(done && h >= 1 && ym >= 1 && l == 0 && xm != 0 ? ": ok\n" : ": FAILED\n");
  }
  SccRtExitProcess(0);
}
