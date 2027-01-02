/*
 * Kraken EFI stub, x86-64: the name-edge step driver (build.sh NE_STEP, the DOMAINS marker image only;
 * ne_step_x64.h). Untrusted, test-image code.
 *
 * - The actor. The row's unit spawns one thread (actor 1), which plays the row's roles in sequence; main is no actor
 *   (it allocates ordinary garbage, the collections the script needs). Every unit spawn is placed on CPU 1, 2, ...,
 *   n - 1 in turn, so the actor is never homed on CPU 0, the flipper's.
 * - The gate. The actor's k-th call of dom_isdeadp (slot 32, SccRtDomIsdeadp) is its gate k: it records the call
 *   (the generation, the pair's name and colour, the heal's counts), then parks in SccRtPark's block until the
 *   driver releases (1, k). It loops, since a park may return spuriously, and counts every return that finds its
 *   release unset. Parked, the actor is left at a routine call: walkable, and walked as any parked thread. Any other
 *   thread passes straight to the routine's body.
 * - The driver is the flipper, at three points: MarkFlip's end (the heal flip published the colour; PhaseFlip has not
 *   stored the generation, so a thread dispatched here is not flipped at its dispatch), before MarkFlipDone's loop
 *   (after its kernel roots; before the stopped sweep and the first drain), and after the term. At each it prints
 *   what the actor's gates and walks recorded since the last point, then runs the row's steps for that point and
 *   generation:
 *   - a scan of a cell: MarkObjectUnder under the actor's walk record, then MarkDrain until the queue is empty (no
 *     other drainer runs while the flipper is here: DrainAll is MarkFlipDone's only);
 *   - a release of (1, k), then a bounded wait (NE_STEP_WAIT_MS) for gate k + 1, then the actor's roots and frame
 *     pairs there (the walk that follows reads that frame);
 *   - a registration of the actor's cells: a read-only walk of its roots (MarkRegsOf, SccGcRootsBeginPairs) keeping
 *     the base roots whose object has the cell header, deduplicated, told apart by content (null: both words 0).
 * - The script starts at the first term at which the actor is parked at gate 1. G is that term's generation. Any
 *   failure (a timeout, the actor in the allocation wait, a refused, raced or unexpected registration, an unscripted
 *   gate, a missed step, an undrained scan) prints its line, releases every gate and stops the script: the row reads
 *   VOID. The allocation wait: a release's wait runs on the flipper inside the collector, and an actor that blocks for
 *   a generation to settle would wait for the flipper, so the driver stops at once rather than time out.
 *
 * NE_STEP=rh (1), a dead pair held in a frame across generations (unit dl11h): term(G) release 1 (T: load X, kill E;
 * gate 2 holding the pair); flip(G+3) scan Z, release 2 (T: store into Z, drop it; gate 3); flipdone(G+3) release 3
 * (T, second turn: walked at its dispatch; load Z; gate 4 holding the copy); term(G+3) end.
 * NE_STEP=rc (2), a dead pair copied from cell to cell (unit dl11c): term(G) release 1; flip(G+1) scan Z, release 2 (T:
 * store into Z, drop it; a new cell W; gate 3), register (Z non-null, W null); flipdone(G+2) scan W, release 3 (T, second turn:
 * walked at its dispatch; load Z, store the copy into W; gate 4); flipdone(G+3) release 4 (T, third turn: walked at its dispatch;
 * load W; gate 5 holding it); term(G+3) end.
 * NE_STEP=rk (3), a domain handle copied from cell to cell (unit dl11k): rc's script without its flip-point scan of
 * Z, with `Ptr pub Dom` cells (new[Dom]: one trace word, below the header) in place of the pair cells, and a cell
 * holding the gates' domain F's handle as the null one. E is live, so Z is left to G+1's own drain, which reaches the
 * handle T stored there; the second turn's load of Z in G+2 is then a heal of E's handle, the heal's record edge (heal_x64.h,
 * KRAKEN_HEAL_RECORD_EDGE), and after the second turn's store W, scanned before it, is E's only holder. The gate and release lines
 * add the heal's record edges, the registration and roots lines each cell's handle and the count of the actor's roots
 * holding a handle of E (X's at the first registration; 0 at that registration itself).
 * The flip-point scan drains a cell before every thread has been checkpointed in the generation, which the collector
 * never does (mark_x64.h, the scan order): a live reference stored there by an unflipped thread is not reached in that
 * generation. Use it only on objects the closure check exempts (rc and rh hold dead pairs).
 *
 * Lines: "ne step: start", "gate", "walk" (with the actor's gate count k at the walk and whether gate k was
 * released: "after gate k parked|running"),
 * "registration", "scan", "release", "roots", "done", and a failure's line ending "the row reads VOID".
 */
#include "ne_step_x64.h"

#include "debug.h"             // DisplayString, DisplayUint64
#include "domain_x64.h"        // kDomHandleBit
#include "gcroots_x64.h"       // SccGcRootsBeginPairs, SccGcRootsNext, SccGcRootsFramePair, SccGcRootLoc
#include "gctab_x64.h"         // SccGcThreadRegs
#include "heal_x64.h"          // HealCountsNow
#include "mark_x64.h"          // MarkHealColourOf, MarkCycleGen
#include "marker_dom_x64.h"    // MarkDomThreadRec
#include "marker_roots_x64.h"  // MarkRegsOf
#include "marktrace_x64.h"     // MarkObjectUnder, MarkDrain
#include "ord_x64.h"           // OrdLoad64, OrdStore64, Xadd64
#include "runtime_x64.h"       // SccTcb, kSavedAtCall, SccRtPark
#include "smp_ord_x64.h"       // ThreadUnparkTcb, SpawnInit
#include "stack_x64.h"         // ThreadStackOf (the allocation wait's words)
#include "windows_x64.h"       // kColourMask
#include "x64.h"               // rdtsc

extern uint64_t gTicksPerSecond;  // stub_x64.cc
extern "C" uint32_t gCpuCount;

#ifndef KRAKEN_NE_STEP_WAIT_MS
#define KRAKEN_NE_STEP_WAIT_MS 5000
#endif

namespace {
constexpr uint64_t kGates = 6;
constexpr uint64_t kWalks = 64;
constexpr uint64_t kCellHeader = 0xc00007 | uint64_t{1} << 36;  // dom_cell_new: scc_rt_alloc(0xc00007, k 1), len at 36
constexpr uint64_t kDomCellHeader = 0x400007 | uint64_t{1} << 36;  // new[Dom]: scc_rt_alloc(0x400007, k 1)

struct Gate {
  uint64_t gen, name, colour, heal_calls, dead_no_write, record_edges;
};
struct Walk {
  uint64_t gen, path, calls, running;  // calls: the actor's gate count k at the walk; running: gate k released
                                       // (between k and k + 1), else parked at gate k
};

SccTcb* gActor;           // the row's actor: the unit's first spawn
uint64_t gSpawned;        // unit spawns so far (Xadd64)
uint64_t gCalls;          // the actor's gate calls (the k of its last); only the actor writes it
uint64_t gRelease;        // the highest k released; only the driver writes it
uint64_t gPasses;         // the gate loop's passes
uint64_t gSpurious;       // park returns that found the release unset
Gate gGate[kGates];
uint64_t gGateShown;
Walk gWalk[kWalks];
uint64_t gWalkN, gWalkShown;
uint64_t gStarted, gStopped, gG;
uint32_t gNext;
uint64_t gX, gZ, gW;      // the cells
uint64_t gE;              // rk: X's handle at the first registration, bare (E's record's name)

enum Point : uint32_t { kAtFlip = 0, kAtFlipDone = 1, kAtTerm = 2 };
enum Op : uint32_t { kOpRelease = 0, kOpScanZ = 1, kOpScanW = 2, kOpRegisterW = 3, kOpEnd = 4 };
struct Step {
  uint32_t point, dg, op, k;
};
constexpr Step kRh[] = {
    {kAtTerm, 0, kOpRelease, 1},  {kAtFlip, 3, kOpScanZ, 0}, {kAtFlip, 3, kOpRelease, 2},
    {kAtFlipDone, 3, kOpRelease, 3}, {kAtTerm, 3, kOpEnd, 0},
};
constexpr Step kRc[] = {
    {kAtTerm, 0, kOpRelease, 1},     {kAtFlip, 1, kOpScanZ, 0},       {kAtFlip, 1, kOpRelease, 2},
    {kAtFlip, 1, kOpRegisterW, 0},   {kAtFlipDone, 2, kOpScanW, 0},   {kAtFlipDone, 2, kOpRelease, 3},
    {kAtFlipDone, 3, kOpRelease, 4}, {kAtTerm, 3, kOpEnd, 0},
};
constexpr Step kRk[] = {
    {kAtTerm, 0, kOpRelease, 1},     {kAtFlip, 1, kOpRelease, 2},     {kAtFlip, 1, kOpRegisterW, 0},
    {kAtFlipDone, 2, kOpScanW, 0},   {kAtFlipDone, 2, kOpRelease, 3}, {kAtFlipDone, 3, kOpRelease, 4},
    {kAtTerm, 3, kOpEnd, 0},
};
struct Row {
  const char* name;
  uint64_t gates;  // the actor's gate calls in the row
  const Step* steps;
  uint32_t nsteps;
  bool handles;  // Dom cells (kDomCellHeader), null when holding the gates' domain's handle; else pair cells
};
constexpr Row kRows[] = {
    {"rh", 4, kRh, sizeof(kRh) / sizeof(kRh[0]), false},
    {"rc", 5, kRc, sizeof(kRc) / sizeof(kRc[0]), false},
    {"rk", 5, kRk, sizeof(kRk) / sizeof(kRk[0]), true},
};
static_assert(KRAKEN_NE_STEP >= 1 && KRAKEN_NE_STEP <= 3, "NE_STEP: rh (1), rc (2) or rk (3)");
constexpr const Row& kRow = kRows[KRAKEN_NE_STEP - 1];

// The calling thread's TCB (SccTcb::self at %fs:0, as dom_k10_x64.cc's SlotSelf reads it).
SccTcb* Self() {
  SccTcb* t;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(t));
  return t;
}

void Str(const char* s) { DisplayString(s); }
void Num(uint64_t v) { DisplayUint64(v); }

void Stop(const char* why, uint64_t a) {
  Str("ne step: ");
  Str(why);
  Str(" ");
  Num(a);
  Str("; the row reads VOID\n");
  OrdStore64(&gStopped, 1);
  OrdStore64(&gRelease, ~uint64_t{0});
  if (gActor != nullptr) ThreadUnparkTcb(gActor);
}

void Show() {
  for (const uint64_t n = OrdLoad64(&gCalls); gGateShown < n && gGateShown < kGates; ++gGateShown) {
    const Gate& g = gGate[gGateShown];
    Str("ne step: gate ");
    Num(gGateShown + 1);
    Str(" gen ");
    Num(g.gen);
    Str(" name ");
    Num(g.name);
    Str(" colour ");
    Num(g.colour);
    Str(" heal calls ");
    Num(g.heal_calls);
    Str(" dead no write ");
    Num(g.dead_no_write);
    if (kRow.handles) {
      Str(" record edges ");
      Num(g.record_edges);
    }
    Str("\n");
  }
  for (const uint64_t n = OrdLoad64(&gWalkN); gWalkShown < n && gWalkShown < kWalks; ++gWalkShown) {
    Str("ne step: walk gen ");
    Num(gWalk[gWalkShown].gen);
    Str(gWalk[gWalkShown].path == 0 ? " ckpt" : " sweep");
    Str(" after gate ");
    Num(gWalk[gWalkShown].calls);
    Str(gWalk[gWalkShown].running != 0 ? " running\n" : " parked\n");
  }
}

// A handle or name word without its colour, bit 3 and niche bits: its record's name.
constexpr uint64_t kBare = ~kColourMask & ~uint64_t{0xF};

// rk: a Dom cell's handle, trace word 0 of 1, below the header (raw.s: movq -16(cell)).
uint64_t Handle(uint64_t c) { return OrdLoad64(reinterpret_cast<const uint64_t*>(c - 16)); }

bool Null(uint64_t c) {
  // rk: null when the handle names the domain of gate 1's pair, F.
  if (kRow.handles) return (Handle(c) & kBare) == (gGate[0].name & kBare);
  // The pair: trace words 0-1 of 3, below the header (raw.s: movdqa -32(cell)).
  return OrdLoad64(reinterpret_cast<const uint64_t*>(c - 32)) == 0 && OrdLoad64(reinterpret_cast<const uint64_t*>(c - 24)) == 0;
}

// The actor's frame at its gate, read only: its cells (base roots with the cell header, deduplicated) into
// cells[0..n), and its root and pair counts and pair names printed. False after a stop.
bool Frame(const char* what, uint64_t cells[], uint64_t* n) {
  SccTcb* const t = gActor;
  SccGcThreadRegs regs = {};
  if (t == nullptr || t->saved != kSavedAtCall || !MarkRegsOf(t, &regs)) {
    Stop("frame refused (regs) at gate", OrdLoad64(&gCalls));
    return false;
  }
  const uint64_t pc0 = regs.pc, passes0 = OrdLoad64(&gPasses), calls0 = OrdLoad64(&gCalls), t0 = rdtsc();
  SccGcRootIter it = {};
  if (SccGcRootsBeginPairs(&it, t, &regs) != 0) {
    Stop("frame refused (walk) at gate", calls0);
    return false;
  }
  uint64_t roots = 0, pairs = 0, names[4] = {}, found = 0, ehandles = 0;
  SccGcRootLoc loc;
  for (;;) {
    const int r = SccGcRootsNext(&it, &loc);
    if (r == 0) break;
    if (r == kSccGcRootsPaused) continue;
    if (r == kSccGcRootsFrame) {
      for (uint64_t j = 0, np = SccGcRootsFramePairCount(&it); j < np; ++j) {
        SccGcPairLoc p;
        if (SccGcRootsFramePair(&it, j, &p) != 1) {
          Stop("frame refused (pair) at gate", calls0);
          return false;
        }
        if (p.skipped) continue;
        if (pairs < 4) names[pairs] = *p.name_where;
        ++pairs;
      }
      continue;
    }
    if (r < 0) {
      Stop("frame refused (walk) at gate", calls0);
      return false;
    }
    if (loc.where == nullptr || loc.tag == 1 || loc.kind == kSccGcRootVector || loc.kind == kSccGcRootDerived ||
        loc.kind == kSccGcRootRoutineArg) {
      continue;
    }
    ++roots;
    if (kRow.handles && gE != 0 && (*loc.where & kDomHandleBit) != 0 && (*loc.where & kBare) == gE) ++ehandles;
    const uint64_t v = *loc.where & ~kColourMask;
    if (v < 16 || (v >> 47) != 0 || OrdLoad64(reinterpret_cast<const uint64_t*>(v - 8)) != (kRow.handles ? kDomCellHeader : kCellHeader)) continue;
    bool seen = false;
    for (uint64_t j = 0; j < found; ++j) seen = seen || cells[j] == v;
    if (seen) continue;
    if (found == 2) {
      Stop("frame found a third cell at gate", calls0);
      return false;
    }
    cells[found++] = v;
  }
  const uint64_t ticks = rdtsc() - t0;
  SccGcThreadRegs post = {};
  if (t->saved != kSavedAtCall || !MarkRegsOf(t, &post) || post.pc != pc0 || OrdLoad64(&gPasses) != passes0 ||
      OrdLoad64(&gCalls) != calls0) {
    Stop("frame raced at gate", calls0);
    return false;
  }
  Str("ne step: ");
  Str(what);
  Str(" at gate ");
  Num(calls0);
  Str(": roots ");
  Num(roots);
  Str(", cells ");
  Num(found);
  Str(", frame pairs ");
  Num(pairs);
  for (uint64_t j = 0; j < pairs && j < 4; ++j) {
    Str(j == 0 ? " (names " : ", ");
    Num(names[j]);
    if (j + 1 == pairs || j == 3) Str(")");
  }
  if (kRow.handles) {
    Str(", E handles ");
    Num(ehandles);
  }
  Str(", ticks ");
  Num(ticks);
  for (uint64_t j = 0; j < found; ++j) {
    Str(j == 0 ? ", cells at " : ", ");
    Num(cells[j]);
    Str(Null(cells[j]) ? " null" : " non-null");
    if (kRow.handles) {
      Str(" handle ");
      Num(Handle(cells[j]));
    }
  }
  Str("\n");
  *n = found;
  return true;
}

// Two cells, one non-null and one null: into *full and *empty.
bool TwoCells(const char* what, uint64_t* full, uint64_t* empty) {
  uint64_t c[2] = {}, n = 0;
  if (!Frame(what, c, &n)) return false;
  if (n != 2 || Null(c[0]) == Null(c[1])) {
    Stop("registration differs (want one non-null and one null cell) at gate", OrdLoad64(&gCalls));
    return false;
  }
  *full = Null(c[0]) ? c[1] : c[0];
  *empty = Null(c[0]) ? c[0] : c[1];
  return true;
}

#if (defined(KRAKEN_GC_RECLAIM) && KRAKEN_GC_RECLAIM) || (defined(KRAKEN_LOS) && KRAKEN_LOS)
extern "C" uint64_t SlotWindowMark();  // ord_x64.asm
constexpr uint64_t kWaitListed = uint64_t{1} << 63;  // thread_x64.cc kWaitLinked: wait_gen's on-the-list bit

// Whether t is on the allocation wait list (thread_x64.cc) for a generation to settle, which needs the collector past
// the point where the driver is spinning. A large-object take's wait (woken by L's zeroer, not the settle) does not
// count. Under ALLOC_WAIT_EARLY_WAKE (a test build) a waiter is listed and unparked at once, so the test may stop a
// thread that was about to retry.
bool InAllocWait(SccTcb* t) {
  const uint64_t w = OrdLoad64(&ThreadStackOf(t)->wait_gen);
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  if ((w & uint64_t{1} << 61) != 0) return false;  // thread_x64.cc kWaitLos
#endif
  return (w & kWaitListed) != 0;
}

// The unit threads on the allocation wait list other than the actor.
uint64_t OthersInAllocWait() {
  uint64_t n = 0;
  for (uint64_t s = kSlotWindowBase, hi = SlotWindowMark(); s < hi; s += kSlotStride) {
    SccTcb* const t = reinterpret_cast<SccTcb*>(s + kTcbPrefix);
    const uint64_t st = OrdLoad64(reinterpret_cast<const uint64_t*>(&t->state));
    if (t != gActor && st >= kThreadAllocated && st <= kThreadBlocked && InAllocWait(t)) ++n;
  }
  return n;
}
#else
bool InAllocWait(SccTcb*) { return false; }
uint64_t OthersInAllocWait() { return 0; }
#endif

// The wait for gate k + 1 after release k, on the flipper. An actor that blocks in the allocation wait cannot reach
// the gate while the flipper spins here (its generation settles only after the collector moves on): that stops the
// script at once with its own line. A timeout's line adds how many other unit threads were in that wait.
bool Wait(uint64_t k) {
  const uint64_t bound = rdtsc() + gTicksPerSecond / 1000 * KRAKEN_NE_STEP_WAIT_MS;
  while (OrdLoad64(&gCalls) < k + 1) {
    if (InAllocWait(gActor)) {
      Stop("actor in the allocation wait before gate", k + 1);
      return false;
    }
    if (rdtsc() > bound) {
      Str("ne step: other unit threads in the allocation wait ");
      Num(OthersInAllocWait());
      Str("\n");
      Stop("timeout waiting for gate", k + 1);
      return false;
    }
    __asm__ volatile("pause");
  }
  return true;
}

void Scan(uint64_t c, uint64_t gen) {
  const TraceResult r = MarkObjectUnder(c, MarkDomThreadRec(gActor));
  const uint64_t bound = rdtsc() + gTicksPerSecond;
  bool drained = true;
  while (!MarkDrain()) {
    if (rdtsc() > bound) {
      drained = false;
      break;
    }
    __asm__ volatile("pause");
  }
  Str("ne step: scan ");
  Num(c);
  Str(" gen ");
  Num(gen);
  Str(" mark result ");
  Num(static_cast<uint64_t>(r));
  Str(drained ? ", drained\n" : ", not drained\n");
  if (!drained) Stop("scan not drained in generation", gen);
}

void End() {
  Show();
  Str("ne step: done ");
  Str(kRow.name);
  Str("; gate calls ");
  Num(OrdLoad64(&gCalls));
  Str(", passes ");
  Num(OrdLoad64(&gPasses));
  Str(", spurious returns ");
  Num(OrdLoad64(&gSpurious));
  Str("\n");
  OrdStore64(&gStopped, 1);
  OrdStore64(&gRelease, ~uint64_t{0});
  ThreadUnparkTcb(gActor);
}

void Run(uint32_t point, uint64_t gen) {
  if (OrdLoad64(&gStopped) != 0) return;
  if (OrdLoad64(&gStarted) == 0) {
    if (point != kAtTerm || gActor == nullptr || OrdLoad64(&gCalls) < 1) return;
    OrdStore64(&gStarted, 1);
    gG = gen;
    Str("ne step: start ");
    Str(kRow.name);
    Str(" G ");
    Num(gen);
    Str(", colours G ");
    Num(MarkHealColourOf(gen));
    Str(" G+1 ");
    Num(MarkHealColourOf(gen + 1));
    Str(" G+2 ");
    Num(MarkHealColourOf(gen + 2));
    Str("\n");
    Show();
    if (!TwoCells("registration", &gX, &gZ)) return;
    if (kRow.handles) gE = Handle(gX) & kBare;
  }
  Show();
  for (; gNext < kRow.nsteps; ++gNext) {
    const Step& s = kRow.steps[gNext];
    const uint64_t at = gG + s.dg;
    if (at > gen || (at == gen && s.point > point)) return;  // a later point
    if (at < gen || s.point < point) {
      Stop("missed step", gNext);
      return;
    }
    switch (s.op) {
      case kOpScanZ:
        Scan(gZ, gen);
        break;
      case kOpScanW:
        Scan(gW, gen);
        break;
      case kOpRegisterW: {
        uint64_t z = 0;
        if (!TwoCells("registration", &z, &gW)) return;
        if (z != gZ) {
          Stop("registration found another Z at gate", OrdLoad64(&gCalls));
          return;
        }
        break;
      }
      case kOpRelease: {
        const HealCounts h = HealCountsNow();
        Str("ne step: release ");
        Num(s.k);
        Str(" gen ");
        Num(gen);
        Str(s.point == kAtFlip ? " at the flip" : s.point == kAtFlipDone ? " before the sweep" : " after the term");
        Str(", heal calls ");
        Num(h.calls);
        Str(" dead no write ");
        Num(h.dead_no_write);
        if (kRow.handles) {
          Str(" record edges ");
          Num(h.record_edges);
        }
        Str("\n");
        OrdStore64(&gRelease, s.k);
        ThreadUnparkTcb(gActor);
        if (!Wait(s.k)) return;
        Show();
        uint64_t c[2] = {}, n = 0;
        if (!Frame("roots", c, &n)) return;
        break;
      }
      default:
        End();
        return;
    }
    if (OrdLoad64(&gStopped) != 0) return;
  }
}
}  // namespace

void NeStepGate(uint64_t name, uint64_t target) {
  SccTcb* const self = Self();
  if (self == nullptr || self != gActor) return;
  const uint64_t k = gCalls + 1;
  if (k <= kGates) {
    const HealCounts h = HealCountsNow();
    gGate[k - 1] = Gate{MarkCycleGen(), name, target & kColourMask, h.calls, h.dead_no_write, h.record_edges};
  }
  OrdStore64(&gCalls, k);
  if (k > kRow.gates) return;  // unscripted: the driver stops at its next point (missed or timed out)
  for (;;) {
    OrdStore64(&gPasses, gPasses + 1);
    if (OrdLoad64(&gRelease) >= k) break;
    SccRtPark();
    if (OrdLoad64(&gRelease) < k) OrdStore64(&gSpurious, gSpurious + 1);
  }
}

void NeStepWalk(const SccTcb* t, uint64_t gen, uint64_t path) {
  if (t != gActor || OrdLoad64(&gStarted) == 0 || OrdLoad64(&gStopped) != 0) return;
  const uint64_t n = Xadd64(&gWalkN, 1);
  const uint64_t k = OrdLoad64(&gCalls);
  if (n < kWalks) gWalk[n] = Walk{gen, path, k, OrdLoad64(&gRelease) >= k ? uint64_t{1} : 0};
}

void NeStepFlip(uint64_t gen) { Run(kAtFlip, gen); }
void NeStepFlipDone(uint64_t gen) { Run(kAtFlipDone, gen); }
void NeStepTerm(uint64_t gen) { Run(kAtTerm, gen); }

uint32_t NeStepPlace(SccTcb* t, const SpawnInit* in, uint32_t to) {
  if (in->kernel_code != 0) return to;
  const uint64_t n = Xadd64(&gSpawned, 1) + 1;
  if (n == 1) OrdStore64(reinterpret_cast<uint64_t*>(&gActor), reinterpret_cast<uint64_t>(t));
  const uint32_t cpus = gCpuCount;
  return cpus > 1 ? static_cast<uint32_t>(1 + (n - 1) % (cpus - 1)) : to;
}
