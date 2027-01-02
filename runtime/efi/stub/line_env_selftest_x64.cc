/*
 * Kraken EFI stub, x86-64: the line env self-test (build.sh LINE_ENV_SELFTEST=1, with GC_MARKER_TEST=2
 * and COLOURS=1; qemu_smoke.py --line-env-test), in place of the raw unit's main thread. It binds two
 * kernel test lines (LineEnvSelfTestSetup, at boot) through rebind (slot 17), so every install is
 * SwapHeld's exchange and HealLineEnv, while the test flipper flips. The handler code is a
 * kernel function that returns at once: each rebind wakes its line once (LineRebound's LineWake), and
 * a run reads nothing and heals nothing.
 * - The mark check (LINE_HEAL_DRILL=2 or 3): in an open cycle, the first line := X, an object born in
 *   the previous generation and held only by this thread (which the walk does not read), so not yet
 *   marked. Around the rebind the line's CPU's own heal row is read (nothing else heals in this image:
 *   no unit code runs). The heal must have marked X in the current set and pushed once, and the image
 *   then exits (the stale install does not run): "heal line env drill: marked 1, pushes +1"; else "heal
 *   line env drill: the env is not marked in the current set".
 * - The stale install (every value): the first line := a new object, and at generation g0, the holder
 *   line := H, keeping w, H's reference as returned then (colour(g0)). The holder line holds H (the slot
 *   is its only root) to the end. At G = g0 + 2, between G's second walk and its term (read before and
 *   after the rebind), the first line := w, which is two generations stale. The line "line env test:
 *   before ... after ... held env marked M" says where it landed. Then 4 more flips, and "line env test:
 *   done" and exit 0. The census (marker_heal) PANICs on an env outside the generation's two colours:
 *   with the heal that never happens; LINE_ENV_NEG=no_walk_recolour (the first bindings only, no rebind:
 *   H is kept across flips with no recolour) and LINE_ENV_NEG=no_heal_entry (w reaches G's term) must
 *   PANIC.
 * - LINE_XCHG_DRILL=N: before anything else, one exchange on the first line (from {0, 0}) prints "line
 *   xchg drill: attempts A, old as drilled D" (A = N + 1; D = 1: the pair returned is the one the
 *   drill's N recolours left, bit 44 set for odd N); N = 3 PANICs inside LineXchg.
 * - After each bind, "line env bind: line L, env colour C, held H, published at birth P in generation B,
 *   generation G, births dropped D": the colour given, the slot's after the rebind, the phase's
 *   published colour when NewObject made the newest object and that generation, the generation now, and
 *   the objects NewObject has dropped because a flip crossed their allocation. NewObject waits until
 *   P is colour(B), so a bind's C is its env's birth generation's colour. A census PANIC names the slot and its colours ("marker: census: line slot").
 * - LINE_ENV_L=1 (with LINE_HEAL_DRILL=2 or 3 and LOS=1): the mark check's X is a 2 MiB object (four
 *   scalar words times 65536, 2 MiB + 16 bytes: class 1 of L), so the line env heal's push is L's
 *   (heal_x64.cc Push -> PushL) and the mark it must find is L's bit (MarkTest). "heal line env drill:
 *   env in L 1" says X's base is in L (HeapLosHeaderOf finds X's header).
 * - LINE_HEAL_DRILL=1: the stale install of w: HealLineEnv's CAS loses ("line heal: ... lost 1"), the
 *   slot holds w with colour(G) (the drill's write), "line env test: slot good 1".
 */
#include "debug.h"
#include "heal_x64.h"       // HealCountsCpu
#include "heap_x64.h"       // HeapLosHeaderOf (LINE_ENV_L)
#include "line_x64.h"       // kLineEnvTestLines, LineEnvSelfTestSetup, LineEnvSelfTestMain, LineEnvSelfTestWalked
#include "mark_x64.h"       // MarkHealColourOf
#include "marktrace_x64.h"  // MarkPeek, kTraceOld
#include "ord_x64.h"        // IrqSaveCli, IrqRestore, OrdLoad64
#include "runtime_x64.h"  // PhaseGood
#include "windows_x64.h"  // kColourMask, kColourShift
#include "x64.h"          // Load16

#if defined(KRAKEN_LINE_ENV_SELFTEST) && KRAKEN_LINE_ENV_SELFTEST

uint64_t MarkAuditGen();   // marker_roots_x64.cc
uint64_t MarkAuditTerm();  // marker_roots_x64.cc

namespace {
constexpr unsigned kHdrNShift = 8;
constexpr uint64_t kHdrTag = 7;  // an object header's low bits, as scc writes them (IsHeader)
using AllocFn = KRAKEN_SCC_ABI uint64_t (*)(uint64_t, uint64_t, uint64_t);
using RebindFn = KRAKEN_SCC_ABI LineClosure (*)(uint64_t, uint64_t, uint64_t, uint64_t);
using ExitFn = KRAKEN_SCC_ABI void (*)(uint64_t);
template <typename F>
F Routine(uint64_t n) {
  return reinterpret_cast<F>(const_cast<void*>(gKabi.routine[n]));
}

LineSlot* gL[kLineEnvTestLines];
uint64_t gWalkGen = 0, gWalkOrd = 0;  // the last walk's generation and its number in it (the flipper's)

KRAKEN_SCC_ABI void OnWake(void*) {}  // a rebind's wake: no work, so no cost beyond the entry

uint64_t gBornPublished = 0, gBornGen = 0;  // NewObject's last object: the colour it gave, its generation
uint64_t gBornRetries = 0;  // objects NewObject dropped for a flip across their allocation, 48 bytes each

// The current generation once its colour is published: MarkFlip stores the generation first, then
// publishes the colour, and a rebind's heal and a birth read the published colour. Spins between.
uint64_t PublishedGen() {
  for (;;) {
    const uint64_t g = MarkAuditGen();
    if (PhaseGood() == MarkHealColourOf(g) && MarkAuditGen() == g) return g;
    __asm__ volatile("pause");
  }
}

// A tagged object of four scalar words (48 bytes, three source units), coloured with the phase's
// published colour, as a unit thread dispatched at that phase colours its births: this kernel thread
// is never re-dispatched, so its own bad mask keeps the colour of its first dispatch. The generation
// is taken before the allocation and must still be the published one after it, so the object is
// allocated and coloured in one generation; an object of a crossed flip is dropped unreachable.
#if defined(KRAKEN_LINE_ENV_L) && KRAKEN_LINE_ENV_L
constexpr uint64_t kObjLen = 65536, kObjUnits = 131073;  // 8 * (1 + 4 * 65536) rounded to 16: 16 * 131073 bytes
#else
constexpr uint64_t kObjLen = 1, kObjUnits = 3;
#endif
uint64_t NewObject() {
  for (;;) {
    const uint64_t g = PublishedGen();
    const uint64_t p = Routine<AllocFn>(kSccRtAlloc)(kHdrTag | uint64_t{4} << kHdrNShift, kObjLen, kObjUnits);
    if (PublishedGen() != g) {
      ++gBornRetries;
      continue;
    }
    gBornGen = g;
    gBornPublished = MarkHealColourOf(g);
    return (p & ~kColourMask) | gBornPublished;
  }
}

// The last bind's facts, for "line env bind:" (Said): the line, the env's colour as given, the
// slot's env colour after the rebind, the published colour at the env's birth, the generation and the
// births dropped so far.
struct BindSeen {
  uint64_t line, given, held, born, born_gen, gen, dropped;
};
BindSeen gBound;

void Bind(uint64_t i, uint64_t env) {
  (void)Routine<RebindFn>(kSccRtRebind)(reinterpret_cast<uint64_t>(gL[i]), gL[i]->line,
                                         reinterpret_cast<uint64_t>(&OnWake), env);
  uint64_t code = 0, held = 0;
  Load16(reinterpret_cast<uint64_t>(gL[i]->closure), &code, &held);
  gBound = {i + 1, env & kColourMask, held & kColourMask, gBornPublished, gBornGen, MarkAuditGen(),
            gBornRetries};
}

// Prints gBound; called after each Bind, and after the window's Now() for the bind inside it.
void Said() {
  DisplayString("line env bind: line ");
  DisplayUint64(gBound.line);
  DisplayString(", env colour ");
  DisplayHex(gBound.given >> kColourShift, 1);
  DisplayString(", held ");
  DisplayHex(gBound.held >> kColourShift, 1);
  DisplayString(", published at birth ");
  DisplayHex(gBound.born >> kColourShift, 1);
  DisplayString(" in generation ");
  DisplayUint64(gBound.born_gen);
  DisplayString(", generation ");
  DisplayUint64(gBound.gen);
  DisplayString(", births dropped ");
  DisplayUint64(gBound.dropped);
  DisplayString("\n");
}

// Until generation g or later has begun and published its colour.
void WaitGen(uint64_t g) {
  while (PublishedGen() < g) __asm__ volatile("pause");
}

// generation, walk-2-done, term-begun, read together enough for the window test
struct Where {
  uint64_t gen, walk2, term;
};
Where Now() {
  const uint64_t g = MarkAuditGen();
  return {g, OrdLoad64(&gWalkGen) == g && OrdLoad64(&gWalkOrd) >= 2 ? 1u : 0u, MarkAuditTerm() >= g ? 1u : 0u};
}

void Say(const char* what, uint64_t v) {
  DisplayString(what);
  DisplayUint64(v);
}
}  // namespace

void LineEnvSelfTestSetup(uint32_t bsp_index) {
  gL[0] = LineCreate("line env test 1", bsp_index);
  gL[1] = LineCreate("line env test 2", bsp_index);
  if (gL[0] == nullptr || gL[1] == nullptr) PANIC("line env test: no line");
  LineAllowCode(reinterpret_cast<uint64_t>(&OnWake), reinterpret_cast<uint64_t>(&OnWake) + 1);
}

void LineEnvSelfTestWalked() {
  const uint64_t g = MarkAuditGen();
  if (OrdLoad64(&gWalkGen) != g) {
    OrdStore64(&gWalkOrd, 0);
    OrdStore64(&gWalkGen, g);
  }
  OrdStore64(&gWalkOrd, OrdLoad64(&gWalkOrd) + 1);
}

KRAKEN_SCC_ABI void LineEnvSelfTestMain(uint64_t, const SccStartBlock*) {
#if defined(KRAKEN_LINE_XCHG_DRILL)
  {
    uint64_t old[2];
    const uint64_t rflags = IrqSaveCli();
    const uint64_t n = LineXchg(gL[0]->closure, 0, 0x10, old);  // the slot is {0, 0}: the drill moves it first
    IrqRestore(rflags);
    Say("line xchg drill: attempts ", n);
    constexpr uint64_t kDrilled = KRAKEN_LINE_XCHG_DRILL % 2 != 0 ? uint64_t{1} << 44 : 0;
    Say(", old as drilled ", old[0] == 0 && old[1] == kDrilled ? 1 : 0);
    DisplayString("\n");
    LineXchg(gL[0]->closure, 0, 0, old);
  }
#endif
  WaitGen(2);
#if defined(KRAKEN_LINE_HEAL_DRILL) && (KRAKEN_LINE_HEAL_DRILL == 2 || KRAKEN_LINE_HEAL_DRILL == 3)
  {
    const uint64_t x = NewObject();
    const uint64_t g = gBornGen;  // x's generation: x has colour(g)
    WaitGen(g + 1);               // now of the previous colour, and held only here
    const uint64_t pre = MarkPeek(x) == kTraceOld ? 1 : 0;
    const uint64_t owner = gL[0]->owner;
    const uint64_t p0 = HealCountsCpu(owner).pushes;
    Bind(0, x);
    const uint64_t p1 = HealCountsCpu(owner).pushes;
    Said();
    const uint64_t marked = MarkPeek(x) == kTraceOld ? 1 : 0;
    Say("heal line env drill: premarked ", pre);
    DisplayString("\n");
#if defined(KRAKEN_LINE_ENV_L) && KRAKEN_LINE_ENV_L
    Say("heal line env drill: env in L ", HeapLosHeaderOf(x) == (x & ~kColourMask) - 8 ? 1 : 0);
    DisplayString("\n");
#endif
    DisplayString(marked == 1 && p1 == p0 + 1 ? "heal line env drill: marked 1, pushes +1\n"
                                               : "heal line env drill: the env is not marked in the current set\n");
    DisplayString("line env test: done\n");  // the mark check alone: its heal is the only one counted
    Routine<ExitFn>(kSccRtExitProcess)(0);
  }
#endif
  Bind(0, NewObject());
  Said();
  const uint64_t w = NewObject();
  const uint64_t g0 = gBornGen;  // w's generation: w has colour(g0)
  Bind(1, w);  // the holder line holds H to the end; w keeps its colour
  Said();
#if defined(KRAKEN_LINE_ENV_NEG) && KRAKEN_LINE_ENV_NEG == 1
  // no_walk_recolour: the first bindings only, held 4 flips (nothing rebinds); the census must PANIC.
  WaitGen(g0 + 4);
  DisplayString("line env test: done\n");
  Routine<ExitFn>(kSccRtExitProcess)(0);
#endif
  const uint64_t g = g0 + 2;
  Where b{}, a{};
  for (;;) {
    b = Now();
    if (b.gen > g) break;  // missed: VOID
    if (b.gen == g && b.walk2 == 1 && b.term == 0) {
      Bind(0, w);
      a = Now();
      Said();
      break;
    }
    __asm__ volatile("pause");
  }
  const uint64_t m = MarkPeek(w) == kTraceOld ? 1 : 0;
  Say("line env test: G ", g);
  Say(" w colour ok ", (w & kColourMask) == MarkHealColourOf(g0) ? 1 : 0);
  Say(" before ", b.gen);
  Say(" ", b.walk2);
  Say(" ", b.term);
  Say(" after ", a.gen);
  Say(" ", a.walk2);
  Say(" ", a.term);
  Say(" held env marked ", m);
  DisplayString("\n");
#if defined(KRAKEN_LINE_HEAL_DRILL) && KRAKEN_LINE_HEAL_DRILL == 1
  {
    uint64_t code = 0, env = 0;
    Load16(reinterpret_cast<uint64_t>(gL[0]->closure), &code, &env);
    const bool good = (env & ~kColourMask) == (w & ~kColourMask) && (env & kColourMask) == MarkHealColourOf(g);
    Say("line env test: slot good ", good ? 1 : 0);
    DisplayString("\n");
  }
#endif
  WaitGen(g + 4);
  DisplayString("line env test: done\n");
  Routine<ExitFn>(kSccRtExitProcess)(0);
}

#endif  // KRAKEN_LINE_ENV_SELFTEST
