/*
 * Kraken EFI stub, x86-64: the E11 bridge's count-mode producer (build.sh COLOURS=1 HEAL_DRILL=1,
 * no DOMAINS; a test build). With the bridge (runtime_x64.cc, KRAKEN_SLOT38_BRIDGE) every unit's
 * routine word 38 is the heal leaf, which faults unless a cycle is published. HealDrillBegin runs
 * on the boot CPU after the APs' join and before the unit's thread starts (SmpTestJobsStart),
 * while nothing heals: it publishes one count cycle (HealCycleBegin, kHealPushCount, no bitmaps,
 * no logs) over the unit's heap, the BSP's slab [start, limit) (stub_x64.cc), in the phase's
 * colour (PhaseGood()). A refused begin PANICs by name. HealDrillReport, at the unit's exit,
 * prints the cycle's counts:
 *   "heal drill: count cycle open, heap [lo, hi), colour c"
 *   "heal drill: calls n, pushes n, outside n, writes n, cas lost n"
 * The cycle is never ended: the unit's end halts every CPU.
 */
#include "debug.h"
#include "heal_x64.h"
#include "heap_x64.h"     // HeapSBase, HeapMappedBytes
#include "runtime_x64.h"  // PhaseGood
#include "thread_x64.h"   // HealDrillBegin, HealDrillReport
#include "x64.h"          // Cpu, gCpus

#if defined(KRAKEN_HEAL_DRILL) && KRAKEN_HEAL_DRILL
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
#error "HEAL_DRILL is the bridge's producer: without DOMAINS only"
#endif
#if !(defined(KRAKEN_COLOURS) && KRAKEN_COLOURS)
#error "HEAL_DRILL needs COLOURS=1 (the bridge)"
#endif

extern Cpu gCpus[kMaxCpus];  // stub_x64.cc

namespace {
HealLogEntry* gNoLogs[kHealCpus];  // all null: count mode reads no log
}

void HealDrillBegin() {
  uint32_t b = 0;
  while (b < kMaxCpus && !gCpus[b].is_bsp) ++b;
  if (b == kMaxCpus) PANIC("heal drill: no CPU is the BSP");
  HealCycleDesc d;
  d.lo = HeapSBase();  // S's mapped part: every CPU's blocks and runs (heap_x64.h)
  d.hi = HeapSBase() + HeapMappedBytes(); KRAKEN_PHASE_COLOUR_RANGE(d)  // PHASE_COLOURS_NEG=narrow_range only
  d.bases = nullptr;
  d.marks = nullptr;
  d.grey = nullptr;
  d.start = 0;
  d.good = PhaseGood();
  d.push = kHealPushCount;
  d.cap = 0;
  d.logs = gNoLogs;
  HealRoundWitness();  // no cycle has run: no heal of an ended one can be running
  if (!HealCycleBegin(d)) PANIC("heal drill: HealCycleBegin refused the count cycle");
  DisplayString("heal drill: count cycle open, heap [");
  DisplayUint64(d.lo);
  DisplayString(", ");
  DisplayUint64(d.hi);
  DisplayString("), colour ");
  DisplayUint64(d.good);
  DisplayString("\n");
}

void HealDrillReport() {
  const HealCounts c = HealCountsNow();
  DisplayString("heal drill: calls ");
  DisplayUint64(c.calls);
  DisplayString(", pushes ");
  DisplayUint64(c.pushes);
  DisplayString(", outside ");
  DisplayUint64(c.outside);
  DisplayString(", writes ");
  DisplayUint64(c.writes);
  DisplayString(", cas lost ");
  DisplayUint64(c.cas_lost);
  DisplayString("\n");
}
#endif  // KRAKEN_HEAL_DRILL
