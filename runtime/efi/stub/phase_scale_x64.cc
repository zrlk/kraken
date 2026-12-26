/*
 * Kraken EFI stub, x86-64: the handshake's timings under load (build.sh PHASE_SCALE=1, with
 * PHASE_SELFTEST=1; a test build): the handshake under `always` and under `in-cycle` with many
 * runnable threads: its length, on whose time, and the longest delay any thread sees. The load
 * is a unit with N runnable threads (runtime/efi/units/phscale); this file only measures, it
 * changes no decision of the handshake.
 *
 * - The length: PhaseFlip's TSC before the generation is stored (PhaseScalePublish) and
 *   once the generation is complete (PhaseScaleComplete): the longest, the sum and a log2
 *   histogram; split into the round (publish to the start of the wait, t0) and the wait.
 * - On whose time: the round's function on each CPU (PhaseRoundAck, interrupts masked),
 *   timed from its entry to its return (PhaseScaleFnTimer): runs, sum and longest; beside it the
 *   flipper's own wait (the length's split). The queue's members at each run (wsum / kRqW0, one load)
 *   give the load the CPU held: the most on one CPU.
 * - The longest delay a thread sees: at each flip of a thread's generation (at its
 *   dispatch, at an armed thread's switch-out checkpoint, or, eager, by the queue walk), the
 *   TSC since the target generation was published: counts by site, the longest and a log2
 *   histogram; and "behind", since the first generation the thread missed (its old one + 1)
 *   was published, the longest (a thread parked across flips counts its parked time there).
 *   The publish times are kept by generation mod kRing; a flip whose generation's entry has
 *   been reused (kRing flips later) is counted stale and not timed, and one whose TSC reads
 *   before the publish (another CPU's TSC behind) is counted as skew and not timed.
 * The words: gPubGen/gPubTsc (the flipper's only, OrdStore64: the generation's entry is
 * cleared, the time stored, then the generation; a reader loads the generation, the time and
 * the generation again), the flipper's counts (the flipper's only), ScaleStat (one block per
 * CPU, Xadd64 or a Cas64 max on the block of the CPU that names it, interrupts masked at every
 * site; read by the report only).
 */
#include "phase_x64.h"

#if defined(KRAKEN_PHASE_SCALE) && KRAKEN_PHASE_SCALE
#include <stdint.h>

#include "debug.h"      // DisplayString, DisplayUint64
#include "ord_x64.h"    // OrdLoad64, OrdStore64, Cas64, Xadd64
#include "stat_x64.h"   // StatCpu, StatLoad, kStatCpus
#include "x64.h"        // Cpu, kMaxCpus, rdtsc, kRqW0

extern uint64_t gTicksPerSecond;  // stub_x64.cc

namespace {
constexpr uint64_t kRing = 1024;   // publish times kept, by generation mod kRing
constexpr uint32_t kBuckets = 48;  // log2 buckets: b holds [2^b, 2^(b+1)) ticks (0 in bucket 0)
uint64_t gPubGen[kRing];
uint64_t gPubTsc[kRing];
uint64_t gPubNow;  // the current flip's publish time
uint64_t gFirstPub, gLastDone;  // the first flip's publish time, the last flip's completion (TSC)
// The flipper's counts (the length).
uint64_t gFlipsTimed, gLenMax, gLenSum, gRoundMax, gRoundSum, gWaitMax, gWaitSum;
uint64_t gLenHist[kBuckets];
struct alignas(64) ScaleStat {
  uint64_t fn_runs;          // the round's function ran here
  uint64_t fn_sum;           // its ticks, summed
  uint64_t fn_max;           // its longest run (a Cas64 max)
  uint64_t members_max;      // the most queue members at a run (a Cas64 max)
  uint64_t flips[3];         // threads' flips timed: at a dispatch, at a switch-out, by the eager walk
  uint64_t delay_max;        // the longest delay from the target's publish to the flip (a Cas64 max)
  uint64_t stale;            // flips whose target's entry was reused
  uint64_t skew;             // flips whose TSC read before the publish
  uint64_t behind_max;       // the longest from the first generation the thread missed (seen + 1) to the flip
  uint64_t behind_stale;     // flips whose first missed generation's entry was reused (or never kept)
  uint64_t delay_hist[kBuckets];
};
static_assert(sizeof(ScaleStat) == 512, "eight lines per CPU");
ScaleStat gScale[kMaxCpus];
ScaleStat& Sc() { return gScale[StatCpu()]; }

uint32_t Bucket(uint64_t v) {
  const uint32_t b = v == 0 ? 0 : 63 - static_cast<uint32_t>(__builtin_clzll(v));
  return b < kBuckets ? b : kBuckets - 1;
}
void Max(uint64_t* w, uint64_t v) {
  for (uint64_t cur = OrdLoad64(w); cur < v;) {
    const uint64_t was = Cas64(w, cur, v);
    if (was == cur) break;
    cur = was;
  }
}
uint64_t ScSum(uint64_t ScaleStat::*f) {
  uint64_t n = 0;
  for (uint32_t i = 0; i < kStatCpus; ++i) n += StatLoad(&(gScale[i].*f));
  return n;
}
uint64_t ScMax(uint64_t ScaleStat::*f) {
  uint64_t m = 0;
  for (uint32_t i = 0; i < kStatCpus; ++i) { const uint64_t v = StatLoad(&(gScale[i].*f)); m = v > m ? v : m; }
  return m;
}
void Hist(const char* what, const uint64_t* h, uint64_t stride) {
  DisplayString("phase scale: ");
  DisplayString(what);
  DisplayString(" log2");
  for (uint32_t b = 0; b < kBuckets; ++b) {
    const uint64_t n = h[b * stride];
    if (n == 0) continue;
    DisplayString(" ");
    DisplayUint64(b);
    DisplayString(":");
    DisplayUint64(n);
  }
  DisplayString("\n");
}
}  // namespace

void PhaseScalePublish(uint64_t gen) {
  const uint64_t t = rdtsc(), i = gen % kRing;
  OrdStore64(&gPubGen[i], 0);
  OrdStore64(&gPubTsc[i], t);
  OrdStore64(&gPubGen[i], gen);
  gPubNow = t;
  if (OrdLoad64(&gFirstPub) == 0) OrdStore64(&gFirstPub, t);
}

void PhaseScaleComplete(uint64_t gen, uint64_t wait_t0) {
  (void)gen;
  const uint64_t now = rdtsc(), len = now - gPubNow, round = wait_t0 - gPubNow, wait = now - wait_t0;
  Xadd64(&gFlipsTimed, 1);
  Xadd64(&gLenSum, len);
  Xadd64(&gRoundSum, round);
  Xadd64(&gWaitSum, wait);
  Max(&gLenMax, len);
  Max(&gRoundMax, round);
  Max(&gWaitMax, wait);
  Xadd64(&gLenHist[Bucket(len)], 1);
  OrdStore64(&gLastDone, now);
}

uint64_t PhaseScaleFnIn(const Cpu& c) {
  Max(&Sc().members_max, c.rq.wsum / kRqW0);
  return rdtsc();
}

void PhaseScaleFnOut(uint64_t t0) {
  const uint64_t d = rdtsc() - t0;
  Xadd64(&Sc().fn_runs, 1);
  Xadd64(&Sc().fn_sum, d);
  Max(&Sc().fn_max, d);
}

namespace {
// The publish time of gen, if its entry still holds it (false: reused).
bool PubTime(uint64_t gen, uint64_t* t) {
  const uint64_t i = gen % kRing;
  const uint64_t g1 = OrdLoad64(&gPubGen[i]);
  *t = OrdLoad64(&gPubTsc[i]);
  return g1 == gen && OrdLoad64(&gPubGen[i]) == gen;
}
}  // namespace

void PhaseScaleFlipped(uint64_t seen, uint64_t gen, uint32_t where) {
  const uint64_t now = rdtsc();
  uint64_t t = 0, t1 = 0;
  if (!PubTime(gen, &t)) {
    Xadd64(&Sc().stale, 1);
    return;
  }
  if (now < t) {
    Xadd64(&Sc().skew, 1);
    return;
  }
  Xadd64(&Sc().flips[where], 1);
  Max(&Sc().delay_max, now - t);
  Xadd64(&Sc().delay_hist[Bucket(now - t)], 1);
  if (seen + 1 != gen && (!PubTime(seen + 1, &t1) || now < t1)) {
    Xadd64(&Sc().behind_stale, 1);
  } else {
    Max(&Sc().behind_max, now - (seen + 1 == gen ? t : t1));
  }
}

void PhaseScaleReport() {
  DisplayString("phase scale: flips timed ");
  DisplayUint64(OrdLoad64(&gFlipsTimed));
  DisplayString(", length max ");
  DisplayUint64(OrdLoad64(&gLenMax));
  DisplayString(" sum ");
  DisplayUint64(OrdLoad64(&gLenSum));
  DisplayString(", round max ");
  DisplayUint64(OrdLoad64(&gRoundMax));
  DisplayString(" sum ");
  DisplayUint64(OrdLoad64(&gRoundSum));
  DisplayString(", wait max ");
  DisplayUint64(OrdLoad64(&gWaitMax));
  DisplayString(" sum ");
  DisplayUint64(OrdLoad64(&gWaitSum));
  DisplayString(" (TSC ticks, publish to complete)\n");
  Hist("length", gLenHist, 1);
  DisplayString("phase scale: round function runs ");
  DisplayUint64(ScSum(&ScaleStat::fn_runs));
  DisplayString(", ticks sum ");
  DisplayUint64(ScSum(&ScaleStat::fn_sum));
  DisplayString(" max ");
  DisplayUint64(ScMax(&ScaleStat::fn_max));
  DisplayString(", queue members at a run, most on one CPU ");
  DisplayUint64(ScMax(&ScaleStat::members_max));
  DisplayString("\n");
  uint64_t f[3] = {0, 0, 0}, hist[kBuckets];
  for (uint32_t b = 0; b < kBuckets; ++b) hist[b] = 0;
  for (uint32_t i = 0; i < kStatCpus; ++i) {
    for (uint32_t k = 0; k < 3; ++k) f[k] += StatLoad(&gScale[i].flips[k]);
    for (uint32_t b = 0; b < kBuckets; ++b) hist[b] += StatLoad(&gScale[i].delay_hist[b]);
  }
  DisplayString("phase scale: thread flips timed at dispatch ");
  DisplayUint64(f[0]);
  DisplayString(", at a switch-out ");
  DisplayUint64(f[1]);
  DisplayString(", eager ");
  DisplayUint64(f[2]);
  DisplayString(", stale ");
  DisplayUint64(ScSum(&ScaleStat::stale));
  DisplayString(", skew ");
  DisplayUint64(ScSum(&ScaleStat::skew));
  DisplayString(", longest delay ");
  DisplayUint64(ScMax(&ScaleStat::delay_max));
  DisplayString(", longest behind ");
  DisplayUint64(ScMax(&ScaleStat::behind_max));
  DisplayString(", behind stale ");
  DisplayUint64(ScSum(&ScaleStat::behind_stale));
  DisplayString(" (TSC ticks, publish to flip)\n");
  Hist("delay", hist, 1);
  DisplayString("phase scale: TSC ticks per second ");
  DisplayUint64(gTicksPerSecond);
  DisplayString(", first publish ");
  DisplayUint64(OrdLoad64(&gFirstPub));
  DisplayString(", last complete ");
  DisplayUint64(OrdLoad64(&gLastDone));
  DisplayString(", report ");
  DisplayUint64(rdtsc());
  DisplayString(" (TSC)\n");
}
#endif  // KRAKEN_PHASE_SCALE
