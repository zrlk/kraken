/*
 * Kraken EFI stub, x86-64: the drive's timing probes (DRIVE_TIMING=1,
 * build.sh; a test build, with a DRIVE_POLICY): one drive at a
 * preemption, from the preempting interrupt to the switch, by part, with
 * the drive on (always, in-cycle inside a cycle) and off (never, in-cycle
 * outside a cycle). Times are TSC ticks; only a board's numbers mean
 * anything, an emulator's rows check the bookkeeping.
 *
 * The points, per CPU (hooks on existing lines, thread_x64.h):
 *   irq  InterruptStub's entry (C++: after entry.asm's state save, a
 *        constant the board run measures against the debug-trap self-test's
 *        int round trip, DB_SELFTEST);
 *   t0   the irq of the interrupt whose end took the decision
 *        (ThreadPreemptCheck -> KRAKEN_DRIVE_START -> DtDriveStart);
 *   t1   the end of the decision's lookup (DriveStops; 0 when none ran);
 *   t2   DriveStart returned (stops armed in DR0/DR1; DR7 at the iretq);
 *   t3   DriveStop's entry (the #DB at the stop);
 *   t4   Resume's entry for the next thread (the switch in).
 * Only unit threads are recorded (kernel-made threads are never driven).
 * A mid-block dispatch's drive (in-cycle and always: DriveResumeMid, armed
 * at Resume, not at a decision) has no decision and is not timed; its stops
 * are counted apart (Cpu::drive_mid_stops), so the drive totals equal every
 * CPU's drive stops less those.
 * A sample is completed at the next Resume: kind and switch-out path pick
 * its histograms; a decision overtaken by another (a drive a routine entry
 * ended whose yield did not switch, DtStays) is counted as abandoned.
 *
 * The timer-sourced wake (with PARK_TEST_TICKS, build.sh): the
 * boot CPU's tick unparks the unit's main thread every K ticks (stub_x64.cc).
 * When main is blocked in park at that tick, the tick's irq time is the
 * wake's t0 (DtWake), and main's next Resume its run (t5). The sample goes
 * by how the thread main took the CPU from left: through a drive's stop
 * (wake via drive), preempted at the decision (wake immediate: never,
 * in-cycle outside a cycle, at a safe point), or any other way (the CPU was
 * idle, or the thread yielded or parked). Main is homed on the boot CPU and
 * the tick runs there, so the record is that CPU's. A wake while main is
 * runnable or running only sets its permit: not counted (wakes not blocked).
 * With DTIME_LINE (build.sh), the wake comes through a line instead: the
 * tick sends a test line on the boot CPU a self-IPI, and the line's handler
 * (line_selftest.asm, LineTestHandler, the unit's convention) unparks main
 * through DtLineUnpark, which marks the wake (DtWake, t0 = the line
 * interrupt's irq) and then calls slot 4's entry. "dtime: line kicks ..."
 * then follows the wake line; kicks and handler runs differ by at most the
 * one in flight at the end.
 * The pending wake is per CPU (DtCpu::wake_t): the CPU that marks it is
 * the one whose next switch to the thread clears it, so a line homed on
 * any CPU is measured on that CPU; a wake whose thread runs elsewhere is
 * counted as "run off the boot CPU" (the line's name for off the waking
 * CPU) when the next wake finds the slot still set, or as pending at the end.
 * Cross-CPU wakes and the NIC source are not measured here.
 *
 * DTIME_SPLIT (build.sh; a diagnostic image, its totals not of record):
 * every lookup on the drive's path timed by its site (KRAKEN_DT_LK,
 * thread_x64.h): the decision's, a re-drive's, DriveStop's re-check and
 * DriveSavedPreempted's. DriveResumeMid's (a mid-block dispatch's
 * DriveStops) has no site and is counted as untimed; an always row has
 * none. DTIME_SPLIT_NEG=no_site, a negative control, counts a re-drive's
 * as untimed too, so an always row must FAIL. Once per decision also the pc-only lookup
 * (SccNextSafePoints, no frame walk) as a control, before the decision's
 * own (it lengthens entry-lookup by its time); the drive and immediate
 * totals split by the thread's stack depth at the decision (shallow: less
 * than 64 KiB used), and run-to-stop by whether a re-drive came. One more
 * line holds the split's summary (KRAKEN DTIME SPLIT SUMMARY).
 * DTIME_DEPTH (build.sh; not with DTIME_SPLIT; its times are not used): on
 * one decision in 16, the thread's frame chain walked from its rbp (to a
 * zero or misaligned link, one outside its stack, or 65536 frames), its
 * frames and the stack's bytes in use kept as histograms; "capped" counts
 * the walks of 4096 frames or more (where the lookup's own walk stops).
 * DTIME_WAKE (build.sh; with PARK_TEST_TICKS; implied by DTIME_DRIVER):
 * per measured wake, the interrupts its CPU took from the waking one to
 * main's run (0: run at the waking interrupt's end), and whether the queue
 * would switch at the waking interrupt's end (ThreadPreemptCheck's test,
 * evaluated only when a thread was running there). DTIME_DRIVER marks
 * main a driver at its first switch in (ThreadMarkDriverTcb); the report
 * reads main's queue parameters back.
 *
 * Histograms: 1024 linear buckets of 4 ticks (below 4096), then 64 per
 * power of two up to 2^48; a percentile is reported as its bucket's upper
 * bound, least/worst/mean exactly. CPUs past kDtCpus are counted, not
 * recorded. Every record is its CPU's, written with interrupts masked
 * (the hooks run in the interrupt path, in Resume and in the #DB); the
 * report runs at the unit's end, after the other CPUs stopped.
 */
#include "debug.h"
#include "runtime_x64.h"
#include "thread_x64.h"
#if defined(KRAKEN_DTIME_LINE_TEST) && KRAKEN_DTIME_LINE_TEST
#include "line_x64.h"
#endif
#include "x64.h"

#if defined(KRAKEN_DRIVE_TIMING) && KRAKEN_DRIVE_TIMING
extern Cpu gCpus[kMaxCpus];        // stub_x64.cc
extern "C" uint32_t gCpuCount;     // stub_x64.cc
extern uint64_t gTicksPerSecond;   // stub_x64.cc
#if defined(KRAKEN_DTIME_WAKE) && KRAKEN_DTIME_WAKE
extern SccTcb* gParkTestThread;    // stub_x64.cc (PARK_TEST_TICKS)
#endif

namespace {
constexpr uint32_t kDtCpus = 8;
constexpr uint32_t kLin = 1024, kLinShift = 2, kPerOctave = 64, kOctaves = 36;  // 2^12 .. 2^48
constexpr uint32_t kBuckets = kLin + kPerOctave * kOctaves;

enum Part : uint32_t {
  kEntryLookup,   // t1 - t0, a drive's decision with its lookup
  kArm,           // t2 - t1
  kRunToStop,     // t3 - t2
  kStopSwitch,    // t4 - t3
  kDriveTotal,    // t4 - t0, a drive that reached its stop
  kImmediate,     // t4 - t0, preempted at the decision (never, off-cycle, at a safe point, refused)
  kRoutineEnd,    // t4 - t0, a drive a routine entry ended, switched at the routine's yield
  kRedriveSave,   // t4 - t0, a drive whose re-drive found a safe point and preempted there
  kWakeDrive,     // wake t0 to main's run, main took the CPU at a drive's stop
  kWakeImm,       // the same, at a preemption taken at the decision
  kWakeOther,     // the same, any other way (idle CPU, a yield, a park)
#if defined(KRAKEN_DTIME_SPLIT) && KRAKEN_DTIME_SPLIT
  kLkDecision,    // the decision's lookup (DriveStops from DriveStart)
  kLkStop,        // DriveStop's re-check
  kLkSave,        // DriveSavedPreempted's re-check
  kLkRedrive,     // a re-drive's (DriveStops from DriveContinue)
  kLkControl,     // the pc-only lookup at a decision (no walk)
  kTotalShallow,  // drive total, the stack shallow at the decision
  kTotalDeep,
  kImmShallow,    // immediate total, likewise
  kImmDeep,
  kRunStop0,      // run-to-stop, no re-drive
  kRunStopRe,     // run-to-stop, re-driven
#endif
#if defined(KRAKEN_DTIME_WAKE) && KRAKEN_DTIME_WAKE
  kWakeIrqs,      // interrupts from the wake's to main's run (counts, not ticks)
#endif
#if defined(KRAKEN_DTIME_DEPTH) && KRAKEN_DTIME_DEPTH
  kDepthFrames,   // frames on the chain at a sampled decision (counts)
  kDepthBytes,    // stack_top - rsp there (bytes)
#endif
  kParts
};
const char* const kPartName[kParts] = {"drive entry-lookup", "drive arm", "drive run-to-stop", "drive stop-switch",
                                       "drive total", "immediate total", "routine-end total", "re-drive-save total",
                                       "wake via drive", "wake immediate", "wake other",
#if defined(KRAKEN_DTIME_SPLIT) && KRAKEN_DTIME_SPLIT
                                       "lookup decision", "lookup stop re-check", "lookup save re-check",
                                       "lookup re-drive", "lookup pc-only control", "drive total shallow",
                                       "drive total deep", "immediate shallow", "immediate deep",
                                       "run-to-stop 0 re-drives", "run-to-stop re-driven",
#endif
#if defined(KRAKEN_DTIME_WAKE) && KRAKEN_DTIME_WAKE
                                       "wake interrupts",
#endif
#if defined(KRAKEN_DTIME_DEPTH) && KRAKEN_DTIME_DEPTH
                                       "depth frames", "depth bytes",
#endif
};
#if defined(KRAKEN_DTIME_DEPTH) && KRAKEN_DTIME_DEPTH
constexpr uint64_t kDepthCap = 65536, kDepthLookupCap = 4096;
#endif
#if defined(KRAKEN_DTIME_SPLIT) && KRAKEN_DTIME_SPLIT
constexpr uint64_t kShallowBytes = 64 * 1024;
#endif

enum Kind : uint32_t { kNone, kDrive, kTramp, kImm };

struct Hist {
  uint64_t n, sum, least, worst;
  uint32_t b[kBuckets];
};

struct alignas(64) DtCpu {
  uint64_t irq, t0, t1, t1f, t2, t3, redrive0;
  uint32_t kind, out;
  uint64_t drives, stops, imm, routine_end, redrive_save, tramp, redriven, abandoned, other, order_bad, no_t0, cycle_in;
  // This CPU's pending wake: set by DtWake and cleared by DtSwitch, both on
  // this CPU with interrupts masked, so each slot has one writer. A wake
  // whose thread runs on another CPU stays pending until this CPU's next
  // wake of it finds it blocked again: counted off-CPU then.
  SccTcb* wake_t;
  uint64_t wake_t0, wakes, wakes_not_blocked, wake_cycle_in, wakes_off_cpu;
  uint64_t first;  // the TSC at this CPU's first switch (DtSwitch, on this CPU): the unit time's start
#if defined(KRAKEN_DTIME_SPLIT) && KRAKEN_DTIME_SPLIT
  uint64_t lk0;      // the running lookup's start (DtLkBegin)
  uint32_t site;     // DriveStops' caller (DtSite; 0: none timed)
  uint32_t deep;     // the decision's stack class
  uint64_t lk_other; // lookups through DriveStops from no timed site
#endif
#if defined(KRAKEN_DTIME_WAKE) && KRAKEN_DTIME_WAKE
  uint64_t irqs;          // interrupts taken on this CPU (DtIrq)
  uint64_t wake_irqs0;    // irqs at the pending wake's mark
  uint32_t wake_eval;     // the pending wake's interrupt-end test not yet taken
  uint64_t wake_tests, wake_switch_now;
#endif
#if defined(KRAKEN_DTIME_DEPTH) && KRAKEN_DTIME_DEPTH
  uint64_t depth_seen, depth_capped, depth_hit_cap;
#endif
  Hist h[kParts];
};
DtCpu gDt[kDtCpus];
uint64_t gDtSkipped;  // hook calls on CPUs past kDtCpus (any CPU may bump it: counted loosely)
#if defined(KRAKEN_DTIME_LINE_TEST) && KRAKEN_DTIME_LINE_TEST
// What LineTestHandler reads (line_selftest.asm, ENV_*; as line_selftest_x64.cc's LineTestEnv).
struct DtLineEnv {
  uint64_t runs;
  SccTcb* tcb;
  const void* unpark;  // DtLineUnpark
  uint64_t mode;       // 0: unpark
  const void* print;
  uint64_t fault;
};
LineSlot* gDtLine;      // the line-sourced wake's line (DtLineSetup)
DtLineEnv gDtLineEnv;   // its handler's env
uint64_t gDtLineKicks;  // self-IPIs sent (the boot CPU's tick; Xadd64)
#endif
#if defined(KRAKEN_DTIME_WAKE) && KRAKEN_DTIME_WAKE
uint64_t gDtDriverMarks;  // main marked at a switch in (DtSwitch; boot CPU)
#endif

DtCpu* Dt(const Cpu& c) { return c.index < kDtCpus ? &gDt[c.index] : nullptr; }

uint32_t Bucket(uint64_t v) {
  if (v < (uint64_t{kLin} << kLinShift)) return static_cast<uint32_t>(v >> kLinShift);
  uint32_t e = 63 - static_cast<uint32_t>(__builtin_clzll(v));  // 12 ..
  if (e >= 12 + kOctaves) return kBuckets - 1;
  uint32_t m = static_cast<uint32_t>(v >> (e - 6)) & (kPerOctave - 1);
  return kLin + (e - 12) * kPerOctave + m;
}
uint64_t BucketTop(uint32_t i) {
  if (i < kLin) return (uint64_t{i} << kLinShift) + ((uint64_t{1} << kLinShift) - 1);
  uint32_t e = 12 + (i - kLin) / kPerOctave, m = (i - kLin) % kPerOctave;
  return ((uint64_t{kPerOctave} + m + 1) << (e - 6)) - 1;
}

void Add(Hist& h, uint64_t v) {
  if (h.n == 0 || v < h.least) h.least = v;
  if (v > h.worst) h.worst = v;
  ++h.n;
  h.sum += v;
  ++h.b[Bucket(v)];
}
}  // namespace

void DtIrq() {
  const uint32_t i = ThisCpuIndex();
  if (i < kDtCpus) {
    gDt[i].irq = rdtsc();
#if defined(KRAKEN_DTIME_WAKE) && KRAKEN_DTIME_WAKE
    ++gDt[i].irqs;
    gDt[i].wake_eval = 0;  // a wake's test is its own interrupt's end only (none when idle there)
#endif
  }
}

#if defined(KRAKEN_DTIME_SPLIT) && KRAKEN_DTIME_SPLIT
void DtSite(Cpu& c, uint32_t site) {
#if defined(KRAKEN_DTIME_SPLIT_NEG) && KRAKEN_DTIME_SPLIT_NEG == 1
  if (site == 4) site = 0;  // no_site: the re-drive's lookup goes untimed
#endif
  if (DtCpu* d = Dt(c)) d->site = site;
}

void DtLkBegin(Cpu& c) {
  if (DtCpu* d = Dt(c)) d->lk0 = rdtsc();
}

// site 0: DriveStops' lookup, timed as its caller's site (then cleared).
int DtLkEnd(Cpu& c, uint32_t site, int n) {
  const uint64_t now = rdtsc();
  DtCpu* d = Dt(c);
  if (d == nullptr) return n;
  if (site == 0) {
    site = d->site;
    d->site = 0;
  }
  if (site == 0 || c.current == nullptr || c.current->kernel_code != 0) {
    if (site == 0) ++d->lk_other;
    return n;
  }
  static constexpr uint32_t kPart[5] = {0, kLkDecision, kLkStop, kLkSave, kLkRedrive};
  if (site < 5 && d->lk0 <= now) Add(d->h[kPart[site]], now - d->lk0);
  return n;
}
#endif

#if defined(KRAKEN_DTIME_WAKE) && KRAKEN_DTIME_WAKE
// ThreadPreemptCheck's switch test. DtWake marks a wake in its interrupt and
// the next interrupt's entry unmarks it, so a test with the mark set is at
// the waking interrupt's end (none comes when the CPU was idle there).
bool DtWouldSwitch(Cpu& c) {
  const bool sw = RqWouldSwitch(&c.rq);
  DtCpu* d = Dt(c);
  if (d != nullptr && d->wake_eval != 0) {
    d->wake_eval = 0;
    ++d->wake_tests;
    if (sw) ++d->wake_switch_now;
  }
  return sw;
}
#endif

void DtLookup(Cpu& c) {
  if (DtCpu* d = Dt(c)) d->t1 = rdtsc();
}

bool DtDriveStart(Cpu& c, SccTcb* t, const uint64_t* frame, uint64_t rbp) {
  DtCpu* d = Dt(c);
  if (d == nullptr || t->kernel_code != 0) {
    if (d == nullptr) ++gDtSkipped;
    return DriveStart(c, t, frame, rbp);
  }
  if (d->kind != kNone) ++d->abandoned;
  d->t0 = d->irq;
  d->t1 = 0;
  d->t3 = 0;
  d->out = 0;
  if (c.drive_cycle_armed != 0) ++d->cycle_in;
#if defined(KRAKEN_DTIME_SPLIT) && KRAKEN_DTIME_SPLIT
  d->deep = t->stack_top - frame[3] >= kShallowBytes ? 1 : 0;
  {
    uint64_t ctl[2];
    const uint64_t a = rdtsc();
    (void)SccNextSafePoints(frame[0], ctl, 2);
    const uint64_t b = rdtsc();
    if (a <= b) Add(d->h[kLkControl], b - a);
  }
  d->site = 1;
#endif
#if defined(KRAKEN_DTIME_DEPTH) && KRAKEN_DTIME_DEPTH
  if ((d->depth_seen++ & 15) == 0) {
    const uint64_t sp = frame[3], top = t->stack_top;
    uint64_t fp = rbp, n = 0;
    while (n < kDepthCap && fp != 0 && (fp & 7) == 0 && fp >= sp && fp + 16 <= top) {
      ++n;
      const uint64_t next = *reinterpret_cast<const uint64_t*>(fp);
      if (next <= fp) break;  // the chain only climbs
      fp = next;
    }
    if (n >= kDepthLookupCap) ++d->depth_capped;
    if (n >= kDepthCap) ++d->depth_hit_cap;
    Add(d->h[kDepthFrames], n);
    Add(d->h[kDepthBytes], top > sp ? top - sp : 0);
  }
#endif
  const bool taken = DriveStart(c, t, frame, rbp);
#if defined(KRAKEN_DTIME_SPLIT) && KRAKEN_DTIME_SPLIT
  d->site = 0;
#endif
  d->t2 = rdtsc();
  d->t1f = d->t1;
  if (taken && c.drive_active != 0) {
    d->kind = kDrive;
    d->redrive0 = c.drive_redrives;
    ++d->drives; KRAKEN_DTC_DRIVE(c)
  } else if (taken) {
    d->kind = kTramp;  // a trampoline: its routine's return yields
    ++d->tramp;
  } else {
    d->kind = kImm;  // preempted at once (ThreadPreemptCheck goes on)
  }
  return taken;
}

void DtStop(Cpu& c) {
  if (DtCpu* d = Dt(c)) d->t3 = rdtsc();
}

void DtOut(Cpu& c, uint32_t kind) {
  if (DtCpu* d = Dt(c)) d->out = kind;
}

void DtStays(Cpu& c) {
  DtCpu* d = Dt(c);
  if (d != nullptr && d->kind != kNone) {
    ++d->abandoned;
    d->kind = kNone;
  }
}

void DtWake(SccTcb* t) {
  const uint32_t i = ThisCpuIndex();
  if (i >= kDtCpus) {
    ++gDtSkipped;
    return;
  }
  DtCpu& d = gDt[i];
  if (t->state != kThreadBlocked) {
    ++d.wakes_not_blocked;
    return;
  }
  if (d.wake_t != nullptr) ++d.wakes_off_cpu;  // the last one ran elsewhere: t blocked again unseen here
  d.wake_t = t;
  d.wake_t0 = d.irq;
#if defined(KRAKEN_DTIME_WAKE) && KRAKEN_DTIME_WAKE
  d.wake_irqs0 = d.irqs;
  d.wake_eval = 1;
#endif
  if (gCpus[i].drive_cycle_armed != 0) ++d.wake_cycle_in;
  ++d.wakes;
}

void DtSwitch(Cpu& c, SccTcb* t) {
  DtCpu* d = Dt(c);
  if (d == nullptr) return;
  const uint64_t t4 = rdtsc();
  if (d->first == 0) d->first = t4; KRAKEN_DTR_SEEN(c, t)
#if defined(KRAKEN_DTIME_DRIVER) && KRAKEN_DTIME_DRIVER
  if (t != nullptr && t == gParkTestThread && gDtDriverMarks == 0 && ThreadMarkDriverTcb(c, t)) ++gDtDriverMarks;
#endif
  if (t == d->wake_t && t != nullptr) {
    d->wake_t = nullptr;
#if defined(KRAKEN_DTIME_WAKE) && KRAKEN_DTIME_WAKE
    d->wake_eval = 0;
#endif
    if (d->wake_t0 <= t4) {
      const bool drive = d->kind == kDrive && d->out == 1 && d->t3 != 0;
      const bool imm = d->kind == kImm && d->out == 1;
      Add(d->h[drive ? kWakeDrive : imm ? kWakeImm : kWakeOther], t4 - d->wake_t0);
#if defined(KRAKEN_DTIME_WAKE) && KRAKEN_DTIME_WAKE
      // The waking interrupt counted itself (DtIrq before DtWake): 0 when main runs at its end.
      Add(d->h[kWakeIrqs], d->irqs - d->wake_irqs0);
#endif
    } else {
      ++d->order_bad;
    }
  }
  if (d->kind == kNone) return;
  const uint32_t kind = d->kind, out = d->out;
  d->kind = kNone;
  d->out = 0;
  if (d->t0 == 0) {
    ++d->no_t0;
    return;
  }
  if (kind == kImm && out == 1) {
    ++d->imm;
    if (d->t0 > t4) { ++d->order_bad; return; }
    Add(d->h[kImmediate], t4 - d->t0);
#if defined(KRAKEN_DTIME_SPLIT) && KRAKEN_DTIME_SPLIT
    Add(d->h[d->deep != 0 ? kImmDeep : kImmShallow], t4 - d->t0);
#endif
  } else if (kind == kDrive && out == 1 && d->t3 != 0) {
    if (!(d->t0 <= d->t1f && d->t1f <= d->t2 && d->t2 <= d->t3 && d->t3 <= t4)) {
      ++d->order_bad;
      return;
    }
    ++d->stops;
    if (c.drive_redrives != d->redrive0) ++d->redriven; KRAKEN_DTR_CHAIN(c, c.drive_redrives - d->redrive0, false)
    Add(d->h[kEntryLookup], d->t1f - d->t0);
    Add(d->h[kArm], d->t2 - d->t1f);
    Add(d->h[kRunToStop], d->t3 - d->t2);
    Add(d->h[kStopSwitch], t4 - d->t3);
    Add(d->h[kDriveTotal], t4 - d->t0); KRAKEN_DTC_DONE(c, c.drive_redrives != d->redrive0, false, t4 - d->t0)
#if defined(KRAKEN_DTIME_SPLIT) && KRAKEN_DTIME_SPLIT
    Add(d->h[d->deep != 0 ? kTotalDeep : kTotalShallow], t4 - d->t0);
    Add(d->h[c.drive_redrives != d->redrive0 ? kRunStopRe : kRunStop0], d->t3 - d->t2);
#endif
  } else if (kind == kDrive && out == 1) {
    ++d->redrive_save; KRAKEN_DTR_CHAIN(c, c.drive_redrives - d->redrive0, true)
    if (d->t0 > t4) { ++d->order_bad; return; }
    Add(d->h[kRedriveSave], t4 - d->t0); KRAKEN_DTC_DONE(c, true, true, t4 - d->t0)
  } else if ((kind == kDrive || kind == kTramp) && out == 2) {
    ++d->routine_end;
    if (d->t0 > t4) { ++d->order_bad; return; }
    Add(d->h[kRoutineEnd], t4 - d->t0);
  } else {
    ++d->other;
  }
}

namespace {
Hist gMerged;  // the report's scratch (the report runs once, on one CPU)

void Show(const char* name, uint64_t v) {
  DisplayString(name);
  DisplayUint64(v);
}

uint64_t Quantile(const Hist& h, uint64_t num, uint64_t den) {
  uint64_t want = (h.n * num + den - 1) / den, acc = 0;
  if (want == 0) want = 1;
  for (uint32_t i = 0; i < kBuckets; ++i) {
    acc += h.b[i];
    if (acc >= want) {
      uint64_t top = BucketTop(i);
      return top > h.worst ? h.worst : top;
    }
  }
  return h.worst;
}
}  // namespace

void DtReport() {
  const uint64_t end = rdtsc();
  const uint32_t ncpu = gCpuCount, rec = ncpu < kDtCpus ? ncpu : kDtCpus;
  uint64_t cnt[12] = {};
  uint64_t stops_all = 0, mid_all = 0, wk[5] = {}, start = 0;
  for (uint32_t j = 0; j < ncpu; ++j) {
    stops_all += gCpus[j].drive_stops;
    mid_all += gCpus[j].drive_mid_stops;
  }
  for (uint32_t j = 0; j < rec; ++j) {
    const DtCpu& d = gDt[j];
    const uint64_t v[12] = {d.drives, d.stops, d.imm, d.routine_end, d.redrive_save, d.tramp,
                            d.redriven, d.abandoned, d.other, d.order_bad, d.no_t0, d.cycle_in};
    for (int k = 0; k < 12; ++k) cnt[k] += v[k];
    const uint64_t w[5] = {d.wakes, d.wakes_not_blocked, d.wake_cycle_in, d.wakes_off_cpu, d.wake_t != nullptr ? 1u : 0u};
    for (int k = 0; k < 5; ++k) wk[k] += w[k];
    if (d.first != 0 && (start == 0 || d.first < start)) start = d.first;
  }
  Show("dtime: cpus ", ncpu);
  Show(" (recorded ", rec);
  Show("), ticks per second ", gTicksPerSecond);
  Show(", skipped hooks ", gDtSkipped);
  DisplayString("\n");
#if (defined(KRAKEN_DTIME_SPLIT) && KRAKEN_DTIME_SPLIT) || (defined(KRAKEN_DTIME_DEPTH) && KRAKEN_DTIME_DEPTH)
  uint64_t p999[kParts] = {};
#endif
  for (uint32_t p = 0; p < kParts; ++p) {
    Hist& m = gMerged;
    m.n = m.sum = m.least = m.worst = 0;
    for (uint32_t i = 0; i < kBuckets; ++i) m.b[i] = 0;
    for (uint32_t j = 0; j < rec; ++j) {
      const Hist& h = gDt[j].h[p];
      if (h.n == 0) continue;
      if (m.n == 0 || h.least < m.least) m.least = h.least;
      if (h.worst > m.worst) m.worst = h.worst;
      m.n += h.n;
      m.sum += h.sum;
      for (uint32_t i = 0; i < kBuckets; ++i) m.b[i] += h.b[i];
    }
    DisplayString("dtime: ");
    DisplayString(kPartName[p]);
    Show(": n ", m.n);
    Show(", least ", m.least);
    Show(", mean ", m.n != 0 ? m.sum / m.n : 0);
    Show(", median ", m.n != 0 ? Quantile(m, 1, 2) : 0);
    Show(", p99.9 ", m.n != 0 ? Quantile(m, 999, 1000) : 0);
    Show(", worst ", m.worst);
    DisplayString("\n");
#if (defined(KRAKEN_DTIME_SPLIT) && KRAKEN_DTIME_SPLIT) || (defined(KRAKEN_DTIME_DEPTH) && KRAKEN_DTIME_DEPTH)
    p999[p] = m.n != 0 ? Quantile(m, 999, 1000) : 0;
#endif
  }
  const char* const name[12] = {"dtime: drives ", ", stops ", ", immediate ", ", routine ends ", ", re-drive saves ",
                                ", trampolines ", ", re-driven ", ", abandoned ", ", other switches ",
                                ", order bad ", ", no t0 ", ", decisions in a cycle "};
  for (int k = 0; k < 12; ++k) Show(name[k], cnt[k]);
  DisplayString("\n");
  Show("dtime: drive stops on every CPU ", stops_all);
  Show(", of them mid-block dispatches' (not timed) ", mid_all);
  DisplayString("\n");
  Show("dtime: timer wakes ", wk[0]);
  Show(", not blocked ", wk[1]);
  Show(", in a cycle ", wk[2]);
  Show(", run off the boot CPU ", wk[3]);
  Show(", pending at the end ", wk[4]);
  DisplayString("\n");
  // The unit's run time, for the rate of preemptions: from the first switch on a recorded CPU to
  // this report (the lines printed before it at the unit's end are included; they take far less).
  Show("dtime: unit ticks ", start != 0 && start <= end ? end - start : 0);
  DisplayString(" (first switch to report)\n"); KRAKEN_DTR_REPORT()
#if defined(KRAKEN_DTIME_WAKE) && KRAKEN_DTIME_WAKE
  {
    uint64_t tests = 0, now = 0;
    for (uint32_t j = 0; j < rec; ++j) {
      tests += gDt[j].wake_tests;
      now += gDt[j].wake_switch_now;
    }
    const SccTcb* m = gParkTestThread;
    const bool drv = m != nullptr && (m->rq.meta & kRqDriver) != 0;
    Show("dtime: wake switch at once ", now);
    Show(" of tests ", tests);
    DisplayString(drv ? ", main driver yes" : ", main driver no");
    Show(", weight ", m != nullptr ? m->rq.weight : 0);
    Show(", request ", m != nullptr ? m->rq.request : 0);
    Show(", marks ", gDtDriverMarks);
    DisplayString("\n");
  }
#endif
#if defined(KRAKEN_DTIME_LINE_TEST) && KRAKEN_DTIME_LINE_TEST
  Show("dtime: line kicks ", OrdLoad64(&gDtLineKicks));
  Show(", handler runs ", gDtLineEnv.runs);
  Show(", line runs ", gDtLine != nullptr ? gDtLine->runs : 0);
  DisplayString("\n");
#endif
#if defined(KRAKEN_DTIME_DEPTH) && KRAKEN_DTIME_DEPTH
  {
    uint64_t capped = 0, hit = 0, n = 0;
    for (uint32_t j = 0; j < rec; ++j) {
      capped += gDt[j].depth_capped;
      hit += gDt[j].depth_hit_cap;
      n += gDt[j].h[kDepthFrames].n;
    }
    Show("dtime: depth walks ", n);
    Show(", at 4096 frames or more ", capped);
    Show(", at the walk's cap ", hit);
    DisplayString("\n");
    Show("KRAKEN DTIME DEPTH SUMMARY: frames p99.9 ", p999[kDepthFrames]);
    Show(", at-cap share ", capped);
    Show("/", n);
    DisplayString("\n");
  }
#endif
#if defined(KRAKEN_DTIME_SPLIT) && KRAKEN_DTIME_SPLIT
  {
    uint64_t other = 0;
    for (uint32_t j = 0; j < rec; ++j) other += gDt[j].lk_other;
    Show("KRAKEN DTIME SPLIT SUMMARY: lookup p99.9 decision ", p999[kLkDecision]);
    Show(" / stop ", p999[kLkStop]);
    Show(" / save ", p999[kLkSave]);
    Show(" / control ", p999[kLkControl]);
    Show(" (hex ticks), untimed ", other);
    DisplayString("\n");
  }
#endif
KRAKEN_DT_NIC_REPORT() KRAKEN_DTC_REPORT() }

#if defined(KRAKEN_DTIME_LINE_TEST) && KRAKEN_DTIME_LINE_TEST
// line_selftest.asm: the handler in the unit's convention, and its code range.
extern "C" KRAKEN_SCC_ABI void LineTestHandler(void* env);
extern "C" void SccKabiEntry4();  // slot 4's entry (smp_ord_x64.asm)

// The wake mark, then slot 4's entry as a unit's handler calls it (rdi: the
// ThreadId). DTIME_LINE_NEG=no_mark leaves the mark out: no wake is
// measured, so a row with --dtime-min-wakes must FAIL (main still wakes).
extern "C" KRAKEN_SCC_ABI void DtLineUnpark(uint64_t id) {
#if !(defined(KRAKEN_DTIME_LINE_TEST_NEG) && KRAKEN_DTIME_LINE_TEST_NEG == 1)
  DtWake(reinterpret_cast<SccTcb*>(id & ~kColourMask));
#endif
  using Entry4Fn = KRAKEN_SCC_ABI void (*)(uint64_t);
  reinterpret_cast<Entry4Fn>(reinterpret_cast<uintptr_t>(&SccKabiEntry4))(id);
}

// At boot, on the boot CPU, before main runs: the line, then its closure,
// stored before any kick can reach it (the slot is not yet published:
// LineSwapClosure's rule, line_x64.h).
void DtLineSetup(uint32_t bsp_index, SccTcb* main) {
  gDtLine = LineCreate("dtime line", bsp_index);
  if (gDtLine == nullptr) PANIC("dtime: no line for the line-sourced wake");
  gDtLineEnv = DtLineEnv{0, main, reinterpret_cast<const void*>(&DtLineUnpark), 0, nullptr, 0};
  uint64_t old[2];
  LineSwapClosure(gDtLine->closure, reinterpret_cast<uint64_t>(&LineTestHandler),
                  reinterpret_cast<uint64_t>(&gDtLineEnv), old);
}

// The boot CPU's tick (interrupts masked): the self-IPI to the line, taken
// after this interrupt's end.
void DtLineKick(volatile uint32_t* lapic) {
  if (gDtLine == nullptr) return;
  Xadd64(&gDtLineKicks, 1);
  gApic.ipi(lapic, 0, static_cast<uint32_t>(gDtLine->vector) | (1u << 14) | (1u << 18));
}
#endif  // KRAKEN_DTIME_LINE_TEST

#if defined(KRAKEN_DTIME_NICWAKE) && KRAKEN_DTIME_NICWAKE
#include "irq_x64.h"
#include "line_x64.h"
#include "ord_x64.h"

/* DTIME_NICWAKE (build.sh): the wake of a unit's driver by its NIC's line. The
 * unit's first rebind with a handler names the line and the binder, the driver
 * (DtNicBind, on the binder's own thread; the rebind marks it a driver). Every
 * interrupt on that line's vector is bracketed in InterruptStub (interrupts
 * masked): the driver's permit and state before the dispatch, then one class
 * after it:
 *   marked       blocked with permit 0 before, permit 1 after: the handler's
 *                unpark (slot 4 on the driver's home, smp_ord_x64.asm
 *                ThreadUnparkTcb; only t's home writes t's permit, so on the
 *                home with interrupts masked only this handler wrote it). The
 *                wake is marked (DtWake: t0 = this interrupt's entry, DtIrq),
 *                except under DTIME_NICWAKE_NEG=no_mark;
 *   already      the permit was 1 before (an earlier wake not yet taken);
 *   not blocked  the driver was running or runnable;
 *   no unpark    blocked with permit 0 before and after;
 *   off home     taken on another CPU than the driver's home: not bracketed (a
 *                cross-CPU wake is not measured, as the line wake's).
 * "dtime: nic dispatches N, marked M, already A, not blocked B, no unpark U,
 * off home H, cross handler wakes X" (X: every CPU's unparks from a handler of
 * a thread homed elsewhere, ThreadUnparkRemote). */
namespace {
struct DtNicCpu {
  uint64_t dispatches, marked, already, not_blocked, no_unpark, off_home;
};
DtNicCpu gDtNic[kDtCpus];
uint64_t gDtNicSlot;  // LineSlot*, 0 before the bind
uint64_t gDtNicMain;  // SccTcb*: the binder
}  // namespace

void DtNicBind(LineSlot* s, uint64_t code) {
  if (code == 0 || OrdLoad64(&gDtNicSlot) != 0) return;
  const uint64_t flags = IrqSaveCli();
  OrdStore64(&gDtNicMain, reinterpret_cast<uint64_t>(gCpus[ThisCpuIndex()].current));
  OrdStore64(&gDtNicSlot, reinterpret_cast<uint64_t>(s));
  IrqRestore(flags);
}

bool DtNicDispatch(uint64_t vector) {
  const LineSlot* s = reinterpret_cast<const LineSlot*>(OrdLoad64(&gDtNicSlot));
  if (s == nullptr || vector != s->vector) return IrqDispatch(vector);
  SccTcb* t = reinterpret_cast<SccTcb*>(OrdLoad64(&gDtNicMain));
  const uint32_t i = ThisCpuIndex();
  if (i >= kDtCpus) {
    ++gDtSkipped;
    return IrqDispatch(vector);
  }
  DtNicCpu& n = gDtNic[i];
  ++n.dispatches;
  if (t->cpu_home != i) {
    ++n.off_home;
    return IrqDispatch(vector);
  }
  const uint64_t permit0 = t->permit;
  const bool blocked0 = t->state == kThreadBlocked;
  const bool r = IrqDispatch(vector);
  if (permit0 != 0) {
    ++n.already;
  } else if (!blocked0) {
    ++n.not_blocked;
  } else if (t->permit != 0) {
    ++n.marked;
#if !(defined(KRAKEN_DTIME_NICWAKE_NEG) && KRAKEN_DTIME_NICWAKE_NEG == 1)
    DtWake(t);
#endif
  } else {
    ++n.no_unpark;
  }
  return r;
}

void DtNicReport() {
  const uint32_t ncpu = gCpuCount, rec = ncpu < kDtCpus ? ncpu : kDtCpus;
  DtNicCpu a = {};
  for (uint32_t j = 0; j < rec; ++j) {
    a.dispatches += gDtNic[j].dispatches;
    a.marked += gDtNic[j].marked;
    a.already += gDtNic[j].already;
    a.not_blocked += gDtNic[j].not_blocked;
    a.no_unpark += gDtNic[j].no_unpark;
    a.off_home += gDtNic[j].off_home;
  }
  uint64_t cross = 0;
  for (uint32_t j = 0; j < ncpu; ++j) cross += gCpus[j].cross_handler_wakes;
  Show("dtime: nic dispatches ", a.dispatches);
  Show(", marked ", a.marked);
  Show(", already ", a.already);
  Show(", not blocked ", a.not_blocked);
  Show(", no unpark ", a.no_unpark);
  Show(", off home ", a.off_home);
  Show(", cross handler wakes ", cross);
  DisplayString("\n");
}
#endif  // KRAKEN_DTIME_NICWAKE

#if defined(KRAKEN_DTIME_CAUSE) && KRAKEN_DTIME_CAUSE
// DTIME_CAUSE (thread_x64.h): the switch test's result, kept per CPU, classes the
// drive DtDriveStart counts (ThreadPreemptCheck tests, then starts the drive, in
// one call with interrupts masked). Every record is its CPU's (Dt's rule).
// Here, after the file's one PANIC (DtLineSetup), so that its line stays.
#if defined(KRAKEN_DTIME_WAKE) && KRAKEN_DTIME_WAKE
#error "DTIME_CAUSE goes without DTIME_WAKE (build.sh): one DtWouldSwitch"
#endif
namespace {
enum Cause : uint32_t { kQueue, kForced, kOtherCause, kCauses };
const char* const kCauseName[kCauses] = {"queue", "forced", "other"};
struct DtCause {
  uint32_t sw, cur;
  uint64_t drives[kCauses], redriven[kCauses];
  Hist total[kCauses], save[kCauses];
};
DtCause gDc[kDtCpus];
}  // namespace

bool DtWouldSwitch(Cpu& c) {
  const bool sw = RqWouldSwitch(&c.rq);
  if (c.index < kDtCpus) gDc[c.index].sw = sw ? 1 : 0;
  return sw;
}

// DtDriveStart, at its drive count: queue takes precedence over forced.
void DtCauseNote(Cpu& c) {
  if (c.index >= kDtCpus) return;
  DtCause& e = gDc[c.index];
#if defined(KRAKEN_DTIME_CAUSE_NEG) && KRAKEN_DTIME_CAUSE_NEG == 1  // DTIME_CAUSE_NEG=no_forced: all queue
  e.cur = kQueue;
#elif defined(KRAKEN_PHASE_HS) && KRAKEN_PHASE_HS
  e.cur = e.sw != 0 ? kQueue : c.ckpt_pending != 0 ? kForced : kOtherCause;
#else
  e.cur = e.sw != 0 ? kQueue : kOtherCause;
#endif
  ++e.drives[e.cur];
}

// DtSwitch, at a drive's stop (save false) or its re-drive's save (save true).
void DtCauseDone(Cpu& c, bool redriven, bool save, uint64_t v) {
  if (c.index >= kDtCpus) return;
  DtCause& e = gDc[c.index];
  if (redriven) ++e.redriven[e.cur];
  Add(save ? e.save[e.cur] : e.total[e.cur], v);
}

void DtCauseReport() {
  const uint32_t ncpu = gCpuCount, rec = ncpu < kDtCpus ? ncpu : kDtCpus;
  uint64_t all[kCauses] = {};
  for (int s = 0; s < 2; ++s) {
    for (uint32_t k = 0; k < kCauses; ++k) {
      Hist& m = gMerged;
      m.n = m.sum = m.least = m.worst = 0;
      for (uint32_t i = 0; i < kBuckets; ++i) m.b[i] = 0;
      for (uint32_t j = 0; j < rec; ++j) {
        const Hist& h = s == 0 ? gDc[j].total[k] : gDc[j].save[k];
        if (h.n == 0) continue;
        if (m.n == 0 || h.least < m.least) m.least = h.least;
        if (h.worst > m.worst) m.worst = h.worst;
        m.n += h.n;
        m.sum += h.sum;
        for (uint32_t i = 0; i < kBuckets; ++i) m.b[i] += h.b[i];
      }
      DisplayString(s == 0 ? "dtime: drive total " : "dtime: re-drive-save total ");
      DisplayString(kCauseName[k]);
      Show(": n ", m.n);
      Show(", least ", m.least);
      Show(", mean ", m.n != 0 ? m.sum / m.n : 0);
      Show(", median ", m.n != 0 ? Quantile(m, 1, 2) : 0);
      Show(", p99.9 ", m.n != 0 ? Quantile(m, 999, 1000) : 0);
      Show(", worst ", m.worst);
      DisplayString("\n");
    }
  }
  for (uint32_t j = 0; j < rec; ++j) {
    const DtCause& e = gDc[j];
    Show("dtime: cause cpu ", j);
    for (uint32_t k = 0; k < kCauses; ++k) {
      DisplayString(k == 0 ? ": " : ", ");
      DisplayString(kCauseName[k]);
      Show(" drives ", e.drives[k]);
      Show(" re-driven ", e.redriven[k]);
      all[k] += e.drives[k];
    }
    DisplayString("\n");
  }
  Show("dtime: cause: queue ", all[kQueue]);
  Show(", forced ", all[kForced]);
  Show(", other ", all[kOtherCause]);
#if defined(KRAKEN_DTIME_CAUSE_NEG) && KRAKEN_DTIME_CAUSE_NEG == 1
  DisplayString(", neg no_forced");
#endif
  DisplayString("\n");
}
#endif  // KRAKEN_DTIME_CAUSE
#endif  // KRAKEN_DRIVE_TIMING
