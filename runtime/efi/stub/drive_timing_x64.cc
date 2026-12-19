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
  kParts
};
const char* const kPartName[kParts] = {"drive entry-lookup", "drive arm", "drive run-to-stop", "drive stop-switch",
                                       "drive total", "immediate total", "routine-end total", "re-drive-save total",
                                       "wake via drive", "wake immediate", "wake other"};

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
  if (i < kDtCpus) gDt[i].irq = rdtsc();
}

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
  const bool taken = DriveStart(c, t, frame, rbp);
  d->t2 = rdtsc();
  d->t1f = d->t1;
  if (taken && c.drive_active != 0) {
    d->kind = kDrive;
    d->redrive0 = c.drive_redrives;
    ++d->drives;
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
  if (gCpus[i].drive_cycle_armed != 0) ++d.wake_cycle_in;
  ++d.wakes;
}

void DtSwitch(Cpu& c, SccTcb* t) {
  DtCpu* d = Dt(c);
  if (d == nullptr) return;
  const uint64_t t4 = rdtsc();
  if (d->first == 0) d->first = t4;
  if (t == d->wake_t && t != nullptr) {
    d->wake_t = nullptr;
    if (d->wake_t0 <= t4) {
      const bool drive = d->kind == kDrive && d->out == 1 && d->t3 != 0;
      const bool imm = d->kind == kImm && d->out == 1;
      Add(d->h[drive ? kWakeDrive : imm ? kWakeImm : kWakeOther], t4 - d->wake_t0);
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
  } else if (kind == kDrive && out == 1 && d->t3 != 0) {
    if (!(d->t0 <= d->t1f && d->t1f <= d->t2 && d->t2 <= d->t3 && d->t3 <= t4)) {
      ++d->order_bad;
      return;
    }
    ++d->stops;
    if (c.drive_redrives != d->redrive0) ++d->redriven;
    Add(d->h[kEntryLookup], d->t1f - d->t0);
    Add(d->h[kArm], d->t2 - d->t1f);
    Add(d->h[kRunToStop], d->t3 - d->t2);
    Add(d->h[kStopSwitch], t4 - d->t3);
    Add(d->h[kDriveTotal], t4 - d->t0);
  } else if (kind == kDrive && out == 1) {
    ++d->redrive_save;
    if (d->t0 > t4) { ++d->order_bad; return; }
    Add(d->h[kRedriveSave], t4 - d->t0);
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
  DisplayString(" (first switch to report)\n");
#if defined(KRAKEN_DTIME_LINE_TEST) && KRAKEN_DTIME_LINE_TEST
  Show("dtime: line kicks ", OrdLoad64(&gDtLineKicks));
  Show(", handler runs ", gDtLineEnv.runs);
  Show(", line runs ", gDtLine != nullptr ? gDtLine->runs : 0);
  DisplayString("\n");
#endif
}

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
#endif  // KRAKEN_DRIVE_TIMING
