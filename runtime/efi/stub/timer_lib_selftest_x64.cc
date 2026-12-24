/*
 * Kraken EFI stub, x86-64: the timer library's tests (TIMER_SELFTEST=4,
 * build.sh; qemu_smoke.py --timer-test 4): the library tests
 * (a), (b), (e), (fw), (i), (j), (lt), (cl), (mp), (pp), (cn), (tw), and
 * (sat) in an ALARM_TEST_CAP image, on one core (core
 * 0: every thread here is spawned pinned to main's core, which is core 0,
 * so it is homed there); then the per-core tests (pc), (fw/c), (tw/c),
 * (lt/c) and (xc), each core's T_c and waiters spawned on it with
 * spawn_on(c) (skipped by name at one CPU). T_c: spawn_flags(may_arm); waiters are
 * kernel-test threads of test owners. The main thread patrols: every
 * 20 ms (a kernel deadline-queue entry unparks it) it looks for a wait past
 * its lost-limit, reports it as lost and rescues its thread, so a lost
 * wake is reported by its own deadline, not by the harness's timeout.
 */
#include "timer_lib_x64.h"

#include "debug.h"
#include "ord_x64.h"
#include "stack_x64.h"  // ThreadAlarmOf: T_c's alarm entry, for (a)
#include "thread_x64.h"  // TimerInsert, TimerRemove
#include "windows_x64.h"  // kColourMask
#include "x64.h"

#if !defined(KRAKEN_TIMER_SELFTEST) || KRAKEN_TIMER_SELFTEST != 4
#error "build with runtime/efi/build.sh TIMER_SELFTEST=4"
#endif

extern uint64_t gTicksPerSecond;  // stub_x64.cc (CalibrateTicks)
extern "C" KRAKEN_SCC_ABI void ThreadUnparkTcb(SccTcb* t);  // runtime_x64.cc, handler-safe

namespace {

template <typename Fn>
Fn Rt(uint64_t n) {
  return reinterpret_cast<Fn>(const_cast<void*>(gKabi.routine[n]));
}
using ExitFn = KRAKEN_SCC_ABI void (*)(uint64_t);
using ExitThreadFn = KRAKEN_SCC_ABI void (*)();
using ParkFn = KRAKEN_SCC_ABI void (*)();
using UnparkFn = KRAKEN_SCC_ABI void (*)(uint64_t);
using ReserveFn = KRAKEN_SCC_ABI uint64_t (*)();
using AllocTcbFn = KRAKEN_SCC_ABI uint64_t (*)(uint64_t, uint64_t);
using InitFn = KRAKEN_SCC_ABI uint64_t (*)(uint64_t);
using SpawnFn = KRAKEN_SCC_ABI int64_t (*)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
using SpawnFlagsFn = KRAKEN_SCC_ABI int64_t (*)(uint64_t, uint64_t, uint64_t);
using RearmFn = KRAKEN_SCC_ABI int64_t (*)(uint64_t);

uint64_t Ld(uint64_t& x) { return OrdLoad64(&x); }
void St(uint64_t& x, uint64_t v) { OrdStore64(&x, v); }
uint64_t TicksUs(uint64_t us) { return gTicksPerSecond / 1000000 * us; }
uint64_t TicksMs(uint64_t ms) { return gTicksPerSecond / 1000 * ms; }
uint64_t UsOf(uint64_t ticks) { return ticks / (gTicksPerSecond / 1000000); }

void ResetL();  // below: each test measures its own L
// Test output only: one thread prints a line at a time, so a waiter
// preempted inside its diagnostic line does not split another thread's
// line (the serial log is parsed by line). A spin with pause: the holder is
// preempted at most for a slice. Orders nothing the tests judge.
uint64_t gPrintLock = 0;
void PrintLock() {
  while (Cas64(&gPrintLock, 0, 1) != 0) __asm__ volatile("pause");
}
void PrintUnlock() { OrdStore64(&gPrintLock, 0); }
uint64_t gFailures = 0;
void Check(bool ok, const char* what) {
  PrintLock();
  DisplayString("timer lib: selftest: ");
  DisplayString(what);
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
  PrintUnlock();
  if (!ok) ++gFailures;
  ResetL();
#if defined(KRAKEN_TL_NEG)
  // A negative control's image stops at its first failed check: the check
  // that failed is the result (qemu_smoke.py --timer-neg reports it).
  if (!ok) {
    DisplayString("timer lib: selftest FAILED\n");
    Rt<ExitFn>(kSccRtExitProcess)(gFailures);
  }
#endif
}
void Show(const char* what, uint64_t v) {
  PrintLock();
  DisplayString("timer lib: selftest: ");
  DisplayString(what);
  DisplayString(" ");
  DisplayUint64(v);
  DisplayString("\n");
  PrintUnlock();
}

// A waiter's job: `repeat` waits of w_us each (w_us2 when not 0: the waits
// alternate), for owner `owner`; each wait judged against the bound.
struct Job {
  uint64_t owner, w_us, w_us2, repeat, start_delay_us;
  uint64_t cancel_all;  // 1: insert `repeat` waits, then cancel them all (no await)
  uint64_t seed;        // not 0: each wait drawn from [w_us, w_us2) by an LCG from seed
  // Results (written by the waiter, read by main after done).
  uint64_t early, over_bound, max_excess, max_late_us, sum_late_us, waits, lost, max_late_w;
  uint64_t refused;  // inserts TlInsert refused (counted in lost too)
  // The wait in progress (the patrol reads these).
  uint64_t cur_insert_tsc, cur_w_us, cur_node, cur_tid, inserted, done;
  uint64_t ret_tsc;  // rdtsc at the last wait's return ((mp) judges it from T_c's release)
  uint64_t watch;    // 1: its node is the one T_c's fire hook watches ((pp))
  uint64_t core;       // the core the waiter is spawned on (spawn_on), 0 by default
  uint64_t home;       // not 0: the waiter's home is preset to home - 1 (a stale home, (xc))
  uint64_t home_seen;  // the waiter's home as TlHome left it, plus 1 (written at its end)
};
// A waiter's results, kept in locals until its end.
struct Res { uint64_t early, over_bound, max_excess, max_late_us, sum_late_us, waits, lost, max_late_w, refused; };
constexpr uint64_t kMaxJobs = 1100;
Job gJobs[kMaxJobs];
uint64_t gL = 0;
uint64_t gOverShown = 0;  // measured interrupt + dispatch latency, ticks
uint64_t gJobsDone = 0;
SccTcb* gMain = nullptr;

// "The bound" (TIMER.md 5.3) is w + w/8 + 2L + B + 1 us, L the interrupt +
// dispatch latency, B a pass's start to its stamp (step 2c), plus P (a
// pass's step 2b to the next pass's stamp) for a node pushed during a pass;
// T_c measures B and P (gTlStats.b_max, p_max), and P is allowed to every
// wait (a waiter cannot tell whether its push fell in a pass). L is measured in each test, over the test (L_run): the largest
// of T_c's lateness after the event that woke it (its alarm's deadline or
// an inserter's unpark: gTlStats.l_wake, timer_lib_x64.cc) and a waiter's
// lateness after T_c's unpark of it (gDispMax). Each wait keeps its excess
// over w + w/8; a test passes when every excess is at most 2 L_run. gL,
// calibrated at the start on an idle core (1 ms kernel entries), is the
// idle L: waits over w + w/8 + 2 gL are counted and printed ("idle bound").
uint64_t gDispMax = 0;
void MaxTo(uint64_t& x, uint64_t v) {
  for (uint64_t m = Ld(x); v > m && Cas64(&x, m, v) != m;) m = Ld(x);
}
uint64_t LRun() {
  uint64_t a = Ld(gTlStats.l_wake), b = Ld(gDispMax);
  return a > b ? a : b;
}
void ResetL() {
  St(gTlStats.l_wake, 0);
  St(gDispMax, 0);
  St(gTlStats.b_max, 0);
  St(gTlStats.p_max, 0);
}
uint64_t BaseTicks(uint64_t w_us) { return TicksUs(w_us + w_us / 8); }
uint64_t BoundTicks(uint64_t w_us) { return BaseTicks(w_us) + 2 * gL; }
// A wait not fired by this long after its insert is reported lost.
uint64_t LostLimit(uint64_t w_us) { return BoundTicks(w_us) + TicksMs(500); }

// A thread's sleep of us microseconds on the kernel deadline queue (not a
// spin: every thread here shares core 0 with T_c, and a spinning waiter
// would delay T_c by up to a slice).
void SleepFire(TimerEntry* e) {
  uint64_t t = OrdLoad64(&e->arg);
  OrdStore64(&e->arg, t | 1);
  ThreadUnparkTcb(reinterpret_cast<SccTcb*>(t));
}
void Sleep(uint64_t us) {
  uint64_t self;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(self));
  TimerEntry e{};
  e.fire = &SleepFire;
  e.arg = self;
  TimerInsert(&e, rdtsc() + TicksUs(us));
  while ((Ld(e.arg) & 1) == 0) Rt<ParkFn>(kSccRtPark)();
}

uint64_t gCnInserted = 0, gCnGo = 0;  // (cn)'s hand-off: inserted, then cancel
[[noreturn]] KRAKEN_SCC_ABI void Waiter(uint64_t k) {
  Job& j = gJobs[k];
  // The job's words are shared with main: read once with OrdLoad64 here,
  // results kept in locals and stored with OrdStore64 before `done`.
  const uint64_t owner = Ld(j.owner), w_us = Ld(j.w_us), w_us2 = Ld(j.w_us2), repeat = Ld(j.repeat);
  const uint64_t delay = Ld(j.start_delay_us), cancel_all = Ld(j.cancel_all);
  uint64_t seed = Ld(j.seed);
  Res res{};
  const uint64_t home = Ld(j.home);
  TlThread tw{home != 0 ? home - 1 : ~uint64_t{0}};
  if (delay != 0) Sleep(delay);
  TlOwner* o = &gTlOwner[owner];
  TlWaitRec recs[128];
  for (uint64_t r = 0; r < repeat; ++r) {
    uint64_t w = (w_us2 != 0 && (r & 1) != 0) ? w_us2 : w_us;
    if (seed != 0) {
      seed = seed * 6364136223846793005ULL + 1442695040888963407ULL;
      w = w_us + (seed >> 33) % (w_us2 - w_us);
    }
    TlWaitRec rec{};
    uint64_t t0 = rdtsc();
    if (!TlInsert(o, &tw, w, &rec)) { ++res.lost; ++res.refused; continue; }
    uint64_t t_ins = rdtsc();
    if (cancel_all != 0) { recs[r] = rec; continue; }
    St(j.cur_w_us, w);
    St(j.cur_node, reinterpret_cast<uint64_t>(rec.node));
    St(j.cur_tid, Ld(rec.node->tid));
    St(j.cur_insert_tsc, t0);
    if (Ld(j.watch) != 0) St(gTlWatchNode, reinterpret_cast<uint64_t>(rec.node));
    St(j.inserted, 1);
    TlAwait(&rec);
    uint64_t t1 = rdtsc();
    St(j.ret_tsc, t1);
    St(j.inserted, 0);
    if (Ld(rec.node->fired_tsc) == 3) { ++res.lost; continue; }  // rescued by the patrol
    // A wait runs from its push (TIMER.md 5.1 step 2: the node is in the
    // inbox from then on), stamped by TlInsert just before it; the work of
    // TlInsert before the push (home, slot mint, node) is the inserter's.
    // Never early and the bound are both judged from the push.
    uint64_t tp = Ld(rec.node->push_tsc);
    uint64_t el = t1 - tp;
    ++res.waits;
    if (el < TicksUs(w)) ++res.early;
    if (el > BoundTicks(w)) {
      ++res.over_bound;
      uint64_t i = Xadd64(&gOverShown, 1);
      if (i < 16) {  // the first few: which wait, how late, and T_c's state
        PrintLock();
        DisplayString("timer lib: selftest: over the bound: w us ");
        DisplayUint64(w);
        DisplayString(" late us ");
        DisplayUint64(UsOf(el - TicksUs(w)));
        DisplayString(" deadline ");
        DisplayUint64(Ld(rec.node->deadline));
        DisplayString(" clock_c ");
        DisplayUint64(Ld(gTlStats.clock_us));
        uint64_t f = Ld(rec.node->fired_tsc), mg = Ld(rec.node->merged_tsc);
        DisplayString(" us: insert call ");
        DisplayUint64(UsOf(t_ins - t0));
        DisplayString(" (to the push ");
        DisplayUint64(UsOf(tp - t0));
        DisplayString(")");
        DisplayString(" ->merged ");
        DisplayUint64(mg > t_ins ? UsOf(mg - t_ins) : 0);
        DisplayString(" ->fired ");
        DisplayUint64(f > mg ? UsOf(f - mg) : 0);
        DisplayString(" fired->ran ");
        DisplayUint64(UsOf(t1 - f));
        DisplayString(" last arm d ");
        DisplayUint64(Ld(gTlStats.arm_d));
        DisplayString(" arm->T_c woke ");
        uint64_t a = Ld(gTlStats.arm_tsc), wk = Ld(gTlStats.wake_tsc);
        DisplayUint64(wk > a ? UsOf(wk - a) : 0);
        DisplayString("\n");
        PrintUnlock();
      }
    }
    if (el > BaseTicks(w) && el - BaseTicks(w) > res.max_excess) res.max_excess = el - BaseTicks(w);
    uint64_t f = Ld(rec.node->fired_tsc) & ~uint64_t{1};
    if (t1 > f) MaxTo(gDispMax, t1 - f);
    uint64_t late = el > TicksUs(w) ? UsOf(el - TicksUs(w)) : 0;
    res.sum_late_us += late;
    if (late > res.max_late_us) { res.max_late_us = late; res.max_late_w = w; }
  }
  if (cancel_all != 0) {
    // (cn): main lets the cancels go once T_c is parked with its alarm.
    St(gCnInserted, 1);
    while (Ld(gCnGo) == 0) Sleep(1000);
    for (uint64_t r = 0; r < repeat; ++r) TlCancel(&recs[r]);
  }
  St(j.early, res.early); St(j.over_bound, res.over_bound); St(j.max_excess, res.max_excess);
  St(j.max_late_us, res.max_late_us); St(j.sum_late_us, res.sum_late_us); St(j.waits, res.waits);
  St(j.lost, res.lost); St(j.max_late_w, res.max_late_w); St(j.home_seen, tw.home_c + 1);
  St(j.refused, res.refused);
  St(j.done, 1);
  Xadd64(&gJobsDone, 1);
  Rt<UnparkFn>(kSccRtUnpark)(reinterpret_cast<uint64_t>(gMain));
  Rt<ExitThreadFn>(kSccRtExitThread)();
  __builtin_unreachable();
}

constexpr uint64_t kHeader = 3 | (kSccTcbFieldBytes / 8 + 1) << 8;  // as timer_selftest_x64.cc
// Every thread is spawned pinned (kSpawnCore, spawn_on) to `core`: core 0, main's, unless a per-core test names another.
bool Spawn(void* entry, uint64_t arg, uint64_t flags, uint64_t* tcb_out, uint64_t core = 0) {
  Rt<ReserveFn>(kSccRtThreadReserve)();
  uint64_t tcb = Rt<AllocTcbFn>(kSccRtAllocTcb)(kHeader, 1);
  uint64_t top = Rt<InitFn>(kSccRtThreadInit)(tcb);
  if (Rt<SpawnFlagsFn>(kSccRtSpawnFlags)(tcb, flags | kSpawnCore, core) != 0) return false;
  if (tcb_out != nullptr) *tcb_out = tcb;
  return Rt<SpawnFn>(kSccRtSpawn)(tcb, top, reinterpret_cast<uint64_t>(entry), arg, 0, 0) > 0;
}

// The patrol's tick: a deadline-queue entry whose fire unparks main.
TimerEntry gTick;
void TickFire(TimerEntry*) { ThreadUnparkTcb(gMain); }

// A lost wait's state, printed when the patrol rescues it.
void Lost(uint64_t k, TlNode* nd) {
  Show("LOST: job", k);
  Show("LOST:  w us", Ld(gJobs[k].cur_w_us));
  Show("LOST:  us since insert", UsOf(rdtsc() - Ld(gJobs[k].cur_insert_tsc)));
  Show("LOST:  node deadline", Ld(nd->deadline));
  Show("LOST:  node cancelled", Ld(nd->cancelled));
  // The core whose shard the wait was pushed into: the preset home if any
  // ((xc)), else the core the waiter runs on (its home).
  const uint64_t hc = Ld(gJobs[k].home) != 0 ? Ld(gJobs[k].home) - 1 : Ld(gJobs[k].core);
  Show("LOST:  core", hc);
  Show("LOST:  clock_c (core 0's)", Ld(gTlStats.clock_us));
  Show("LOST:  armed_c", Ld(gTlCore[hc].armed));
  Show("LOST:  bound_c", Ld(gTlCore[hc].bound));
  Show("LOST:  passes", Ld(gTlStats.passes));
}

// Runs jobs [first, first + n) and waits for them, patrolling; false if a
// spawn failed or the run outlasted limit_ms.
uint64_t gLostByPatrol = 0;
bool Run(uint64_t first, uint64_t n, uint64_t limit_ms) {
  St(gJobsDone, 0);
  for (uint64_t k = first; k < first + n; ++k)
    if (!Spawn(reinterpret_cast<void*>(&Waiter), k, 0, nullptr, Ld(gJobs[k].core))) return false;
  uint64_t end = rdtsc() + TicksMs(limit_ms);
  while (Ld(gJobsDone) < n) {
    if (rdtsc() > end) return false;
    TimerInsert(&gTick, rdtsc() + TicksMs(20));
    Rt<ParkFn>(kSccRtPark)();
    for (uint64_t k = first; k < first + n; ++k) {
      Job& j = gJobs[k];
      // The waiter may be preempted between its stores of one wait's
      // fields, or move to its next wait between these loads: read the
      // node, then the fields, then the node again, and judge the time
      // after the loads (an insert stamped after `now` is not lost).
      uint64_t node = Ld(j.cur_node);
      if (Ld(j.inserted) == 0) continue;
      uint64_t ins = Ld(j.cur_insert_tsc), w = Ld(j.cur_w_us);
      uint64_t now = rdtsc();
      if (Ld(j.cur_node) != node || Ld(j.inserted) == 0) continue;
      if (ins > now || now - ins <= LostLimit(w)) continue;
      TlNode* nd = reinterpret_cast<TlNode*>(node);
      if (Cas64(&nd->fired_tsc, 0, 3) == 0) {  // lost: rescue the waiter
        ++gLostByPatrol;
        Lost(k, nd);
        ThreadUnparkTcb(reinterpret_cast<SccTcb*>(Ld(j.cur_tid)));
      }
    }
  }
  TimerRemove(&gTick);
  return true;
}

// True when the patrol rescued no wait since the last call (per test).
uint64_t gLostSeen = 0;
bool NoNewLost() {
  bool ok = gLostByPatrol == gLostSeen;
  gLostSeen = gLostByPatrol;
  return ok;
}

struct Sum { uint64_t early, over, max_excess, lost, max_late, waits, sum_late, max_late_w; };
Sum Summ(uint64_t first, uint64_t n) {
  Sum s{};
  for (uint64_t k = first; k < first + n; ++k) {
    Job& j = gJobs[k];
    s.early += Ld(j.early); s.over += Ld(j.over_bound); s.lost += Ld(j.lost);
    if (Ld(j.max_excess) > s.max_excess) s.max_excess = Ld(j.max_excess);
    s.waits += Ld(j.waits); s.sum_late += Ld(j.sum_late_us);
    if (Ld(j.max_late_us) > s.max_late) { s.max_late = Ld(j.max_late_us); s.max_late_w = Ld(j.max_late_w); }
  }
  return s;
}
// Every wait of s within the bound with L = L_run, B and P measured (TIMER.md 5.3).
uint64_t SumAllowance();
bool InBound(const Sum& s) { return s.max_excess <= SumAllowance(); }
// Microseconds a - b, signed, shown as "-n" when b is the larger.
void ShowDiffUs(uint64_t a, uint64_t b) {
  if (a >= b) {
    DisplayUint64(UsOf(a - b));
  } else {
    DisplayString("-");
    DisplayUint64(UsOf(b - a));
  }
}
// The terms of the bound as measured now (us): 2 L_run, B, P.
void ShowTerms() {
  DisplayString(", 2L_run us "); DisplayUint64(UsOf(2 * LRun()));
  DisplayString(", b_max us "); DisplayUint64(UsOf(Ld(gTlStats.b_max)));
  DisplayString(", p_max us "); DisplayUint64(UsOf(Ld(gTlStats.p_max)));
}
// The allowance InBound judges, ticks.
uint64_t SumAllowance() { return 2 * LRun() + Ld(gTlStats.b_max) + Ld(gTlStats.p_max) + TicksUs(1); }
constexpr uint64_t kNotJudged = ~uint64_t{0};
// A test's waits: "over the idle bound" counts waits over w + w/8 + 2 gL
// (gL calibrated on an idle core) and is shown only; the slack is against
// `allow` (ticks over w + w/8), the allowance the test's check judges, or
// shown as not judged when the check judges no lateness (kNotJudged).
void ShowSum(const char* t, const Sum& s, uint64_t allow) {
  DisplayString("timer lib: selftest: "); DisplayString(t);
  DisplayString(": waits "); DisplayUint64(s.waits);
  DisplayString(", early "); DisplayUint64(s.early);
  DisplayString(", over the idle bound (shown) "); DisplayUint64(s.over);
  DisplayString(", excess over w + w/8 us max "); DisplayUint64(UsOf(s.max_excess));
  DisplayString(", L_run us "); DisplayUint64(UsOf(LRun()));
  DisplayString(", lost "); DisplayUint64(s.lost);
  DisplayString(", late us max "); DisplayUint64(s.max_late);
  DisplayString(" (w us "); DisplayUint64(s.max_late_w);
  DisplayString(") mean "); DisplayUint64(s.waits ? s.sum_late / s.waits : 0);
  ShowTerms();
  if (allow == kNotJudged) {
    DisplayString(", lateness not judged by this check");
  } else {
    DisplayString(", allowance us "); DisplayUint64(UsOf(allow));
    DisplayString(", slack us "); ShowDiffUs(allow, s.max_excess);
  }
  DisplayString("\n");
}
// A job's words are written with OrdStore64 (the waiter reads them with
// OrdLoad64 after its spawn).
void Job1(uint64_t k, uint64_t owner, uint64_t w, uint64_t repeat, uint64_t delay = 0, uint64_t w2 = 0) {
  Job& j = gJobs[k];
  for (uint64_t* p = reinterpret_cast<uint64_t*>(&j); p < reinterpret_cast<uint64_t*>(&j + 1); ++p) St(*p, 0);
  St(j.owner, owner); St(j.w_us, w); St(j.w_us2, w2); St(j.repeat, repeat); St(j.start_delay_us, delay);
}

// L: a deadline-queue entry 1 ms ahead unparks main; how late main runs.
uint64_t gCalT = 0;
TimerEntry gCal;
void CalFire(TimerEntry*) { St(gCalT, rdtsc()); ThreadUnparkTcb(gMain); }
void Calibrate() {
  uint64_t mx = 0;
  for (int i = 0; i < 20; ++i) {
    gCal = TimerEntry{}; gCal.fire = &CalFire;
    uint64_t dl = rdtsc() + TicksMs(1);
    TimerInsert(&gCal, dl);
    while (rdtsc() < dl || Ld(gCalT) == 0) Rt<ParkFn>(kSccRtPark)();
    uint64_t l = rdtsc() - dl;
    if (l > mx) mx = l;
    St(gCalT, 0);
  }
  gL = mx;
  Show("idle L (us, max of 20 1 ms kernel entries)", UsOf(gL));
}

// The waiter used by the hooked races: one insert, flagged, then await.
uint64_t gRaceRel = 0;  // rdtsc at main's release of the waiter's hold (0: none)
uint64_t gRaceInserted = 0, gRaceW = 0, gRaceOwner = 0, gRaceLost = 0, gRaceEl = 0, gRaceDone = 0;
uint64_t gRaceElPush = 0;  // from the insert's start: never early is judged on it
// The race waiter's own dispatch after T_c fired its wait (ticks): shown,
// and kept out of L_run, so the wait judged does not widen its own bound.
uint64_t gRaceDisp = 0;
uint64_t gRaceLate = 0;  // 1: this race's wait is padded (TIMER_NEG=late_*)
#if defined(KRAKEN_TL_NEG_LATE_I1)
constexpr uint64_t kLateAt = 2;  // (i1)
#elif defined(KRAKEN_TL_NEG_LATE_I2)
constexpr uint64_t kLateAt = 3;  // (i2)
#elif defined(KRAKEN_TL_NEG_LATE_MP)
constexpr uint64_t kLateAt = 4;  // (mp)
#elif defined(KRAKEN_TL_NEG_LATE_PP)
constexpr uint64_t kLateAt = 5;  // (pp)
#else
constexpr uint64_t kLateAt = 0;
#endif
// A hooked race's allowance over w + w/8 (TIMER.md 5.3): 2 L_run + B + P +
// 1 us, measured by T_c and the other waiters, none of it by the wait
// judged (RaceFire takes it as T_c fires that wait).
uint64_t RaceAllowance() { return 2 * LRun() + Ld(gTlStats.b_max) + Ld(gTlStats.p_max) + TicksUs(1); }
// (pp)'s host-stall measure S_win: a probe thread sleeps 1 ms at a time on
// its own deadline-queue entry through (pp)'s window and keeps its worst
// lateness after that entry's deadline. It shares no deadline with T_c's
// alarm, so an alarm armed from the wrong origin does not reach it, and a
// slow T_c path (it is preempted by slices) does not either.
uint64_t gProbeStop = 0, gProbeMax = 0, gProbeSleeps = 0, gProbeDone = 0;
[[noreturn]] KRAKEN_SCC_ABI void StallProbe(uint64_t) {
  while (Ld(gProbeStop) == 0) {
    uint64_t t0 = rdtsc();
    Sleep(1000);
    uint64_t t1 = rdtsc();
    if (t1 - t0 > TicksUs(1000)) MaxTo(gProbeMax, t1 - t0 - TicksUs(1000));
    St(gProbeSleeps, Ld(gProbeSleeps) + 1);
  }
  St(gProbeDone, 1);
  Rt<ExitThreadFn>(kSccRtExitThread)();
  __builtin_unreachable();
}
// (pp)'s allowance over w + w/8: 2 S_win + B + 1 us. gL (one boot sample
// of the same path) is not in it: a stall at calibration would widen the
// bound past the 30 ms an alarm counted from the wrong origin is late by.
constexpr uint64_t kPpMinSleeps = 10;  // fewer probe sleeps in the window: no stall measure
uint64_t PpAllowance() { return 2 * Ld(gProbeMax) + Ld(gTlStats.b_max) + TicksUs(1); }
uint64_t gPpSleepsSnap = 0;  // probe sleeps as T_c fired (pp)'s wait
uint64_t gPpWinStart = 0, gPpWinSnap = 0;  // the window: the probe's start to T_c's fire (ticks)
uint64_t gFirePp = 0;         // 1: the fire hook takes (pp)'s allowance, not a race's
uint64_t gPpSwinSnap = 0, gPpBSnap = 0;  // S_win and B as T_c fired (pp)'s wait
uint64_t gRacePadUs = 0;      // the pad moved onto the race's deadline (TIMER_NEG=late_*)
uint64_t gRaceAllowSnap = 0;  // the allowance as T_c fires the race's wait (ticks)
uint64_t RacePadUs() { return Ld(gRacePadUs); }
// T_c's fire hook for the race's node (gTlFireHook). The allowance the
// race is judged on is taken here, as T_c fires it: from T_c's own measures
// and the other waiters', before the waiter judged runs. TIMER_NEG=late_*:
// while the pad is short of w/8 + that allowance + 1 ms, the deadline moves
// on by the shortfall (L, B and P count from the moved deadline, so no
// measure sees the pad), so the wait fires past its bound.
uint64_t RaceFire(uint64_t) {
  uint64_t a = Ld(gFirePp) != 0 ? PpAllowance() : RaceAllowance();
  if (Ld(gRaceLate) != 0) {
    uint64_t need = Ld(gRaceW) / 8 + UsOf(a) + 1000, pad = Ld(gRacePadUs);
    if (need > pad) {
      St(gRacePadUs, need);
      return need - pad;
    }
  }
  St(gRaceAllowSnap, a);
  St(gPpSwinSnap, Ld(gProbeMax));
  St(gPpBSnap, Ld(gTlStats.b_max));
  St(gPpSleepsSnap, Ld(gProbeSleeps));
  St(gPpWinSnap, rdtsc() - Ld(gPpWinStart));
  return 0;
}
// A hooked race's wait of w_us against its bound, every term shown: El,
// X (its lateness over w, less the pad), the pad, 2 L_run, B, P, the
// waiter's own dispatch (not in the bound), the allowance, and the slack
// (the bound less El; negative when over).
bool RaceInBound(const char* t, uint64_t w_us) {
  uint64_t el = Ld(gRaceEl), base = BaseTicks(w_us), a = Ld(gRaceAllowSnap);
  uint64_t over_w = TicksUs(w_us) + TicksUs(RacePadUs());
  PrintLock();
  DisplayString("timer lib: selftest: "); DisplayString(t);
  DisplayString(" bound: el us "); DisplayUint64(UsOf(el));
  DisplayString(", X us "); ShowDiffUs(el, over_w);
  DisplayString(", pad us "); DisplayUint64(RacePadUs());
  DisplayString(" (2 L_run + B + P + 1 us as T_c fired it; now:");
  ShowTerms();
  DisplayString(")");
  DisplayString(", race disp us "); DisplayUint64(UsOf(Ld(gRaceDisp)));
  DisplayString(", allowance us "); DisplayUint64(UsOf(a));
  DisplayString(", slack us "); ShowDiffUs(base + a, el);
  DisplayString("\n");
  PrintUnlock();
  return el <= base + a;
}
[[noreturn]] KRAKEN_SCC_ABI void RaceWaiter(uint64_t) {
  TlThread tw{~uint64_t{0}};
  TlWaitRec rec{};
  uint64_t t0 = rdtsc();
  bool ok = TlInsert(&gTlOwner[Ld(gRaceOwner)], &tw, Ld(gRaceW), &rec);
  if (ok) St(gTlWatchNode, reinterpret_cast<uint64_t>(rec.node));  // RaceFire runs when it falls due
  St(gRaceInserted, 1);
  Job& j = gJobs[kMaxJobs - 1];  // AwaitRace's patrol reads it (OrdLoad64)
  St(j.cur_w_us, Ld(gRaceW)); St(j.cur_node, reinterpret_cast<uint64_t>(rec.node));
  St(j.cur_tid, rec.node ? Ld(rec.node->tid) : 0); St(j.cur_insert_tsc, t0); St(j.inserted, ok ? 1 : 0);
  if (ok) TlAwait(&rec);
  St(j.inserted, 0);
  uint64_t rel = Ld(gRaceRel);
  uint64_t t1 = rdtsc();
  St(gRaceEl, t1 - (rel > t0 ? rel : t0));  // the hold is not the wait's
  St(gRaceElPush, t1 - t0);
  St(gRaceLost, (!ok || Ld(rec.node->fired_tsc) == 3) ? 1 : 0);
  if (ok && Ld(rec.node->fired_tsc) != 3) {
    uint64_t f = Ld(rec.node->fired_tsc) & ~uint64_t{1};
    St(gRaceDisp, t1 > f ? t1 - f : 0);
  }
  St(gRaceDone, 1);
  Rt<UnparkFn>(kSccRtUnpark)(reinterpret_cast<uint64_t>(gMain));
  Rt<ExitThreadFn>(kSccRtExitThread)();
  __builtin_unreachable();
}
// Patrols the race waiter (job kMaxJobs - 1) until it is done.
void AwaitRace(uint64_t limit_ms) {
  uint64_t end = rdtsc() + TicksMs(limit_ms);
  while (Ld(gRaceDone) == 0 && rdtsc() < end) {
    TimerInsert(&gTick, rdtsc() + TicksMs(20));
    Rt<ParkFn>(kSccRtPark)();
    Job& j = gJobs[kMaxJobs - 1];
    if (Ld(j.inserted) != 0 && rdtsc() - Ld(j.cur_insert_tsc) > LostLimit(Ld(j.cur_w_us))) {
      TlNode* nd = reinterpret_cast<TlNode*>(Ld(j.cur_node));
      if (Cas64(&nd->fired_tsc, 0, 3) == 0) ThreadUnparkTcb(reinterpret_cast<SccTcb*>(Ld(j.cur_tid)));
    }
  }
  TimerRemove(&gTick);
}
void StartRace(uint64_t owner, uint64_t w) {
  St(gRaceInserted, 0); St(gRaceDone, 0); St(gRaceLost, 0); St(gRaceRel, 0); St(gRaceDisp, 0);
  St(gRacePadUs, 0); St(gRaceAllowSnap, 0); St(gTlWatchNode, 0);
  St(gRaceOwner, owner); St(gRaceW, w);
  Spawn(reinterpret_cast<void*>(&RaceWaiter), 0, 0, nullptr);
}
void WaitWord(uint64_t& x, uint64_t v, uint64_t ms) {
  uint64_t end = rdtsc() + TicksMs(ms);
  while (Ld(x) != v && rdtsc() < end) {
    TimerInsert(&gTick, rdtsc() + TicksMs(1));
    Rt<ParkFn>(kSccRtPark)();
  }
  TimerRemove(&gTick);
}

}  // namespace

// T_c's last published clock_c with the TSC before and after its rearm (a
// consistent triple: clock_seq even and unchanged across the reads).
void ReadClock(uint64_t* c, uint64_t* before, uint64_t* after) {
  for (;;) {
    uint64_t q = Ld(gTlStats.clock_seq);
    *c = Ld(gTlStats.clock_us);
    *before = Ld(gTlStats.clock_tsc_before);
    *after = Ld(gTlStats.clock_tsc);
    if ((q & 1) == 0 && Ld(gTlStats.clock_seq) == q) return;
  }
}

extern "C" uint32_t gCpuCount;  // stub_x64.cc: the CPUs started
namespace {
// The cores with a T_c: 1 (core 0) until the per-core tests serve more.
uint64_t gTlServed = 1;
}  // namespace
namespace {

// A per-core check on a run with one CPU: named as skipped (qemu_smoke.py
// asks for these lines at --smp 1).
void Skip1Cpu(const char* what) {
  PrintLock();
  DisplayString("timer lib: selftest: ");
  DisplayString(what);
  DisplayString(": skipped (1 CPU)\n");
  PrintUnlock();
}

// Job k on `core`, as Job1.
void JobOn(uint64_t k, uint64_t core, uint64_t owner, uint64_t w, uint64_t repeat, uint64_t delay = 0) {
  Job1(k, owner, w, repeat, delay);
  St(gJobs[k].core, core);
}

constexpr const char* kPerCore[] = {
    "(pc) T_c on every other core by spawn_on(c) with may_arm, homed there",
    "(fw/c) the first wait on each other core returns within the bound, none early; that core's T_c made its tables",
    "(tw/c) two threads on each other core, 400 waits: home_core() once per thread, each its own core",
    "(lt/c) waits on each other core inserted while its T_c sleeps on 1 s: each within the bound",
    "(xc) threads on every core push into core 0's slot (a stale home), woken together: none lost, none early",
};

// The per-core form (TIMER.md 8): one T_c per core, spawned on it with
// spawn_on(c), and the tests on each core other than 0 (whose T_c the
// tests before served); then (xc), pushes from every core into one slot
// of core 0's shard at once (a home is a hint, TIMER.md 2: a thread whose
// home is stale pushes into another core's slot), which the push's LOCK
// CMPXCHG must keep whole. A machine with more cores than kTlCores fails
// by name, and the cores up to kTlCores are tested.
void PerCoreTests() {
  const uint64_t n = gCpuCount < kTlCores ? gCpuCount : kTlCores;
  if (gCpuCount > kTlCores) Check(false, "(pc) more cores than kTlCores: not every core served");
  St(gTlServed, n);
  if (n < 2) {
    for (const char* what : kPerCore) Skip1Cpu(what);
    return;
  }
  Show("per-core: cores served", n);
  bool pc = true;
  for (uint64_t c = 1; c < n; ++c) {
    uint64_t tc = 0;
    bool ok = Spawn(reinterpret_cast<void*>(&TlTcMain), c, kSpawnMayArm, &tc, c);
    St(gTlCore[c].tid, tc);
    pc = ok && OrdLoad32(&reinterpret_cast<SccTcb*>(tc & ~kColourMask)->cpu_home) == c && pc;
  }
  Check(pc, kPerCore[0]);

  for (uint64_t c = 1; c < n; ++c) JobOn(c - 1, c, 0, 10000, 1);
  bool ran = Run(0, n - 1, 5000);
  Sum s = Summ(0, n - 1);
  ShowSum("(fw/c)", s, SumAllowance());
  bool tables = true;
  for (uint64_t c = 1; c < n; ++c) tables = Ld(gTlCore[c].tables) == 1 && tables;
  Check(NoNewLost() && ran && s.waits == n - 1 && s.early == 0 && InBound(s) && tables, kPerCore[1]);

  const uint64_t h0 = Ld(gTlHomeCalls), ntw = 2 * (n - 1);
  for (uint64_t k = 0; k < ntw; ++k) JobOn(k, 1 + k / 2, 15, k % 2 == 0 ? 100 : 150, 200);
  ran = Run(0, ntw, 60000);
  s = Summ(0, ntw);
  bool homes = true;
  for (uint64_t k = 0; k < ntw; ++k) homes = Ld(gJobs[k].home_seen) == Ld(gJobs[k].core) + 1 && homes;
  ShowSum("(tw/c)", s, kNotJudged);
  Show("(tw/c) home_core calls", Ld(gTlHomeCalls) - h0);
  Check(NoNewLost() && ran && s.waits == 200 * ntw && s.early == 0 && s.lost == 0 &&
            Ld(gTlHomeCalls) - h0 == ntw && homes,
        kPerCore[2]);

  uint64_t x = 0x2545f4914f6cdd1dULL;
  for (uint64_t c = 1; c < n; ++c) {
    const uint64_t b = 4 * (c - 1);
    JobOn(b, c, 12, 1000000, 1);
    for (uint64_t i = 1; i < 4; ++i) {
      x = x * 6364136223846793005ULL + 1442695040888963407ULL;
      JobOn(b + i, c, 12, i == 1 ? 1000 : i == 2 ? 10000 : 100000, 4, 50000 + (x >> 33) % 400000);
    }
  }
  ran = Run(0, 4 * (n - 1), 20000);
  s = Summ(0, 4 * (n - 1));
  ShowSum("(lt/c)", s, SumAllowance());
  Check(NoNewLost() && ran && s.early == 0 && InBound(s) && s.lost == 0 && s.waits == 13 * (n - 1), kPerCore[3]);

  // (xc): equal waits, so T_c fires each round's waits in one pass and
  // their next pushes come together, from every core. 1200 rounds, so
  // that a push without LOCK (TIMER_NEG=push_nolock) loses a wait in a run,
  // not just in most runs: on a loaded host the cores' pushes rarely meet
  // at the same instant, and each round is another chance. The rounds take
  // 2400 nodes a core from TlNodeNew's pool (kTlMaxNodes), never refilled.
  const uint64_t nxc = 2 * n;
  for (uint64_t k = 0; k < nxc; ++k) {
    JobOn(k, k / 2, 13, 500, 1200);
    St(gJobs[k].home, 1);
  }
  // 60 s, about 20 x its usual length under load: a lost push FAILs here
  // inside the harness's wait (--wait 120), not by the run's end.
  ran = Run(0, nxc, 60000);
  s = Summ(0, nxc);
  ShowSum("(xc)", s, kNotJudged);
  // A refused insert (TlInsert's else) counts as lost too: shown apart, so
  // that a lost push (TIMER_NEG=push_nolock) is told from a full pool.
  uint64_t refused = 0;
  for (uint64_t k = 0; k < nxc; ++k) refused += Ld(gJobs[k].refused);
  Show("(xc) inserts refused (in lost)", refused);
  Check(NoNewLost() && ran && s.waits == 1200 * nxc && s.early == 0 && s.lost == 0, kPerCore[4]);
}

}  // namespace

// Until T_c is parked with no alarm (or 500 ms).
void WaitIdle() {
  uint64_t t = rdtsc();
  while ((Ld(gTlCore[0].armed) != 0 || Ld(gTlCore[0].bound) != 0) && rdtsc() - t < TicksMs(500)) {
    TimerInsert(&gTick, rdtsc() + TicksMs(5));
    Rt<ParkFn>(kSccRtPark)();
  }
  TimerRemove(&gTick);
}

KRAKEN_SCC_ABI void TlSelfTest(SccTcb* me) {
  gMain = me;
  gTick.fire = &TickFire;
  St(gTlFireHook, reinterpret_cast<uint64_t>(&RaceFire));
  Calibrate();

  // T_c on core 0, may_arm (kSpawnMayArm; K1's only arm check).
  uint64_t tc = 0;
  St(gTlCore[0].tid, 0);
  bool spawned = Spawn(reinterpret_cast<void*>(&TlTcMain), 0, kSpawnMayArm, &tc);
  St(gTlCore[0].tid, tc);
  Check(spawned && Rt<RearmFn>(kSccRtAlarmRearm)(1000) == -1 && Rt<RearmFn>(kSccRtAlarmRearm)(kAlarmNone) == -1,
        "T_c spawned with may_arm; a thread without it is refused by alarm_rearm");

  // (fw) the first wait on the core: T_c parked with no alarm and no
  // tables; a local unpark wakes it; it allocates the tables.
  uint64_t passes0 = Ld(gTlStats.passes);
  Job1(0, 0, 10000, 1);
  bool ran = Run(0, 1, 5000);
  Sum s = Summ(0, 1);
  ShowSum("(fw)", s, SumAllowance());
  Check(NoNewLost() && ran && s.waits == 1 && s.early == 0 && InBound(s) && Ld(gTlCore[0].tables) == 1 &&
            Ld(gTlStats.passes) > passes0,
        "(fw) the first wait returns within the bound, none early; T_c made its tables");

  // (fw2) a stale bound at idle (TIMER.md 5.4 step 1 stores 0): after an
  // alarm of 2 ms fired and T_c went idle, a wait of 100 ms must wake it.
  Job1(0, 1, 2000, 1);
  ran = Run(0, 1, 5000);
  Job1(0, 1, 100000, 1);
  ran = Run(0, 1, 5000) && ran;
  s = Summ(0, 1);
  ShowSum("(fw2)", s, SumAllowance());
  Check(NoNewLost() && ran && s.waits == 1 && s.lost == 0 && s.early == 0 && InBound(s),
        "(fw2) after an alarm fired, an idle T_c is woken by a long wait: within the bound");

  // (fw3) a first claim racing T_c's park: T_c holds after building its
  // rescan list; a fresh owner publishes its claim block and claim, sees
  // armed_c set (no unpark); T_c's rescan must find it (mode 3).
  St(gTlHold, kTlHoldBeforeEndIdle);
  St(gTlHeldAt, 0);
  // Wakes T_c; its 2 ms alarm fires after T_c parked (no permit left over
  // from an alarm that fired during a pass), and once the node has fired
  // T_c ends a pass with no alarm, where it holds.
  Job1(0, 2, 2000, 1);
  Spawn(reinterpret_cast<void*>(&Waiter), 0, 0, nullptr);
  WaitWord(gTlHeldAt, kTlHoldBeforeEndIdle, 2000);
  bool held = Ld(gTlHeldAt) == kTlHoldBeforeEndIdle;
  StartRace(3, 10000);  // owner 3: no claims yet
  WaitWord(gRaceInserted, 1, 2000);
  St(gRaceRel, rdtsc());  // the hold after the insert is the test's, not the wait's
  St(gTlHold, 0);
  AwaitRace(5000);
  Show("(fw3) race wait us", UsOf(Ld(gRaceEl)));
  bool fw3_in = RaceInBound("(fw3)", 10000);
  Check(held && Ld(gRaceDone) == 1 && Ld(gRaceLost) == 0 && Ld(gRaceElPush) >= TicksUs(10000) && fw3_in,
        "(fw3) a first claim published while T_c ends its pass is found by the rescan: within the bound");

  uint64_t x = 0x2545f4914f6cdd1dULL;
  // (lt) lateness: T_c sleeps on a 1000 ms wait; waits of 1, 10, 100 ms
  // are inserted at random times meanwhile; each within the bound.
  Job1(0, 12, 1000000, 1);
  for (uint64_t k = 1; k < 8; ++k) {
    x = x * 6364136223846793005ULL + 1442695040888963407ULL;
    uint64_t w = k % 3 == 0 ? 1000 : k % 3 == 1 ? 10000 : 100000;
    Job1(k, 12, w, 4, 50000 + (x >> 33) % 400000);
  }
  ran = Run(0, 8, 20000);
  s = Summ(0, 8);
  ShowSum("(lt)", s, SumAllowance());
  Check(NoNewLost() && ran && s.early == 0 && InBound(s) && s.lost == 0 && s.waits == 1 + 7 * 4,
        "(lt) waits inserted while T_c sleeps on 1 s: each within [w, w + w/8 + 2L + B + 1 us], L and B measured");

  // (cl) clock: one wait of 2 s pending; a thread makes 2000 waits of
  // 200 us (each wakes T_c, which rearms twice per wake). clock_c never
  // runs ahead of real time and, after each step 2c, is under 1 us behind
  // it (T_c checks each reading against the TSC around the call); nothing
  // early.
  // clock_c's advance is judged against the TSC between the two rearms that
  // made the first and last clock_us read here (T_c idle before (cl) adds
  // its idle time at its next wake, so clock_us at the start is from T_c's
  // last call, not from now).
  uint64_t c0, t0b, t0a;
  ReadClock(&c0, &t0b, &t0a);
  uint64_t ahead0 = Ld(gTlStats.clock_ahead), behind0 = Ld(gTlStats.clock_behind);
  Job1(0, 13, 2000000, 1);
  Job1(1, 13, 200, 2000, 1000);
  ran = Run(0, 2, 60000);
  uint64_t c1, t1b, t1a;
  ReadClock(&c1, &t1b, &t1a);
  uint64_t real_us = UsOf(t1a - t0b), dclock = c1 - c0;
  // c1 <= the time to t1a, and c0 > the time to t0b less 1 us (the floor):
  // so dclock < (t1a - t0b) + 1 us, exactly (not through UsOf's rounding).
  bool cl_le = static_cast<unsigned __int128>(dclock) * gTicksPerSecond <
               static_cast<unsigned __int128>(t1a - t0b) * 1000000 + gTicksPerSecond;
  (void)t0a; (void)t1b;
  s = Summ(0, 2);
  ShowSum("(cl)", s, kNotJudged);
  Show("(cl) clock_c advanced us", dclock);
  Show("(cl) real us", real_us);
  uint64_t ahead = Ld(gTlStats.clock_ahead) - ahead0, behind = Ld(gTlStats.clock_behind) - behind0;
  Show("(cl) readings ahead", ahead);
  Show("(cl) readings 1 us or more behind", behind);
  Check(NoNewLost() && ran && s.early == 0 && s.lost == 0 && cl_le && ahead == 0 && behind == 0,
        "(cl) 2000 G2 wakes under a 2 s alarm: clock_c never ahead of real time, under 1 us behind after each step 2c, nothing early");

  // (mp) merge during a pass (TIMER.md 5.3, the stamp): T_c is held for
  // 20 ms at a pass's start, after its last rearm and before step 2b,
  // while waits of 2, 5, 10 and 15 ms are pushed; each returns no earlier
  // than its wait (a stamp from the clock before the hold would fire them
  // at once), and, counted from the release (the hold is the test's), within
  // the bound: four pushes merged in one pass.
  WaitIdle();
  St(gTlHold, kTlHoldPassStart);
  St(gTlHeldAt, 0);
  St(gJobsDone, 0);
  Job1(0, 12, 0, 1);  // wakes T_c (due at once)
  Spawn(reinterpret_cast<void*>(&Waiter), 0, 0, nullptr);
  WaitWord(gTlHeldAt, kTlHoldPassStart, 2000);
  bool mp_held = Ld(gTlHeldAt) == kTlHoldPassStart;
  uint64_t th = rdtsc();
  bool mp_inside = true;  // every push seen made while T_c is held
  constexpr uint64_t kMpW[4] = {2000, 5000, 10000, 15000};
  for (uint64_t k = 1; k <= 4; ++k) {
    Job1(k, 12, kMpW[k - 1], 1);
    Spawn(reinterpret_cast<void*>(&Waiter), k, 0, nullptr);
    WaitWord(gJobs[k].inserted, 1, 2000);
    if (Ld(gJobs[k].inserted) != 1) mp_inside = false;
  }
  uint64_t mp_push = rdtsc() - th;  // the pushes take this long; main releases T_c only after them
  // The 15 ms node fires last: RaceFire takes the allowance as T_c fires it
  // (and, under TIMER_NEG=late_mp, pads it past its bound).
  St(gRaceW, kMpW[3]); St(gRaceLate, kLateAt == 4 ? 1 : 0);
  St(gRacePadUs, 0); St(gRaceAllowSnap, 0);
  St(gTlWatchNode, Ld(gJobs[4].cur_node));
  while (rdtsc() - th < TicksMs(20)) {
    TimerInsert(&gTick, rdtsc() + TicksMs(1));
    Rt<ParkFn>(kSccRtPark)();
  }
  TimerRemove(&gTick);
  uint64_t mp_rel = rdtsc();
  St(gTlHoldLeft, 0); St(gTlHoldStamp, 0);
  St(gTlHold, 0);
  WaitWord(gJobsDone, 5, 5000);
  St(gTlWatchNode, 0); St(gRaceLate, 0);
  s = Summ(0, 5);
  ShowSum("(mp)", s, kNotJudged);  // from the push; the hold is the test's: judged from the release, below
  // (mp) lateness: each wait from T_c leaving the hold (the hold is the
  // test's; T_c spins in it, so after main's release it runs again only
  // when next scheduled) within w + w/8 + the allowance T_c's fire of the
  // last node saw. gTlHoldLeft is Hold's last step (timer_lib_x64.cc,
  // Hold); the pass's step 2b, its clock and its stamp come after it
  // (TlTcMain, "bool held = Hold(kTlHoldPassStart)"), so T_c's own time to
  // the stamp is judged. The origin must lie between the release and the
  // stamp (gTlHoldStamp). Both are T_c's stores, before the unparks
  // that let the waiters count gJobsDone; main reads them after.
  uint64_t mp_left = Ld(gTlHoldLeft), mp_stamp = Ld(gTlHoldStamp);
  bool mp_resumed = mp_left >= mp_rel && mp_stamp >= mp_left;
  uint64_t mp_ex = 0;
  for (uint64_t k = 1; k <= 4; ++k) {
    uint64_t r = Ld(gJobs[k].ret_tsc), b = mp_left + BaseTicks(kMpW[k - 1]);
    if (r > b && r - b > mp_ex) mp_ex = r - b;
  }
  uint64_t mp_a = Ld(gRaceAllowSnap);
  PrintLock();
  DisplayString("timer lib: selftest: (mp) bound: T_c resumed after the release us "); ShowDiffUs(mp_left, mp_rel);
  DisplayString(", stamp after T_c resumed us "); ShowDiffUs(mp_stamp, mp_left);
  DisplayString(", excess over w + w/8 from T_c's resume us max "); DisplayUint64(UsOf(mp_ex));
  DisplayString(", pad us "); DisplayUint64(RacePadUs());
  DisplayString(", allowance us "); DisplayUint64(UsOf(mp_a));
  DisplayString(" (as T_c fired the 15 ms node; now:"); ShowTerms(); DisplayString(")");
  DisplayString(", slack us "); ShowDiffUs(mp_a, mp_ex);
  DisplayString("\n");
  PrintUnlock();
  bool mp_in = mp_resumed && mp_a != 0 && mp_ex <= mp_a;
  bool mp_nolost = NoNewLost();
  Show("(mp) held, pushes in, none rescued", (mp_held ? 100 : 0) + (mp_inside ? 10 : 0) + (mp_nolost ? 1 : 0));
  Show("(mp) pushes us", UsOf(mp_push));
  Check(mp_nolost && mp_held && mp_inside && s.waits == 5 && s.early == 0 && s.lost == 0 && mp_in,
        "(mp) waits pushed while T_c is held at a pass's start for 20 ms: none early, each within the bound from T_c's resume");

  // (pp) a padded pass (TIMER.md 5.3, why the target counts from the
  // clock T_c merged with): T_c spins 30 ms between its merge and its
  // end-of-pass rearm; a 100 ms wait inserted while T_c is idle returns
  // within w + w/8 + 2 S_win + B + 1 us (an alarm counted from
  // the rearm would be 30 ms late). S_win is the stall probe's worst
  // lateness over the window (StallProbe), taken as T_c fires the wait; no
  // measure relative to T_c's alarm is in the allowance. TIMER_NEG=
  // late_rearm pads the pass past the wait's whole bound (a slow rearm
  // path); late_pp moves the wait's deadline as the late_* NEGs do.
  WaitIdle();
  St(gProbeStop, 0); St(gProbeMax, 0); St(gProbeSleeps, 0); St(gProbeDone, 0);
  St(gPpWinStart, rdtsc()); St(gPpWinSnap, 0);
  bool pp_probe = Spawn(reinterpret_cast<void*>(&StallProbe), 0, 0, nullptr);
  WaitWord(gProbeSleeps, 2, 2000);  // the probe is sleeping in steps
  St(gRaceW, 100000); St(gRaceLate, kLateAt == 5 ? 1 : 0);
  St(gRacePadUs, 0); St(gRaceAllowSnap, 0); St(gPpSwinSnap, 0); St(gPpBSnap, 0); St(gPpSleepsSnap, 0);
  St(gFirePp, 1);
#if defined(KRAKEN_TL_NEG_LATE_REARM)
  St(gTlPadUs, 160000);  // TIMER_NEG=late_rearm: past w + w/8 = 112.5 ms by 47.5 ms
#else
  St(gTlPadUs, 30000);
#endif
  Job1(0, 13, 100000, 1);
  St(gJobs[0].watch, 1);
  ran = Run(0, 1, 5000);
  St(gTlWatchNode, 0); St(gFirePp, 0); St(gRaceLate, 0);
  St(gProbeStop, 1);
  WaitWord(gProbeDone, 1, 2000);
  s = Summ(0, 1);
  uint64_t pp_a = Ld(gRaceAllowSnap);
  ShowSum("(pp)", s, pp_a);
  PrintLock();
  DisplayString("timer lib: selftest: (pp) bound: excess us "); DisplayUint64(UsOf(s.max_excess));
  DisplayString(", pad us "); DisplayUint64(RacePadUs());
  DisplayString(", S_win us "); DisplayUint64(UsOf(Ld(gPpSwinSnap)));
  DisplayString(" (stall probe: 1 ms sleeps on its own entry, "); DisplayUint64(Ld(gPpSleepsSnap));
  DisplayString(" as T_c fired, window us "); DisplayUint64(UsOf(Ld(gPpWinSnap)));
  DisplayString(", "); DisplayUint64(Ld(gProbeSleeps));
  DisplayString(" in all; max at the end "); DisplayUint64(UsOf(Ld(gProbeMax)));
  DisplayString("), B us "); DisplayUint64(UsOf(Ld(gPpBSnap)));
  DisplayString(", allowance us "); DisplayUint64(UsOf(pp_a));
  DisplayString(" (2 S_win + B + 1 us as T_c fired it; gL us "); DisplayUint64(UsOf(gL));
  DisplayString(" not in it), slack us "); ShowDiffUs(pp_a, s.max_excess);
  DisplayString("\n");
  PrintUnlock();
  bool pp_measured = Ld(gPpSleepsSnap) >= kPpMinSleeps;
  Show("(pp) stall measure present (probe sleeps >= 10 as T_c fired)", pp_measured ? 1 : 0);
  Check(NoNewLost() && ran && pp_probe && Ld(gProbeDone) == 1 && s.waits == 1 && s.early == 0 && s.lost == 0 &&
            Ld(gTlPadUs) == 0 && pp_measured && pp_a != 0 && s.max_excess <= pp_a,
        "(pp) a pass padded 30 ms before its rearm: a 100 ms wait within the bound");

#if defined(KRAKEN_ALARM_TEST_CAP) && KRAKEN_ALARM_TEST_CAP
  // (sat) saturation (TIMER.md 5.3): in this image a rearm returns at most
  // kAlarmCapUs = 1000 us. T_c idles 50 x the cap, then a 2 ms wait is
  // inserted; it returns no earlier than 2 ms (step 2c loops past the cap
  // before the merge).
  WaitIdle();
  Sleep(50 * kAlarmCapUs);
  uint64_t cap0 = Ld(gTlStats.cap_returns);
  Job1(0, 14, 2000, 1);
  ran = Run(0, 1, 5000);
  s = Summ(0, 1);
  ShowSum("(sat)", s, kNotJudged);
  Show("(sat) returns at the cap", Ld(gTlStats.cap_returns) - cap0);
  Check(NoNewLost() && ran && s.waits == 1 && s.early == 0 && s.lost == 0 && Ld(gTlStats.cap_returns) - cap0 >= 45,
        "(sat) a 2 ms wait after an idle of 50 x the cap: not early, the clock caught up first");
#endif

  // (cn) cancel retention: 100 waits of 5 s, inserted; once T_c is parked
  // with its 5 s alarm they are all cancelled at once (the cancels must
  // wake it); T_c drops every node within a wake and a pass, and parks
  // with no alarm.
  uint64_t drop0 = Ld(gTlStats.dropped_cancelled);
  Job1(0, 14, 5000000, 100);
  St(gJobs[0].cancel_all, 1);
  St(gCnInserted, 0);
  St(gCnGo, 0);
  St(gJobsDone, 0);
  ran = Spawn(reinterpret_cast<void*>(&Waiter), 0, 0, nullptr);
  WaitWord(gCnInserted, 1, 5000);
  uint64_t tpk = rdtsc();
  while ((Ld(gTlCore[0].armed) != 0 || Ld(gTlCore[0].bound) == 0) && rdtsc() - tpk < TicksMs(1000)) {
    TimerInsert(&gTick, rdtsc() + TicksMs(1));
    Rt<ParkFn>(kSccRtPark)();
  }
  TimerRemove(&gTick);
  bool cn_parked = Ld(gTlCore[0].armed) == 0 && Ld(gTlCore[0].bound) != 0;
  Show("(cn) T_c parked with its alarm before the cancels", cn_parked ? 1 : 0);
  St(gCnGo, 1);
  uint64_t tcn = rdtsc();
  WaitWord(gJobsDone, 1, 5000);
  ran = ran && Ld(gJobsDone) == 1;
  while ((Ld(gTlStats.dropped_cancelled) - drop0 < 100 || Ld(gTlCore[0].bound) != 0) && rdtsc() - tcn < TicksMs(1000)) {
    TimerInsert(&gTick, rdtsc() + TicksMs(5));
    Rt<ParkFn>(kSccRtPark)();
  }
  TimerRemove(&gTick);
  Show("(cn) dropped", Ld(gTlStats.dropped_cancelled) - drop0);
  Show("(cn) us to drop all and disarm", UsOf(rdtsc() - tcn));
  Check(ran && cn_parked && Ld(gTlStats.dropped_cancelled) - drop0 >= 100 && Ld(gTlCore[0].bound) == 0,
        "(cn) 100 cancelled 5 s waits dropped and T_c disarmed within 1 s");

  // (tw) per-thread home: two threads of one owner, 1000 waits each;
  // home_core() is called once per thread.
  uint64_t h0 = Ld(gTlHomeCalls);
  Job1(0, 15, 100, 1000);
  Job1(1, 15, 150, 1000);
  ran = Run(0, 2, 60000);
  s = Summ(0, 2);
  ShowSum("(tw)", s, kNotJudged);
  Show("(tw) home_core calls", Ld(gTlHomeCalls) - h0);
  Check(NoNewLost() && ran && s.early == 0 && s.lost == 0 && Ld(gTlHomeCalls) - h0 == 2,
        "(tw) two threads, 2000 waits: home_core() called once per thread");

  // (j) capability, dynamic: X writes due = 0 into owner 4's
  // slot 1000 times while owner 4 makes 50 waits; all within the bound.
  Job1(0, 4, 5000, 50);
  St(gJobsDone, 0);
  Spawn(reinterpret_cast<void*>(&Waiter), 0, 0, nullptr);
  WaitWord(gJobs[0].inserted, 1, 2000);  // the waiter's slot is current now
  TlSlot* sj = reinterpret_cast<TlSlot*>(Ld(reinterpret_cast<TlClaim*>(Ld(gTlOwner[4].claims))[0].cur));
  uint64_t visits0 = Ld(sj->visits);
  uint64_t p0 = Ld(gTlStats.passes);
  for (uint64_t r = 0; r < 1000 && Ld(gJobsDone) == 0; ++r) {
    St(sj->due, 0);
    TimerInsert(&gTick, rdtsc() + TicksUs(200));
    Rt<ParkFn>(kSccRtPark)();
  }
  WaitWord(gJobsDone, 1, 10000);
  s = Summ(0, 1);
  ShowSum("(j)", s, SumAllowance());
  uint64_t dv = Ld(sj->visits) - visits0, dp = Ld(gTlStats.passes) - p0;
  Show("(j) visits", dv);
  Show("(j) passes", dp);
  // One pass may be in flight when visits0 and p0 are read (T_c counts a
  // pass before that pass's visit, and main can run between the two), so
  // the visits can lead the passes by one; never by more without a second
  // visit in some pass. The end reads (visits, then passes) can only add to
  // the passes.
  Check(NoNewLost() && s.waits == 50 && s.early == 0 && InBound(s) && s.lost == 0 && dv <= dp + 1,
        "(j) a holder of the slot writing due: every wait within the bound, at most one visit per pass");

  // (i) idle-drop race, both orders. A thread of owner 5 reads its slot
  // (step 0) and holds; T_c, kept busy by owner 6's waits, picks the slot
  // for the idle drop and holds before the revoke (i1) or after the
  // revoke's re-read (i2); the push then lands; the wait must fire.
  for (uint64_t v = 0; v < 2; ++v) {
    Job1(0, 5, 1000, 1);  // links owner 5's slot
    Run(0, 1, 5000);
    uint64_t site = v == 0 ? kTlHoldBeforeDrop : kTlHoldAfterRecheck;
    St(gTlHoldSlot, Ld(reinterpret_cast<TlClaim*>(Ld(gTlOwner[5].claims))[0].cur));
    St(gTlWHoldOwner, reinterpret_cast<uint64_t>(&gTlOwner[5]));
    St(gTlWHold, 1); St(gTlWHeldAt, 0);
    St(gRaceLate, kLateAt == 2 + v ? 1 : 0);
    StartRace(5, 20000);
    WaitWord(gTlWHeldAt, 1, 2000);
    St(gTlHold, site); St(gTlHeldAt, 0);
    Job1(0, 6, 20000, 30);  // keeps clock_c running past IDLE_US
    St(gJobsDone, 0);
    Spawn(reinterpret_cast<void*>(&Waiter), 0, 0, nullptr);
    WaitWord(gTlHeldAt, site, 20000);
    bool h = Ld(gTlHeldAt) == site;
    St(gRaceRel, rdtsc());
    St(gTlWHold, 0);
    WaitWord(gRaceInserted, 1, 2000);
    St(gTlHold, 0);
    AwaitRace(5000);
    WaitWord(gJobsDone, 1, 20000);
    St(gTlHoldSlot, 0);
    Show(v == 0 ? "(i1) held" : "(i2) held", h ? 1 : 0);
    Show(v == 0 ? "(i1) race done, lost" : "(i2) race done, lost", Ld(gRaceDone) * 10 + Ld(gRaceLost));
    Show(v == 0 ? "(i1) race wait us" : "(i2) race wait us", UsOf(Ld(gRaceEl)));
    bool i_in = RaceInBound(v == 0 ? "(i1)" : "(i2)", 20000);
    Check(h && Ld(gRaceDone) == 1 && Ld(gRaceLost) == 0 && i_in,
          v == 0 ? "(i1) a push before the idle drop's revoke: the slot is kept, the wait fires"
                 : "(i2) a push after the revoke's re-read: the waiter re-inserts, the wait fires");
  }

  // (e) insert against park: 1000 rounds of a 1 ms wait made just as T_c
  // ends a pass and parks; none lost.
  Job1(0, 7, 1000, 1000);
  ran = Run(0, 1, 60000);
  s = Summ(0, 1);
  ShowSum("(e)", s, SumAllowance());
  Check(NoNewLost() && ran && s.lost == 0 && s.early == 0 && InBound(s), "(e) 1000 waits racing T_c's park: none lost, none early, each within the bound");

  // (b) never early: 1000 waits in 8 owners, waits in [1, 300] ms, by 900
  // waiter threads (jobs 0-99 make two waits, the rest one). A process has
  // once had a cap of 1023 spawns in all (scc's maxThreads); bare metal has
  // none now, but each waiter still costs a slot and a stack, and the tests
  // before use about 30, so 900; (b) runs last but (a).
  x = 0x9e3779b97f4a7c15ULL;
  for (uint64_t k = 0; k < 900; ++k) {
    x = x * 6364136223846793005ULL + 1442695040888963407ULL;
    Job1(k, 4 + k % 8, 1000, k < 100 ? 2 : 1, 0, 300000);
    St(gJobs[k].seed, x | 1);
  }
  ran = Run(0, 900, 120000);
  s = Summ(0, 900);
  ShowSum("(b)", s, kNotJudged);
  Check(NoNewLost() && ran && s.waits == 1000 && s.early == 0 && s.lost == 0, "(b) 1000 waits in 8 owners: all return, none early");

  PerCoreTests();

  // (a) empty: every served core's T_c parked with no alarm; for 50 ms no
  // T_c's alarm is in a deadline queue and no T_c wakes. dl_fired counts
  // every entry that expires on this core (the slice's, the patrol's
  // tick), so it is shown, not judged.
  const uint64_t served = Ld(gTlServed);
  auto busy = [served] {
    for (uint64_t c = 0; c < served; ++c)
      if (Ld(gTlCore[c].armed) != 0 || Ld(gTlCore[c].bound) != 0) return true;
    return false;
  };
  auto queued = [served] {
    uint64_t q = 0;
    for (uint64_t c = 0; c < served; ++c)
      q += Ld(ThreadAlarmOf(reinterpret_cast<SccTcb*>(Ld(gTlCore[c].tid) & ~kColourMask))->queued) != 0;
    return q;
  };
  uint64_t tw0 = rdtsc();
  while (busy() && rdtsc() - tw0 < TicksMs(500)) {
    TimerInsert(&gTick, rdtsc() + TicksMs(5));
    Rt<ParkFn>(kSccRtPark)();
  }
  TimerRemove(&gTick);
  uint64_t a_idle = rdtsc() - tw0;
  uint64_t f0 = readgsqword(offsetof(Cpu, dl_fired)), wk0 = Ld(gTlStats.wake_tsc), q0 = queued();
  uint64_t end = rdtsc() + TicksMs(50);
  while (rdtsc() < end) __asm__ volatile("pause");
  uint64_t q1 = queued(), wk1 = Ld(gTlStats.wake_tsc);
  uint64_t a_armed = 0, a_bound = 0;
  for (uint64_t c = 0; c < served; ++c) {
    a_armed += Ld(gTlCore[c].armed) != 0;
    a_bound += Ld(gTlCore[c].bound) != 0;
  }
  Show("(a) cores checked", served);
  Show("(a) T_c idle after us", UsOf(a_idle));
  Show("(a) armed, bound set", (a_armed != 0 ? 10 : 0) + (a_bound != 0 ? 1 : 0));
  Show("(a) T_c's alarm queued before, after", (q0 != 0 ? 10 : 0) + (q1 != 0 ? 1 : 0));
  Show("(a) T_c woke", wk1 != wk0 ? 1 : 0);
  Show("(a) kernel entries expired on the core (any)", readgsqword(offsetof(Cpu, dl_fired)) - f0);
  Check(a_armed == 0 && a_bound == 0 && q0 == 0 && q1 == 0 && wk1 == wk0,
        "(a) nothing pending: T_c parked with no alarm queued, not woken for 50 ms");

  Show("patrol: lost waits", gLostByPatrol);
  Show("passes", Ld(gTlStats.passes));
  Show("unparks", Ld(gTlStats.unparks));
  Show("idle drops", Ld(gTlStats.idle_drops));
  DisplayString(gFailures == 0 ? "timer lib: selftest ok\n" : "timer lib: selftest FAILED\n");
  Rt<ExitFn>(kSccRtExitProcess)(gFailures);
}
