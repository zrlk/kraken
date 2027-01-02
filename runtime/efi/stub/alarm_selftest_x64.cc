/*
 * Kraken EFI stub, x86-64: the alarm self-test (ALARM_SELFTEST=1,
 * build.sh), in place of the raw unit (which is loaded all the same);
 * the kernel tests k1, k1r, k2, k3r, k4-k10 and K2, all through
 * alarm_rearm (k10 only with ALARM_TEST_CAP). For qemu_smoke.py
 * --alarm-test.
 *
 * The test's threads are spawned through the unit's routines, as a unit
 * would spawn them; those that arm get spawn_flags(kSpawnMayArm) between
 * init and spawn. With DOMAINS the main thread (root) makes the timer
 * domain T, registers it, and spawns T's threads wearing T's HOME (the
 * K5 self-test's stand-in for spawn h_D). Each AP runs
 * k1, K2 and k6 for its own core on a test thread homed there, its k1
 * threads pinned to that core (kSpawnCore), and main checks that spawn
 * placement leaves pinned children on the spawner's core (k3-place) and
 * that spawn_on(c) homes a child on each core c (k3-on).
 * k1 runs its 1000 arms per core on 100 threads of 10 arms each, so that
 * the waits overlap (sequential arms of up to 300 ms would take minutes).
 * One line per check, "alarm: selftest: <check>: ok" or ": FAILED", then
 * "alarm: selftest ok" or "alarm: selftest FAILED", and the exit status
 * (the failures).
 */
#include "alarm_selftest_x64.h"

#include <stddef.h>  // clang's own header: offsetof

#include "debug.h"
#include "ord_x64.h"
#include "stack_x64.h"  // ThreadAlarmOf
#include "thread_x64.h"  // TimerQueued
#include "windows_x64.h"  // kColourMask
#include "x64.h"
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
#include "domain_x64.h"
#endif

#if !defined(KRAKEN_ALARM_SELFTEST)
#error "build with runtime/efi/build.sh ALARM_SELFTEST=1"
#endif

extern uint64_t gTicksPerSecond;  // stub_x64.cc (CalibrateTicks)
extern "C" uint32_t gCpuCount;    // stub_x64.cc: the CPUs started
extern Cpu gCpus[kMaxCpus];       // stub_x64.cc: this CPU's deadline queue (k6)
// thread_x64.cc: the alarm's conversions, checked directly (k1, k3).
uint64_t AlarmTicks(uint64_t d_us);
uint64_t AlarmElapsedUs(uint64_t ticks);

namespace {

using ExitFn = KRAKEN_SCC_ABI void (*)(uint64_t);
using ExitThreadFn = KRAKEN_SCC_ABI void (*)();
using ParkFn = KRAKEN_SCC_ABI void (*)();
using UnparkFn = KRAKEN_SCC_ABI void (*)(SccTcb*);
using ReserveFn = KRAKEN_SCC_ABI uint64_t (*)();
using AllocTcbFn = KRAKEN_SCC_ABI uint64_t (*)(uint64_t, uint64_t);
using InitFn = KRAKEN_SCC_ABI uint64_t (*)(uint64_t);
using SpawnFn = KRAKEN_SCC_ABI int64_t (*)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
using HomeFn = KRAKEN_SCC_ABI uint64_t (*)();
using FlagsFn = KRAKEN_SCC_ABI int64_t (*)(uint64_t, uint64_t, uint64_t);
using RegisterFn = KRAKEN_SCC_ABI int64_t (*)(uint64_t);
using RearmFn = KRAKEN_SCC_ABI int64_t (*)(uint64_t);

template <typename Fn>
Fn Routine(uint64_t n) {
  return reinterpret_cast<Fn>(const_cast<void*>(gKabi.routine[n]));
}
uint64_t HomeCore() { return Routine<HomeFn>(kSccRtHomeCore)(); }
int64_t Rearm(uint64_t d_us) { return Routine<RearmFn>(kSccRtAlarmRearm)(d_us); }
void Park() { Routine<ParkFn>(kSccRtPark)(); }
void Unpark(SccTcb* t) { Routine<UnparkFn>(kSccRtUnpark)(t); }

SccTcb* Self() {
  SccTcb* t;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(t));
  return t;
}

uint64_t gFailures = 0;
void Check(bool ok, const char* what) {
  DisplayString("alarm: selftest: ");
  DisplayString(what);
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
  if (!ok) ++gFailures;
}
void Show(const char* what, uint64_t v) {
  DisplayString("alarm: selftest: ");
  DisplayString(what);
  DisplayString(" ");
  DisplayUint64(v);
  DisplayString("\n");
}

uint64_t Ms(uint64_t ms) { return gTicksPerSecond / 1000 * ms; }
uint64_t Us(uint64_t us) { return gTicksPerSecond / 1000000 * us; }
void Spin(uint64_t ms) {
  uint64_t end = rdtsc() + Ms(ms);
  while (rdtsc() < end) __asm__ volatile("pause" ::: "memory");
}
void SpinUs(uint64_t us) {
  uint64_t end = rdtsc() + Us(us);
  while (rdtsc() < end) __asm__ volatile("pause" ::: "memory");
}
// ceil(a * b / m) for a quotient below 2^64, by shift and subtract over
// the 128-bit product (no library division): the reference the alarm's
// split conversions are checked against.
uint64_t MulDivUp(uint64_t a, uint64_t b, uint64_t m) {
  unsigned __int128 p = static_cast<unsigned __int128>(a) * b + (m - 1);
  unsigned __int128 rem = 0;
  uint64_t q = 0;
  for (int i = 127; i >= 0; --i) {
    rem = rem << 1 | static_cast<uint64_t>(p >> i & 1);
    q <<= 1;
    if (rem >= m) {
      rem -= m;
      q |= 1;
    }
  }
  return q;
}
// The least whole number of ticks not shorter than d_us (exact).
uint64_t ExactTicks(uint64_t d_us) { return MulDivUp(d_us, gTicksPerSecond, 1000000); }
// The least whole number of microseconds not shorter than t ticks (exact).
uint64_t ExactUs(uint64_t t) { return MulDivUp(t, 1000000, gTicksPerSecond); }
// The whole microseconds in t ticks, rounded down (exact): the largest n
// with n x TPS <= t x 10^6.
uint64_t ExactUsDown(uint64_t t) {
  uint64_t n = MulDivUp(t, 1000000, gTicksPerSecond);
  return MulDivUp(n, gTicksPerSecond, 1000000) > t ? n - 1 : n;
}
bool TimerIdle() { return TimerQueued() == 0 && readgsqword(offsetof(Cpu, timer_armed)) == 0; }
uint64_t Permit(SccTcb* t) { return OrdLoad64(&t->permit); }
uint64_t AlarmQueued(SccTcb* t) { return OrdLoad64(&ThreadAlarmOf(t)->queued); }
// Every word another thread writes or reads goes through OrdLoad64 /
// OrdStore64 or a locked routine (Xadd64, Cas64), never a plain access.
int64_t LdI(const uint64_t* p) { return static_cast<int64_t>(OrdLoad64(p)); }
SccTcb* LdT(const uint64_t* p) { return reinterpret_cast<SccTcb*>(OrdLoad64(p)); }
void StT(uint64_t* p, SccTcb* t) { OrdStore64(p, reinterpret_cast<uint64_t>(t)); }

// HOME the test's spawns wear (DOMAINS: T's name word once registered; 0:
// the spawner's own).
uint64_t gWear = 0;
constexpr uint64_t kNoFlags = ~uint64_t{0};
constexpr uint64_t kHeader = 3 | (kSccTcbFieldBytes / 8 + 1) << 8;

// k7': a core spawn_flags must refuse (none such in the scheduler).
#define KRAKEN_K7_NO_CORE gCpuCount

// A thread at f(arg); spawn_flags(flags, core) between init and spawn
// unless flags is kNoFlags (its result in *flags_rc). nullptr: no thread.
SccTcb* Spawn(KRAKEN_SCC_ABI void (*f)(uint64_t), uint64_t arg, uint64_t flags, uint64_t core,
              int64_t* flags_rc, uint64_t wear) {
  SccTcb* me = Self();
  uint64_t old = OrdLoad64(&me->home);
  if (wear != 0) OrdStore64(&me->home, wear);
  Routine<ReserveFn>(kSccRtThreadReserve)();
  uint64_t tcb = Routine<AllocTcbFn>(kSccRtAllocTcb)(kHeader, 1);
  uint64_t top = Routine<InitFn>(kSccRtThreadInit)(tcb);
  int64_t fr = 0;
  if (flags != kNoFlags) fr = Routine<FlagsFn>(kSccRtSpawnFlags)(tcb, flags, core);
  if (flags_rc != nullptr) *flags_rc = fr;
  int64_t r = Routine<SpawnFn>(kSccRtSpawn)(tcb, top, reinterpret_cast<uint64_t>(f), arg, 0, 0);
  if (wear != 0) OrdStore64(&me->home, old);
  return r > 0 ? reinterpret_cast<SccTcb*>(tcb & ~kColourMask) : nullptr;
}
[[noreturn]] void ExitSelf() {
  OrdStore64(&Self()->exited, 1);
  Routine<ExitThreadFn>(kSccRtExitThread)();
  for (;;) {
  }
}

// ---- k1 and K2: per core, kPerCore threads of kArms arms each ----
// In the cap image a park of D us takes about D / cap capped returns to
// catch up after, so there d is drawn from [3, 10] caps. The arm's own
// rearm can credit up to one cap (a preemption between the catch-up and
// it) and the catch-up's last return is under one, so at least 2 capped
// returns remain in every catch-up after a park (k1 checks it). The
// uncapped image covers d up to 300 ms.
#if defined(KRAKEN_ALARM_TEST_CAP) && KRAKEN_ALARM_TEST_CAP
constexpr uint64_t kPerCore = 100, kArms = 10, kMinUs = 3 * kAlarmCapUs, kMaxUs = 10 * kAlarmCapUs;
#else
constexpr uint64_t kPerCore = 100, kArms = 10, kMaxUs = 300000;
#endif
uint64_t gLeft[kMaxCpus];        // threads of core c still running
uint64_t gWaiter[kMaxCpus];      // who waits for them (its TCB)
uint64_t gEarly[kMaxCpus];       // returns before the deadline
uint64_t gRefused[kMaxCpus];     // arms that returned -1
uint64_t gHomeBad[kMaxCpus];     // home_core() != Cpu::index
uint64_t gLateMax[kMaxCpus];     // the largest lateness, ticks
uint64_t gReturns[kMaxCpus];     // returns counted

void NoteMax(uint64_t* p, uint64_t v) {
  uint64_t old = OrdLoad64(p);
  while (v > old) {
    uint64_t seen = Cas64(p, old, v);
    if (seen == old) break;
    old = seen;
  }
}

// rearm(NONE) until a return is below the cap: the thread's clock then
// lags the TSC by under 1 us. Bounded (10^5 calls, 100 s of the test
// image's 1000 us cap), so a clock that never catches up fails a check
// instead of hanging the run.
int64_t CatchUp(uint64_t* sum = nullptr) {
  int64_t e;
  uint64_t n = 0;
  do {
    e = Rearm(kAlarmNone);
    if (sum != nullptr && e > 0) *sum += static_cast<uint64_t>(e);
  } while (e == static_cast<int64_t>(kAlarmCapUs) && ++n < 100000);
  return e;
}

#if defined(KRAKEN_ALARM_TEST_CAP) && KRAKEN_ALARM_TEST_CAP
// k1's catch-up in the cap image: each rearm credits at most the cap, so a
// clock behind by L takes L / cap calls, and on a slow host (an emulator
// whose timer writes serialise) the calls can cost more than the cap they
// credit: the clock then never catches up. So the catch-up is bounded by
// TSC time on this core's k1 budget, and running out of it is a named
// failure, not a hang: the arms left are skipped and k1 fails.
constexpr uint64_t kK1BudgetMs = 8000;
uint64_t gK1End[kMaxCpus];  // this core's k1 deadline (TSC), set by RunK1Here
uint64_t gK1Slow = 0;       // catch-ups that ran out of the budget, any core
uint64_t gK1CapMin = ~uint64_t{0}, gK1CapMax = 0;  // capped returns per catch-up after a park, any core

void NoteMin(uint64_t* p, uint64_t v) {
  uint64_t old = OrdLoad64(p);
  while (v < old) {
    uint64_t seen = Cas64(p, old, v);
    if (seen == old) break;
    old = seen;
  }
}

// rearm(NONE) until a return below the cap, or the core's k1 budget is out
// (then the cap, and gK1Slow counts it). after_park: a catch-up after one
// of k1's parks (a thread's first arm starts its clock, so it has nothing
// to catch up): its capped returns are counted.
int64_t K1CatchUp(uint32_t c, bool after_park) {
  int64_t e;
  uint64_t capped = 0;
  for (;;) {
    e = Rearm(kAlarmNone);
    if (e != static_cast<int64_t>(kAlarmCapUs)) break;
    ++capped;
    if (rdtsc() >= OrdLoad64(&gK1End[c])) {
      Xadd64(&gK1Slow, 1);
      return e;
    }
  }
  if (after_park) {
    NoteMin(&gK1CapMin, capped);
    NoteMax(&gK1CapMax, capped);
  }
  return e;
}
#endif

[[noreturn]] KRAKEN_SCC_ABI void K1Thread(uint64_t arg) {
  const uint64_t c = arg >> 16;
  uint64_t x = 0x9e3779b97f4a7c15ULL ^ (arg * 0x2545F4914F6CDD1DULL);
  if (HomeCore() != ThisCpuIndex() || HomeCore() != c) Xadd64(&gHomeBad[c], 1);
  for (uint64_t j = 0; j < kArms; ++j) {
    x = x * 6364136223846793005ULL + 1442695040888963407ULL;
#if defined(KRAKEN_ALARM_TEST_CAP) && KRAKEN_ALARM_TEST_CAP
    uint64_t d = kMinUs + (x >> 33) % (kMaxUs - kMinUs + 1);
#else
    uint64_t d = 1 + (x >> 33) % kMaxUs;
#endif
    // The target counts from the clock instant of the caught-up call, under
    // 1 us before its reading, which is after t0: never before d - 1 us.
    uint64_t t0 = rdtsc();
#if defined(KRAKEN_ALARM_TEST_CAP) && KRAKEN_ALARM_TEST_CAP
    if (OrdLoad64(&gK1Slow) != 0) continue;  // out of budget: the arms left are skipped
    int64_t ce = K1CatchUp(static_cast<uint32_t>(c), j != 0);
    if (ce == static_cast<int64_t>(kAlarmCapUs)) continue;
#else
    int64_t ce = CatchUp();
#endif
    if (ce < 0 || Rearm(d) < 0) {
      Xadd64(&gRefused[c], 1);
      continue;
    }
    Park();  // only this alarm unparks this thread
    uint64_t el = rdtsc() - t0, w = ExactTicks(d);
    Xadd64(&gReturns[c], 1);
    if (el + ExactTicks(1) < w) Xadd64(&gEarly[c], 1);
    else if (el > w) NoteMax(&gLateMax[c], el - w);
  }
  if (Xadd64(&gLeft[c], ~uint64_t{0}) == 1) Unpark(LdT(&gWaiter[c]));
  ExitSelf();
}

// This core's k1 threads, then waits for them. false: a spawn failed.
bool RunK1Here() {
  const uint32_t c = ThisCpuIndex();
#if defined(KRAKEN_ALARM_TEST_CAP) && KRAKEN_ALARM_TEST_CAP
  OrdStore64(&gK1End[c], rdtsc() + Ms(kK1BudgetMs));
#endif
  StT(&gWaiter[c], Self());
  OrdStore64(&gLeft[c], kPerCore);
  bool ok = true;
  for (uint64_t i = 0; i < kPerCore; ++i) {
    int64_t fr = -1;
    SccTcb* t = Spawn(&K1Thread, uint64_t{c} << 16 | i, kSpawnMayArm | kSpawnCore, c, &fr, OrdLoad64(&gWear));
    if (t == nullptr || fr != 0) {
      ok = false;
      if (Xadd64(&gLeft[c], ~uint64_t{0}) == 1) break;
    }
  }
  while (OrdLoad64(&gLeft[c]) != 0) Park();
  return ok;
}

// k6 on this core: nothing armed, alone, for 50 ms. The caller's own alarm
// is not queued. A thread that exited with negative lag stays on this CPU's
// run queue as a delayed node (E-1) until it is eligible, and a slice the
// scheduler linked meanwhile stays until it expires (its fire then finds
// none and the timer goes tickless). So first wait for the run queue to be
// empty, the deadline queue empty and the timer disarmed, while the deadline
// queue holds only this CPU's slice and retry entries (any other entry, an
// alarm among them, fails); then nothing may fire for 50 ms. The wait's bound, 1 s, is 20 times E-2's lag bound (kLagBoundUs,
// 50 slices of kSliceUs = 1 ms, thread_x64.cc), which bounds how long an
// exited thread's delayed node keeps the queue non-empty and so how long a
// slice is re-linked; the longest drain is shown (k6 drain us).
uint64_t gK6DrainMax = 0;
bool OnlySchedEntries() {
  uint64_t f = IrqSaveCli();  // this CPU's queue, as TimerQueued
  Cpu& c = gCpus[ThisCpuIndex()];
  bool ok = true;
  for (TimerEntry* e = c.dl_head; e != nullptr; e = e->next) ok = ok && (e == &c.slice_entry || e == &c.retry_entry);
  IrqRestore(f);
  return ok;
}
// This CPU's run queue holds no node (a delayed one included).
bool RqEmptyHere() {
  uint64_t f = IrqSaveCli();  // this CPU's run queue, as the scheduler
  bool empty = RqCount(&gCpus[ThisCpuIndex()].rq) == 0;
  IrqRestore(f);
  return empty;
}
bool IdleHere() {
  if (AlarmQueued(Self()) != 0) return false;
  const uint64_t t0 = rdtsc(), end = t0 + Ms(1000);
  while (!RqEmptyHere() || !TimerIdle()) {
    if (rdtsc() > end || !OnlySchedEntries()) return false;
    __asm__ volatile("pause" ::: "memory");
  }
  NoteMax(&gK6DrainMax, (rdtsc() - t0) / Us(1));
  uint64_t f0 = readgsqword(offsetof(Cpu, dl_fired));
  Spin(50);
  return TimerIdle() && readgsqword(offsetof(Cpu, dl_fired)) == f0;
}

uint64_t gApGo = 0, gApDone = 0, gApSpawnBad = 0, gApIdleBad = 0;

// A check that needs a second CPU, on a run with one: named as skipped, so
// that a reader of the serial output sees it was not made (neither ok nor
// FAILED; qemu_smoke.py asks for these lines at --smp 1).
void Skip1Cpu(const char* what) {
  DisplayString("alarm: selftest: ");
  DisplayString(what);
  DisplayString(": skipped (1 CPU)\n");
}

// ---- k3-place: a spinner keeps main's queue non-empty, so each spawn
// scans for an idle CPU; children pinned to main's core (arg bit 0) must
// run there with home_core main's core, unpinned ones must leave it. ----
uint64_t gK3Stop = 0, gK3Done = 0, gK3PinBad = 0, gK3Left = 0;
uint64_t gK3Main = 0;  // its TCB
// k3-on: spawn_on(c) from main for every core c, with every AP idle: each
// child runs on c with home_core c (K3Kid, its pinned arm).
SccTcb* k3t[2 * 2 * kMaxCpus + 1];  // the spinner, then the children
[[noreturn]] KRAKEN_SCC_ABI void K3Spinner(uint64_t) {
  while (OrdLoad64(&gK3Stop) == 0) __asm__ volatile("pause" ::: "memory");
  Xadd64(&gK3Done, 1);
  Unpark(LdT(&gK3Main));
  ExitSelf();
}
// k3-busy: a spinner spawn_on'd to the last core says it runs (gK3BusyUp),
// then spins until gK3Stop; a child spawn_on'd to that busy core must run
// there too (the hand-over, then the scheduler's slices), not be placed on
// an idle core by the scan.
uint64_t gK3BusyUp = 0;
[[noreturn]] KRAKEN_SCC_ABI void K3BusySpinner(uint64_t) {
  OrdStore64(&gK3BusyUp, 1);
  Unpark(LdT(&gK3Main));
  while (OrdLoad64(&gK3Stop) == 0) __asm__ volatile("pause" ::: "memory");
  Xadd64(&gK3Done, 1);
  Unpark(LdT(&gK3Main));
  ExitSelf();
}
[[noreturn]] KRAKEN_SCC_ABI void K3Kid(uint64_t arg) {
  const uint64_t c = arg >> 1, here = ThisCpuIndex();
  if ((arg & 1) != 0) {
    if (here != c || HomeCore() != c) Xadd64(&gK3PinBad, 1);
  } else if (here != c) {
    Xadd64(&gK3Left, 1);
  }
  Xadd64(&gK3Done, 1);
  Unpark(LdT(&gK3Main));
  ExitSelf();
}

// ---- the worker W (may arm): k2, k4 ----
struct WorkerResults {  // written by W, read by main after done (all OrdStore64 / OrdLoad64)
  uint64_t k2;
  uint64_t k2_el;
  uint64_t k4;
  uint64_t k4_extra;
  uint64_t done;
} gW;
uint64_t gMain = 0;  // its TCB

[[noreturn]] KRAKEN_SCC_ABI void Worker(uint64_t) {
  SccTcb* me = Self();
  // k2: rearm 100 ms, then 1 ms: one return near 1 ms (not before 1 ms -
  // 1 us after t0, the caught-up clock's instant), none at 100 ms.
  CatchUp();
  uint64_t t0 = rdtsc();
  int64_t a = Rearm(100000), b = Rearm(1000);
  Park();
  const uint64_t k2_el = rdtsc() - t0;
  OrdStore64(&gW.k2_el, k2_el);
  Spin(150);
  OrdStore64(&gW.k2, a >= 0 && b >= 0 && k2_el + ExactTicks(1) >= ExactTicks(1000) && k2_el < Ms(90) &&
                         Permit(me) == 0 && AlarmQueued(me) == 0);

  // k4: 10^4 re-arms timed around the first alarm's expiry: the re-arm
  // replaces it or follows its fire; at most one extra return a round, and
  // no double link (TimerLink's PANIC would end the run).
  bool ok = true;
  uint64_t extra = 0;
  const uint64_t q0 = TimerQueued();
  for (uint64_t i = 0; i < 10000; ++i) {
    uint64_t d = 1 + i % 64;
    ok = CatchUp() >= 0 && ok;  // the target then counts from about now
    uint64_t t = rdtsc();
    ok = Rearm(d) >= 0 && ok;
    uint64_t at = t + ExactTicks(d) + Us(i % 7);
    while (rdtsc() < at) __asm__ volatile("pause" ::: "memory");
    ok = Rearm(1) >= 0 && ok;
    Park();
    while (AlarmQueued(me) != 0) __asm__ volatile("pause" ::: "memory");
    if (Permit(me) != 0) {
      ++extra;
      Park();
    }
  }
  OrdStore64(&gW.k4_extra, extra);
  OrdStore64(&gW.k4, ok && extra <= 10000 && Permit(me) == 0 && AlarmQueued(me) == 0 && TimerQueued() == q0);

  OrdStore64(&gW.done, 1);
  Unpark(LdT(&gMain));
  ExitSelf();
}

// ---- the rearm worker R (may arm): k8, rearm's bounds, k1r, k3r, k9, k10 ----
struct RearmResults {  // written by R, read by main after done (all OrdStore64 / OrdLoad64)
  uint64_t k8;
  uint64_t k8_lag_max;  // the largest (time from just after the first call) - sum, us
  uint64_t lim;
  uint64_t k1r;
  uint64_t k1r_late;  // the largest lateness, ticks
  uint64_t k3r;
  uint64_t k3r_r, k3r_lo, k3r_hi;
  uint64_t k9;
  uint64_t k10;
  uint64_t k10_n;
  uint64_t done;
} gR;

[[noreturn]] KRAKEN_SCC_ABI void RearmWorker(uint64_t) {
  SccTcb* me = Self();
  uint64_t x = 0x13198A2E03707344ULL;

  // k8: this thread's first rearm (0, the clock's origin), then 10^4
  // rearm(NONE) calls 0-63 us apart, a rearm(1 s) before every 16th: after
  // each, the returns' sum is at most the whole us from just before the
  // first call to just after this one (never ahead), and at least the
  // whole us from just after the first call to just before this one (never
  // a whole us behind; no drift). A return at the cap (the thread was preempted for longer
  // than the cap, in the ALARM_TEST_CAP image) is followed by rearm(NONE)
  // calls until one is below it, all counted, before the check.
  const uint64_t b0 = rdtsc();
  bool ok = Rearm(kAlarmNone) == 0;
  const uint64_t a0 = rdtsc();
  uint64_t sum = 0, lag = 0;
  for (uint64_t i = 0; ok && i < 10000; ++i) {
    x = x * 6364136223846793005ULL + 1442695040888963407ULL;
    SpinUs(x >> 58);
    if (i % 16 == 15) {
      const int64_t e = Rearm(1000000);
      ok = e >= 0;
      if (e > 0) sum += static_cast<uint64_t>(e);
      if (e == static_cast<int64_t>(kAlarmCapUs)) CatchUp(&sum);
    }
    const uint64_t b = rdtsc();
    const int64_t e = Rearm(kAlarmNone);
    ok = ok && e >= 0;
    if (e > 0) sum += static_cast<uint64_t>(e);
    if (e == static_cast<int64_t>(kAlarmCapUs)) CatchUp(&sum);
    const uint64_t a = rdtsc();
    const uint64_t lo = ExactUsDown(b - a0);
    ok = ok && sum <= ExactUsDown(a - b0) && sum >= lo;
    if (ExactUsDown(a - a0) > sum && ExactUsDown(a - a0) - sum > lag) lag = ExactUsDown(a - a0) - sum;
  }
  OrdStore64(&gR.k8_lag_max, lag);
  OrdStore64(&gR.k8, ok);

  // rearm's bounds: 2^32 us is armed; 2^32 + 1 is refused and changes
  // nothing (the pending alarm stays, its deadline too).
  const int64_t rm = Rearm(kAlarmMaxUs);
  const bool q1 = AlarmQueued(me) != 0;
  const uint64_t dl = OrdLoad64(&ThreadAlarmOf(me)->deadline);
  const int64_t ro = Rearm(kAlarmMaxUs + 1);
  const bool q2 = AlarmQueued(me) != 0 && OrdLoad64(&ThreadAlarmOf(me)->deadline) == dl;
  const int64_t rn = Rearm(kAlarmNone);
  OrdStore64(&gR.lim, rm >= 0 && q1 && ro == -1 && q2 && rn >= 0 && AlarmQueued(me) == 0);

  // k1r: 200 rounds of rearm(NONE), then at once rearm(d), d in [1, 2000]
  // us, then park: the return comes no earlier than d - 1 us after the
  // TSC read before the rearm(NONE) (the target counts from that call's
  // clock instant, under 1 us before its reading).
  bool k1 = true;
  uint64_t late = 0;
  for (uint64_t i = 0; i < 200; ++i) {
    x = x * 6364136223846793005ULL + 1442695040888963407ULL;
    const uint64_t d = 1 + (x >> 33) % 2000;
    if (CatchUp() == static_cast<int64_t>(kAlarmCapUs)) {  // a clock that never catches up: no park on it
      k1 = false;
      break;
    }
    const uint64_t t0 = rdtsc();
    const int64_t e0 = Rearm(kAlarmNone), e1 = Rearm(d);
    if (e0 < 0 || e1 < 0) {
      k1 = false;
      continue;
    }
    Park();  // only this alarm unparks this thread
    const uint64_t el = rdtsc() - t0, w = ExactTicks(d);
    if (el + ExactTicks(1) < w) k1 = false;
    else if (el > w && el - w > late) late = el - w;
  }
  OrdStore64(&gR.k1r_late, late);
  OrdStore64(&gR.k1r, k1);

  // k3r: rearm(5000), then rearm(NONE) 500 us later: the whole us from the
  // first call's clock instant to the second's reading (rounded down),
  // within what the TSC around both calls allows; the alarm out, the queue
  // as before; no later return.
  CatchUp();
  const uint64_t q0 = TimerQueued();
  const uint64_t c0 = rdtsc();
  const int64_t ra = Rearm(5000);
  const uint64_t c1 = rdtsc();
  SpinUs(500);
  const uint64_t c2 = rdtsc();
  const int64_t r = Rearm(kAlarmNone);
  const uint64_t c3 = rdtsc();
  const uint64_t qn = TimerQueued();
  const uint64_t k3_lo = ExactUsDown(c2 - c1), k3_hi = ExactUsDown(c3 - c0) + 1;
  OrdStore64(&gR.k3r_r, static_cast<uint64_t>(r));
  OrdStore64(&gR.k3r_lo, k3_lo);
  OrdStore64(&gR.k3r_hi, k3_hi);
  Spin(10);
  OrdStore64(&gR.k3r, ra >= 0 && r >= 0 && static_cast<uint64_t>(r) >= k3_lo && static_cast<uint64_t>(r) <= k3_hi &&
                          qn == q0 && Permit(me) == 0 && AlarmQueued(me) == 0);

  // k9: with interrupts masked, rearm(1), 50 us, rearm(NONE): the alarm,
  // due but its interrupt not yet run, leaves the queue; no unpark after.
  const uint64_t f = IrqSaveCli();
  const int64_t r1 = Rearm(1);
  SpinUs(50);
  const bool due = AlarmQueued(me) != 0;
  const int64_t r2 = Rearm(kAlarmNone);
  const bool still = AlarmQueued(me) != 0;
  IrqRestore(f);
  Spin(10);
  OrdStore64(&gR.k9, r1 >= 0 && r2 >= 0 && due && !still && Permit(me) == 0);

#if defined(KRAKEN_ALARM_TEST_CAP) && KRAKEN_ALARM_TEST_CAP
  // k10 (ALARM_TEST_CAP: the cap 1000 us): caught up, then 50 ms with no
  // call; rearm(NONE) returns the cap until it has caught up, then less;
  // the sum is the whole us between the two clock instants, within 1 us
  // of what the TSC around the calls allows.
  const uint64_t s0 = rdtsc();
  CatchUp();
  const uint64_t s1 = rdtsc();
  Spin(50);
  uint64_t n = 0, total = 0, e0 = 0, e1 = 0;
  int64_t e;
  do {
    e0 = rdtsc();
    e = Rearm(kAlarmNone);
    e1 = rdtsc();
    total += static_cast<uint64_t>(e);
    ++n;
  } while (e == static_cast<int64_t>(kAlarmCapUs) && n < 1000);
  OrdStore64(&gR.k10_n, n);
  OrdStore64(&gR.k10, e >= 0 && n >= 45 && n < 1000 && total <= ExactUsDown(e1 - s0) + 1 &&
                          total + 1 >= ExactUsDown(e0 - s1));
#endif

  OrdStore64(&gR.done, 1);
  Unpark(LdT(&gMain));
  ExitSelf();
}

// ---- k7': who may arm ----
uint64_t gArmRc[3] = {1, 1, 1};  // int64_t results
uint64_t gArmDone = 0;
[[noreturn]] KRAKEN_SCC_ABI void ArmOnce(uint64_t i) {
  const int64_t rc = Rearm(1000);
  OrdStore64(&gArmRc[i], static_cast<uint64_t>(rc));
  if (rc >= 0) Rearm(kAlarmNone);
  Xadd64(&gArmDone, 1);
  Unpark(LdT(&gMain));
  ExitSelf();
}
// k5: arms 1 s, then exits (arg 0) or spins until killed (arg 1).
uint64_t gArmed5 = 0;
[[noreturn]] KRAKEN_SCC_ABI void Armer(uint64_t spin) {
  int64_t r = Rearm(1000000);
  OrdStore64(&gArmed5, r >= 0 ? 1 : 2);
  if (spin != 0) {
    for (;;) __asm__ volatile("pause" ::: "memory");
  }
  ExitSelf();
}
// Parked threads that never run (the targets of refused spawn_flags).
[[noreturn]] KRAKEN_SCC_ABI void Idle(uint64_t) { ExitSelf(); }

// n1: two threads pinned to each core that hand the core to each other (unpark the other, park), so each park
// switches through Resume. Each compares %fs:72 (SccTcb::alloc_blk) with this CPU's AllocBlock (%gs:alloc_block) at
// its first instruction and after each of kN1Rounds parks; a mismatch counts wrong. Each also counts whether its
// first run is off the spawner's core (main's), so the cross-core case is shown run, not inferred from the spawn path.
constexpr uint64_t kN1Rounds = 8;
uint64_t gN1Checked = 0, gN1Wrong = 0, gN1Done = 0, gN1Spawner = 0, gN1OffCore = 0;
uint64_t gN1Tcb[kMaxCpus][2];  // the pair's TCBs, by core
void N1Check() {
  uint64_t blk;
  __asm__ volatile("movq %%fs:72, %0" : "=r"(blk));
  Xadd64(&gN1Checked, 1);
  if (blk != readgsqword(offsetof(Cpu, alloc_block))) Xadd64(&gN1Wrong, 1);
}
[[noreturn]] KRAKEN_SCC_ABI void N1Thread(uint64_t arg) {
  const uint64_t c = arg >> 1, j = arg & 1;
  if (ThisCpuIndex() != OrdLoad64(&gN1Spawner)) Xadd64(&gN1OffCore, 1);
  StT(&gN1Tcb[c][j], Self());
  const uint64_t end = rdtsc() + Ms(2000);
  while (OrdLoad64(&gN1Tcb[c][j ^ 1]) == 0 && rdtsc() < end) Spin(1);
  SccTcb* other = LdT(&gN1Tcb[c][j ^ 1]);
  N1Check();
  for (uint64_t i = 0; other != nullptr && i < kN1Rounds; ++i) {
    Unpark(other);
    Park();
    N1Check();
  }
  if (other != nullptr) Unpark(other);  // the other's last park
  Xadd64(&gN1Done, 1);
  Unpark(LdT(&gK3Main));
  ExitSelf();
}

bool WaitFor(uint64_t* p, uint64_t v, uint64_t ms) {
  uint64_t end = rdtsc() + Ms(ms);
  while (OrdLoad64(p) < v) {
    if (rdtsc() > end) return false;
    Park();
  }
  return true;
}
bool WaitState(SccTcb* t, ThreadState s, uint64_t ms) {
  uint64_t end = rdtsc() + Ms(ms);
  while (OrdLoad64(reinterpret_cast<const uint64_t*>(&t->state)) != s) {
    if (rdtsc() > end) return false;
    __asm__ volatile("pause" ::: "memory");
  }
  return true;
}

void ConversionTests() {
  // k1: AlarmTicks is the exact ceiling (never a tick short), up to 2^32 us.
  bool ok = true;
  uint64_t x = 0x243F6A8885A308D3ULL;
  const uint64_t fixed[] = {1, 2, 3, 999, 1000, 1001, 999999, 1000000, 1000001, 123456789,
                            kAlarmMaxUs - 1, kAlarmMaxUs};
  for (uint64_t d : fixed) ok = ok && AlarmTicks(d) == ExactTicks(d);
  for (uint64_t i = 0; ok && i < 1000; ++i) {
    x = x * 6364136223846793005ULL + 1442695040888963407ULL;
    uint64_t d = 1 + (x >> 20) % kAlarmMaxUs;
    ok = AlarmTicks(d) == ExactTicks(d);
  }
  Check(ok, "k1: delay to ticks is the exact ceiling, up to 2^32 us");
  // k1r: AlarmTicks of S + D is the exact ceiling up to 2^40 us.
  ok = true;
  for (uint64_t i = 0; ok && i < 1000; ++i) {
    x = x * 6364136223846793005ULL + 1442695040888963407ULL;
    uint64_t d = 1 + (x >> 20) % (uint64_t{1} << 40);
    ok = AlarmTicks(d) == ExactTicks(d);
  }
  Check(ok, "k1r: (S + D) to ticks is the exact ceiling, up to 2^40 us");
  // k3r: AlarmElapsedUs is the exact floor, up to 2^60 ticks.
  ok = true;
  for (uint64_t i = 0; ok && i < 1000; ++i) {
    x = x * 6364136223846793005ULL + 1442695040888963407ULL;
    uint64_t t = x >> 4;
    ok = AlarmElapsedUs(t) == ExactUsDown(t);
  }
  Check(ok, "k3r: ticks to elapsed is the exact floor");
}

bool K1Report(uint32_t c) {
  Show("k1: core", c);
  Show("k1: returns", OrdLoad64(&gReturns[c]));
  Show("k1: largest lateness us", OrdLoad64(&gLateMax[c]) / (gTicksPerSecond / 1000000 + 1));
  return OrdLoad64(&gReturns[c]) == kPerCore * kArms && OrdLoad64(&gEarly[c]) == 0 && OrdLoad64(&gRefused[c]) == 0;
}

}  // namespace

// An AP's side (TestThreadOn, interrupts masked there): k1, K2 and k6 for
// this core, with interrupts on for the alarms; masked again at the end.
void AlarmSelfTestAp() {
  __asm__ volatile("sti" ::: "memory");
  while (OrdLoad64(&gApGo) == 0) __asm__ volatile("pause" ::: "memory");
  if (!RunK1Here()) Xadd64(&gApSpawnBad, 1);
  if (!IdleHere()) Xadd64(&gApIdleBad, 1);
  Xadd64(&gApDone, 1);
  __asm__ volatile("cli" ::: "memory");
}

KRAKEN_SCC_ABI void AlarmSelfTestMain(SccTcb* me, const SccStartBlock*) {
  StT(&gMain, me);
  Show("ticks per second", gTicksPerSecond);
  int64_t fr = 0;
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  // k7 (DOMAINS): T, the timer domain, and N, another; only root registers
  // a domain, not root itself, once.
  DomRecord* root = DomRoot();
  DomRecord *t = nullptr, *n = nullptr;
  DomNew(root, true, uint64_t{32} << 20, &t);
  DomNew(root, true, uint64_t{4} << 20, &n);
  Check(t != nullptr && n != nullptr, "k7: the timer domain and another made");
  if (t == nullptr || n == nullptr) {
    Routine<ExitFn>(kSccRtExitProcess)(gFailures);
    return;
  }
  auto reg = Routine<RegisterFn>(kSccRtAlarmRegister);
  int64_t r_root = reg(DomHandleOf(root));
  uint64_t old = OrdLoad64(&me->home);
  OrdStore64(&me->home, DomNameOf(n));
  int64_t r_nonroot = reg(DomHandleOf(t));
  OrdStore64(&me->home, old);
  int64_t r_t = reg(DomHandleOf(t));
  int64_t r_again = reg(DomHandleOf(n));
  Check(r_root == -1 && r_nonroot == -1 && r_t == 0 && r_again == -1,
        "k7: alarm_register refuses root's handle, a non-root caller and a second call");
  OrdStore64(&gWear, DomNameOf(t));
#endif
  OrdStore64(&gApGo, 1);

  ConversionTests();

  // k1 and K2 on this core.
  bool spawned = RunK1Here();
  Check(spawned && K1Report(0), "k1: 1000 arms on the boot CPU, none returns early");
  Check(OrdLoad64(&gHomeBad[0]) == 0, "K2: home_core is the CPU each thread runs on");

  // k2 and k4 on the worker.
  SccTcb* w = Spawn(&Worker, 0, kSpawnMayArm, 0, &fr, OrdLoad64(&gWear));
  bool wdone = w != nullptr && fr == 0 && WaitFor(&gW.done, 1, 600000);
  Show("k2: return after us", OrdLoad64(&gW.k2_el) / (gTicksPerSecond / 1000000 + 1));
  Check(wdone && OrdLoad64(&gW.k2) != 0, "k2: a re-arm replaces the pending alarm: one return, at the new deadline");
  Show("k4: extra returns", OrdLoad64(&gW.k4_extra));
  Check(wdone && OrdLoad64(&gW.k4) != 0, "k4: re-arms at expiry: at most one extra return a round, no double link");

  // rearm: k8, its bounds, k1r, k3r, k9 (and k10) on a fresh worker.
  SccTcb* rw = Spawn(&RearmWorker, 0, kSpawnMayArm, 0, &fr, OrdLoad64(&gWear));
  bool rdone = rw != nullptr && fr == 0 && WaitFor(&gR.done, 1, 120000);
  Show("k8: largest lag us", OrdLoad64(&gR.k8_lag_max));
  Check(rdone && OrdLoad64(&gR.k8) != 0,
        "k8: 10^4 rearms, arms between: the sum never ahead of the TSC, never a whole us behind");
  Check(rdone && OrdLoad64(&gR.lim) != 0, "k1r: rearm arms 2^32 us; 2^32 + 1 is refused and changes nothing");
  Show("k1r: largest lateness us", OrdLoad64(&gR.k1r_late) / (gTicksPerSecond / 1000000 + 1));
  Check(rdone && OrdLoad64(&gR.k1r) != 0, "k1r: 200 rearm rounds, none returns before d - 1 us");
  Show("k3r: elapsed us", OrdLoad64(&gR.k3r_r));
  Show("k3r: bounds us", OrdLoad64(&gR.k3r_lo));
  Show("k3r: bounds us", OrdLoad64(&gR.k3r_hi));
  Check(rdone && OrdLoad64(&gR.k3r) != 0, "k3r: rearm(NONE) gives the elapsed us rounded down, the alarm out, no later return");
  Check(rdone && OrdLoad64(&gR.k9) != 0, "k9: rearm(NONE) takes out a due alarm whose interrupt has not run");
#if defined(KRAKEN_ALARM_TEST_CAP) && KRAKEN_ALARM_TEST_CAP
  Show("k10: capped returns", OrdLoad64(&gR.k10_n));
  Check(rdone && OrdLoad64(&gR.k10) != 0, "k10: after 50 ms, rearm returns the cap until caught up; the sum within 1 us");
#endif

  // k7': no bit, the core flag alone, the may-arm flag; refused flags.
  int64_t fb = 1, fc = 1;
  SccTcb* ta = Spawn(&ArmOnce, 0, kNoFlags, 0, nullptr, OrdLoad64(&gWear));
  SccTcb* tb = Spawn(&ArmOnce, 1, kSpawnCore, ThisCpuIndex(), &fb, OrdLoad64(&gWear));
  SccTcb* tc = Spawn(&ArmOnce, 2, kSpawnMayArm, 0, &fc, OrdLoad64(&gWear));
  bool armed3 = ta != nullptr && tb != nullptr && tc != nullptr && WaitFor(&gArmDone, 3, 5000);
  Check(armed3 && fb == 0 && fc == 0 && LdI(&gArmRc[0]) == -1 && LdI(&gArmRc[1]) == -1 && LdI(&gArmRc[2]) >= 0,
        "k7': no flag and the core flag alone are refused at arm; may_arm arms");
  int64_t f_bad = 0, f_core = 0, f_live = 0;
  Spawn(&Idle, 0, 4, 0, &f_bad, OrdLoad64(&gWear));
  Spawn(&Idle, 0, kSpawnCore, KRAKEN_K7_NO_CORE, &f_core, OrdLoad64(&gWear));
  f_live = ta != nullptr ? Routine<FlagsFn>(kSccRtSpawnFlags)(reinterpret_cast<uint64_t>(ta), kSpawnMayArm, 0) : 0;
  Check(f_bad == -1 && f_core == -1 && f_live == -1 && Rearm(1000) == -1,
        "k7': spawn_flags refuses an unknown flag, a core not in the scheduler, a spawned thread; main cannot arm");
  Check(Rearm(kAlarmNone) == -1 && Rearm(1000) == -1, "k7': main cannot rearm, NONE included");
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  // k7: a thread of N (not the timer domain) gets no flag.
  int64_t fn_arm = 0, fn_core = 0;
  Spawn(&Idle, 0, kSpawnMayArm, 0, &fn_arm, DomNameOf(n));
  Spawn(&Idle, 0, kSpawnCore, ThisCpuIndex(), &fn_core, DomNameOf(n));
  Check(fn_arm == -1 && fn_core == -1, "k7: another domain's spawn_flags (may_arm, core) is refused");
#endif

  // k5: exit with an alarm armed: out of the queue, never fires on it.
  OrdStore64(&gArmed5, 0);
  SccTcb* te = Spawn(&Armer, 0, kSpawnMayArm, 0, &fr, OrdLoad64(&gWear));
  bool ex = te != nullptr && fr == 0 && WaitState(te, kThreadExited, 2000);
  bool unq = ex && OrdLoad64(&gArmed5) == 1 && AlarmQueued(te) == 0;
  Spin(1200);
  Check(unq && Permit(te) == 0, "k5: an exit takes its armed alarm out; no unpark reaches it after");

  // The APs' k1, K2, k6.
  uint64_t end = rdtsc() + Ms(120000);
  while (OrdLoad64(&gApDone) + 1 < gCpuCount && rdtsc() < end) Spin(10);
  bool aps = OrdLoad64(&gApDone) + 1 == gCpuCount && OrdLoad64(&gApSpawnBad) == 0;
  for (uint32_t c = 1; c < gCpuCount; ++c) aps = K1Report(c) && OrdLoad64(&gHomeBad[c]) == 0 && aps;
  if (gCpuCount > 1) {
    Check(aps, "k1, K2: 1000 arms on each AP, none early, home_core its index");
    Check(aps && OrdLoad64(&gApIdleBad) == 0, "k6: each AP idle: no expiry for 50 ms, the timer disarmed");
  } else {
    Skip1Cpu("k1, K2 on each AP");
    Skip1Cpu("k6 on each AP");
  }

  // k3-place, with every AP idle (their test threads are done).
  Spin(20);
  StT(&gK3Main, me);
  const uint64_t here = ThisCpuIndex(), kids = 2 * gCpuCount;
  int64_t fs = -1;
  k3t[0] = Spawn(&K3Spinner, 0, kSpawnCore, here, &fs, OrdLoad64(&gWear));
  bool k3ok = fs == 0;
  for (uint64_t i = 0; i < kids; ++i) {
    int64_t fk = -1;
    k3t[1 + i] = Spawn(&K3Kid, here << 1 | 1, kSpawnCore, here, &fk, OrdLoad64(&gWear));
    k3ok = fk == 0 && k3ok;
  }
  for (uint64_t i = 0; i < kids; ++i) k3t[1 + kids + i] = Spawn(&K3Kid, here << 1, kNoFlags, 0, nullptr, OrdLoad64(&gWear));
  OrdStore64(&gK3Stop, 1);
  k3ok = WaitFor(&gK3Done, 2 * kids + 1, 5000) && k3ok;
  // Every one exited. Exited is not off the run queue under E-1 (a delayed
  // node stays until eligible); k6's IdleHere waits for that.
  for (uint64_t i = 0; i < 2 * kids + 1; ++i) k3ok = k3t[i] != nullptr && WaitState(k3t[i], kThreadExited, 2000) && k3ok;
  Show("k3-place: pinned off-core, unpinned that left", OrdLoad64(&gK3PinBad) << 32 | OrdLoad64(&gK3Left));
  if (gCpuCount > 1) {
    Check(k3ok && OrdLoad64(&gK3PinBad) == 0 && OrdLoad64(&gK3Left) > 0,
          "k3-place: pinned children stay on the spawner's core with every AP idle; unpinned ones leave it");
  } else {
    // No other core to leave to: only the pinned half is a check.
    Check(k3ok && OrdLoad64(&gK3PinBad) == 0, "k3-place: pinned children stay on the spawner's core");
    Skip1Cpu("k3-place leave");
  }

  // k3-on, after k3-place: its children exited, so every AP is idle again.
  OrdStore64(&gK3PinBad, 0);
  OrdStore64(&gK3Done, 0);
  bool onok = true;
  uint64_t idle_at = 0;  // APs in their idle wait just before their child's spawn: the hand-over's IPI wakes them
  for (uint32_t c = 0; c < gCpuCount; ++c) {
    int64_t fk = -1;
    if (c != here && OrdLoad32(&gCpus[c].idle) == 1) ++idle_at;
    k3t[c] = Spawn(&K3Kid, uint64_t{c} << 1 | 1, kSpawnCore, c, &fk, OrdLoad64(&gWear));
    onok = fk == 0 && onok;
  }
  onok = WaitFor(&gK3Done, gCpuCount, 5000) && onok;
  for (uint32_t c = 0; c < gCpuCount; ++c) onok = k3t[c] != nullptr && WaitState(k3t[c], kThreadExited, 2000) && onok;
  Show("k3-on: children off their core", OrdLoad64(&gK3PinBad));
  Show("k3-on: targets idle at the spawn", idle_at);
  Check(onok && OrdLoad64(&gK3PinBad) == 0, "k3-on: spawn_on(c) for every core c: the child runs on c, home_core c");

  // k3-busy, after k3-on: the last core runs a spinner; spawn_on to it.
  if (gCpuCount > 1) {
    const uint32_t b = gCpuCount - 1;
    OrdStore64(&gK3Stop, 0);
    OrdStore64(&gK3Done, 0);
    OrdStore64(&gK3PinBad, 0);
    OrdStore64(&gK3BusyUp, 0);
    int64_t fb = -1, fk = -1;
    SccTcb* sp = Spawn(&K3BusySpinner, 0, kSpawnCore, b, &fb, OrdLoad64(&gWear));
    bool bok = sp != nullptr && fb == 0;
    bok = bok && WaitFor(&gK3BusyUp, 1, 2000) && OrdLoad32(&gCpus[b].idle) == 0;
    SccTcb* kid = bok ? Spawn(&K3Kid, uint64_t{b} << 1 | 1, kSpawnCore, b, &fk, OrdLoad64(&gWear)) : nullptr;
    bok = kid != nullptr && fk == 0 && WaitFor(&gK3Done, 1, 5000) && bok;
    OrdStore64(&gK3Stop, 1);
    // Each thread that was spawned unparks main once when it is done: wait for exactly those.
    bok = WaitFor(&gK3Done, uint64_t{sp != nullptr} + uint64_t{kid != nullptr}, 5000) && bok;
    bok = sp != nullptr && WaitState(sp, kThreadExited, 2000) && bok;
    bok = kid != nullptr && WaitState(kid, kThreadExited, 2000) && bok;
    Show("k3-busy: children off their core", OrdLoad64(&gK3PinBad));
    Check(bok && OrdLoad64(&gK3PinBad) == 0,
          "k3-busy: spawn_on onto a core running a spinner: the child runs there, home_core that core");
  } else {
    Skip1Cpu("k3-busy");
  }

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  // k5 (DOMAINS): a kill of T while its thread holds an armed alarm: the
  // reap takes it out.
  OrdStore64(&gArmed5, 0);
  SccTcb* tk = Spawn(&Armer, 1, kSpawnMayArm, 0, &fr, OrdLoad64(&gWear));
  bool armed = tk != nullptr && fr == 0;
  uint64_t end5 = rdtsc() + Ms(2000);
  while (armed && OrdLoad64(&gArmed5) == 0 && rdtsc() < end5) Spin(1);
  armed = armed && OrdLoad64(&gArmed5) == 1;
  DomResult kr = armed ? DomKill(t, t, me) : kDomRefused;
  bool reaped = armed && kr == kDomOk && WaitState(tk, kThreadKilled, 500) && AlarmQueued(tk) == 0;
  Spin(1200);
  Check(reaped && Permit(tk) == 0, "k5: a kill's reap takes the armed alarm out; no unpark reaches it after");
#endif

#if defined(KRAKEN_ALARM_TEST_CAP) && KRAKEN_ALARM_TEST_CAP
  // k1 in the cap image: every catch-up within the core's budget.
  if (OrdLoad64(&gK1Slow) != 0) DisplayString("alarm: selftest: k1 catch-up exceeded 8000 ms: host too slow for the cap\n");
  Check(OrdLoad64(&gK1Slow) == 0, "k1: every catch-up under the cap within its core's 8000 ms budget");
  Show("k1: capped returns per catch-up after a park, fewest", OrdLoad64(&gK1CapMin));
  Show("k1: capped returns per catch-up after a park, most", OrdLoad64(&gK1CapMax));
  Check(OrdLoad64(&gK1CapMax) != 0 && OrdLoad64(&gK1CapMin) >= 2,
        "k1: every catch-up after a park went through at least 2 capped returns");
#endif
  // n1: the block pointer at every switch-in.
  bool n1ok = true;
  OrdStore64(&gN1Spawner, ThisCpuIndex());
  for (uint32_t c = 0; c < gCpuCount; ++c) {
    for (uint32_t j = 0; j < 2; ++j) {
      int64_t fn = -1;
      SccTcb* t1 = Spawn(&N1Thread, uint64_t{c} << 1 | j, kSpawnCore, c, &fn, OrdLoad64(&gWear));
      n1ok = t1 != nullptr && fn == 0 && n1ok;
    }
  }
  n1ok = WaitFor(&gN1Done, 2 * gCpuCount, 5000) && n1ok;
  DisplayString("thread: alloc_blk at switch-in: checked ");
  DisplayUint64(OrdLoad64(&gN1Checked));
  DisplayString(", wrong ");
  DisplayUint64(OrdLoad64(&gN1Wrong));
  DisplayString("\n");
  Show("n1: first runs off the spawner's core", OrdLoad64(&gN1OffCore));
  Check(n1ok && OrdLoad64(&gN1Checked) == 2 * gCpuCount * (kN1Rounds + 1) && OrdLoad64(&gN1Wrong) == 0,
        "n1: %fs:72 is this CPU's AllocBlock at every switch-in");

  // k6: alone, nothing armed.
  Check(IdleHere(), "k6: idle: no expiry for 50 ms, the timer disarmed");
  Show("k6: drain us, the longest", OrdLoad64(&gK6DrainMax));

  DisplayString(gFailures == 0 ? "alarm: selftest ok\n" : "alarm: selftest FAILED\n");
  Routine<ExitFn>(kSccRtExitProcess)(gFailures);
}
