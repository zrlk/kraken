/*
 * Kraken EFI stub, x86-64: the timer self-tests (TIMER_SELFTEST=1..3,
 * build.sh), in place of the raw unit (which is loaded all the same);
 * see thread_x64.h, "deadline queue". For qemu_smoke.py --timer-test N.
 *
 * 1: the per-CPU deadline queue that replaced the single slice deadline
 * (thread_x64.h), and the runtime-only SccKabiLeaf24 (runtime_x64.h). The
 * main thread runs alone (no slice), with interrupts on; every entry's fire
 * runs in the timer interrupt and records when it ran and in which order.
 * 2: the timer line (TIMER_LINE_US, line_x64.h), bound to a kernel handler.
 * 3: bounded parks (PARK_BOUND_US, thread_x64.h), with spawned sleepers
 * nobody unparks and an unpark from the timer interrupt at the bound.
 * TIMER_TEST_SLACK=S (2 to 100) widens its two upper bounds on time to S
 * bounds, for hosts whose stalls stretch a park's measured length (QEMU
 * under TCG on a loaded host); 0 keeps the tight bounds. The lower bounds
 * ("none early"), the counts and the block count are the same either way.
 * PARK_TEST_NEG names a negative control that must fail at any host load:
 * w_doubled (the test's bound twice the runtime's, so every park reads
 * early) or block_with_permit (park blocks although its permit is set; only
 * the left re-park's block count sees it, thread_x64.h).
 */
#include "timer_selftest_x64.h"

#include "debug.h"
#include "line_x64.h"    // TimerLine, SccRtRebind, LineAllowCode
#include "thread_x64.h"  // TimerInsert, TimerRemove, TimerQueued, ThreadBoundReturns
#include "x64.h"
#if KRAKEN_TIMER_SELFTEST == 4
KRAKEN_SCC_ABI void TlSelfTest(SccTcb* me);  // timer_lib_selftest_x64.cc
#endif

#if !defined(KRAKEN_TIMER_SELFTEST)
#error "build with runtime/efi/build.sh TIMER_SELFTEST=1"
#endif

extern uint64_t gTicksPerSecond;  // stub_x64.cc (CalibrateTicks)
#if KRAKEN_TIMER_SELFTEST == 3
#include "stack_x64.h"  // StackTrimmerTcb, gTrimBoundReturns, gTestBoundReturns (KRAKEN_BOUND_RETURN_COUNT)
extern "C" uint32_t gCpuCount;  // stub_x64.cc: the CPUs started
extern Cpu gCpus[kMaxCpus];     // stub_x64.cc
#endif

// runtime_x64.cc: unpark's lock-free push, handler-safe.
extern "C" KRAKEN_SCC_ABI void ThreadUnparkTcb(SccTcb* t);

namespace {

using ExitFn = KRAKEN_SCC_ABI void (*)(uint64_t);
using ParkFn = KRAKEN_SCC_ABI void (*)();
using ReserveFn = KRAKEN_SCC_ABI uint64_t (*)();
using AllocTcbFn = KRAKEN_SCC_ABI uint64_t (*)(uint64_t, uint64_t);
using InitFn = KRAKEN_SCC_ABI uint64_t (*)(uint64_t);
using SpawnFn = KRAKEN_SCC_ABI int64_t (*)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                           uint64_t);

template <typename Fn>
Fn Routine(uint64_t n) {
  return reinterpret_cast<Fn>(const_cast<void*>(gKabi.routine[n]));
}

constexpr uint64_t kMany = 1000;
TimerEntry gEntries[kMany];
volatile uint64_t gFireTsc[kMany];  // when entry i fired (0: not yet)
volatile uint64_t gOrder[kMany];    // the entries' indices, in the order they fired
volatile uint64_t gFired = 0;
volatile uint64_t gLeafValue = 0;   // SccKabiLeaf24's value in the interrupt

uint64_t gFailures = 0;
void Check(bool ok, const char* what) {
  DisplayString("timer: selftest: ");
  DisplayString(what);
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
  if (!ok) ++gFailures;
}

uint64_t Ms(uint64_t ms) { return gTicksPerSecond / 1000 * ms; }
uint64_t Us(uint64_t us) { return gTicksPerSecond / 1000000 * us; }

void Show(const char* what, uint64_t v) {
  DisplayString("timer: selftest: ");
  DisplayString(what);
  DisplayString(" ");
  DisplayUint64(v);
  DisplayString("\n");
}

bool TimerIdle() { return TimerQueued() == 0 && readgsqword(offsetof(Cpu, timer_armed)) == 0; }

void Finish() {
  DisplayString(gFailures == 0 ? "timer: selftest ok\n" : "timer: selftest FAILED\n");
  Routine<ExitFn>(kSccRtExitProcess)(gFailures);
}

// In the timer interrupt (ThreadTimerExpire), interrupts masked.
void Fire(TimerEntry* e) {
  gFireTsc[e->arg] = rdtsc();
  gOrder[gFired] = e->arg;
  gFired = gFired + 1;
}

void FireLeaf(TimerEntry* e) {
  gLeafValue = SccKabiLeaf24();
  Fire(e);
}

void Reset(uint64_t n) {
  for (uint64_t i = 0; i < n; ++i) {
    gEntries[i] = TimerEntry{};
    gEntries[i].fire = &Fire;
    gEntries[i].arg = i;
    gFireTsc[i] = 0;
  }
  gFired = 0;
}

// Spins (interrupts on) until n entries have fired or ms have passed.
bool WaitFired(uint64_t n, uint64_t ms) {
  uint64_t end = rdtsc() + Ms(ms);
  while (gFired < n) {
    if (rdtsc() > end) return false;
    __asm__ volatile("pause" ::: "memory");
  }
  return true;
}

void Spin(uint64_t ms) {
  uint64_t end = rdtsc() + Ms(ms);
  while (rdtsc() < end) __asm__ volatile("pause" ::: "memory");
}

#if KRAKEN_TIMER_SELFTEST == 1
void QueueTest() {
  uint64_t fired0 = readgsqword(offsetof(Cpu, dl_fired));

  // 0. Alone: no slice, nothing queued, the timer disarmed (tickless).
  Check(TimerQueued() == 0 && readgsqword(offsetof(Cpu, timer_armed)) == 0,
        "alone at the start: nothing queued, the timer disarmed");

  // 1. A deadline already past fires at once.
  Reset(1);
  uint64_t t = rdtsc();
  TimerInsert(&gEntries[0], t - 1);
  Check(WaitFired(1, 100) && gFireTsc[0] >= t && TimerQueued() == 0,
        "a deadline in the past fires at once");

  // 2. Three entries out of order fire in deadline order, none early.
  Reset(3);
  t = rdtsc();
  uint64_t d[3] = {t + Ms(3), t + Ms(1), t + Ms(2)};
  for (uint64_t i = 0; i < 3; ++i) TimerInsert(&gEntries[i], d[i]);
  bool ok = WaitFired(3, 200) && gOrder[0] == 1 && gOrder[1] == 2 && gOrder[2] == 0;
  for (uint64_t i = 0; i < 3; ++i) ok = ok && gFireTsc[i] >= d[i];
  Check(ok, "three entries fire in deadline order, none before its deadline");

  // 3. Equal deadlines fire in insertion order.
  Reset(3);
  t = rdtsc() + Ms(2);
  for (uint64_t i = 0; i < 3; ++i) TimerInsert(&gEntries[i], t);
  Check(WaitFired(3, 200) && gOrder[0] == 0 && gOrder[1] == 1 && gOrder[2] == 2,
        "equal deadlines fire in insertion order");

  // 4. A removed entry never fires; re-inserting moves an entry.
  Reset(2);
  t = rdtsc();
  TimerInsert(&gEntries[0], t + Ms(5));
  TimerRemove(&gEntries[0]);
  TimerInsert(&gEntries[1], t + Ms(1));
  TimerInsert(&gEntries[1], t + Ms(8));
  ok = WaitFired(1, 200);
  Spin(20);
  Check(ok && gFired == 1 && gOrder[0] == 1 && gFireTsc[0] == 0 && gFireTsc[1] >= t + Ms(8) &&
            TimerQueued() == 0,
        "a removed entry does not fire; a re-inserted one fires once, at its new deadline");

  // 5. 1000 entries at scattered deadlines all fire, in deadline order. The
  // inserts walk the sorted list (O(n^2) in all), which under QEMU TCG takes
  // tens of milliseconds: the base of 500 ms keeps every deadline after the
  // last insert, so no entry can fire while an earlier one is still to be
  // inserted. The check fails if the inserts outlast the base.
  Reset(kMany);
  t = rdtsc();
  uint64_t x = 0x9e3779b97f4a7c15ULL;
  for (uint64_t i = 0; i < kMany; ++i) {
    x = x * 6364136223846793005ULL + 1442695040888963407ULL;
    TimerInsert(&gEntries[i], t + Ms(500) + (x >> 33) % Ms(30));
  }
  uint64_t inserted = rdtsc();
  DisplayString("timer: selftest: 1000 inserts took ms ");
  DisplayUint64((inserted - t) / Ms(1));
  DisplayString("\n");
  ok = inserted < t + Ms(500) && gFired == 0 && WaitFired(kMany, 5000);
  for (uint64_t k = 0; ok && k < kMany; ++k) {
    uint64_t i = gOrder[k];
    ok = gFireTsc[i] >= gEntries[i].deadline &&
         (k == 0 || gEntries[gOrder[k - 1]].deadline <= gEntries[i].deadline);
  }
  Check(ok && TimerQueued() == 0, "1000 entries fire, each once, in deadline order, none early");

  // 6. A far deadline: under the LAPIC one-shot its count clamps at 2^32 - 1
  // and the timer may fire before it; such a fire only re-arms. It fires once,
  // not before its deadline. Under QEMU TCG the LAPIC count runs slow against
  // the TSC (a fire 1.2 s late is common, more under load), so the wait is
  // long: lateness is a platform property here, earliness is the bug.
  Reset(1);
  t = rdtsc();
  TimerInsert(&gEntries[0], t + Ms(6000));
  ok = WaitFired(1, 30000);
  DisplayString("timer: selftest: far entry fired after ms ");
  DisplayUint64((gFireTsc[0] - t) / Ms(1));
  DisplayString("\n");
  Check(ok && gFired == 1 && gFireTsc[0] >= t + Ms(6000), "a far deadline (6 s) fires once, not early");

  // 7. SccKabiLeaf24: non-decreasing in a thread, and callable in the timer
  // interrupt (handler-safe: no guard, no store, no stack switch).
  Reset(1);
  gEntries[0].fire = &FireLeaf;
  uint64_t a = SccKabiLeaf24();
  TimerInsert(&gEntries[0], rdtsc() + Ms(1));
  ok = WaitFired(1, 100);
  uint64_t b = SccKabiLeaf24();
  Check(ok && a != 0 && a <= gLeafValue && gLeafValue <= b, "SccKabiLeaf24 non-decreasing, and runs in the timer interrupt");

  // 8. Tickless again: nothing queued, the timer disarmed; the expirations counted.
  uint64_t fired = readgsqword(offsetof(Cpu, dl_fired)) - fired0;
  DisplayString("timer: selftest: expirations ");
  DisplayUint64(fired);
  DisplayString("\n");
  Check(TimerQueued() == 0 && readgsqword(offsetof(Cpu, timer_armed)) == 0 && fired == 1 + 3 + 3 + 1 + kMany + 1 + 1,
        "alone at the end: nothing queued, the timer disarmed, every expiration counted");
}
#endif

#if KRAKEN_TIMER_SELFTEST == 2
// The handler's env: its runs (LineEntry calls it with rdi = env).
volatile uint64_t gLineRuns = 0;
KRAKEN_SCC_ABI void TimerLineHandler(volatile uint64_t* runs) { *runs = *runs + 1; }

void LineTest() {
  LineSlot* line = TimerLine(ThisCpuIndex());
  Check(line != nullptr && TimerIdle(), "the timer line made; unbound, nothing queued, the timer disarmed");
  if (line == nullptr) return;
  auto code = reinterpret_cast<uint64_t>(&TimerLineHandler);
  auto env = reinterpret_cast<uint64_t>(&gLineRuns);
  auto slot = reinterpret_cast<uint64_t>(line);
  LineAllowCode(code, code + 1);
  auto bind = [&](uint64_t c) { SccRtRebind(slot, line->line, c, c != 0 ? env : 0); };

  // 1. Bound for 200 ms: the bind's wake runs it once, then each period.
  uint64_t t0 = rdtsc();
  bind(code);
  Spin(200);
  bind(0);
  uint64_t periods = (rdtsc() - t0) / Us(kTimerLineUs);
  uint64_t runs = gLineRuns;
  Show("periods while bound", periods);
  Show("runs while bound", runs);
  Check(runs >= 1 + periods / 2 && runs <= periods + 2,
        "bound, the handler runs about once a period, never more often");

  // 2. Unbound: no entry, the timer disarmed, and no run for 50 ms.
  bool idle = TimerIdle();
  Spin(50);
  Check(idle && gLineRuns == runs && line->runs == runs,
        "unbound: nothing queued, the timer disarmed, no run for 50 ms");

  // 3. A second bind keeps the one entry; unbinding takes it out.
  bind(code);
  bind(code);
  uint64_t queued = TimerQueued();
  bind(0);
  Check(queued == 1 && TimerIdle(), "bound twice: one entry; unbound: none");

  // 4. Bound and unbound with interrupts masked, the period passing in
  // between: the bind's wake and the timer's interrupt are pending at the
  // unbind, and neither runs the handler.
  Spin(5);
  runs = gLineRuns;
  __asm__ volatile("cli" ::: "memory");
  bind(code);
  Spin(3 * kTimerLineUs / 1000 + 1);
  bind(0);
  __asm__ volatile("sti" ::: "memory");
  Spin(10);
  Check(gLineRuns == runs && TimerIdle(), "a wake and an expiry pending at the unbind run nothing");
}
#endif

#if KRAKEN_TIMER_SELFTEST == 3
constexpr uint64_t kSleepers = 1000, kSleeps = 3, kRaces = 200;
#if defined(KRAKEN_TIMER_TEST_SLACK) && KRAKEN_TIMER_TEST_SLACK
// The upper bounds in bounds: S of them, and the check's text names S.
constexpr uint64_t kSlack = KRAKEN_TIMER_TEST_SLACK;
#define KRAKEN_SHORTEST_BOUND_TEXT KRAKEN_STR(KRAKEN_TIMER_TEST_SLACK)
#else
constexpr uint64_t kSlack = 0;
#define KRAKEN_SHORTEST_BOUND_TEXT "1.25"
#endif
#if defined(KRAKEN_PARK_TEST_NEG_W_DOUBLED) && KRAKEN_PARK_TEST_NEG_W_DOUBLED
constexpr uint64_t kTestBoundTimes = 2;  // the negative control: the test's bound twice the runtime's
#else
constexpr uint64_t kTestBoundTimes = 1;
#endif
volatile uint64_t gSleeps = 0, gSleepersDone = 0, gShortest = ~0ULL;

/* Bound returns (KRAKEN_BOUND_RETURN_COUNT): the test's threads' on every
   CPU (the sleepers run on all of them), and rule L's trimmer's, which parks
   with the same bound. */
uint64_t TestReturns() { return OrdLoad64(&gTestBoundReturns); }
uint64_t TrimReturns() { return OrdLoad64(&gTrimBoundReturns); }

// Every CPU's count is the two together: two equal readings 1 ms apart
// (each return adds to the two counters before the CPU's).
bool ReturnsAddUp() {
  uint64_t last[3] = {~0ULL, ~0ULL, ~0ULL};
  for (uint64_t round = 0; round < 100; ++round) {
    uint64_t now[3] = {TestReturns(), TrimReturns(), 0};
    for (uint32_t i = 0; i < gCpuCount; ++i) now[2] += OrdLoad64(&gCpus[i].bound_returns);
    if (now[0] == last[0] && now[1] == last[1] && now[2] == last[2]) return now[2] == now[0] + now[1];
    for (int k = 0; k < 3; ++k) last[k] = now[k];
    for (uint64_t t = rdtsc(); rdtsc() - t < Ms(1);) __asm__ volatile("pause" ::: "memory");
  }
  return false;
}

// Nothing queued on this CPU, but for the trimmer's bound when it heads
// this CPU's bound list (its home is the boot CPU): that list's one entry.
// The trimmer wakes at its bound too (and is then queued, with a slice
// entry for it), so this is looked for each 1 ms, for up to 100 ms.
bool TimerIdleButTrimmer() {
  const uint64_t trimmer = reinterpret_cast<uint64_t>(StackTrimmerTcb());
  for (uint64_t k = 0; k < 100; ++k) {
    const uint64_t f = IrqSaveCli();
    const bool trim = trimmer != 0 && readgsqword(offsetof(Cpu, bound_head)) == trimmer;
    const uint64_t n = TimerQueued(), armed = readgsqword(offsetof(Cpu, timer_armed));
    IrqRestore(f);
    if (trim ? n == 1 : n == 0 && armed == 0) return true;
    for (uint64_t t = rdtsc(); rdtsc() - t < Ms(1);) __asm__ volatile("pause" ::: "memory");
  }
  return false;
}

// Parks once; its length in ticks.
uint64_t TimedPark() {
  uint64_t t = rdtsc();
  Routine<ParkFn>(kSccRtPark)();
  return rdtsc() - t;
}

void NoteSleep(uint64_t ticks) {
  Xadd64(const_cast<uint64_t*>(&gSleeps), 1);
  uint64_t old = OrdLoad64(const_cast<uint64_t*>(&gShortest));
  while (ticks < old) {  // lower gShortest to ticks unless another sleeper lowered it further
    uint64_t seen = Cas64(const_cast<uint64_t*>(&gShortest), old, ticks);
    if (seen == old) break; old = seen; }
}

// A sleeper: parks kSleeps times (nobody unparks it), then exits.
[[noreturn]] KRAKEN_SCC_ABI void Sleeper(uint64_t) {
  for (uint64_t i = 0; i < kSleeps; ++i) NoteSleep(TimedPark());
  Xadd64(const_cast<uint64_t*>(&gSleepersDone), 1);
  Routine<KRAKEN_SCC_ABI void (*)()>(kSccRtExitThread)();
  __builtin_unreachable();
}

// The race's unpark, in the timer interrupt (a handler's unpark).
SccTcb* gMain = nullptr;
volatile uint64_t gRaceUnparks = 0;
void RaceFire(TimerEntry*) {
  ThreadUnparkTcb(gMain);
  gRaceUnparks = gRaceUnparks + 1;
}

bool SpawnSleepers() {
  // A TCB object as scc's spawn of a function taking one scalar word lays
  // it out (thread_selftest_x64.cc): pinned, kind 3, no trace word.
  constexpr uint64_t kHeader = 3 | (kSccTcbFieldBytes / 8 + 1) << 8;
  bool ok = true;
  for (uint64_t i = 0; ok && i < kSleepers; ++i) {
    ok = Routine<ReserveFn>(kSccRtThreadReserve)() == i + 1;
    uint64_t tcb = Routine<AllocTcbFn>(kSccRtAllocTcb)(kHeader, 1);
    uint64_t top = Routine<InitFn>(kSccRtThreadInit)(tcb);
    ok = ok && Routine<SpawnFn>(kSccRtSpawn)(tcb, top, reinterpret_cast<uint64_t>(&Sleeper), i, 0, 0) > 0;
  }
  return ok;
}

void BoundTest(SccTcb* me) {
  const uint64_t w = Us(KRAKEN_PARK_BOUND_US) * kTestBoundTimes;
  gMain = me;
  gTimerTestMain = me;  // thread_x64.h: park counts this thread's blocks

  // 1. Alone, nobody unparks: each park returns at its bound, not before.
  uint64_t r0 = TestReturns(), t0 = TrimReturns();
  bool ok = true;
  uint64_t shortest = ~0ULL, longest = 0;
  for (uint64_t i = 0; i < 3; ++i) {
    const uint64_t took = TimedPark();
    ok = took >= w && ok;
    if (took < shortest) shortest = took;
    if (took > longest) longest = took;
  }
  Check(ok && TestReturns() - r0 == 3 && TimerIdleButTrimmer(),
        "alone: three parks return at their bound, none early; nothing queued after");
  // Not late either: a one-shot that fires in proportion late (the LAPIC
  // one-shot's count calibrated too high, stub_x64.cc TimerSetup) makes
  // every park late, so even the shortest of the three is past 1.25 bounds;
  // one late park alone (an interrupt held off once) is not this.
  Show("alone: the shortest park, in percent of the bound", shortest * 100 / w);
  Show("alone: the longest park, in percent of the bound", longest * 100 / w);
  Check(shortest <= (kSlack != 0 ? kSlack * w : w + w / 4),
        "alone: the shortest park returns within " KRAKEN_SHORTEST_BOUND_TEXT " bounds (else: the timer's calibration)");

  // 2. kSleepers spawned threads park kSleeps times each; main parks until
  // they are done. Every return is a bound's, none early.
  r0 = TestReturns();
  bool spawned = SpawnSleepers();
  uint64_t main_parks = 0;
  while (OrdLoad64(const_cast<uint64_t*>(&gSleepersDone)) < kSleepers) {
    TimedPark();
    ++main_parks;
  }
  uint64_t returns = TestReturns() - r0;
  Show("sleeper parks", gSleeps);
  Show("main parks", main_parks);
  Show("bound returns", returns);
  Check(spawned && gSleeps == kSleepers * kSleeps && gShortest >= w &&
            returns == kSleeps * kSleepers + main_parks,
        "1000 sleepers: every park returns at its bound, none early, each counted");

  // 3. The race: an unpark from the timer interrupt timed
  // around main's bound, from W/2 to 3W/2 after the park (a one-shot may
  // fire late, and both may expire in one interrupt, so the spread is
  // wide enough for each side to win some rounds). Each permit is taken
  // once: by the park it ends, or, when the bound won, by the next park,
  // at once: that park does not block (main's block count, a count that
  // host load cannot move) and returns well inside the bound (a time bound,
  // the slack's under TIMER_TEST_SLACK). A permit lost on the way would end
  // that park at its bound with none, a bound return beyond `left`. Both
  // outcomes must occur.
  TimerEntry race{};
  race.fire = &RaceFire;
  uint64_t left = 0, taken = 0, left_blocks = 0;
  ok = true;
  r0 = TestReturns();
  for (uint64_t i = 0; i < kRaces; ++i) {
    TimerInsert(&race, rdtsc() + w / 2 + w / 20 * (i % 21));
    TimedPark();
    while (gRaceUnparks < i + 1) __asm__ volatile("pause" ::: "memory");
    if (OrdLoad64(&me->permit) != 0) {
      ++left;
      const uint64_t b0 = OrdLoad64(&gTimerTestMainBlocks);
      ok = TimedPark() < (kSlack != 0 ? kSlack * w : w / 2) && ok;
      left_blocks += OrdLoad64(&gTimerTestMainBlocks) - b0;
    } else {
      ++taken;
    }
  }
  Show("race: permits taken by the park they ended", taken);
  Show("race: permits left for the next park", left);
  const uint64_t race_returns = TestReturns() - r0, race_permit = me->permit;
  const bool race_idle = TimerIdleButTrimmer();
  const bool race_ok = ok && left_blocks == 0 && left + taken == kRaces && left != 0 && taken != 0 &&
                       race_returns == left && race_permit == 0 && race_idle;
  if (!race_ok) {
    // Which part failed (the verdict below is one line for all of them).
    Show("race: FAILED part: left parks fast (1 = ok)", ok ? 1 : 0);
    Show("race: FAILED part: left parks that blocked (want 0)", left_blocks);
    Show("race: FAILED part: bound returns (want = left)", race_returns);
    Show("race: FAILED part: permit at the end (want 0)", race_permit);
    Show("race: FAILED part: timer idle but the trimmer (1 = ok)", race_idle ? 1 : 0);
  }
  Check(race_ok,
        "unpark at the bound: both sides win; each permit taken once, a bound's return only when it was left");

  // 4. Rule L's trimmer parks with the same bound: every CPU's count is the
  // test's threads' and the trimmer's.
  Show("trimmer's bound returns", TrimReturns() - t0);
  Check(ReturnsAddUp(), "every CPU's bound returns: the test's threads' and rule L's trimmer's");
}
#endif

}  // namespace

#if KRAKEN_TIMER_SELFTEST == 3
SccTcb* gTimerTestMain = nullptr;    // thread_x64.h, KRAKEN_TIMER_TEST_BLOCK
uint64_t gTimerTestMainBlocks = 0;
#endif

KRAKEN_SCC_ABI void TimerSelfTestMain([[maybe_unused]] SccTcb* me, const SccStartBlock*) {
#if KRAKEN_TIMER_SELFTEST == 1
  QueueTest();
#elif KRAKEN_TIMER_SELFTEST == 2
  LineTest();
#elif KRAKEN_TIMER_SELFTEST == 3
  BoundTest(me);
#elif KRAKEN_TIMER_SELFTEST == 4
  TlSelfTest(me);  // exits
#endif
  Finish();
}
