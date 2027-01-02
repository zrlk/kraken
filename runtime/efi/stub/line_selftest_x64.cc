// Kraken EFI stub, x86-64: the line self-test (line_selftest_x64.h).

#include "line_selftest_x64.h"

#include "debug.h"
#include "line_cap_selftest_x64.h"
#include "x64.h"

#if !defined(KRAKEN_LINE_SELFTEST)
#error "build with runtime/efi/build.sh LINE_SELFTEST=1..4"
#endif

// line_selftest.asm.
extern "C" uint8_t LineTestCode[], LineTestCodeEnd[];
extern "C" KRAKEN_SCC_ABI void LineTestHandler(void* env);
extern "C" KRAKEN_SCC_ABI uint64_t LineTestBusy(void* env, volatile uint32_t* icr, uint32_t value,
                                                uint32_t x2apic);
extern "C" KRAKEN_SCC_ABI uint64_t LineTestPark(const void* park_entry);

// What the handler reads (line_selftest.asm, ENV_*).
struct LineTestEnv {
  uint64_t runs;
  SccTcb* tcb;
  const void* unpark;  // slot 4's entry
  uint64_t mode;       // 0 unpark, 1 print, 2 fault
  const void* print;   // slot 2's entry
  uint64_t fault;      // an address that faults
};

extern "C" const uint64_t gIsrStackBytes;        // stub_x64.cc

static LineSlot* gTestLine = nullptr;
static uint64_t gKickTicks = 0;  // ticks until the kick; 0: none due (atomic)

void LineSelfTestSetup(uint32_t bsp_index) {
  gTestLine = LineCreate("line selftest", bsp_index); KRAKEN_LINE_PLACE_SETUP(gTestLine)
  if (gTestLine == nullptr) PANIC("line selftest: no line");
  LineAllowCode(reinterpret_cast<uint64_t>(LineTestCode),
                reinterpret_cast<uint64_t>(LineTestCodeEnd));
}

void LineSelfTestTick(volatile uint32_t* lapic) {
  uint64_t left = OrdLoad64(&gKickTicks);
  if (left != 0 && Xadd64(&gKickTicks, ~0ULL) == 1) {
    if (gTestLine->owner != ThisCpuIndex()) PANIC("line selftest: a kick off the line's CPU");
    gApic.ipi(lapic, 0, static_cast<uint32_t>(gTestLine->vector) | (1u << 14) | (1u << 18));
  }
}

static uint64_t gFailures = 0;

static void Check(bool ok, const char* what) {
  DisplayString("line selftest: ");
  DisplayString(what);
  DisplayString(ok ? ": ok\n" : ": BAD\n");
  if (!ok) ++gFailures;
}

static void Mask(const char* what, uint64_t mask) {
  DisplayString("line selftest: ");
  DisplayString(what);
  DisplayString(" changed-register mask ");
  DisplayUint64(mask);
  DisplayString("\n");
}

KRAKEN_SCC_ABI void LineSelfTestMain(SccTcb* self, const SccStartBlock*) {
  using RebindFn = KRAKEN_SCC_ABI LineClosure (*)(uint64_t, uint64_t, uint64_t, uint64_t);
  using ExitFn = KRAKEN_SCC_ABI void (*)(uint64_t);
  using ParkFn = KRAKEN_SCC_ABI void (*)();
  auto rebind = reinterpret_cast<RebindFn>(const_cast<void*>(gKabi.routine[kSccRtRebind]));
  auto park = reinterpret_cast<ParkFn>(const_cast<void*>(gKabi.routine[kSccRtPark]));
  auto exit_process =
      reinterpret_cast<ExitFn>(const_cast<void*>(gKabi.routine[kSccRtExitProcess]));
  LineSlot* s = gTestLine;
  uint64_t slot = reinterpret_cast<uint64_t>(s);
  uint64_t code = reinterpret_cast<uint64_t>(&LineTestHandler); KRAKEN_UNIT_TRAP_LINE_CODE(code)
  static LineTestEnv env1, env2;
  LineTestEnv* envs[] = {&env1, &env2};
  for (LineTestEnv* e : envs) {
    e->tcb = self;
    e->unpark = gKabi.routine[kSccRtUnpark];
    e->print = gKabi.routine[kSccRtPrint];
    e->fault = readgsqword(offsetof(Cpu, isr_stack_top)) - gIsrStackBytes - 8;
  }
  env1.mode = KRAKEN_LINE_SELFTEST == 2 ? 1 : KRAKEN_LINE_SELFTEST == 3 ? 2 : 0;
  if (KRAKEN_LINE_SELFTEST == 2) DisplayString("line selftest: the handler calls print\n");
  if (KRAKEN_LINE_SELFTEST == 3) {
    DisplayString("line selftest: the handler reads ");
    DisplayUint64(env1.fault);
    DisplayString(", under the interrupt stack\n");
  }
  if (KRAKEN_LINE_SELFTEST == 4) {
    DisplayString("line selftest: rebind with a wrong line word\n");
    rebind(slot, s->line + 1, code, reinterpret_cast<uint64_t>(&env1));
  }

  // The first bind: the old closure is {0, 0}; the handler runs once
  // before rebind returns (the self-IPI), and unparks this thread.
  LineClosure old = rebind(slot, s->line, code, reinterpret_cast<uint64_t>(&env1));
  Check(old.code == 0 && old.env == 0, "rebind 1 returns the closure {0, 0}");
  Check(env1.runs == 1 && s->runs == 1, "rebind 1 ran the handler once, before returning");
  uint64_t calls = readgsqword(offsetof(Cpu, park_calls));
  park();  // the handler's unpark left the permit set
  Check(readgsqword(offsetof(Cpu, park_calls)) == calls + 1, "park returned on the permit the bind run's unpark set");

  // The handler interrupting thread code.
  auto lapic = reinterpret_cast<volatile uint32_t*>(readgsqword(offsetof(Cpu, lapic)));
  if (s->owner != ThisCpuIndex()) PANIC("line selftest: a self-IPI off the line's CPU");
  uint64_t mask = LineTestBusy(&env1, &lapic[kLapicInterruptCommand0],
                               static_cast<uint32_t>(s->vector) | (1u << 14) | (1u << 18),
                               gX2apic ? 1u : 0u);
  Mask("thread code interrupted:", mask);
  Check(mask == 0 && env1.runs == 2,
        "a run interrupting thread code kept rbx, rbp, rcx, r8-r15, rsp and ymm7");
  park();

  // The handler unparking this thread while it is parked in scc_rt_park:
  // the timer kicks the line 200 ticks from now (the timer re-arms with a
  // count of 1, so a tick is short), by when park has halted: the check
  // needs a spurious wake, the timer's, before the handler's.
  uint64_t spurious = readgsqword(offsetof(Cpu, park_spurious));
  OrdStore64(&gKickTicks, 200);
  mask = LineTestPark(gKabi.routine[kSccRtPark]);
  Mask("parked:", mask);
  Check(mask == 0 && env1.runs == 3 && readgsqword(offsetof(Cpu, park_spurious)) > spurious,
        "the handler unparked the parked thread; rbx, rbp, r12-r15, rsp and ymm7 kept");

  // The second bind returns the first closure, and runs the new one once.
  old = rebind(slot, s->line, code, reinterpret_cast<uint64_t>(&env2));
  Check(old.code == code && old.env == reinterpret_cast<uint64_t>(&env1),
        "rebind 2 returns the closure rebind 1 bound");
  Check(env2.runs == 1 && env1.runs == 3, "rebind 2 ran the new closure once");
  park(); KRAKEN_LINE_PLACE_RUN(s, &env2) KRAKEN_LINE_CAP_RUN()

  DisplayString("line selftest: done, failures ");
  DisplayUint64(gFailures);
  DisplayString("\n");
  exit_process(gFailures);
}

#if defined(KRAKEN_LINE_PLACE_TEST) && KRAKEN_LINE_PLACE_TEST
// LINE_PLACE_TEST, at the file's end (line_selftest_x64.h). Test-only: the
// test's own words between the two threads go through OrdLoad64/OrdStore64;
// the checks read a line's words after the rebinds that wrote them returned
// on the reading CPU, or after the other thread's done store.
#include "ord_x64.h"     // OrdLoad64, IrqSaveCli, IrqRestore
#include "smp_ord_x64.h"  // OrdStore64
#include "thread_x64.h"  // TestThreadOn

extern "C" KRAKEN_SCC_ABI void LinePlaceHandler(void* env);  // line_selftest.asm
extern Cpu gCpus[kMaxCpus];  // stub_x64.cc

namespace {
// What LinePlaceHandler writes (line_selftest.asm).
struct PlaceEnv {
  uint64_t runs;       // its runs
  uint64_t cpu;        // the CPU of the last run
  uint64_t off_owner;  // runs on a CPU other than the slot's owner
  LineSlot* slot;
};
constexpr uint64_t kRaceRounds = 256;
// [0]: the BSP's, [1]: CPU 1's. Env 0 of each is the phase (1)/(2) bind;
// 1..kRaceRounds the race's.
PlaceEnv gPlaceEnv[2][kRaceRounds + 1];
// The env each race rebind returned, per binder.
uint64_t gReturned[2][kRaceRounds];
LineSlot* gPlaceSlot = nullptr;
uint64_t gPlaceOldEnv = 0;  // the closure the self-test left bound
uint64_t gPhase = 0;        // CPU 1's progress: 1 bound, 2 raced, 3 busy run done
uint64_t gRaceGo = 0;
uint64_t gPlaceFailures = 0;
LineTestEnv gBusyEnv;

void PlaceCheck(bool ok, const char* what) {
  DisplayString("line place: ");
  DisplayString(what);
  DisplayString(ok ? ": ok\n" : ": BAD\n");
  if (!ok) ++gPlaceFailures;
}

uint64_t Code() { return reinterpret_cast<uint64_t>(&LinePlaceHandler); }

LineClosure Bind(PlaceEnv* e, uint64_t code) {
  return SccRtRebind(reinterpret_cast<uint64_t>(gPlaceSlot), gPlaceSlot->line, code,
                     reinterpret_cast<uint64_t>(e));
}

void Race(uint32_t who) {
  for (uint64_t i = 1; i <= kRaceRounds; ++i) gReturned[who][i - 1] = Bind(&gPlaceEnv[who][i], Code()).env;
}

void WaitPhase(uint64_t p) {
  while (OrdLoad64(&gPhase) < p) __asm__ volatile("pause");
}

// CPU 1's side (a test thread there: TestThreadEntry masks interrupts;
// rebind and CpuCall want them enabled).
void PlaceAp() {
  IrqRestore(IrqSaveCli() | kRflagsIf);
  LineClosure old = Bind(&gPlaceEnv[1][0], Code());
  PlaceCheck(old.code == reinterpret_cast<uint64_t>(&LineTestHandler) && old.env == gPlaceOldEnv,
             "(1) CPU 1's rebind returns the closure the BSP bound");
  PlaceCheck(gPlaceSlot->owner == 1 && gPlaceEnv[1][0].runs == 1 && gPlaceEnv[1][0].cpu == 1,
             "(1) the line moved to CPU 1, and the new closure ran there once");
  OrdStore64(&gPhase, 1);
  while (OrdLoad64(&gRaceGo) == 0) __asm__ volatile("pause");
  Race(1);
  OrdStore64(&gPhase, 2);
  while (OrdLoad64(&gRaceGo) != 2) __asm__ volatile("pause");
  // (4) CPU 1's save area: the busy run of the self-test, on CPU 1.
  gBusyEnv = LineTestEnv{};
  gBusyEnv.tcb = reinterpret_cast<SccTcb*>(readgsqword(offsetof(Cpu, current)));
  gBusyEnv.unpark = gKabi.routine[kSccRtUnpark];
  gBusyEnv.print = gKabi.routine[kSccRtPrint];
  (void)SccRtRebind(reinterpret_cast<uint64_t>(gPlaceSlot), gPlaceSlot->line,
                    reinterpret_cast<uint64_t>(&LineTestHandler), reinterpret_cast<uint64_t>(&gBusyEnv));
  volatile uint32_t* const lapic = gCpus[ThisCpuIndex()].lapic;  // this CPU's record's field, typed
  if (gPlaceSlot->owner != ThisCpuIndex()) PANIC("line selftest: a self-IPI off the line's CPU");
  const uint64_t mask = LineTestBusy(&gBusyEnv, &lapic[kLapicInterruptCommand0],
                                     static_cast<uint32_t>(gPlaceSlot->vector) | (1u << 14) | (1u << 18),
                                     gX2apic ? 1u : 0u);
  PlaceCheck(gPlaceSlot->owner == 1 && mask == 0 && gBusyEnv.runs == 2,
             "(4) on CPU 1, a run interrupting thread code kept rbx, rbp, rcx, r8-r15, rsp and ymm7");
  OrdStore64(&gPhase, 3);
}
}  // namespace

void LinePlaceSetup(LineSlot* s) { LineSetNoDevice(s); }

void LinePlaceRun(LineSlot* s, const void* old_env) {
  gPlaceSlot = s;
  gPlaceOldEnv = reinterpret_cast<uint64_t>(old_env);
  for (auto& side : gPlaceEnv) {
    for (PlaceEnv& e : side) e = PlaceEnv{0, ~0ull, 0, s};
  }
  TestThreadOn(1, &PlaceAp);
  WaitPhase(1);
  // (2) The BSP binds again: the line moves back.
  LineClosure old = Bind(&gPlaceEnv[0][0], Code());
  PlaceCheck(old.code == Code() && old.env == reinterpret_cast<uint64_t>(&gPlaceEnv[1][0]),
             "(2) the BSP's rebind returns CPU 1's closure");
  PlaceCheck(s->owner == 0 && gPlaceEnv[0][0].runs == 1 && gPlaceEnv[0][0].cpu == 0,
             "(2) the line moved back to the BSP, and the new closure ran there once");
  // (3) The race.
  OrdStore64(&gRaceGo, 1);
  Race(0);
  WaitPhase(2);
  // Every env bound (the race's 2 * kRaceRounds and the BSP's phase (2) env)
  // is returned by exactly one rebind or is the closure left bound.
  uint64_t lo, hi;
  Load16(reinterpret_cast<uint64_t>(s->closure), &lo, &hi);
  uint64_t bad_count = 0, runs_bad = 0, off_owner = 0;
  auto seen = [&](uint64_t env) {
    uint64_t n = 0;
    for (const auto& side : gReturned) {
      for (uint64_t r : side) n += r == env;
    }
    return n + (hi == env);
  };
  if (seen(reinterpret_cast<uint64_t>(&gPlaceEnv[0][0])) != 1) ++bad_count;
  for (uint32_t who = 0; who < 2; ++who) {
    for (uint64_t i = 1; i <= kRaceRounds; ++i) {
      const PlaceEnv& e = gPlaceEnv[who][i];
      if (seen(reinterpret_cast<uint64_t>(&e)) != 1) ++bad_count;
      if (e.runs != 1) ++runs_bad;
      off_owner += e.off_owner;
    }
  }
  PlaceCheck(lo == Code() && bad_count == 0,
             "(3) race: every closure bound came back from exactly one rebind or is the last one");
  PlaceCheck(runs_bad == 0, "(3) race: each closure ran exactly once (its rebind's wake)");
  PlaceCheck(off_owner == 0, "(3) race: no closure ran on a CPU other than the line's owner");
  DisplayString("line place: race: ");
  DisplayUint64(2 * kRaceRounds);
  DisplayString(" rebinds, closures miscounted ");
  DisplayUint64(bad_count);
  DisplayString(", run counts wrong ");
  DisplayUint64(runs_bad);
  DisplayString(", runs off the owner ");
  DisplayUint64(off_owner);
  DisplayString("\n");
  OrdStore64(&gRaceGo, 2);
  WaitPhase(3);
  DisplayString("line place: done, failures ");
  DisplayUint64(gPlaceFailures);
  DisplayString("\n");
  gFailures += gPlaceFailures;
}
#endif
