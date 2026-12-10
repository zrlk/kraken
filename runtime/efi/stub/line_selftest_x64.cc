// Kraken EFI stub, x86-64: the line self-test (line_selftest_x64.h).

#include "line_selftest_x64.h"

#include "debug.h"
#include "x64.h"

#if !defined(KRAKEN_LINE_SELFTEST)
#error "build with runtime/efi/build.sh LINE_SELFTEST=1..5"
#endif

// line_selftest.asm.
extern "C" uint8_t LineTestCode[], LineTestCodeEnd[];
extern "C" KRAKEN_SCC_ABI void LineTestHandler(void* env);
extern "C" KRAKEN_SCC_ABI uint64_t LineTestBusy(void* env, volatile uint32_t* icr, uint32_t value);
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

extern uint64_t gParkCalls, gParkSpuriousWakes;  // runtime_x64.cc
extern "C" const uint64_t gIsrStackBytes;        // stub_x64.cc

static LineSlot* gTestLine = nullptr;
static uint64_t gKickTicks = 0;  // ticks until the kick; 0: none due (atomic)

void LineSelfTestSetup(uint32_t bsp_apic_id) {
  gTestLine = LineCreate("line selftest", bsp_apic_id);
  if (gTestLine == nullptr) PANIC("line selftest: no line");
  LineAllowCode(reinterpret_cast<uint64_t>(LineTestCode),
                reinterpret_cast<uint64_t>(LineTestCodeEnd));
}

void LineSelfTestTick(volatile uint32_t* lapic) {
  uint64_t left = __atomic_load_n(&gKickTicks, __ATOMIC_RELAXED);
  if (left != 0 && __atomic_sub_fetch(&gKickTicks, 1, __ATOMIC_RELAXED) == 0) {
    lapic[kLapicInterruptCommand0] =
        static_cast<uint32_t>(gTestLine->vector) | (1u << 14) | (1u << 18);
  }
}

static uint64_t gFailures = 0;

// IST 1's high-water mark, for LINE_SELFTEST=1: Paint fills all of IST 1
// with a pattern, with interrupts masked, from thread context (nothing is
// on IST 1 then: NMI, #DF and #MC have their own stacks); HighWater says how
// many bytes below its top the deepest interrupt since then wrote.
constexpr uint64_t kIstPaint = 0x1575a1575a1575a1ull;

static void PaintIst() {
  uint64_t top = readgsqword(offsetof(Cpu, isr_stack_top));
  uint64_t rflags;
  __asm__ volatile("pushfq; popq %0; cli" : "=r"(rflags)::"memory");
  for (uint64_t a = top - gIsrStackBytes; a < top; a += 8) {
    *reinterpret_cast<volatile uint64_t*>(a) = kIstPaint;
  }
  if (rflags & 0x200) __asm__ volatile("sti" ::: "memory");
}

static uint64_t HighWater() {
  uint64_t top = readgsqword(offsetof(Cpu, isr_stack_top));
  uint64_t a = top - gIsrStackBytes;
  while (a < top && *reinterpret_cast<volatile uint64_t*>(a) == kIstPaint) a += 8;
  return top - a;
}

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
  uint64_t code = reinterpret_cast<uint64_t>(&LineTestHandler);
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
  if (KRAKEN_LINE_SELFTEST == 5) {
    DisplayString("line selftest: rebind with the interrupt stack one byte short\n");
    rebind(slot, s->line, code, reinterpret_cast<uint64_t>(&env1));
  }
  if (KRAKEN_LINE_SELFTEST == 1) PaintIst();

  // The first bind: the old closure is {0, 0}; the handler runs once
  // before rebind returns (the self-IPI), and unparks this thread.
  LineClosure old = rebind(slot, s->line, code, reinterpret_cast<uint64_t>(&env1));
  Check(old.code == 0 && old.env == 0, "rebind 1 returns the closure {0, 0}");
  Check(env1.runs == 1 && s->runs == 1, "rebind 1 ran the handler once, before returning");
  uint64_t calls = gParkCalls;
  park();  // the handler's unpark left the permit set
  Check(gParkCalls == calls + 1, "park returned on the permit the bind run's unpark set");

  // The handler interrupting thread code.
  auto lapic = reinterpret_cast<volatile uint32_t*>(readgsqword(offsetof(Cpu, lapic)));
  uint64_t mask = LineTestBusy(&env1, &lapic[kLapicInterruptCommand0],
                               static_cast<uint32_t>(s->vector) | (1u << 14) | (1u << 18));
  Mask("thread code interrupted:", mask);
  Check(mask == 0 && env1.runs == 2,
        "a run interrupting thread code kept rbx, rbp, rcx, r8-r15, rsp and ymm7");
  park();

  // The handler unparking this thread while it is parked in scc_rt_park:
  // the timer kicks the line 200 ticks from now (the timer re-arms with a
  // count of 1, so a tick is short), by when park has halted: the check
  // needs a spurious wake, the timer's, before the handler's.
  uint64_t spurious = gParkSpuriousWakes;
  __atomic_store_n(&gKickTicks, 200, __ATOMIC_RELAXED);
  mask = LineTestPark(gKabi.routine[kSccRtPark]);
  Mask("parked:", mask);
  Check(mask == 0 && env1.runs == 3 && gParkSpuriousWakes > spurious,
        "the handler unparked the parked thread; rbx, rbp, r12-r15, rsp and ymm7 kept");

  // The second bind returns the first closure, and runs the new one once.
  old = rebind(slot, s->line, code, reinterpret_cast<uint64_t>(&env2));
  Check(old.code == code && old.env == reinterpret_cast<uint64_t>(&env1),
        "rebind 2 returns the closure rebind 1 bound");
  Check(env2.runs == 1 && env1.runs == 3, "rebind 2 ran the new closure once");
  park();

  if (KRAKEN_LINE_SELFTEST == 1) {
    uint64_t used = HighWater();
    DisplayString("line selftest: interrupt stack high water ");
    DisplayUint64(used);
    DisplayString(" bytes, reserve ");
    DisplayUint64(kLineEntryReserve);
    DisplayString("\n");
    Check(2 * used <= kLineEntryReserve, "the interrupt stack's high water is at most half the reserve");
  }

  DisplayString("line selftest: done, failures ");
  DisplayUint64(gFailures);
  DisplayString("\n");
  exit_process(gFailures);
}
