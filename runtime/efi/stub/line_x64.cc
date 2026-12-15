// Kraken EFI stub, x86-64: interrupt lines (line_x64.h).

#include "line_x64.h"

#include "debug.h"
#include "gctab_x64.h"  // gRawUnitCode: the unit's executable segment
#include "irq_x64.h"
#include "thread_x64.h"  // TimerInsert, TimerRemove
#include "x64.h"
#include "ord_x64.h"  // SpinTryIrq64, SpinTry64, SpinRelease64, IrqRestore: the bind lock

// entry.asm: the interrupt-time call (an IrqHandler: env = the slot).
extern "C" KRAKEN_SCC_ABI void LineEntry(uint64_t slot, uint64_t vector);
// entry.asm: one aligned 16-byte load of closure[0..1] into old[0..1] and
// one aligned 16-byte store of (code, env) into closure.
extern "C" KRAKEN_SCC_ABI void LineSwapClosure(uint64_t* closure, uint64_t code, uint64_t env,
                                               uint64_t* old);
// entry.asm: LineEntry's XSAVE area (64-byte aligned) and its size.
extern "C" uint8_t* gLineXsave;
extern "C" uint8_t gLineXsaveArea[];
extern "C" const uint64_t gLineXsaveAreaBytes;
uint64_t XsaveAreaBytes();  // runtime_x64.cc

extern uint64_t gTicksPerSecond;  // stub_x64.cc (CalibrateTicks)

static LineSlot gLineSlots[kLines];
static uint64_t gLineCount = 0;
static uint64_t gLineCodeLo = 0, gLineCodeHi = 0;

// The timer line (line_x64.h): its slot, its deadline-queue entry and its
// period in TSC ticks.
static LineSlot* gTimerLine = nullptr;
static TimerEntry gTimerLineEntry;
static uint64_t gTimerLinePeriod = 0;

// The wake of a line: a self-IPI on its vector (fixed, edge, shorthand
// self; SDM Vol. 3A 13.6.1), taken once interrupts are unmasked. The
// fences order the caller's stores before the ICR write (the rule for
// x2APIC, where the ICR write is not serializing; here the ICR is
// memory-mapped, kept for uniformity).
static void LineWake(const LineSlot* s) {
  auto lapic = reinterpret_cast<volatile uint32_t*>(readgsqword(offsetof(Cpu, lapic)));
  __asm__ volatile("mfence; lfence" ::: "memory");
  ApicWrite(lapic, kLapicInterruptCommand0,
            static_cast<uint32_t>(s->vector) | (1u << 14) | (1u << 18));
}

// The timer line's expiry (ThreadTimerExpire, in the timer interrupt,
// interrupts masked): the line's wake, and the entry again one period
// after its deadline, or one period from now when that has passed too.
static void TimerLineFire(TimerEntry* e) {
  LineWake(gTimerLine);
  uint64_t now = rdtsc(), next = e->deadline + gTimerLinePeriod;
  TimerInsert(e, next > now ? next : now + gTimerLinePeriod);
}

LineSlot* TimerLine(uint32_t owner) {
  if (kTimerLineUs == 0 || gTimerLine != nullptr) return gTimerLine;
  gTimerLinePeriod = gTicksPerSecond / 1000000 * kTimerLineUs;
  if (gTimerLinePeriod == 0) PANIC("TimerLine: the TSC rate is not known");
  gTimerLineEntry = TimerEntry{};
  gTimerLineEntry.fire = &TimerLineFire;
  gTimerLine = LineCreate("timer", owner);
  return gTimerLine;
}

LineSlot* LineCreate(const char* name, uint32_t owner) {
  if (gLineXsave == nullptr) {
    // XSAVE writes XSTATE_BV and XRSTOR needs the rest of the header zero;
    // the area is in .bss, zeroed here once.
    if (XsaveAreaBytes() > gLineXsaveAreaBytes) PANIC("LineCreate: the XSAVE area is too small");
    for (uint64_t i = 0; i < gLineXsaveAreaBytes; ++i) gLineXsaveArea[i] = 0;
    gLineXsave = gLineXsaveArea;
  }
  if (gLineCount == kLines) return nullptr;
  LineSlot* s = &gLineSlots[gLineCount];
  uint32_t vector = IrqAllocate(&LineEntry, reinterpret_cast<uint64_t>(s), name);
  if (vector == 0) return nullptr;
  ++gLineCount;
  s->lock = 0;
  { uint64_t was[2]; LineSwapClosure(s->closure, 0, 0, was); }  // one 16-byte store: the vector is wired
  s->vector = vector;
  s->owner = owner;
  s->line = vector;
  s->runs = 0;
  __atomic_store_n(&s->magic, kLineSlotMagic, __ATOMIC_RELEASE);
  DisplayString("line: ");
  DisplayString(name);
  DisplayString(", vector ");
  DisplayUint64(vector);
  DisplayString(", slot ");
  DisplayUint64(reinterpret_cast<uint64_t>(s));
  DisplayString(", CPU ");
  DisplayUint64(owner);
  DisplayString("\n");
  return s;
}

void LineAllowCode(uint64_t lo, uint64_t hi) {
  gLineCodeLo = lo;
  gLineCodeHi = hi;
}

// A broken contract of rebind: a fault frame naming slot 17, the unit ends.
[[noreturn]] static void refuse(const char* why) {
  UnitFault(kSccRtRebind, UnitReturnAddress(), why);
}

KRAKEN_SCC_ABI LineClosure SccRtRebind(uint64_t slot, uint64_t line, uint64_t code,
                                       uint64_t env) {
  LineSlot* s = nullptr;
  for (uint64_t i = 0; i < gLineCount; ++i) {
    if (slot == reinterpret_cast<uint64_t>(&gLineSlots[i])) s = &gLineSlots[i];
  }
  if (s == nullptr || __atomic_load_n(&s->magic, __ATOMIC_ACQUIRE) != kLineSlotMagic) {
    refuse("the slot is not a line slot");
  }
  if (line != s->line) refuse("the line is not the slot's line"); KRAKEN_K6_LINE_GATE(s)
  if (ThisCpuIndex() != s->owner) refuse("not on the line's CPU"); KRAKEN_LINE_STRIP63(code)
  bool in_unit = code >= gRawUnitCode.code_lo && code < gRawUnitCode.code_hi;
  bool allowed = code >= gLineCodeLo && code < gLineCodeHi;
  if (code != 0 && !in_unit && !allowed) refuse("the code is not in the unit's text");
  // A thread that binds a handler is a driver (thread_x64.h).
  if (code != 0) ThreadMarkDriver();
  // Interrupts masked and the lock tried in one routine (ord_x64.asm:
  // CLI, then XCHG).
  uint64_t rflags;
  if (SpinTryIrq64(&s->lock, &rflags) == 0) {
    // On the owner CPU with interrupts masked nothing else can hold it.
    refuse("the bind lock is held");
  }
  LineClosure old;
  LineSwapClosure(s->closure, code, env, &old.code); KRAKEN_LINE_AFTER_SWAP(s, code, &old)
  SpinRelease64(&s->lock); KRAKEN_LINE_TORN_FAULT()
  // The timer line runs only while bound: its entry is queued by the first
  // rebind with code != 0 (a later one keeps its period going) and taken
  // out by one with code 0. On the owner, interrupts masked, as the queue
  // wants.
  if (s == gTimerLine) {
    if (code == 0) {
      TimerRemove(&gTimerLineEntry);
    } else if (gTimerLineEntry.queued == 0) {
      TimerInsert(&gTimerLineEntry, rdtsc() + gTimerLinePeriod);
    }
  }
  // The wake, after the closure's store and the lock's release: taken
  // below, before rebind returns, if interrupts were unmasked at the call.
  LineWake(s);
  IrqRestore(rflags);
  return old;
}

// DOMAINS K6b and the unit-end quiesce (line_x64.h): at the file's end.
// Every image: the quiesce at the unit's end unbinds the lines it stops.
void LineUnbind(LineSlot* s) {
#if defined(KRAKEN_LINE_STOP_TEST) && KRAKEN_LINE_STOP_TEST == 2
  { uint64_t was[2]; LineSwapClosure(s->closure, 0, 0, was); return; }  // the negative control: a bare swap
#endif
  // The bind lock's holder is a rebind on the line's CPU with interrupts
  // masked, a few instructions (line_x64.h), so the spin ends. No time
  // bound in production: a bound would only detect a broken kernel
  // invariant. DEBUG_ASSERT=1 images (test only) assert it: 1 s held, and
  // at least kLineUnbindMinSpins failed attempts (CalibrateTicks's last
  // fallback, EFI Stall, has no floor, so the TSC deadline alone could
  // be now), PANIC.
#if defined(KRAKEN_DEBUG_ASSERT) && KRAKEN_DEBUG_ASSERT
  constexpr uint64_t kLineUnbindMinSpins = uint64_t{1} << 24;
  uint64_t spins = 0, until = rdtsc() + gTicksPerSecond;
#endif
  while (SpinTry64(&s->lock) == 0) {
#if defined(KRAKEN_DEBUG_ASSERT) && KRAKEN_DEBUG_ASSERT
    if (++spins >= kLineUnbindMinSpins && rdtsc() > until) {
      PANIC("line: LineUnbind: the bind lock held for 1 s (K6b O2)");
    }
#endif
    __asm__ volatile("pause");
  }
  KRAKEN_SMP_LOCK_DEPTH(1)
  LineClosure old;
  LineSwapClosure(s->closure, 0, 0, &old.code);
  SpinRelease64(&s->lock);
  KRAKEN_SMP_LOCK_DEPTH(-1)
}
