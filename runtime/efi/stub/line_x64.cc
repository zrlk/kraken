// Kraken EFI stub, x86-64: interrupt lines (line_x64.h).

#include "line_x64.h"

#include "debug.h"
#include "gctab_x64.h"  // gRawUnitCode: the unit's executable segment
#include "irq_x64.h"
#include "thread_x64.h"  // TimerInsert, TimerRemove
#include "x64.h"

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
  lapic[kLapicInterruptCommand0] = static_cast<uint32_t>(s->vector) | (1u << 14) | (1u << 18);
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
  s->closure[0] = s->closure[1] = 0;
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
  if (line != s->line) refuse("the line is not the slot's line");
  if (readgsqword(offsetof(Cpu, lapic_id)) != s->owner) refuse("not on the line's CPU");
  bool in_unit = code >= gRawUnitCode.code_lo && code < gRawUnitCode.code_hi;
  bool allowed = code >= gLineCodeLo && code < gLineCodeHi;
  if (code != 0 && !in_unit && !allowed) refuse("the code is not in the unit's text");
  // A thread that binds a handler is a driver (thread_x64.h).
  if (code != 0) ThreadMarkDriver();
  uint64_t rflags;
  __asm__ volatile("pushfq; popq %0; cli" : "=r"(rflags)::"memory");
  uint64_t free = 0;
  if (!__atomic_compare_exchange_n(&s->lock, &free, 1, false, __ATOMIC_ACQUIRE,
                                   __ATOMIC_RELAXED)) {
    // On the owner CPU with interrupts masked nothing else can hold it.
    refuse("the bind lock is held");
  }
  LineClosure old;
  LineSwapClosure(s->closure, code, env, &old.code);
  __atomic_store_n(&s->lock, 0, __ATOMIC_RELEASE);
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
  if (rflags & 0x200) __asm__ volatile("sti" ::: "memory");
  return old;
}
