// Kraken EFI stub, x86-64: interrupt lines (line_x64.h).

#include "line_x64.h"

#include "debug.h"
#include "gctab_x64.h"  // gRawUnitCode: the unit's executable segment
#include "irq_x64.h"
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

#if !defined(KRAKEN_LINE_SELFTEST)
#error "build with runtime/efi/build.sh: it says which line self-test runs (LINE_SELFTEST)"
#endif

// The IST 1 bytes rebind may promise a handler run: IST 1's size. With
// LINE_SELFTEST=5, a test build only, one byte less than the reserve and
// the handler's budget take, so that rebind must refuse (the negative case).
static uint64_t LineIstBytes() {
  if (KRAKEN_LINE_SELFTEST == 5) return kLineEntryReserve + kLineHandlerStackBytes - 1;
  return gIsrStackBytes;
}

static LineSlot gLineSlots[kLines];
static uint64_t gLineCount = 0;
// Rebinds that returned (LineReportAtEnd).
static uint64_t gLineRebinds = 0;
static uint64_t gLineCodeLo = 0, gLineCodeHi = 0;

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
  if (code != 0 && kLineEntryReserve + kLineHandlerStackBytes > LineIstBytes()) {
    refuse("the handler's stack need exceeds the interrupt stack");
  }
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
  __atomic_fetch_add(&gLineRebinds, 1, __ATOMIC_RELAXED);
  // The wake: a self-IPI on the line's vector (fixed, edge, shorthand
  // self; SDM Vol. 3A 13.6.1). It is taken once interrupts are unmasked:
  // below, before rebind returns, if they were unmasked at the call. The
  // fences order the closure's store and the lock's release before the
  // ICR write (the rule for x2APIC, where the ICR write is not
  // serializing; here the ICR is memory-mapped, kept for uniformity).
  auto lapic = reinterpret_cast<volatile uint32_t*>(readgsqword(offsetof(Cpu, lapic)));
  __asm__ volatile("mfence; lfence" ::: "memory");
  lapic[kLapicInterruptCommand0] = static_cast<uint32_t>(s->vector) | (1u << 14) | (1u << 18);
  if (rflags & 0x200) __asm__ volatile("sti" ::: "memory");
  return old;
}

void LineReportAtEnd() {
  if (gLineCount == 0) return;
  DisplayString("line: rebinds ");
  DisplayUint64(__atomic_load_n(&gLineRebinds, __ATOMIC_RELAXED));
  DisplayString("\n");
}
