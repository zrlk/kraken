// Kraken EFI stub, x86-64: the interrupt vector registry (irq_x64.h).

#include "irq_x64.h"

#include "debug.h"
#include "x64.h"

IrqVector gIrqVectors[256];

// lfence; rdtsc: the read is not done before the instructions ahead of it
// (SDM Vol. 2B RDTSC).
static inline uint64_t FencedTsc() {
  uint32_t lo, hi;
  __asm__ volatile("lfence\n\trdtsc" : "=a"(lo), "=d"(hi)::"memory");
  return (uint64_t{hi} << 32) | lo;
}

// entry.asm: calls handler(env, vector), saving the registers the System V
// convention lets it change and the Microsoft one does not.
extern "C" void IrqCallHandler(IrqHandler handler, uint64_t env, uint64_t vector);

// The next vector IrqAllocate hands out.
static uint32_t gIrqNextVector = kIrqFirstDeviceVector;

uint32_t IrqAllocate(IrqHandler handler, uint64_t env, const char* name) {
  uint32_t vector = __atomic_fetch_add(&gIrqNextVector, 1, __ATOMIC_RELAXED);
  if (vector > kIrqLastDeviceVector) return 0;
  IrqVector& v = gIrqVectors[vector];
  v.env = env;
  v.count = 0;
  v.cycles_max = 0;
  v.cycles_sum = 0;
  v.name = name;
  // Published last: IrqDispatch reads env only after it sees the handler.
  __atomic_store_n(&v.handler, handler, __ATOMIC_RELEASE);
  return vector;
}

bool IrqDispatch(uint64_t vector) {
  IrqVector& v = gIrqVectors[vector & 0xFF];
  IrqHandler handler = __atomic_load_n(&v.handler, __ATOMIC_ACQUIRE);
  if (handler == nullptr) return false;
  __atomic_fetch_add(&v.count, 1, __ATOMIC_RELAXED);
  // The handler's time (FencedTsc). A vector
  // runs on one CPU with interrupts masked (handlers do not nest), so the
  // plain read-modify-writes of the two sums cannot race.
  uint64_t t0 = FencedTsc();
  IrqCallHandler(handler, v.env, vector);
  uint64_t t = FencedTsc() - t0;
  if (t > v.cycles_max) v.cycles_max = t;
  v.cycles_sum = v.cycles_sum + t;
  return true;
}

void IrqPrintCounts() {
  auto lapic = reinterpret_cast<volatile uint32_t*>(readgsqword(offsetof(Cpu, lapic)));
  for (uint32_t vector = kIrqFirstDeviceVector; vector <= kIrqLastDeviceVector; ++vector) {
    const IrqVector& v = gIrqVectors[vector];
    if (__atomic_load_n(&v.handler, __ATOMIC_ACQUIRE) == nullptr || v.name == nullptr) continue;
    DisplayString("irq: ");
    DisplayString(v.name);
    DisplayString(", vector ");
    DisplayUint64(vector);
    DisplayString(": interrupts taken ");
    DisplayUint64(__atomic_load_n(&v.count, __ATOMIC_RELAXED));
    // The vector's bit in this CPU's IRR: accepted by the local APIC and not
    // yet dispatched (SDM Vol. 3A 13.8.4, p. 13-31). With IF clear at the
    // unit's end such an interrupt is held, not lost (7.8.1, p. 7-7), and
    // never counted. Only read.
    DisplayString(", pending at exit ");
    DisplayUint64((lapic[kLapicIrr0 + 4 * (vector / 32)] >> (vector % 32)) & 1);
    DisplayString("\n");
    DisplayString("irq time: ");
    DisplayString(v.name);
    DisplayString(", vector ");
    DisplayUint64(vector);
    DisplayString(": max ");
    DisplayUint64(v.cycles_max);
    DisplayString(" cycles, total ");
    DisplayUint64(v.cycles_sum);
    DisplayString(" cycles\n");
  }
}

void IrqPrintCpuFeatures() {
  uint32_t a, b, c, d;
  __cpuid(1, a, b, c, d);
  // InitPlatform refused a CPU without AVX (CheckAtomic16), so this CPU,
  // an AP included, has it; one without it here is a broken platform.
  if (((c >> 28) & 1) == 0) PANIC("a CPU without AVX got past CheckAtomic16");
  DisplayString("cpu: AVX yes: aligned 16-byte loads and stores are atomic\n");
}
