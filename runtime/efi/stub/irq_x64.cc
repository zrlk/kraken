// Kraken EFI stub, x86-64: the interrupt vector registry (irq_x64.h).

#include "irq_x64.h"

#include "debug.h"
#include "x64.h"

IrqVector gIrqVectors[256];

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
  v.name = name;
  // Published last: IrqDispatch reads env only after it sees the handler.
  __atomic_store_n(&v.handler, handler, __ATOMIC_RELEASE);
  return vector;
}

bool IrqDispatch(uint64_t vector) {
  IrqVector& v = gIrqVectors[vector & 0xFF];
  IrqHandler handler = __atomic_load_n(&v.handler, __ATOMIC_ACQUIRE);
  if (handler == nullptr) return false;
  // A statistic, bumped with a plain add: a vector is delivered to one CPU
  // (its MSI or IRTE target) and IF is clear here, so one CPU counts it at
  // a time. While a line moves to another CPU both may count it once, and
  // a count lost then is harmless: only IrqPrintCounts and the self-tests
  // read it.
  __atomic_store_n(&v.count, __atomic_load_n(&v.count, __ATOMIC_RELAXED) + 1, __ATOMIC_RELAXED);
  KRAKEN_LINE_STORM_COUNT(vector)
  IrqCallHandler(handler, v.env, vector);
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
    DisplayUint64((ApicRead(lapic, kLapicIrr0 + 4 * (vector / 32)) >> (vector % 32)) & 1);
    DisplayString("\n");
  }
}

void IrqPrintCpuFeatures() {
  uint32_t a, b, c, d;
  __cpuid(1, a, b, c, d);
  DisplayString((c >> 28) & 1 ? "cpu: AVX yes: aligned 16-byte loads and stores are atomic\n"
                              : "cpu: AVX no: W16 violated (CheckW16 should have refused the boot)\n");
}
