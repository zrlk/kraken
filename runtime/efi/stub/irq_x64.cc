// Kraken EFI stub, x86-64: the interrupt vector registry (irq_x64.h).

#include "irq_x64.h"

#include <stddef.h>  // clang's own header: offsetof

#include "debug.h"
#include "x64.h"
#include "ord_x64.h"

IrqVector gIrqVectors[256];

// The next vector IrqAllocate hands out.
static uint32_t gIrqNextVector = kIrqFirstDeviceVector;

uint32_t IrqAllocate(IrqHandler handler, uint64_t env, const char* name) {
  uint32_t vector = Xadd32(&gIrqNextVector, 1);
  if (vector > kIrqLastDeviceVector) return 0;
  IrqVector& v = gIrqVectors[vector];
  v.env = env;
  v.count = 0;
  v.name = name;
  // Published last: IrqDispatch reads env only after it sees the handler.
  OrdStore64(reinterpret_cast<uint64_t*>(&v.handler), reinterpret_cast<uint64_t>(handler));
  return vector;
}

// IrqDispatch is NASM (entry.asm), which reads these offsets.
static_assert(sizeof(IrqVector) == 32 && offsetof(IrqVector, handler) == 0 &&
                  offsetof(IrqVector, env) == 8 && offsetof(IrqVector, count) == 16,
              "entry.asm IrqDispatch: the registry entry's layout");

void IrqPrintCounts() {
  auto lapic = reinterpret_cast<volatile uint32_t*>(readgsqword(offsetof(Cpu, lapic)));
  for (uint32_t vector = kIrqFirstDeviceVector; vector <= kIrqLastDeviceVector; ++vector) {
    const IrqVector& v = gIrqVectors[vector];
    if (OrdLoad64(reinterpret_cast<const uint64_t*>(&v.handler)) == 0 || v.name == nullptr) continue;
    DisplayString("irq: ");
    DisplayString(v.name);
    DisplayString(", vector ");
    DisplayUint64(vector);
    DisplayString(": interrupts taken ");
    DisplayUint64(OrdLoad64(&v.count));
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
  DisplayString(gHaveNx ? "cpu: NX yes: execute-disable used\n"
                        : "cpu: NX no: execute-disable not used (data pages are executable)\n");
}
