/*
 * Kraken EFI stub, x86-64: the interrupt vector registry.
 *
 * One entry per vector: a handler, the word it is given, and how many times
 * it ran. InterruptStub (stub_x64.cc) runs the handler of a registered
 * vector, then sends the EOI, before its iretq (SDM Vol. 3A 13.8.5,
 * p. 13-31). The timer's vector (32) and the spurious vector stay
 * InterruptStub's own; a vector with no handler is counted there and
 * ignored.
 *
 * Device vectors are handed out from 0x40 up: the LAPIC ranks an interrupt
 * by its vector's upper four bits (its priority class, SDM Vol. 3A
 * 13.8.3.1, p. 13-29), so a device vector outranks the timer's (class 2).
 *
 * A handler is called with the System V convention (KRAKEN_SCC_ABI), as
 * scc-compiled code will be, with interrupts masked, on the interrupt
 * stack (IST 1, 128 KiB), and on the CPU that took the interrupt.
 */
#ifndef KRAKEN_EFI_IRQ_X64_H_
#define KRAKEN_EFI_IRQ_X64_H_

#include <stdint.h>  // clang's own header

#include "runtime_x64.h"  // KRAKEN_SCC_ABI

/* A handler: (its registered word, the vector). It may change any register
   the System V convention lets a callee change, xmm0-xmm15 included:
   IrqDispatch calls it through IrqCallHandler (entry.asm), which saves the
   ones isr_standard_stub does not (rdi, rsi, xmm6-xmm15). */
using IrqHandler = KRAKEN_SCC_ABI void (*)(uint64_t env, uint64_t vector);

struct IrqVector {
  IrqHandler handler;  // null: not registered
  uint64_t env;
  uint64_t count;      // the handler's runs
  const char* name;    // for IrqPrintCounts; null: not printed
  // The handler's time in TSC cycles, from IrqDispatch's call to its
  // return (for a line: LineEntry's register saves and the bound handler):
  // the longest run and the sum of all runs.
  uint64_t cycles_max;
  uint64_t cycles_sum;
};

/* The first and the last vector IrqAllocate hands out (0xFF is the
   spurious vector, stub_x64.cc). */
constexpr uint32_t kIrqFirstDeviceVector = 0x40;
constexpr uint32_t kIrqLastDeviceVector = 0xFE;

/* The registry, indexed by vector. */
extern IrqVector gIrqVectors[256];

/* Registers `handler` with `env` on the next free device vector and
   returns the vector, or 0 when none is left. Any CPU, any time. A vector
   with a `name` is counted in IrqPrintCounts. */
uint32_t IrqAllocate(IrqHandler handler, uint64_t env, const char* name = nullptr);

/* Prints one line per device vector registered with a name: "irq: NAME,
   vector V: interrupts taken N, pending at exit P" (V and N in hex; P is
   the vector's bit in the calling CPU's IRR, 1 for an interrupt the local
   APIC accepted that was not dispatched). At the unit's end, with
   interrupts masked. P is only meaningful for a vector that targets the
   calling CPU: the unit's end runs on the BSP, and the device vectors
   printed (the RTL8168's, a line's) are routed to the BSP; another CPU's
   IRR is not read. After each such line, a second one gives the handler's
   time in TSC cycles: "irq time: NAME, vector V: max M cycles, total T
   cycles" (hex), the longest run and the sum (R-5's handler time; the
   cycles are converted with the TSC rate printed at boot). */
void IrqPrintCounts();

/* At the unit's end, before the device vectors' counts (ExitOnKernelStack;
   stub_x64.cc): with the Realtek function handed out (as the RTL8168
   package or as a window package), turns its interrupt sources off (its
   IntrMask := 0, read back, at the chip's offset and width; one line says
   which BAR and offset), stops the unit's line handler, and keeps
   interrupts unmasked for a bounded window on the BSP, so that a message
   the function sent before its sources went off is taken and counted
   rather than left in the IRR. Called and returns with interrupts masked;
   does nothing for other units. */
void QuiesceHandedOutInterrupts();

/* InterruptStub's part: runs the handler registered on `vector` and counts
   the run; false (and nothing run) if there is none. The caller sends the
   EOI. */
bool IrqDispatch(uint64_t vector);

/* Prints that the CPU has AVX (CPUID.01H:ECX[28]), so aligned 16-byte
   loads and stores of SSE/AVX registers are single-copy atomic on both
   vendors (SDM Vol. 3A 11.1.1, p. 11-2; AMD64 APM vol. 2, 7.3.2, p. 197), a
   platform requirement (InitPlatform's CheckAtomic16 refuses a CPU without
   it at boot). A CPU without AVX here panics. */
void IrqPrintCpuFeatures();

#endif  // KRAKEN_EFI_IRQ_X64_H_
