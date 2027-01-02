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
};

/* The first and the last vector IrqAllocate hands out (0xFF is the
   spurious vector, stub_x64.cc; priority class 15, 0xF0-0xFE, is kept for
   the restartable sequences' fallback, kRseqFbVector, rseq_x64.h, so that
   a CR8 of 14 holds back every device). */
constexpr uint32_t kIrqFirstDeviceVector = 0x40;
constexpr uint32_t kIrqLastDeviceVector = 0xEF;
constexpr uint32_t kIrqDeviceVectors = kIrqLastDeviceVector - kIrqFirstDeviceVector + 1;  // 176

/* A vector space: a registry indexed by vector (the table IrqDispatch reads
   for the CPUs that use the space) and which device vectors are taken. A
   vector means something only on the CPUs of its space. Written only by its
   writer CPU (IrqAllocate, IrqFree), or by the BSP before that CPU starts;
   read by IrqDispatch on its CPUs (the handler stored last, cleared first). */
struct IrqSpace {
  IrqVector* table;  // 256 entries
  uint64_t taken[3];  // bit i: device vector kIrqFirstDeviceVector + i taken (or reserved)
  uint32_t writer;    // the dense index of the CPU that writes it
  uint32_t used;      // device vectors taken, reserved ones included
};

/* CPU 0's registry, indexed by vector; every CPU's until IrqSpacesSplit.
   IrqDispatch (entry.asm) reads the calling CPU's, Cpu::irq_table. */
extern IrqVector gIrqVectors[256];

/* At boot, before any IrqAllocate: every CPU record's space and
   Cpu::irq_table, and the device vectors reserved for fixed users (the IRQ
   and rseq self-tests' vectors) marked taken. */
void IrqSpacesInit();
/* At boot, after the CPU census and the frames (BootCarvePages), before
   any device's IrqAllocate: a space of its own for each census AP (a
   zeroed registry, the fixed users' reservations copied, written by that
   AP once it runs); CPU 0 keeps gIrqVectors. Says "irq: a vector space per
   CPU: N spaces, registries set N". */
void IrqSpacesSplit();

/* Registers `handler` with `env` on the lowest free device vector of CPU
   `cpu`'s space and returns the vector, or 0 when none is left there. On the
   space's writer, or by CpuCall on it once the APs are awake (WakeupAPs);
   before that, on the BSP. A vector with a `name` is counted in IrqPrintCounts. */
uint32_t IrqAllocate(uint32_t cpu, IrqHandler handler, uint64_t env, const char* name = nullptr);

/* Returns device vector `vector` of CPU `cpu`'s space: the handler cleared
   first, then the vector marked free. The caller has drained every
   interrupt that could still arrive on it. As IrqAllocate. */
void IrqFree(uint32_t cpu, uint32_t vector);

/* The registry entry of `vector` in CPU `cpu`'s space (for counts and
   checks; any CPU, read only). */
const IrqVector& IrqEntry(uint32_t cpu, uint32_t vector);

/* Adds n to vector `vector`'s count in CPU `cpu`'s space: a moved line's
   count, carried from its old vector. On cpu with interrupts masked (its
   dispatch is the count's only other writer). */
void IrqAddCount(uint32_t cpu, uint32_t vector, uint64_t n);

/* CPU `cpu`'s space: device vectors taken (reserved ones included). */
uint32_t IrqUsed(uint32_t cpu);

/* Prints one line per device vector registered with a name, space by
   space: "irq: NAME, vector V: interrupts taken N, pending at exit P" (V and
   N in hex; P is the vector's bit in the calling CPU's IRR, 1 for an
   interrupt the local APIC accepted that was not dispatched). At the unit's end, with
   interrupts masked. P is only meaningful for a vector that targets the
   calling CPU: the unit's end runs on the BSP, and the device vectors
   printed (the RTL8168's, a line's) are routed to the BSP; another CPU's
   IRR is not read. Then one line per CPU some of whose rebinds kept their
   line on its owner for want of a free vector here (Cpu::line_moves_full):
   "irq: CPU N: device vectors used U of A, moves kept on the owner (target
   full) F". */
void IrqPrintCounts();

/* At the unit's end, before the device vectors' counts (ExitOnKernelStack;
   stub_x64.cc): stops the unit's line handlers, masks the messages of every
   function handed out as a bus master in its configuration space (MSI-X
   Function Mask, else MSI Enable := 0, verified; pci_x64.h,
   MaskHandedOutMessages; one line per function), and keeps interrupts
   unmasked for a bounded window on the BSP, so that a message a function
   sent before its mask is taken and counted rather than left in the IRR
   (no window when no function's messages were masked). Then every
   handed-out function's MSI and MSI-X off and its interrupt remapping
   entries cleared (StopHandedOutInterrupts, pci_x64.h; one line each); its
   bus mastering goes off after this (StopHandedOutBusMastering, HaltUnit).
   No device register is written. Called and returns with interrupts
   masked. */
void QuiesceHandedOutInterrupts();

/* InterruptStub's part: runs the handler registered on `vector` and counts
   the run; false (and nothing run) if there is none. The caller sends the
   EOI. NASM (entry.asm), Microsoft convention. */
extern "C" bool IrqDispatch(uint64_t vector);

/* Prints whether the CPU has AVX (CPUID.01H:ECX[28]): with it, aligned
   16-byte loads and stores of SSE/AVX registers are single-copy atomic on
   both vendors (SDM Vol. 3A 11.1.1, p. 11-2; AMD64 APM vol. 2, 7.3.2,
   p. 197), which later work relies on (W16; the boot refuses a machine
   without it, stub_x64.cc CheckW16); then whether it has NX (gHaveNx): with
   it pages are mapped execute-disable where they must not run, without it
   only their read-only bits are enforced. It only prints. */
void IrqPrintCpuFeatures();

/* K-MSI storm bound (build.sh LINE_STORM_LIMIT=N, N != 0; line_x64.h):
   IrqDispatch counts each delivery on a line's vector, before the handler
   runs (LineStormCount, line_storm_x64.cc; entry.asm calls it when
   assembled with -dKRAKEN_LINE_STORM_LIMIT). Without it there is no call. */
#if defined(KRAKEN_LINE_STORM_LIMIT) && KRAKEN_LINE_STORM_LIMIT
extern "C" void LineStormCount(uint64_t vector);
#endif

#endif  // KRAKEN_EFI_IRQ_X64_H_
