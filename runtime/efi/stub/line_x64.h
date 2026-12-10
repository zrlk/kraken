/*
 * Kraken EFI stub, x86-64: interrupt lines, native (WeakCore's binding
 * start without its line threads). A line is one device vector of a
 * function handed to the unit (the RTL8168's MSI or MSI-X entry 0). Each
 * line has a slot record made at boot (WeakCore's mkSlot): the bind lock,
 * the bound closure (code, env), the vector and the CPU that takes it.
 *
 * The unit binds a handler with scc_rt_rebind (slot 17, SccRtRebind): on
 * the slot's CPU, with interrupts masked, it takes the lock, exchanges the
 * closure in one aligned 16-byte store, releases the lock, and then wakes
 * the line: a self-IPI on the line's vector, so the new handler runs once
 * through the interrupt path as soon as interrupts are unmasked again.
 *
 * At interrupt time (LineEntry, entry.asm) the closure is read with one
 * aligned 16-byte load, without the lock (WeakCore: the interrupt-time
 * routine need not take it), and code(env) is called with the System V
 * convention: rdi = env, rsp 16-byte aligned at the call, DF = 0, IF = 0,
 * on IST 1, on the line's CPU. Every general register and the whole
 * extended state (XSAVE) of the interrupted code are kept around it: scc
 * names no callee-saved register on x86-64, and VEX code would clear the
 * upper halves of the ymm registers. A closure with code 0 (the initial
 * one, {0, 0}) runs nothing. The EOI follows (InterruptStub).
 *
 * What a handler may do: read and write its env's cells and the shared
 * registers it holds, and call unpark (slot 4) and abort (slot 5). Any
 * other kernel routine ends the unit (runtime_x64.h, KRAKEN_KABI_GUARD),
 * and so does any exception in it (README, IST 1). Handlers do not nest:
 * an interrupt of the same vector during a run is taken after the EOI, and
 * the handler runs again.
 *
 * No collector scans the slots: when a collector runs, line slots must
 * become roots (their env words). None frees memory today.
 */
#ifndef KRAKEN_EFI_LINE_X64_H_
#define KRAKEN_EFI_LINE_X64_H_

#include <stddef.h>  // clang's own header: offsetof
#include <stdint.h>  // clang's own header

#include "runtime_x64.h"  // KRAKEN_SCC_ABI

constexpr uint64_t kLineSlotMagic = 0x31454e494c434353ull;  // "SCCLINE1"

struct alignas(64) LineSlot {
  uint64_t magic;   // kLineSlotMagic once made
  uint64_t lock;    // the bind lock: 0 free, 1 held
  alignas(16) uint64_t closure[2];  // code, env: one 16-byte access
  uint64_t vector;  // the line's vector
  uint64_t owner;   // the APIC id of the CPU that takes it
  uint64_t line;    // the line word handed to the unit (= vector)
  uint64_t runs;    // handler runs (code != 0)
};
static_assert(offsetof(LineSlot, closure) == 16, "LineEntry loads it at 16");
static_assert(offsetof(LineSlot, runs) == 56, "LineEntry counts at 56");

// Lines the runtime can make.
constexpr uint64_t kLines = 4;

// Makes a line on a new device vector (IrqAllocate, counted under `name`),
// taken by the CPU with APIC id `owner`, with the closure {0, 0}. Returns
// the slot, or null when no slot or vector is left. At boot, on the BSP.
LineSlot* LineCreate(const char* name, uint32_t owner);

// The stack a bound handler may use, on IST 1 (stub_x64.cc, kIsrStackPages).
// The binding start the stub provides gives each line the handler budgets
// `restricted 8 4` (fuel 8, stack 4 cells): the handler package's type
// carries them, and scc refuses a binding start whose line budgets differ
// from the package's (Scc/Test/FrontendTest.lean, the binding start tests).
// scc compiles restricted code with no stack check and refuses, at compile
// time, a restricted function whose stack need exceeds its budget at
// kBytesPerStackCell bytes per cell (Scc/Lower/Restricted.lean, "The byte
// check", bytesPerCell, provisional there: a change in scc must change it
// here too). Runtime routines a handler calls (unpark; abort never returns
// on IST 1) are not counted by scc.
constexpr uint64_t kLineHandlerFuel = 8;
constexpr uint64_t kLineHandlerStackCells = 4;
constexpr uint64_t kBytesPerStackCell = 64;
constexpr uint64_t kLineHandlerStackBytes = kBytesPerStackCell * kLineHandlerStackCells;
// The IST 1 bytes a handler run needs besides its own frames: the interrupt
// frame and the dispatch above the handler's entry rsp (InterruptStub,
// IrqDispatch, LineEntry; the XSAVE area is gLineXsave, not on the stack),
// and the frames of slot 4's entry and SccRtUnpark below it.
// LINE_SELFTEST=1 measures IST 1's high-water mark (line_selftest_x64.h)
// and checks that it is at most half of this: under QEMU it was 0x278
// (632) bytes. Handlers
// do not nest (IF = 0 throughout), so one run is the most IST 1 holds.
constexpr uint64_t kLineEntryReserve = 4096;

// The result of scc_rt_rebind: the old closure, in rax:rdx.
struct LineClosure {
  uint64_t code, env;
};

/* scc_rt_rebind (slot 17): binds (code, env) to the line `line` of slot
   `slot` and returns the closure it replaces. Ends the unit with a fault
   frame naming slot 17 unless slot is a slot LineCreate made, line is its
   line word, the calling CPU is its owner, and code is 0 or lies in the
   unit's executable segment (or a range LineAllowCode added); and, for
   code other than 0, unless IST 1 holds kLineEntryReserve plus the
   handler's budget, kLineHandlerStackBytes. A hand-written unit's handler
   gets no compile-time check: its stack is its author's contract, and the
   page under IST 1 turns an overrun into the end of the unit. */
KRAKEN_SCC_ABI LineClosure SccRtRebind(uint64_t slot, uint64_t line, uint64_t code,
                                       uint64_t env);

// For the line self-test: code in [lo, hi) may be bound too.
void LineAllowCode(uint64_t lo, uint64_t hi);

// At the unit's end (HaltUnit), if a line was made: "line: rebinds N"
// (hex), the rebinds that bound or unbound a handler (R-5's rebind count).
void LineReportAtEnd();

#endif  // KRAKEN_EFI_LINE_X64_H_
