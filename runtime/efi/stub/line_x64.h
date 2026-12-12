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
 * and so does any exception in it (TrapStub; exceptions run on their own
 * IST, so the handler's frames on IST 1 stay whole for the report). Handlers do not nest:
 * an interrupt of the same vector during a run is taken after the EOI, and
 * the handler runs again.
 *
 * No collector scans the slots: when a collector runs, line slots must
 * become roots (their env words). None frees memory today.
 *
 * The timer line (TIMER_LINE_US=P, build.sh; t1_6_7_d1_design section 3.1):
 * a line with no device, made at boot when P != 0, owned by the BSP, and
 * handed to the unit as the last (slot, line) pair of a version 4 or 5
 * start block. While it is bound (rebind with code != 0) its entry is in
 * the owner's deadline queue (thread_x64.h) and each expiry wakes the line
 * as rebind does, with a self-IPI on its vector, so the handler runs
 * through LineEntry like any line's, about every P microseconds; a period
 * that has passed unseen is skipped, never caught up, so P times the runs
 * never exceeds the time that went by. Rebind with code 0 takes the entry
 * out: an unbound timer line causes no interrupt. Its runs are a unit's
 * time source (a runtime property: no proved statement depends on it).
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

#if !defined(KRAKEN_LINE_SLOTS) || !defined(KRAKEN_TIMER_LINE_US)
#error "build with runtime/efi/build.sh: it says how many lines (LINE_SLOTS) and the timer line's period"
#endif

// Lines the runtime can make (LINE_SLOTS, build.sh).
constexpr uint64_t kLines = KRAKEN_LINE_SLOTS;
// The timer line's period in microseconds (TIMER_LINE_US); 0: no timer line.
constexpr uint64_t kTimerLineUs = KRAKEN_TIMER_LINE_US;

// Makes a line on a new device vector (IrqAllocate, counted under `name`),
// taken by the CPU with APIC id `owner`, with the closure {0, 0}. Returns
// the slot, or null when no slot or vector is left. At boot, on the BSP.
LineSlot* LineCreate(const char* name, uint32_t owner);

// The result of scc_rt_rebind: the old closure, in rax:rdx.
struct LineClosure {
  uint64_t code, env;
};

/* scc_rt_rebind (slot 17): binds (code, env) to the line `line` of slot
   `slot` and returns the closure it replaces. Ends the unit with a fault
   frame naming slot 17 unless slot is a slot LineCreate made, line is its
   line word, the calling CPU is its owner, and code is 0 or lies in the
   unit's executable segment (or a range LineAllowCode added). */
KRAKEN_SCC_ABI LineClosure SccRtRebind(uint64_t slot, uint64_t line, uint64_t code,
                                       uint64_t env);

// For the line self-test: code in [lo, hi) may be bound too.
void LineAllowCode(uint64_t lo, uint64_t hi);

// The timer line: made on the first call when kTimerLineUs != 0, taken by
// the CPU with APIC id `owner` (the BSP); null when kTimerLineUs is 0 or no
// line is left. At boot, on the BSP, after the timer's calibration.
LineSlot* TimerLine(uint32_t owner);

#endif  // KRAKEN_EFI_LINE_X64_H_
