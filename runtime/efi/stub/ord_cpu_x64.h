/*
 * Kraken EFI stub, x86-64: the interrupt flag, control-register, TLB and
 * local-APIC ordering routines of ord_x64.asm (NASM; each one's
 * instructions and their SDM cites are there). No C++ inline asm masks or
 * unmasks interrupts, writes a control register, invalidates a TLB entry,
 * orders a local-APIC write, fences the write-combining buffers or writes
 * back the caches: these do.
 */
#ifndef KRAKEN_EFI_ORD_CPU_X64_H_
#define KRAKEN_EFI_ORD_CPU_X64_H_

#include <stdint.h>  // clang's own header

#include "runtime_x64.h"  // KRAKEN_SCC_ABI

extern "C" {
// IF := 0 (CLI).
KRAKEN_SCC_ABI void IrqDisable();
// IF := 1 (STI).
KRAKEN_SCC_ABI void IrqEnable();
// STI; HLT; CLI: the idle wait, its wake not lost (STI's shadow covers HLT).
// Rule L: Cpu::tlb_seen's bit 63 set before the STI; after the CLI, the
// idle exit (bit 63 cleared with XCHG, then the gate).
KRAKEN_SCC_ABI void IdleStiHltCli();
// Rule L: gTlbGen += 1 (LOCK XADD); returns the new value, the retire's tag.
KRAKEN_SCC_ABI uint64_t TlbRetire();
// Rule L, the gate now: g := gTlbGen; CR3 := CR3 (every non-global TLB
// entry and the paging-structure caches flushed); Cpu::tlb_seen := g.
KRAKEN_SCC_ABI void TlbGateNow();
// Rule L, the gate on this CPU (IF = 0): if gTlbGen differs from tlb_seen,
// CR3 := CR3 and tlb_seen := the generation loaded first.
KRAKEN_SCC_ABI void TlbGateSelf();
// STI; NOP; CLI: one instruction boundary at which interrupts are taken.
KRAKEN_SCC_ABI void IrqWindow();
// IF := 0, *cr0 := CR0, CR0.WP := 0: RFLAGS before.
KRAKEN_SCC_ABI uint64_t WpOffIrq(uint64_t* cr0);
// CR0 := cr0, then IF := rflags.IF.
KRAKEN_SCC_ABI void WpRestoreIrq(uint64_t cr0, uint64_t rflags);
// *entry := value (one MOV), then CR0 := cr0, then IF := rflags.IF: a
// page-table leaf written whole as the last store of a write-protection
// scope (x64_mmu.h, DisableWriteProtection::StoreAndRestore).
KRAKEN_SCC_ABI void PteStoreWpRestoreIrq(uint64_t* entry, uint64_t value, uint64_t cr0, uint64_t rflags);
// INVLPG of the page holding p.
KRAKEN_SCC_ABI void InvlpgAt(const void* p);
// MOV to CR0, CR3, CR4.
KRAKEN_SCC_ABI void WriteCr0(uint64_t v);
KRAKEN_SCC_ABI void WriteCr3(uint64_t v);
KRAKEN_SCC_ABI void WriteCr4(uint64_t v);
// The local APIC's register forms (x64.h, ApicOps): the xAPIC page's
// dword at lapic + 4 * reg; the x2APIC MSR 800h + reg / 4 (lapic unused;
// RDMSR / WRMSR, the high half 0).
KRAKEN_SCC_ABI uint32_t ApicMmioRead(volatile uint32_t* lapic, uint32_t reg);
KRAKEN_SCC_ABI void ApicMmioWrite(volatile uint32_t* lapic, uint32_t reg, uint32_t v);
KRAKEN_SCC_ABI uint32_t ApicMsrRead(volatile uint32_t* lapic, uint32_t reg);
KRAKEN_SCC_ABI void ApicMsrWrite(volatile uint32_t* lapic, uint32_t reg, uint32_t v);
// MFENCE; LFENCE; the x2APIC ICR (MSR 830h) := dest:low (lapic unused).
KRAKEN_SCC_ABI void X2apicIpiSend(volatile uint32_t* lapic, uint32_t dest, uint32_t low);
// *p := v; MFENCE.
KRAKEN_SCC_ABI void MmioWrite32Mfence(volatile uint32_t* p, uint32_t v);
// SFENCE: the write-combining buffers emptied (debug.h, write_combining_fence).
KRAKEN_SCC_ABI void WcFence();
// WBINVD: every modified cache line written back to memory, then the caches
// invalidated (for a device that does not snoop).
KRAKEN_SCC_ABI void Wbinvd();
// IA32_TSC_DEADLINE := v.
KRAKEN_SCC_ABI void TscDeadlineWrite(uint64_t v);
KRAKEN_SCC_ABI void SccRtExitThreadEntry();
KRAKEN_SCC_ABI void ThreadWakeKick();  // jumped to by ThreadUnparkTcb; no C++ caller
struct SccTcb;
[[noreturn]] KRAKEN_SCC_ABI void DomParkKilled(SccTcb* self);  // ord_x64.asm: jumps to DomParkKilledIrqOff
}  // extern "C"

#endif  // KRAKEN_EFI_ORD_CPU_X64_H_
