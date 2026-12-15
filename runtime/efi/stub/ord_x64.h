/*
 * Kraken EFI stub, x86-64: the spin locks' instructions, the routines of
 * ord_x64.asm (NASM; each one's instructions and their SDM cites are
 * there). A lock word is a naturally aligned uint32_t or uint64_t, 0 when
 * free. K-ORD part 1a: every lock of the stub (devmem's Hold and HoldIf,
 * the give mutex, the line bind lock, the page, slot, stack pool, defer,
 * MMU and serial locks) takes and gives its word only through these.
 */
#ifndef KRAKEN_EFI_ORD_X64_H_
#define KRAKEN_EFI_ORD_X64_H_

#include <stdint.h>  // clang's own header

#include "runtime_x64.h"  // KRAKEN_SCC_ABI

extern "C" {
// The word := 1, once it was 0 (XCHG); spins (PAUSE) while it is not.
KRAKEN_SCC_ABI void SpinAcquire32(uint32_t* l);
KRAKEN_SCC_ABI void SpinAcquire64(uint64_t* l);
// The word := 0 (MOV).
KRAKEN_SCC_ABI void SpinRelease32(uint32_t* l);
KRAKEN_SCC_ABI void SpinRelease64(uint64_t* l);
// One XCHG of 1: 1 if the word was 0 (taken), else 0. Only for 0/1 words.
KRAKEN_SCC_ABI uint32_t SpinTry64(uint64_t* l);
// One LOCK CMPXCHG 0 -> token: the word before (0: taken).
KRAKEN_SCC_ABI uint32_t CasTry32(uint32_t* l, uint32_t token);
KRAKEN_SCC_ABI uint64_t CasTry64(uint64_t* l, uint64_t token);
// One MOV load (a lock's owner test; orders nothing).
KRAKEN_SCC_ABI uint32_t OrdLoad32(const uint32_t* p);
KRAKEN_SCC_ABI uint64_t OrdLoad64(const uint64_t* p);
// RFLAGS before, then CLI.
KRAKEN_SCC_ABI uint64_t IrqSaveCli();
// STI if rflags has IF (bit 9).
KRAKEN_SCC_ABI void IrqRestore(uint64_t rflags);
// IrqSaveCli, then SpinAcquire32, in one routine: RFLAGS before.
KRAKEN_SCC_ABI uint64_t SpinAcquireIrq32(uint32_t* l);
// SpinRelease32, then IrqRestore(rflags), in one routine.
KRAKEN_SCC_ABI void SpinReleaseIrq32(uint32_t* l, uint64_t rflags);
// *rflags := RFLAGS, CLI, then SpinTry64, in one routine.
KRAKEN_SCC_ABI uint32_t SpinTryIrq64(uint64_t* l, uint64_t* rflags);
// *p := v (one MOV store), then the word at p (one MOVZX load), then LFENCE:
// what follows the call runs after the read completed. A configuration
// register's write and its read back (ECAM), in one routine.
KRAKEN_SCC_ABI uint16_t CfgWrite16Readback(volatile uint16_t* p, uint16_t v);
// ord_x64.asm: configuration space, MSI-X table, I/O APIC and
// BAR register accesses, one completed access (Cfg*) or one fixed group per
// call. The Cfg* routines end with LFENCE after a read (the ECAM completion premise in ord_x64.asm).
KRAKEN_SCC_ABI uint8_t CfgRead8(volatile uint8_t* p);
KRAKEN_SCC_ABI uint16_t CfgRead16(volatile uint16_t* p);
KRAKEN_SCC_ABI uint32_t CfgRead32(volatile uint32_t* p);
KRAKEN_SCC_ABI uint32_t CfgWrite32Readback(volatile uint32_t* p, uint32_t v);
// *p := v once, then the register at p read until its bits under mask equal
// v's, then LFENCE: the write is verified, not only completed. mask leaves
// out read-only and reserved bits. No deadline (a plain wait): a register
// that never reads back as written (a hardwired bit, a function gone,
// reading all ones) holds the caller for good.
KRAKEN_SCC_ABI uint16_t CfgWrite16Verify(volatile uint16_t* p, uint16_t v, uint16_t mask);
KRAKEN_SCC_ABI uint32_t CfgWrite32Verify(volatile uint32_t* p, uint32_t v, uint32_t mask);
KRAKEN_SCC_ABI uint32_t MmioRead32(volatile uint32_t* p);
KRAKEN_SCC_ABI void MmioWrite32(volatile uint32_t* p, uint32_t v);
KRAKEN_SCC_ABI uint8_t MmioRead8(volatile uint8_t* p);
KRAKEN_SCC_ABI uint16_t MmioRead16(volatile uint16_t* p);
KRAKEN_SCC_ABI void MmioWrite8(volatile uint8_t* p, uint8_t v);
KRAKEN_SCC_ABI void MmioWrite16(volatile uint16_t* p, uint16_t v);
// *sel := v, then the dword at win.
KRAKEN_SCC_ABI uint32_t MmioSelectRead32(volatile uint32_t* sel, volatile uint32_t* win, uint32_t v);
// A read, then LFENCE: drains the earlier posted writes on its path.
KRAKEN_SCC_ABI uint32_t MmioRead32Drain(volatile uint32_t* p);
KRAKEN_SCC_ABI uint8_t MmioRead8Drain(volatile uint8_t* p);
// One MSI-X table entry: mask, address low/high, data, unmask, drain.
KRAKEN_SCC_ABI void MsixEntryProgram(volatile uint32_t* entry, uint32_t address_lo, uint32_t address_hi,
                                     uint32_t data);
// IOREGSEL := reg, then IOWIN read / written.
KRAKEN_SCC_ABI uint32_t IoApicRead(volatile uint32_t* base, uint32_t reg);
KRAKEN_SCC_ABI void IoApicWrite(volatile uint32_t* base, uint32_t reg, uint32_t v);
// One XCHG of 1: 1 if the dword was 0 (this call acted), else 0. A once-flag.
KRAKEN_SCC_ABI uint32_t OnceTry32(uint32_t* p);
// One MOV store of v.
KRAKEN_SCC_ABI void OrdStore32(uint32_t* p, uint32_t v);
// One XCHG of the byte: the byte before.
KRAKEN_SCC_ABI uint8_t Xchg8(uint8_t* p, uint8_t v);
// One byte load (orders nothing).
KRAKEN_SCC_ABI uint8_t Load8(const uint8_t* p);
// MFENCE.
KRAKEN_SCC_ABI void OrdMfence();
}  // extern "C"

#endif  // KRAKEN_EFI_ORD_X64_H_
