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

// A 16-byte word's two halves, as Cas128 returns them (rax:rdx: two uint64_t
// members, so the System V ABI returns the struct in that register pair).
struct Cas128Old {
  uint64_t lo, hi;
};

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
// p 16-aligned: the old 16 bytes; (nlo, nhi) if they were (lo, hi) (one LOCK
// CMPXCHG16B). The heap budget's tents and the domain collector's release.
KRAKEN_SCC_ABI Cas128Old Cas128(void* p, uint64_t lo, uint64_t hi, uint64_t nlo, uint64_t nhi);
// *entry := value, one plain MOV: a paging-structure entry written whole
// (x64_mmu.cc), so a page walk reads either the old entry or the new one.
KRAKEN_SCC_ABI void PteStore(uint64_t* entry, uint64_t value);
// base[0, pages * 4096) := 0 by plain qword stores (x64_mmu.cc,
// AllocatePages: a new page-table page's zero fill comes before the entry
// that points to it).
KRAKEN_SCC_ABI void ZeroPages(void* base, uint64_t pages);
// table[i] := first + i * step for i = 0..511 by plain qword stores, then
// *entry := link (one MOV, last): a split large page's table filled before
// the entry that points to it (x64_mmu.cc, SplitLargePage).
KRAKEN_SCC_ABI void PteFillLink(uint64_t* table, uint64_t first, uint64_t step,
                                uint64_t* entry, uint64_t link);
// *p |= bits, *p &= mask by LOCK CMPXCHG; the old value.
KRAKEN_SCC_ABI uint64_t OrdFetchOr64(uint64_t* p, uint64_t bits);
// *p |= bits on a doubleword by LOCK CMPXCHG; the old value.
KRAKEN_SCC_ABI uint32_t OrdFetchOr32(uint32_t* p, uint32_t bits);
KRAKEN_SCC_ABI uint64_t OrdFetchAnd64(uint64_t* p, uint64_t mask);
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
// *p := v once, then the register at p read back once, then LFENCE; returns
// 1 if its bits under mask equal v's, else 0, and puts the read in *got
// (CfgWrite16Verify, unless got is null). mask leaves out read-only and
// reserved bits. A register that does not read back as written (a
// hardwired bit, a function gone, reading all ones) is not written again:
// the caller reports it. No wait. Changes rax, rsi.
KRAKEN_SCC_ABI uint32_t CfgWrite16Verify(volatile uint16_t* p, uint16_t v, uint16_t mask, uint16_t* got);
KRAKEN_SCC_ABI uint32_t CfgWrite32Verify(volatile uint32_t* p, uint32_t v, uint32_t mask);
#if defined(KRAKEN_DOMAINS_K6) && KRAKEN_DOMAINS_K6
// *p := (*p & ~clear) | set, written once and read back once as
// CfgWrite16Verify, unless the first read returns FFFFh (the function not
// answering): then it returns FFFFh and nothing is written. The caller tells
// the outcomes apart by the value: FFFFh, the bits as written, or not
// (stuck). The DOMAINS K6 teardown's writes only (devmem_x64.cc). Changes
// rax, rcx, rdx, rsi.
KRAKEN_SCC_ABI uint16_t CfgUpdate16OrGone(volatile uint16_t* p, uint16_t clear, uint16_t set);
#endif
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
#if defined(KRAKEN_IOAPIC_TEST) && KRAKEN_IOAPIC_TEST
/* IOAPIC_TEST=1|no_ret (build.sh): MaskIoApics also writes every entry it
   has masked once more, through IoApicWrite, with the same value; after
   each write IOREGSEL must still select that entry (IoApicWrite returned
   without touching the select) and the entry must read back masked. One
   CPU, before the others start. */
inline uint32_t gIoApicTestWrites = 0, gIoApicTestBad = 0;
#define KRAKEN_IOAPIC_TEST_STEP(base, reg, low)                                           \
  {                                                                                       \
    IoApicWrite((base), (reg), (low) | (1u << 16));                                       \
    ++gIoApicTestWrites;                                                                  \
    uint32_t sel = OrdLoad32(const_cast<const uint32_t*>((base)));                        \
    if (sel != (reg) || (IoApicRead((base), (reg)) & (1u << 16)) == 0) ++gIoApicTestBad;  \
  }
#define KRAKEN_IOAPIC_TEST_SAY()                                          \
  {                                                                       \
    DisplayString("ioapic: write test: ");                                \
    DisplayUint64(gIoApicTestWrites);                                     \
    DisplayString(" writes, select kept and entry masked after each: ");  \
    DisplayString(gIoApicTestBad == 0 ? "ok\n" : "FAILED\n");           \
  }
#else
#define KRAKEN_IOAPIC_TEST_STEP(base, reg, low)
#define KRAKEN_IOAPIC_TEST_SAY()
#endif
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
// The old dword at p; *p += d (one LOCK XADD).
KRAKEN_SCC_ABI uint32_t Xadd32(uint32_t* p, uint32_t d);
// In smp_ord_x64.asm (also assembled for every image):
// The old *p; *p := v (XCHG).
KRAKEN_SCC_ABI uint64_t Xchg64(uint64_t* p, uint64_t v);
// The old *p; *p := v if it was expected (LOCK CMPXCHG).
KRAKEN_SCC_ABI uint64_t Cas64(uint64_t* p, uint64_t expected, uint64_t v);
// devmem's lend words (devmem_x64.cc): LendFind(q) -> q's state word if q is
// the cells of a lendable buffer (page-aligned, inside the lend pool, its
// header page's bit set in gLendHeads), else 0 (a state word is never 0: it
// carries kLendTag). LendStateSwap(p, was, now) -> 1 if the quadword at p was
// `was` and is now `now | gLendCycle` (one LOCK CMPXCHG), else 0.
// LendFindCells(q) -> q's cell count under the same test, else 0 (a count is
// never 0): accept and pass_n's lock-free read of the count.
KRAKEN_SCC_ABI uint64_t LendFind(uint64_t q);
KRAKEN_SCC_ABI uint64_t LendFindCells(uint64_t q);
// LendPublish(a): ln_try's buffer made known (devmem_x64.cc SccRtLnTry), its
// cells already zeroed: writes the record's base and bytes, the owner,
// cell and state words below the cells (the state ORed with gLendCycle), then
// sets the header page's bit in gLendHeads with LOCK CMPXCHG. Every store a
// lock-free reader (LendFind and its caller) relies on is made here, before the bit.
struct LendPublishArgs {
  uint64_t base, bytes, owner, cells, state;
  uint64_t* heads_word;
  uint64_t bit;
};
KRAKEN_SCC_ABI void LendPublish(const LendPublishArgs* a);
// LendPublishZero(a): zeroes [a->base, a->base + a->bytes) (REP STOSQ), then
// LendPublish(a). LendZeroAcquire(base, bytes, l): the same zero fill, then
// SpinAcquireCounted32(l) (K6: the fill before the device's lock is taken).
KRAKEN_SCC_ABI void LendPublishZero(const LendPublishArgs* a);
KRAKEN_SCC_ABI void LendZeroAcquire(uint64_t base, uint64_t bytes, uint32_t* l);
// LendDropZeroAcquire(q, l): zeroes q's cells (the count at q - 32, rounded up to
// pages), then SpinAcquireCounted32(l): a dropped buffer's fill before its relink.
KRAKEN_SCC_ABI void LendDropZeroAcquire(uint64_t q, uint32_t* l);
KRAKEN_SCC_ABI bool LendStateSwap(uint64_t* p, uint64_t was, uint64_t now);
// *p := v (MOV).
KRAKEN_SCC_ABI void OrdStore64(uint64_t* p, uint64_t v);
// The old *p; *p += d (LOCK XADD).
KRAKEN_SCC_ABI uint64_t Xadd64(uint64_t* p, uint64_t d);
}  // extern "C"

// The register of type T (8, 16 or 32 bits) at address a: one MmioRead8/16/32
// or MmioWrite8/16/32, chosen by T's width, for code that names a register by
// its type.
template <typename T>
T MmioReadAt(uint64_t a) {
  static_assert(sizeof(T) == 1 || sizeof(T) == 2 || sizeof(T) == 4, "a register of 8, 16 or 32 bits");
  if constexpr (sizeof(T) == 1) return MmioRead8(reinterpret_cast<volatile uint8_t*>(a));
  if constexpr (sizeof(T) == 2) return MmioRead16(reinterpret_cast<volatile uint16_t*>(a));
  if constexpr (sizeof(T) == 4) return MmioRead32(reinterpret_cast<volatile uint32_t*>(a));
}
template <typename T>
void MmioWriteAt(uint64_t a, T v) {
  static_assert(sizeof(T) == 1 || sizeof(T) == 2 || sizeof(T) == 4, "a register of 8, 16 or 32 bits");
  if constexpr (sizeof(T) == 1) MmioWrite8(reinterpret_cast<volatile uint8_t*>(a), v);
  if constexpr (sizeof(T) == 2) MmioWrite16(reinterpret_cast<volatile uint16_t*>(a), v);
  if constexpr (sizeof(T) == 4) MmioWrite32(reinterpret_cast<volatile uint32_t*>(a), v);
}

#endif  // KRAKEN_EFI_ORD_X64_H_
