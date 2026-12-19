// Kraken EFI stub, x86-64: the heal's and the phase word's shared accesses
// (heal_ord_x64.asm, NASM; each one's instructions and their SDM cites are
// there). Images with DOMAINS=1 or COLOURS=1 only. Every routine is a leaf
// that HealLeaf may call (build.sh heal_check allows exactly these).
#pragma once
#include <stdint.h>  // clang's own header

#ifndef KRAKEN_SCC_ABI
#define KRAKEN_SCC_ABI __attribute__((sysv_abi))
#endif

// A 16-byte slot's two words, as HealCas128 returns them (rax:rdx: two uint64_t
// members, so the System V ABI returns the struct in that register pair).
struct HealPair {
  uint64_t lo, hi;
};

extern "C" {
// One MOV load (acquire).
KRAKEN_SCC_ABI uint32_t HealLoad32(const uint32_t* p);
KRAKEN_SCC_ABI uint64_t HealLoad64(const uint64_t* p);
// One MOV store (release).
KRAKEN_SCC_ABI void HealStore64(uint64_t* p, uint64_t v);
// *p |= bits (LOCK OR); *p &= mask (LOCK AND); *p += 1 (LOCK INC).
KRAKEN_SCC_ABI void HealOr64(uint64_t* p, uint64_t bits);
KRAKEN_SCC_ABI void HealAnd64(uint64_t* p, uint64_t mask);
KRAKEN_SCC_ABI void HealInc64(uint64_t* p);
// *p += 1 (INC, no LOCK): only for a word that this CPU alone writes.
KRAKEN_SCC_ABI void HealIncLocal64(uint64_t* p);
// The old *p; *p := v if it was expected (LOCK CMPXCHG).
KRAKEN_SCC_ABI uint64_t HealCas64(uint64_t* p, uint64_t expected, uint64_t v);
// p 16-aligned: the old 16 bytes; (nlo, nhi) if they were (lo, hi) (LOCK CMPXCHG16B).
KRAKEN_SCC_ABI HealPair HealCas128(void* p, uint64_t lo, uint64_t hi, uint64_t nlo, uint64_t nhi);
// Bit k of the bitmap m set (LOCK BTS on m[k / 64]); its old value.
KRAKEN_SCC_ABI uint32_t HealBts64(uint64_t* m, uint64_t k);
// rflags, then CLI; rflags restored (POPFQ).
KRAKEN_SCC_ABI uint64_t HealIrqSave();
KRAKEN_SCC_ABI void HealIrqRestore(uint64_t rflags);
}  // extern "C"

