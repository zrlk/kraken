// Kraken EFI stub, x86-64: per-CPU statistics.
//
// A statistic (a count only a report or a self-test reads) lives in one
// block per CPU, alignas(64) so that no two CPUs write one cache line,
// indexed by StatCpu(). Only its own CPU writes a block (every caller names
// its word through St() or a block indexed by StatCpu()): a count with one
// ADD to memory, written below as that instruction (StatAdd), which an
// interrupt on this CPU cannot split; a maximum with its load, compare and
// store under masked interrupts. Readers sum (or max-reduce) the blocks with OrdLoad64: a count
// read while another CPU bumps it may be behind, as with the shared counts
// before. STAT_NEG=1 (build.sh, a test build) reads CPU 0's block only, the
// negative control.
//
// Where the thread can move between StatCpu() and the write (interrupts on,
// not pinned: PSt()'s counts and maxima, the K5 kill, hand-off, trim, spawn-lat
// and refused-unmap blocks), the caller writes the named block with a locked
// Xadd64 (a maximum: a Cas64 loop) instead: if the thread has moved, the write
// lands in another CPU's block and loses no count, and only then is that line
// shared. Two StatCpu() calls in one function may name different blocks; the
// sum is the same.

#ifndef KRAKEN_EFI_STAT_X64_H_
#define KRAKEN_EFI_STAT_X64_H_

#include <stdint.h>

#include "x64.h"
#include "ord_x64.h"      // OrdLoad64, IrqSaveCli, IrqRestore
#include "smp_ord_x64.h"  // OrdStore64

#include <stddef.h>  // offsetof

// This CPU's block: by dense index (Cpu::index), as gCpus and the other
// per-CPU tables are (x64.h, kMaxCpus).
static inline uint32_t StatCpu() { return ThisCpuIndex(); }
#if defined(KRAKEN_STAT_NEG) && KRAKEN_STAT_NEG
constexpr uint32_t kStatCpus = 1;
#else
constexpr uint32_t kStatCpus = kMaxCpus;
#endif
// *c += n: one ADD with a memory destination, not locked, in the caller's
// code (no call). c is this CPU's own block: only this CPU writes it, and an
// interrupt is taken only at an instruction boundary, so no handler on this
// CPU writes it between the read and the write of the ADD. Another CPU reads
// it with OrdLoad64; an aligned quadword write is atomic (11.1.1), so it sees
// the old or the new count. "+m": the one operand is *c itself.
static inline void StatAdd(uint64_t* c, uint64_t n) {
  __asm__ volatile("addq %1, %0" : "+m"(*c) : "er"(n));
}
static inline void StatMax(uint64_t* c, uint64_t v) {
  const uint64_t rflags = IrqSaveCli();  // no handler on this CPU between the test and the store
  if (v > OrdLoad64(c)) OrdStore64(c, v);
  IrqRestore(rflags);
}
static inline uint64_t StatLoad(const uint64_t* c) { return OrdLoad64(c); }
// The sum over the first kStatCpus blocks of field f. Every block array has
// kMaxCpus entries (each CPU writes its own, StatCpu()), STAT_NEG=1 included:
// only the readers stop at kStatCpus.
template <class Block>
uint64_t StatSum(const Block (&blocks)[kMaxCpus], uint64_t Block::*f) {
  uint64_t n = 0;
  for (uint32_t i = 0; i < kStatCpus; ++i) n += StatLoad(&(blocks[i].*f));
  return n;
}

#endif  // KRAKEN_EFI_STAT_X64_H_
