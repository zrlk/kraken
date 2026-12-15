// Kraken EFI stub, x86-64: per-CPU statistics.
//
// A statistic (a count only a report or a self-test reads) lives in one
// block per CPU, alignas(64) so that no two CPUs write one cache line,
// indexed by StatCpu(). Only its own CPU writes a block, with a plain add:
// every writer runs in a kernel routine or with interrupts off, a routine is
// not preempted (thread_x64.cc, ThreadPreemptCheck), and a count an interrupt handler may
// bump is bumped with interrupts off, so nothing else on the CPU writes the
// block between the load and the store.
// Readers sum (or max-reduce) the blocks with relaxed loads: a count read
// while another CPU bumps it may be behind, as with the shared counts
// before. STAT_NEG=1 (build.sh, a test build) reads CPU 0's block only, the
// negative control.

#ifndef KRAKEN_EFI_STAT_X64_H_
#define KRAKEN_EFI_STAT_X64_H_

#include <stdint.h>

#include "x64.h"

#include <stddef.h>  // offsetof

// This CPU's block: by dense index (Cpu::index), as gCpus and the other
// per-CPU tables are (x64.h, kMaxCpus).
static inline uint32_t StatCpu() { return ThisCpuIndex(); }
#if defined(KRAKEN_STAT_NEG) && KRAKEN_STAT_NEG
constexpr uint32_t kStatCpus = 1;
#else
constexpr uint32_t kStatCpus = kMaxCpus;
#endif
static inline void StatAdd(uint64_t* c, uint64_t n) {
  __atomic_store_n(c, __atomic_load_n(c, __ATOMIC_RELAXED) + n, __ATOMIC_RELAXED);
}
static inline void StatMax(uint64_t* c, uint64_t v) {
  if (v > __atomic_load_n(c, __ATOMIC_RELAXED)) __atomic_store_n(c, v, __ATOMIC_RELAXED);
}
static inline uint64_t StatLoad(const uint64_t* c) { return __atomic_load_n(c, __ATOMIC_RELAXED); }

#endif  // KRAKEN_EFI_STAT_X64_H_
