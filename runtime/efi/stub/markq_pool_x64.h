// Kraken EFI stub, x86-64: the marker's chunk pool, its image condition and
// the self-test's hooks (markq_x64.h declares the pool's interface).
// Untrusted.
#ifndef KRAKEN_EFI_MARKQ_POOL_X64_H_
#define KRAKEN_EFI_MARKQ_POOL_X64_H_

#include <stdint.h>  // clang's own header

#include "markq_x64.h"

// The pool is compiled in every marker image (KRAKEN_MARKER).
#if defined(KRAKEN_MARKER) && KRAKEN_MARKER
#define KRAKEN_MARKQ_POOL 1
#else
#define KRAKEN_MARKQ_POOL 0
#endif

#if KRAKEN_MARKQ_POOL
uint64_t MarkPoolReservePages(uint32_t cpus);  // side-map slot kSmMarkQ's pages (sidemap_x64.cc's Size)
uint64_t MarkPoolChunks();                     // chunks the pool holds (the reserve plus this cycle's grown)
uint64_t MarkPoolEmptyCount();                 // a walk of the empty list (quiescent callers only)
uint64_t MarkPoolGrownTotal();                 // frames taken since boot
MarkChunk* MarkPoolTakeListed();               // an empty chunk from the list only (never grows: any context); nullptr if dry
#if defined(KRAKEN_MARKQ_SELFTEST) && KRAKEN_MARKQ_SELFTEST == 1
// The self-test's hooks (markq_selftest_x64.cc; its entry points are in
// debug.h, KRAKEN_MARKQ_SELFTEST_RUN/AP).
void MarkPoolSetPopHook(void (*hook)(void* head, uint64_t ptr, uint64_t tag));
void* MarkPoolEmptyHead();
#endif
#endif

#endif  // KRAKEN_EFI_MARKQ_POOL_X64_H_
