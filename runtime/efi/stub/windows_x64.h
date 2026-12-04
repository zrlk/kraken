/*
 * Kraken EFI stub, x86-64: the fixed address windows of a raw unit's
 * memory, each with its named base and limit.
 *
 * Thread-private memory is in the upper half (bit 47 set: not mirrored,
 * never coloured; start.h, "Placement"), in two disjoint windows, each with
 * its own bump allocator, apart from the kernel's upper-half allocations
 * (AllocateUpperVirtualAddress, PML4 entry 256: kernel stacks, device
 * windows):
 *
 * - the TCB window holds every thread's TCB (with its XSAVE area), and
 *   nothing else;
 * - the stack window holds the stack pool (stack_x64.h) and every tier-2
 *   stack reservation, and nothing else.
 *
 * So a TCB never lies inside a stack range, and a stack range never inside
 * another region.
 *
 * The unit's image has its own window in the lower half (kUnitWindowBase).
 */
#ifndef KRAKEN_EFI_WINDOWS_X64_H_
#define KRAKEN_EFI_WINDOWS_X64_H_

#include <stdint.h>  // clang's own header

/* The TCB window: PML4 entry 258, 1 GiB. A TCB takes at most a few pages
   (sizeof(SccTcb) and the XSAVE area: under 16 KiB even with AMX state), so
   it holds tens of thousands. */
constexpr uint64_t kTcbWindowBase = 0xFFFF810000000000ULL;
constexpr uint64_t kTcbWindowLimit = kTcbWindowBase + (uint64_t{1} << 30);
/* The stack window: PML4 entry 260, 512 GiB (the whole entry): the stack
   pool and, per thread that grows past the tier-1 sizes, one reservation of
   the stack cap and a guard page. */
constexpr uint64_t kStackWindowBase = 0xFFFF820000000000ULL;
constexpr uint64_t kStackWindowLimit = kStackWindowBase + (uint64_t{1} << 39);

/* The unit window, lower half: the raw unit's image (its code, read-only
   data, routine table and writable segment) is mapped from its base b0 =
   kUnitWindowBase (LoadRawUnit), not at addresses of the shared lower-half
   bump allocator (AllocateVirtualAddress), whose order of use decides where
   things land. b0 is 2^41 aligned (granule aligned for any segment
   alignment the loader accepts, at most 2^30); the window's 8 GiB hold any
   unit the loader accepts (vaddr and memsz at most 2^32 each), and its end
   is below 2^44 - 4096 (shared memory stays clear of the colour boundary);
   it lies above the identity-mapped RAM (InitMMU checks it) and below the
   bump allocator's start (x64_mmu.cc checks it). One unit at a time.

   The certified statement's premise is env.base = b0 until the shift lemma
   lets a certificate hold at every admissible base: this constant must not
   change without a matching change to the certificates. */
constexpr uint64_t kUnitWindowBase = 0x00000A0000000000ULL;
constexpr uint64_t kUnitWindowBytes = uint64_t{1} << 33;
static_assert(kUnitWindowBase % (uint64_t{1} << 30) == 0);
static_assert(kUnitWindowBase + kUnitWindowBytes <= (uint64_t{1} << 44) - 4096);

/* `pages` pages of fresh virtual addresses in the window, unmapped; a
   window that is full is a PANIC. */
uint64_t AllocateTcbWindow(uint64_t pages);
uint64_t AllocateStackWindow(uint64_t pages);

#endif  // KRAKEN_EFI_WINDOWS_X64_H_
