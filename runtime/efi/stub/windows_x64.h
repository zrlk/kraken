/*
 * Kraken EFI stub, x86-64: the fixed address windows of a raw unit's
 * memory, each with its named base and limit.
 *
 * Threads' stacks are in the upper half (bit 47 set: not mirrored, never
 * coloured; start.h, "Placement"), in the stack window, which holds the
 * stack pool (stack_x64.h) and every tier-2 stack reservation and nothing
 * else, with its own bump allocator, apart from the kernel's upper-half
 * allocations (AllocateUpperVirtualAddress, PML4 entry 256: kernel stacks,
 * device windows). So a stack range never lies inside another region.
 *
 * In the lower half, each with its own window: the unit's image
 * (kUnitWindowBase) and the threads' slots (kSlotWindowBase), each holding
 * a TCB with its XSAVE area at kTcbPrefix bytes into the slot, which a
 * ThreadId names with a colour.
 */
#ifndef KRAKEN_EFI_WINDOWS_X64_H_
#define KRAKEN_EFI_WINDOWS_X64_H_

#include <stdint.h>  // clang's own header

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

/* Colour (start.h, "Placement"): bits 46:44 of a lower-half reference. The
   lower half is mirrored with period 2^44 (x64_mmu.h, MirrorLowerHalf), so
   a | c << 44 for c = 0..7 are the same memory. */
constexpr uint64_t kColourShift = 44;
constexpr uint64_t kColours = 8;
constexpr uint64_t kColourMask = (kColours - 1) << kColourShift;
static_assert(kColourMask == 0x0000700000000000ULL);

/* Where the lower-half bump allocator (AllocateVirtualAddress) starts. */
constexpr uint64_t kLowerBumpStart = 0x00000B0000000000ULL;

/* The slot window, lower half (PML4 entry 21), 512 GiB: every thread's slot,
   kSlotStride bytes apart and kSlotStride aligned, and nothing else. Slot i
   starts at kSlotWindowBase + i * kSlotStride, and slots are handed out in
   order (runtime_x64.cc, AllocSlot). A slot holds, from its start: the
   prefix (kTcbPrefix bytes), whose last word, at tcb - 8, is the TCB's
   object header and whose words below it are the trace words of a spawned
   thread's argument words (scc's allocF layout, Scc/Lower/Runtime.lean:
   [trace][header][scalars]); then the TCB, with its XSAVE area and the
   kernel's stack state (AllocThread), so the TCB is the object
   scc_rt_alloc_tcb returns. Only the pages that hold the prefix and the TCB
   are mapped, with pages from the page allocator, when the slot is handed
   out; the rest of the stride is never mapped, so a slot's neighbours are
   guard pages. A TCB takes under 16 KiB - kTcbPrefix even with AMX state,
   so the window holds 2^25 slots. Slots never move and are not reused, so
   a ThreadId (the TCB's address with a colour, start.h) names its slot for
   good. Between the unit window and the bump allocator, below 2^44 - 4096,
   and above the identity-mapped RAM (InitMMU checks the unit window, below
   it). The AArch64 twin keeps its records in the upper half
   (thread_a64.h), with the same prefix. */
constexpr uint64_t kSlotWindowBase = 0x00000A8000000000ULL;
constexpr uint64_t kSlotWindowBytes = uint64_t{1} << 39;
constexpr uint64_t kSlotStride = uint64_t{1} << 14;
constexpr uint64_t kTcbPrefix = 256;
static_assert(kSlotWindowBase % (uint64_t{1} << 30) == 0);
static_assert(kSlotWindowBase >= kUnitWindowBase + kUnitWindowBytes);
static_assert(kSlotWindowBase + kSlotWindowBytes <= kLowerBumpStart);
static_assert(kSlotWindowBase + kSlotWindowBytes <= (uint64_t{1} << 44) - 4096);
static_assert(kTcbPrefix % 64 == 0 && kTcbPrefix < kSlotStride);

/* `pages` pages of fresh virtual addresses in the stack window, unmapped;
   a window that is full is a PANIC. (The slot window has no bump allocator:
   AllocSlot hands out its slots by index.) */
uint64_t AllocateStackWindow(uint64_t pages);

#endif  // KRAKEN_EFI_WINDOWS_X64_H_
