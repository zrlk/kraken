/*
 * Kraken EFI stub, x86-64: the 2 MiB frame allocator over every block of
 * conventional memory.
 *
 * The frames: FrameAllocInit walks the memory map InitMMU kept (the one
 * ExitBootServices accepted) once and takes every EfiConventionalMemory
 * range, and only those: boot-services and loader ranges still hold the
 * image, the memory map's buffer and (very likely) the live page tables,
 * so reclaiming them is a later step with its own exclusion set. From each
 * range it removes the bump's block (AllocatePages, x64_mmu.h) rounded out
 * to 2 MiB and the first 2 MiB of RAM (page 0 and the AP bootstrap at
 * 0x8000), and keeps the 2 MiB-aligned interior of what is left as a block
 * of frames. A block whose interior is not all identity-mapped,
 * writable and write-back (IdentityMappedWriteBack) is dropped; so are the
 * smallest blocks past kMaxFrameBlocks. Every drop is counted and printed
 * in the boot line "frames: …". Adjacent conventional ranges are not
 * merged (each keeps its own interior) [a later step if a map needs it].
 *
 * Frame i is the i-th 2 MiB frame counting up from the lowest block, so a
 * higher index is a higher address; frames are handed out highest first
 * (the low ones stay for the bump and for whoever needs memory below
 * 4 GiB). A frame's contents are NOT zeroed: the caller zeroes it before
 * anyone else can read it (PageAlloc zeroes each page it hands out).
 *
 * Concurrency contract (any CPU, any number at once, interrupts on or off;
 * no lock, so an interrupt handler may call these too):
 * - gFree counts the frames neither handed out nor being taken. A take
 *   first reserves one by a compare-and-swap that decrements gFree (a unit
 *   take only while gFree stays at or above the reserve's frames after the
 *   decrement: take-under-check, so unit takes never enter the reserve),
 *   then searches the handed-out bitmap from the top for a clear bit and
 *   claims it with an atomic fetch-or; if the old bit was already set
 *   (another CPU claimed it first) it searches on. The search terminates:
 *   clear bits = gFree + takes that reserved but have not claimed + frees
 *   that cleared but have not counted, so a reserved take always has a
 *   clear bit to find (it may rescan from the top when a bit is cleared
 *   behind it).
 * - A free tests and clears the frame's bit in one fetch-and and is
 *   refused, with nothing changed, if the old bit was clear (of two frees
 *   of one frame exactly one is accepted); then it increments gFree
 *   (release). It is also refused for an unaligned address, an address in
 *   no block, and a frame PageAlloc has split into pages (a split frame
 *   stays split; its pages go back to PageAlloc one by one).
 * The reserve: ReserveBytes (page_alloc_x64.h) of the frames' bytes, in
 * whole frames, rounded down. Kernel takes (FrameAlloc) may use it.
 *
 * AArch64: the twin (page_a64's allocator) is a follow-up, with the same
 * Conventional-only rule for the arm EFI path.
 */
#ifndef KRAKEN_EFI_FRAME_ALLOC_X64_H_
#define KRAKEN_EFI_FRAME_ALLOC_X64_H_

#include <stdint.h>  // clang's own header

constexpr uint64_t kFrameBytes = uint64_t{1} << 21;  // 2 MiB
constexpr uint32_t kMaxFrameBlocks = 64;

/* Builds the block table and the bitmaps (from AllocatePages) and prints
   the boot line. Once, on the BSP, after InitMMU and MirrorLowerHalf and
   before PageAllocInit. */
void FrameAllocInit();

/* A frame's first byte for the kernel (may use the reserve), or 0 if no
   frame is free. The contents are not zeroed. */
uint64_t FrameAlloc();

/* The boot carve (stub_x64.cc), for per-CPU memory set up before the APs
   start (stacks, the TSS page, the early slab, the XSAVE area): `pages`
   zeroed, identity-mapped 4 KiB pages, contiguous, from the current frame
   (FrameAlloc; a new one when the rest is too short, the old one's tail
   left unused), never given back. If no frame is free, or pages exceed a
   frame, the bump (AllocatePages) serves the request, counted on the boot
   line "carve: …" (BootCarveReport). On the BSP only, after
   FrameAllocInit, before WakeupAPs. */
uint64_t BootCarvePages(uint64_t pages);
void BootCarveReport();

/* A frame for a unit's request, or 0 (nothing changed) when taking it
   would leave fewer free frames than the reserve. Not zeroed. */
uint64_t FrameAllocForUnit();

/* A frame taken for good, as FrameAlloc (may use the reserve; 0 if no
   frame is free; not zeroed), marked permanent before it is returned: from
   then on FrameFreeChecked refuses it, so a stray free of memory that stays
   in use (the boot carve's frames) cannot hand it out again. */
uint64_t FrameAllocPermanent();

/* Gives back a frame FrameAlloc or FrameAllocForUnit handed out: false
   (nothing changed) if pa is not 2 MiB-aligned, lies in no block, is not
   handed out (already free), was split by PageAlloc, or was taken by
   FrameAllocPermanent. [[nodiscard]]: a caller must look at the result. */
[[nodiscard]] bool FrameFreeChecked(uint64_t pa);

/* Whether pa lies in a frame of some block (O(log blocks)). */
bool InFrameBlock(uint64_t pa);

/* For PageAlloc (page_alloc_x64.h), which splits frames into pages. */
/* The number of frames (fixed at FrameAllocInit). */
uint64_t FrameCount();
/* Free frames now (not handed out, not being taken). Any CPU; a snapshot. */
uint64_t FramesFree();
/* The index (0 .. FrameCount()-1) of the frame holding pa in *f, or false if
   pa lies in no block. O(log blocks). */
bool FrameIndexOf(uint64_t pa, uint64_t* f);
/* Marks a handed-out frame (FrameAlloc's result) as split into pages: from
   then on FrameFreeChecked refuses it and it is never handed out again
   (a split frame stays split for good). PANIC if it is not handed out. */
void FrameSetSplit(uint64_t pa);
/* Whether frame f is split. */
bool FrameIsSplit(uint64_t f);

struct FrameAllocCounts {
  uint64_t blocks, frames, reserve_frames, free_frames;
  uint64_t dropped_max, dropped_not_wb, short_ranges;
  uint64_t allocs, frees, refused, unit_refused, rescans, permanent;
  uint64_t lowest, highest_end;  // the first frame's byte, one past the last
};
FrameAllocCounts FrameAllocGetCounts();

#if defined(KRAKEN_FRAME_SELFTEST) && KRAKEN_FRAME_SELFTEST
/* The frame self-test (build.sh FRAME_SELFTEST=1, or 2 for the negative
   control, whose bitmap and count updates are plain test-then-write with a
   widened window; qemu_smoke.py --frame-test): on the BSP after the APs are
   up, (a) alloc/free/realloc, (b) refusals, (c) a multi-CPU race, (d) the
   reserve edge, (e) coverage and one owner per byte; each prints
   'frames: <check>: ok' or ': FAILED', then 'frames: self-test ok' or
   'frames: self-test FAILED (n)'. aps: the APs waiting in FrameSelfTestAp. */
void FrameSelfTest(uint32_t aps);
/* An AP's part of steps (c) and (d); returns when the step is done or
   skipped. */
void FrameSelfTestAp();
#endif

/* DOMAINS (build.sh DOMAINS=1; domain_x64.h): the record space's frames come
   from this allocator, so the boot hook that sets it up sits here, at the
   end, where it moves no line of the files that include it (byte-equal: without
   KRAKEN_DOMAINS the hook is an empty statement and no object changes). */
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
void DomainInit();  // domain_x64.h
#define KRAKEN_DOMAINS_INIT_HOOK() DomainInit()
#else
#define KRAKEN_DOMAINS_INIT_HOOK() ((void)0)
#endif

// GB_FORCE_DSM=1 (QEMU rows only): FrameAllocInit also leaves the display
// function's stolen memory out of its frames (frame_alloc_x64.cc, at its end).
#if defined(KRAKEN_GB_FORCE_DSM) && KRAKEN_GB_FORCE_DSM
uint32_t FrameExcludeForcedDsm(uint64_t (*x)[2]);
#define KRAKEN_FRAME_EXCLUSIONS 3
#define KRAKEN_FRAME_EXCLUDE_DSM(x) FrameExcludeForcedDsm(x)
#else
#define KRAKEN_FRAME_EXCLUSIONS 2
#define KRAKEN_FRAME_EXCLUDE_DSM(x) 2u
#endif

#endif  // KRAKEN_EFI_FRAME_ALLOC_X64_H_
