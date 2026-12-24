/*
 * Kraken EFI stub, x86-64: the page-flip test image (BOARD_GFX_FLIP=1,
 * build.sh; test code, not a runtime display routine). Implementation in
 * gfx_flip_x64.cc; its ordering-critical instructions are gfx_ord_x64.asm.
 */
#ifndef KRAKEN_EFI_GFX_FLIP_X64_H_
#define KRAKEN_EFI_GFX_FLIP_X64_H_

// In SetupPciFunctions, after the remapping units are set up (with
// DMAR_ALL_UNITS=1 and no function handed out, the unit covering 00:02.0
// blocks it except for its reserved memory): finds 00:02.0, maps its
// registers and aperture pages, and registers its interrupt vector. Says
// why, and leaves the run out, if 00:02.0 is not an Intel display function.
void GfxFlipSetup();

// Before the first unit thread runs, on the BSP (interrupts masked; turned
// on for the flips only): the aperture negative and its positive partner,
// then the flips; restores the
// plane and the interrupt state the firmware left, shows the summary and
// halts. Returns at once if GfxFlipSetup left the run out.
void GfxFlipRun();

#if defined(KRAKEN_BOARD_GFX_GUC) && KRAKEN_BOARD_GFX_GUC
// BOARD_GFX_GUC=1, in place of GfxFlipRun (a test image; the product path to
// a GuC blob is IMG-B): the aperture test, then the GuC loaded into free
// stolen memory, one copy engine context drawing into the flip buffer
// through it, a flip to that buffer and back (gfx_guc_x64.inc); clears every
// GGTT entry it set, restores the plane, shows the summary and halts.
void GfxGucRun();
#elif defined(KRAKEN_BOARD_GFX_CURSOR) && KRAKEN_BOARD_GFX_CURSOR
// BOARD_GFX_CURSOR=1, in place of GfxFlipRun: the aperture test, then the
// hardware cursor in display buffer blocks plane 1 gives up, with the
// watermarks from the build (gfx_cursor_x64.inc); restores both, shows the
// summary and halts.
void GfxCursorRun();
#if defined(KRAKEN_GB3_SRC) && KRAKEN_GB3_SRC == 1
// BOARD_GFX_CURSOR_SRC=1: GfxCursorRun returns with the handler moving the
// cursor by the pointer mailbox; this prints the pointer's state (position,
// buttons, reports, clamps) when the run ends.
void GfxCursorReport();
#endif
#endif
#if defined(KRAKEN_GB7_KEYS) || defined(KRAKEN_GB7_WM_MBOX)
#include <stdint.h>

// GB7_KEYS=1: at the unit's exit, waits (parked) until the console thread
// has torn the window test down, so that the unit's end does not stop it
// half way (gfx_guc_x64.inc).
void GfxConsoleWait(uint64_t status);
#endif

// GB_FORCE_DSM=1 (QEMU rows only): the stolen pages the tests may take
// (gfx_flip_x64.cc InReserved) are only those the firmware's memory map gives
// as conventional or boot-services memory, which nothing uses after the
// hand-over once the frames leave them out (frame_alloc_x64.cc, at its end);
// true for any other page (loader, runtime-services, ACPI, reserved).
#if defined(KRAKEN_GB_FORCE_DSM) && KRAKEN_GB_FORCE_DSM
#include <stdint.h>
bool FrameForcedDsmUnusable(uint64_t pa);
#define KRAKEN_DSM_FORCED_OUT(pa) FrameForcedDsmUnusable(pa)
#else
#define KRAKEN_DSM_FORCED_OUT(pa) false
#endif
// GB_FORCE_DSM=1 (QEMU rows only): BuildBuffer fills B's pages after the
// first through the pages themselves when they are identity-mapped
// write-back (RAM kept out of the frames, frame_alloc_x64.cc), as it does
// with B in RAM; the first page still goes through the aperture. Otherwise
// only the first page is filled (each aperture store is one message to the
// device model). x64_mmu.h: IdentityMappedWriteBack.
#if defined(KRAKEN_GB_FORCE_DSM) && KRAKEN_GB_FORCE_DSM
bool IdentityMappedWriteBack(uint64_t lo, uint64_t hi);
#define KRAKEN_FDSM_B_PHYS(base, n) IdentityMappedWriteBack((base), (base) + ((n) << 12))
#else
#define KRAKEN_FDSM_B_PHYS(base, n) false
#endif

#endif  // KRAKEN_EFI_GFX_FLIP_X64_H_
