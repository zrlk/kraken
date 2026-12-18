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
#endif

#endif  // KRAKEN_EFI_GFX_FLIP_X64_H_
