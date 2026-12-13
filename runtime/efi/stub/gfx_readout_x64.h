/*
 * Kraken EFI stub, x86-64: the GFX read-out image (BOARD_GFX_READOUT=1,
 * build.sh). Implementation in gfx_readout_x64.cc; what is read and printed
 * is decided in gfx_readout_core.h.
 */
#ifndef KRAKEN_EFI_GFX_READOUT_X64_H_
#define KRAKEN_EFI_GFX_READOUT_X64_H_

#include "gfx_readout_core.h"

// Whether the image is built for the GFX read-out (build.sh).
constexpr bool kBoardGfxReadout = KRAKEN_BOARD_GFX_READOUT;

// The GOP state InitVideo records before ExitBootServices (debug.cc).
extern gfxro::GopInfo gGfxGop;

// Reads the display, GT and remapping-unit state of 00:02.0 as the firmware
// left it and shows it on three held pages, then halts. It writes no device
// register and no configuration space: the only stores are to the kernel's
// page tables (uncached mappings for the reads) and to the framebuffer
// (the console). Call it first in SetupPciFunctions, on the BSP, before the
// APs start and before anything sets up a device or a remapping unit.
[[noreturn]] void BoardGfxReadout();

#endif  // KRAKEN_EFI_GFX_READOUT_X64_H_
