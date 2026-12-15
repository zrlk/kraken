/*
 * Kraken EFI stub, x86-64: the GFX read-out images' device accesses, the
 * routines of gfx_mmio_x64.asm (NASM; each one's instruction and the SDM
 * cites are there).
 */
#ifndef KRAKEN_EFI_GFX_MMIO_X64_H_
#define KRAKEN_EFI_GFX_MMIO_X64_H_

#include <stdint.h>  // clang's own header

#include "runtime_x64.h"  // KRAKEN_SCC_ABI

extern "C" {
KRAKEN_SCC_ABI uint32_t GfxRoLoad32(uint64_t p);
KRAKEN_SCC_ABI uint64_t GfxRoLoad64(uint64_t p);
KRAKEN_SCC_ABI void GfxRoPut32(uint64_t p, uint32_t v);
}  // extern "C"

#endif  // KRAKEN_EFI_GFX_MMIO_X64_H_
