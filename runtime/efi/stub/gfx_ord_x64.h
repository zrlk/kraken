/*
 * Kraken EFI stub, x86-64: the page-flip test image's ordering-critical
 * instructions, the routines of gfx_ord_x64.asm (NASM; each one's
 * instructions and their SDM cites are there).
 */
#ifndef KRAKEN_EFI_GFX_ORD_X64_H_
#define KRAKEN_EFI_GFX_ORD_X64_H_

#include <stdint.h>  // clang's own header

#include "runtime_x64.h"  // KRAKEN_SCC_ABI

extern "C" {
KRAKEN_SCC_ABI uint32_t GfxMmioRead32(uint64_t p);
KRAKEN_SCC_ABI void GfxMmioWrite32(uint64_t p, uint32_t v);
KRAKEN_SCC_ABI void GfxMmioWrite64(uint64_t p, uint64_t v);
KRAKEN_SCC_ABI void GfxWcFillSfence(uint64_t dst, uint64_t pattern, uint64_t words);
KRAKEN_SCC_ABI void GfxFillFlushPage(uint64_t page, uint64_t pattern);
KRAKEN_SCC_ABI uint32_t GfxFlushRead32(uint64_t p);
// Assembled only with BOARD_GFX_GUC=1 (build.sh: -dKRAKEN_GFX_GUC).
KRAKEN_SCC_ABI void GfxWcCopySfence(uint64_t dst, uint64_t src, uint64_t words);
}  // extern "C"

#endif  // KRAKEN_EFI_GFX_ORD_X64_H_
