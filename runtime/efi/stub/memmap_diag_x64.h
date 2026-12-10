/*
 * Kraken EFI stub, x86-64, only with MEMMAP_DIAG=1 (build.sh): the memory
 * map diagnostic screen. Implementation in memmap_diag_x64.cc.
 */
#ifndef KRAKEN_EFI_MEMMAP_DIAG_X64_H_
#define KRAKEN_EFI_MEMMAP_DIAG_X64_H_

// Clears the screen and prints, on one screen and on the serial port:
// - the memory map that ExitBootServices accepted (InitMMU), sorted by base,
//   with adjacent blocks of the same class merged (class, base, pages; loader
//   and boot services code and data and conventional memory are one class,
//   "ram");
// - the MTRRs: capabilities, default type, the 11 fixed-range MSRs, and each
//   variable range's start, size and type;
// - IA32_PAT, as the firmware left it;
// - a line saying whether every page of usable RAM at or above 4 GiB has
//   MTRR type WB.
// Then halts with interrupts masked. Call it from Handoff on the BSP, before
// CheckMtrrs (which may refuse) and before ProgramPat changes IA32_PAT.
[[noreturn]] void MemMapDiagScreen();

#endif  // KRAKEN_EFI_MEMMAP_DIAG_X64_H_
