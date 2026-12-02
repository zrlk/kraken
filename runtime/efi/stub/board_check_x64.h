/*
 * Kraken EFI stub, x86-64: the board IOMMU check, built with
 * BOARD_IOMMU_CHECK=1 (build.sh). Implementation in board_check_x64.cc.
 */
#ifndef KRAKEN_EFI_BOARD_CHECK_X64_H_
#define KRAKEN_EFI_BOARD_CHECK_X64_H_

// Whether the image is built for the board IOMMU check (build.sh).
constexpr bool kBoardIommuCheck = KRAKEN_BOARD_IOMMU_CHECK;

// Does to the function BOARD_IOMMU_DEVICE (build.sh; default the Realtek
// 10ec:8168; the first one, or the one RTL_FUNCTION names) what the stub does to the virtio-net function it hands out:
// bus mastering off on every function, relaxed ordering and no snoop off,
// its remapping unit set up with an empty second-stage table (unless that
// unit also covers the display, which must stay as the firmware left it),
// bus mastering on, the faults polled. Then clears the screen, shows one
// summary of numbered lines (I1 ...) at twice the usual size where it
// fits, ending with PASS or the first failing line, and halts. Call it
// instead of setting up the virtio-net function, on the BSP, before the
// APs start; it does not return.
[[noreturn]] void BoardIommuCheck();

#endif  // KRAKEN_EFI_BOARD_CHECK_X64_H_
