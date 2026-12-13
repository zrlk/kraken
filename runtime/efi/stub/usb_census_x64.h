/*
 * Kraken EFI stub, x86-64: the board USB census (B-U1), built with
 * BOARD_USB_CENSUS=1 (build.sh; only together with BOARD_IOMMU_CHECK=1).
 * A test image for a machine read off its screen: what the firmware
 * enumerated on USB, and what every xHCI controller (class 0C0330h) shows
 * in its registers, before and after the hand-off from the firmware and
 * after a controller reset. Implementation in usb_census_x64.cc.
 */
#ifndef KRAKEN_EFI_USB_CENSUS_X64_H_
#define KRAKEN_EFI_USB_CENSUS_X64_H_

#include <efi.h>

#include "pci_x64.h"

#if !defined(KRAKEN_BOARD_USB_CENSUS)
#error "build with runtime/efi/build.sh: it says whether the USB census is built"
#endif

// Whether the image is built with the USB census (build.sh).
constexpr bool kBoardUsbCensus = KRAKEN_BOARD_USB_CENSUS;

// Before ExitBootServices, with boot services: records, as text lines for
// page 0, the device path of the device this image was loaded from, and
// every handle with the USB I/O protocol (its device descriptor's IDs and
// class, its first interface's class, its device path). Uses only boot
// services; touches no device register. Call it from efi_main before the
// memory map is taken.
void UsbCensusBeforeExit(EFI_HANDLE image, EFI_SYSTEM_TABLE* st);

// After ExitBootServices, from the board check, right after its PCI walk
// (bus mastering off everywhere) and before anything writes a VT-d or a
// device register: shows page 0 (above), one page per xHCI controller
// (read-only, then the hand-off), the live port table, and the controllers'
// reset, each page held with a countdown. Returns to the board check.
void UsbCensus();

#endif  // KRAKEN_EFI_USB_CENSUS_X64_H_
