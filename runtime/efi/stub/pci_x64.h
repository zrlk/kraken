/*
 * Kraken EFI stub, x86-64: the PCI functions the stub sets up for raw units,
 * and the page attribute table their uncached mappings rely on. So far one
 * kind of function: a modern virtio-net device (FindVirtioNet), whose
 * registers the stub maps uncached and describes to the unit. Implementation
 * in pci_x64.cc.
 */
#ifndef KRAKEN_EFI_PCI_X64_H_
#define KRAKEN_EFI_PCI_X64_H_

#include <stdint.h>  // clang's own header

#include "start.h"  // kSccVirtioNetNotifyStride

// Sets this CPU's IA32_PAT to its power-up value (SetPat). PAT is per CPU,
// so every CPU calls it: the BSP before it maps anything uncached, each AP
// first thing in CpuEntryPoint. Returns the value it found.
uint64_t SetPat();

// The values of IA32_PAT after power-up or reset (Intel SDM vol. 3A,
// 14.12.4, Table 14-12): PA0..PA7 = WB, WT, UC-, UC, WB, WT, UC-, UC. The
// stub maps device registers with PCD = 1, PWT = 1 and PAT = 0, which
// selects PA3: UC, whatever the MTRRs say for the range (14.12.3, Table 14-7
// for how PAT and MTRR types combine; UC wins).
constexpr uint64_t kPatPowerUp = 0x0007040600070406ull;

// A PCI function: its segment group and its bus, device and function
// numbers.
struct PciFunctionId {
  uint16_t segment;
  uint8_t bus, dev, fn;
};

// What WalkPci saw.
struct PciWalk {
  uint64_t functions;  // functions found
  uint64_t mastering;  // of them, with bus mastering on (now off)
  uint64_t found;      // functions with the vendor and device asked for
  PciFunctionId target;  // the first of them
  bool have_display;
  PciFunctionId display;  // the first display controller (class 03h)
  bool have_xhci;
  PciFunctionId xhci;  // the first xHCI USB controller (class 0C0330h)
};

// Maps the ECAM ranges of the MCFG table uncached, then walks every
// function, turning its bus mastering off (no DMA before the IOMMU is set
// up), and records the first function with the vendor and device asked for
// and the first display controller. Says how many functions it found and
// how many had bus mastering on.
void WalkPci(uint16_t vendor, uint16_t device, PciWalk* w);

// A PCI Express function's Device Control register before and after
// KeepRequestsOrderedAndSnooped; present is false without the capability.
struct PcieDeviceControl {
  bool present;
  uint16_t before, after;
};

// Clears Enable Relaxed Ordering and Enable No Snoop in f's Device Control
// register, if f has a PCI Express capability, and says what it did.
PcieDeviceControl KeepRequestsOrderedAndSnooped(const PciFunctionId& f);

// One virtio structure the device's capability list names (virtio 1.2,
// 4.1.4): where it lies in the BAR.
struct VirtioPciRegion {
  uint64_t offset;  // within the BAR
  uint64_t length;  // bytes
};

// A modern virtio-net function (vendor 0x1af4, device 0x1041; virtio 1.2,
// 4.1.2.1) as FindVirtioNet found and set it up. Its four structures lie in
// BAR 4, which QEMU's virtio-pci gives them (hw/virtio/virtio-pci.c:
// modern_mem_bar_idx = 4, a 64-bit prefetchable memory BAR), and which the
// stub maps uncached at its own address: virtual address = physical
// address, for the whole BAR.
struct VirtioNetFn {
  uint16_t segment;  // its PCI segment group
  uint8_t bus, dev, fn;
  uint64_t cfg;       // its configuration space (its ECAM page), uncached
  uint64_t bar;       // BAR 4's address
  uint64_t bar_size;  // BAR 4's size in bytes, a power of two >= 4096
  VirtioPciRegion common, notify, isr, device;
  uint32_t notify_off_multiplier;
  uint8_t mac[6];  // from device configuration (virtio 1.2, 5.1.4)
};

// The queue notify stride the stub accepts, the stride of the carved
// package's notify block (start.h): a function whose notify_off_multiplier
// differs is refused. It is QEMU's default (4; 0x1000 with page-per-vq=on).
constexpr uint32_t kVirtioNetNotifyStride = kSccVirtioNetNotifyStride;

// Walks PCI configuration space through ECAM (the ACPI MCFG table, gMcfg)
// for the first modern virtio-net function, and sets it up: BAR 4 sized and
// mapped uncached, memory decoding on, bus mastering off (StartBusMastering
// turns it on later), its virtio
// structures found and checked, its MAC address read. Says on the display
// what it found, or why it refused the function. Returns whether *out
// describes a usable function. The ECAM ranges are remapped uncached on the
// way, and every function the walk finds, chosen or not, has its bus
// mastering turned off (so no DMA before the IOMMU is set up). Call it once, on the BSP, after SetPat and before the APs start, so
// that nothing else changes the page tables meanwhile.
bool FindVirtioNet(VirtioNetFn* out);

// The configuration space (ECAM page) of the function at segment, bus,
// device and function, as FindVirtioNet mapped it, or 0 if no MCFG range
// covers it. Valid after FindVirtioNet.
uint64_t EcamFunction(uint16_t segment, uint8_t bus, uint8_t dev, uint8_t fn);

// Turns bus mastering on for the function at segment, bus, device and
// function, and for every bridge between it and the root of its ECAM range.
// Call it only once the IOMMU translates the function's DMA (SetupDMAR):
// before that its DMA would reach memory untranslated.
struct BusMastering {
  uint16_t command;  // the function's command register afterwards
  uint64_t bridges;  // bridges turned on above it
};
BusMastering StartBusMastering(uint16_t segment, uint8_t bus, uint8_t dev, uint8_t fn);

// Maps device registers [lo, hi) uncached at their own addresses, as
// FindVirtioNet maps a BAR, and flushes the TLBs and caches.
void MapDeviceRegisters(uint64_t lo, uint64_t hi);

#endif  // KRAKEN_EFI_PCI_X64_H_
