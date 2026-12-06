/*
 * Kraken EFI stub, x86-64: the PCI functions the stub sets up for raw units
 * (their uncached mappings rely on IA32_PAT, kKrakenPat in x64.h). Two kinds
 * of function: a modern virtio-net device (FindVirtioNet) and a Realtek
 * RTL8168 NIC (FindRtl8168), whose registers the stub maps uncached and
 * describes to the unit. Implementation in pci_x64.cc.
 */
#ifndef KRAKEN_EFI_PCI_X64_H_
#define KRAKEN_EFI_PCI_X64_H_

#include <stdint.h>  // clang's own header

#include "start.h"  // kSccVirtioNetNotifyStride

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
  PciFunctionId target;  // the first of them, or the selected function
  bool have_target;      // target is a function the walk found
  bool target_matches;   // target has the vendor and device asked for
  bool have_display;
  PciFunctionId display;  // the first display controller (class 03h)
  bool have_xhci;
  PciFunctionId xhci;  // the first xHCI USB controller (class 0C0330h)
};

// Maps the ECAM ranges of the MCFG table uncached, then walks every
// function, turning its bus mastering off (no DMA before the IOMMU is set
// up), and records the first function with the vendor and device asked for
// and the first display controller. Says how many functions it found and
// how many had bus mastering on. With `select`, target is that address
// instead, whatever is there (have_target and target_matches say what);
// without, have_target and target_matches are both found != 0.
void WalkPci(uint16_t vendor, uint16_t device, PciWalk* w,
             const PciFunctionId* select = nullptr);

// The function the build names for the RTL8168 (build.sh, RTL_FUNCTION),
// or nullptr if it names none (then the first 10ec:8168 is taken).
const PciFunctionId* RtlFunctionSelector();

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
// mastering turned off (so no DMA before the IOMMU is set up). Call it once, on the BSP, after ProgramPat (stub_x64.cc) and before the APs start, so
// that nothing else changes the page tables meanwhile.
bool FindVirtioNet(VirtioNetFn* out);

// A Realtek RTL8168 function (10ec:8168) as FindRtl8168 found and set it
// up: its registers lie in BAR 2, a 64-bit memory BAR (BAR 0 is its port
// I/O BAR, BAR 4 its MSI-X table), which the stub maps uncached at its own
// address.
struct Rtl8168Fn {
  uint16_t segment;  // its PCI segment group
  uint8_t bus, dev, fn;
  uint64_t cfg;       // its configuration space (its ECAM page), uncached
  uint64_t bar;       // BAR 2's address
  uint64_t bar_size;  // BAR 2's size in bytes, a power of two >= 4096
};

// Walks PCI configuration space as FindVirtioNet does, for the function
// `select` (RtlFunctionSelector), or for the first 10ec:8168 without one,
// and sets it up: BAR 2 sized and mapped uncached, memory decoding on, I/O
// decoding and bus mastering off (StartBusMastering turns that on later),
// relaxed ordering and no snoop off. Writes no device register. Says on the
// display which function it chose, and refuses it (returns false) if it is
// not a 10ec:8168, has no MSI capability, or its BAR 2 is not usable. Same rules for calling it as
// FindVirtioNet; call one of the two, once.
bool FindRtl8168(const PciFunctionId* select, Rtl8168Fn* out);

// The configuration space (ECAM page) of the function at segment, bus,
// device and function, as FindVirtioNet mapped it, or 0 if no MCFG range
// covers it. Valid after WalkPci (FindVirtioNet, FindRtl8168).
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

// The offset of the capability `id` in f's capability list, or 0 if f has
// none. Valid after WalkPci.
uint8_t FindCapability(const PciFunctionId& f, uint8_t id);

// f's MSI as EnableMsi left it (PCI Express Base Specification 6.0, 7.7.1).
struct MsiState {
  uint8_t cap;       // the MSI capability's offset; 0: f has none (nothing done)
  uint16_t control;  // Message Control afterwards
  uint64_t address;  // Message Address (the upper half 0)
  uint16_t data;     // Message Data
  uint16_t command;  // f's command register afterwards
  bool msix_was_on;  // MSI-X was enabled, and was turned off
};

// Makes f signal its interrupts as one MSI message: a write of `vector`
// (fixed delivery, edge) to the local APIC whose ID is `apic_id`, in
// physical destination mode (SDM Vol. 3A 13.11.1-13.11.2, p. 13-35). In
// order: MSI-X off (a function must not have both on, 6.1.4.3), INTx off
// (Interrupt Disable, 7.5.1.1.3), MSI off while its address and data are
// written, then MSI on with one message (Multiple Message Enable 0). A
// function with per-vector masking keeps its mask bits as they are (0
// after reset: unmasked). Call it once f's bus mastering is on (an MSI is
// a memory write). Returns what it read back.
MsiState EnableMsi(const PciFunctionId& f, uint8_t apic_id, uint8_t vector);

// Maps device registers [lo, hi) uncached at their own addresses, as
// FindVirtioNet maps a BAR, and flushes the TLBs and caches.
void MapDeviceRegisters(uint64_t lo, uint64_t hi);

#endif  // KRAKEN_EFI_PCI_X64_H_
