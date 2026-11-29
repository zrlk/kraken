/*
 * Kraken EFI stub, x86-64: IA32_PAT, PCI configuration space through ECAM,
 * and the virtio-net function raw units drive (see pci_x64.h).
 */
#include "pci_x64.h"

#include "acpi.h"
#include "debug.h"
#include "pci.h"
#include "x64.h"
#include "x64_mmu.h"

extern MCFG* gMcfg;  // stub_x64.cc (GetACPITables)

constexpr uint32_t kPatMsr = 0x277;  // IA32_PAT
constexpr uint64_t kPage = 4096;
constexpr uint64_t k2M = 1ull << 21;

// Writes v as `digits` hex digits, leading zeros included (DisplayUint64
// drops them).
static void DisplayHex(uint64_t v, int digits) {
  char s[17];
  for (int i = 0; i < digits; ++i) {
    s[digits - 1 - i] = "0123456789abcdef"[(v >> (4 * i)) & 0xF];
  }
  s[digits] = 0;
  DisplayString(s);
}

// Flushes this CPU's TLBs, global entries and every PCID included (a write
// to CR4 that changes PGE does that, Intel SDM vol. 3A, 5.10.4.1), and
// writes back and invalidates its caches. Needed after a change of memory
// type, from cacheable to UC in particular (14.12.4).
static void FlushTlbAndCaches() {
  constexpr uint64_t kCr4Pge = 1ull << 7;
  uint64_t cr4 = readcr4();
  writecr4(cr4 ^ kCr4Pge);
  writecr4(cr4);
  _wbinvd();
}

// Programs the power-up value rather than trusting what the firmware left:
// a mapping with PCD = PWT = 1 is UC only while PA3 is UC. edk2 (OvmfPkg,
// UefiCpuPkg) never writes IA32_PAT, so under QEMU's edk2 this finds the
// power-up value already, and the write is skipped. The procedure is
// 14.12.4's: write the MSR, then flush the TLBs and the caches. CPUs without
// PAT (CPUID.01H:EDX.PAT[16] = 0) select UC from PCD alone; nothing to do.
uint64_t SetPat() {
  uint32_t eax, ebx, ecx, edx;
  __cpuid(1, eax, ebx, ecx, edx);
  if ((edx & (1u << 16)) == 0) return 0;
  uint64_t old = rdmsr(kPatMsr);
  if (old != kPatPowerUp) {
    wrmsr(kPatMsr, kPatPowerUp);
    FlushTlbAndCaches();
  }
  return old;
}

/* ----------------------------------------------------------------------
 * ECAM
 *
 * Each function's configuration space is a 4 KiB page at the MCFG record's
 * base + (bus << 20 | device << 15 | function << 12) (PCI Express Base
 * Specification 6.0, 7.2.2, Table 7-1; the base is that of bus 0). The
 * stub reads and writes it with naturally aligned accesses of at most 32
 * bits, which every root complex translates (7.2.2), and through uncached
 * mappings (MapUncached), so that each access reaches the device, in
 * program order, whatever the MTRRs say for the range.
 * -------------------------------------------------------------------- */

struct ConfigSpace {
  uint64_t base;  // the function's ECAM page
  uint8_t r8(uint32_t o) const { return *reinterpret_cast<volatile uint8_t*>(base + o); }
  uint16_t r16(uint32_t o) const { return *reinterpret_cast<volatile uint16_t*>(base + o); }
  uint32_t r32(uint32_t o) const { return *reinterpret_cast<volatile uint32_t*>(base + o); }
  void w16(uint32_t o, uint16_t v) const { *reinterpret_cast<volatile uint16_t*>(base + o) = v; }
  void w32(uint32_t o, uint32_t v) const { *reinterpret_cast<volatile uint32_t*>(base + o) = v; }
};

constexpr uint32_t kCfgVendor = offsetof(PCIConfig, vendor_id);
constexpr uint32_t kCfgDevice = offsetof(PCIConfig, device_id);
constexpr uint32_t kCfgCommand = offsetof(PCIConfig, command);
constexpr uint32_t kCfgStatus = offsetof(PCIConfig, status);
constexpr uint32_t kCfgHeaderType = offsetof(PCIConfig, header_type);
constexpr uint32_t kCfgBar0 = offsetof(PCIConfig, header_0) + offsetof(PCIConfigHeader0, bar);
constexpr uint32_t kCfgCapPtr =
    offsetof(PCIConfig, header_0) + offsetof(PCIConfigHeader0, capabilities_ptr);
static_assert(kCfgCommand == 0x04 && kCfgStatus == 0x06 && kCfgHeaderType == 0x0E);
static_assert(kCfgBar0 == 0x10 && kCfgCapPtr == 0x34);

// Maps [lo, hi) uncached at its own addresses (PCD = PWT = 1, PAT = 0: PA3,
// UC; see kPatPowerUp), replacing the firmware's identity mapping in place,
// so that no second mapping of the range with another memory type exists.
// 2 MiB pages where the range allows, 4 KiB pages elsewhere. Map4kPage and
// Map2MPage split the firmware's larger pages on the way; the rest of a
// split page keeps the firmware's attributes. Not non-executable: the
// mapping functions have no NX bit yet. The caller flushes the TLBs and
// caches afterwards (FlushTlbAndCaches): replacing a table of 4 KiB pages
// by one 2 MiB page leaves stale entries that INVLPG of one address does
// not reach.
static void MapUncached(uint64_t lo, uint64_t hi) {
  for (uint64_t a = lo; a < hi;) {
    if (a % k2M == 0 && hi - a >= k2M) {
      Map2MPage(a, a, true, true, /*remap_ok=*/true);
      a += k2M;
    } else {
      Map4kPage(a, a, true, true, /*remap_ok=*/true);
      a += kPage;
    }
  }
}

// Clears the function's Bus Master Enable (PCI Express Base Specification
// 6.0, 7.5.1.1.3: with it clear, the function issues no memory or I/O
// request of its own, so no DMA and no MSI). The firmware may leave it on
// for the devices its drivers used, and until the IOMMU translates (and
// blocks) DMA nothing else stops such a device writing anywhere in memory.
// Returns whether it was on.
static bool StopBusMastering(ConfigSpace c) {
  uint16_t command = c.r16(kCfgCommand);
  if ((command & kPCICommandBusMasterEnable) == 0) return false;
  c.w16(kCfgCommand, command & ~kPCICommandBusMasterEnable);
  return true;
}

void MapDeviceRegisters(uint64_t lo, uint64_t hi) {
  MapUncached(lo, hi);
  FlushTlbAndCaches();
}

uint64_t EcamFunction(uint16_t segment, uint8_t bus, uint8_t dev, uint8_t fn) {
  uint64_t records = (gMcfg->header.length - sizeof(MCFG)) / sizeof(MCFGRecord);
  const auto* record = reinterpret_cast<const MCFGRecord*>(gMcfg + 1);
  for (uint64_t i = 0; i < records; ++i) {
    const MCFGRecord& r = record[i];
    if (r.pci_segment_group == segment && r.start_bus_number <= bus &&
        bus <= r.end_bus_number) {
      return r.base_address + (uint64_t{bus} << 20 | uint64_t{dev} << 15 | uint64_t{fn} << 12);
    }
  }
  return 0;
}

/* ----------------------------------------------------------------------
 * virtio-net
 * -------------------------------------------------------------------- */

constexpr uint16_t kVirtioVendor = 0x1AF4;
constexpr uint16_t kVirtioNetModern = 0x1041;  // 0x1040 + device ID 1
constexpr uint32_t kVirtioNetBar = 4;
// Larger BARs are refused rather than mapped page by page.
constexpr uint64_t kVirtioNetMaxBar = 16ull << 20;

// The capability's cfg_type (virtio 1.2, 4.1.4), indices into the arrays
// below.
enum : uint8_t { kCapCommon = 1, kCapNotify = 2, kCapIsr = 3, kCapDevice = 4 };
static const char* const kCapName[] = {"", "common", "notify", "isr", "device"};

// Common configuration (virtio 1.2, 4.1.4.3): the fields the stub reads.
constexpr uint32_t kCommonDeviceFeatureSelect = 0x00;
constexpr uint32_t kCommonDeviceFeature = 0x04;
constexpr uint32_t kCommonConfigGeneration = 0x15;
// The fields up to queue_device (0x30, 8 bytes), the ones a driver needs.
constexpr uint64_t kCommonMinBytes = 0x38;
constexpr uint32_t kVirtioNetFMac = 5;  // VIRTIO_NET_F_MAC (virtio 1.2, 5.1.3)

static void DisplayBdf(uint8_t bus, uint8_t dev, uint8_t fn) {
  DisplayHex(bus, 2);
  DisplayString(":");
  DisplayHex(dev, 2);
  DisplayString(".");
  DisplayHex(fn, 1);
}

static bool Refuse(const char* why) {
  DisplayString("virtio-net: function refused: ");
  DisplayString(why);
  DisplayString("\n");
  return false;
}

// Clears Enable Relaxed Ordering and Enable No Snoop in the function's PCI
// Express Device Control register (PCIe 6.0, 7.5.3.4, pp. 958-961), so that
// its requests are neither reordered past earlier writes nor allowed to
// bypass the CPU caches: the unit's DMA cells are ordinary write-back
// memory, and its driver relies on the default ordering. A function with
// no PCI Express capability (a conventional PCI function, such as virtio
// on q35's root bus) has neither bit. Says what it did. QEMU hardwires both
// bits to 0 (hw/pci/pcie.c: the register's writable bits are the error
// reporting enables and FLR), so there the register reads the same before
// and after; on hardware Enable Relaxed Ordering defaults to 1.
static PcieDeviceControl KeepRequestsOrderedAndSnooped(ConfigSpace c) {
  uint8_t at = 0;
  if ((c.r16(kCfgStatus) & kPCIStatusCapabilitiesList) != 0) {
    at = c.r8(kCfgCapPtr) & 0xFC;
    for (int count = 0; at >= 0x40 && c.r8(at) != kPCICapabilityExpress;
         at = c.r8(at + 1) & 0xFC) {
      if (++count > 48) {
        at = 0;
        break;
      }
    }
  }
  if (at < 0x40) {
    DisplayString("pcie: no PCI Express capability: device control untouched\n");
    return {};
  }
  uint32_t reg = at + kPCIExpressDeviceControl;
  uint16_t before = c.r16(reg);
  c.w16(reg, before & ~(kPCIExpressEnableRelaxedOrdering | kPCIExpressEnableNoSnoop));
  uint16_t after = c.r16(reg);
  DisplayString("pcie: device control ");
  DisplayHex(before, 4);
  DisplayString(" -> ");
  DisplayHex(after, 4);
  DisplayString(" (relaxed ordering ");
  DisplayString((after & kPCIExpressEnableRelaxedOrdering) ? "ON" : "off");
  DisplayString(", no snoop ");
  DisplayString((after & kPCIExpressEnableNoSnoop) ? "ON" : "off");
  DisplayString(")\n");
  return {true, before, after};
}

PcieDeviceControl KeepRequestsOrderedAndSnooped(const PciFunctionId& f) {
  return KeepRequestsOrderedAndSnooped(ConfigSpace{EcamFunction(f.segment, f.bus, f.dev, f.fn)});
}

// Sets up the function at c (FindVirtioNet), or refuses it: says why and
// returns false, with its command register as the firmware left it.
static bool SetupVirtioNet(ConfigSpace c, VirtioNetFn* out) {
  if ((c.r8(kCfgHeaderType) & 0x7F) != 0) return Refuse("not a type 0 header");
  constexpr uint32_t bar_lo_at = kCfgBar0 + 4 * kVirtioNetBar;
  constexpr uint32_t bar_hi_at = bar_lo_at + 4;
  uint32_t lo = c.r32(bar_lo_at), hi = c.r32(bar_hi_at);
  if ((lo & (kPCIBARIsIOspace | kPCIBARTypeMask)) != kPCIBARType64) {
    return Refuse("BAR 4 is not a 64-bit memory BAR");
  }
  // Size BAR 4 with memory decoding off, so that the device never decodes
  // the all-ones address: write all ones, read back the bits that stick (the
  // address bits the device implements), put the address back.
  uint16_t command = c.r16(kCfgCommand);
  c.w16(kCfgCommand, command & ~(kPCICommandMemoryEnable | kPCICommandIOEnable));
  c.w32(bar_lo_at, 0xFFFFFFFF);
  c.w32(bar_hi_at, 0xFFFFFFFF);
  uint64_t mask = (uint64_t{c.r32(bar_hi_at)} << 32) | (c.r32(bar_lo_at) & ~0xFu);
  c.w32(bar_lo_at, lo);
  c.w32(bar_hi_at, hi);
  c.w16(kCfgCommand, command);
  uint64_t bar = (uint64_t{hi} << 32) | (lo & ~0xFu);
  uint64_t size = ~mask + 1;
  if (mask == 0 || (size & (size - 1)) != 0) return Refuse("BAR 4 has no valid size");
  DisplayString("virtio-net: BAR 4 at ");
  DisplayUint64(bar);
  DisplayString(" size ");
  DisplayUint64(size);
  DisplayString("\n");
  if (bar == 0) return Refuse("BAR 4 has no address (the firmware assigned none)");
  if (size < kPage) return Refuse("BAR 4 is smaller than a page");
  if (size > kVirtioNetMaxBar) return Refuse("BAR 4 is larger than 16 MiB");
  if (bar % size != 0) return Refuse("BAR 4 is not aligned to its size");

  // The virtio structures: the first vendor capability (0x09) of each
  // cfg_type 1-4, as the driver should take them (virtio 1.2, 4.1.4.1);
  // other cfg_types are not used (5, PCI configuration access, for one).
  if ((c.r16(kCfgStatus) & kPCIStatusCapabilitiesList) == 0) {
    return Refuse("no capability list");
  }
  VirtioPciRegion region[5] = {};
  bool have[5] = {};
  uint32_t multiplier = 0;
  uint8_t at = c.r8(kCfgCapPtr) & 0xFC;
  // At most 48 capabilities fit in 0x40-0xFF; more means a loop.
  for (int count = 0; at >= 0x40; at = c.r8(at + 1) & 0xFC) {
    if (++count > 48) return Refuse("the capability list loops");
    if (c.r8(at) != kPCICapabilityVendor) continue;
    uint8_t cap_len = c.r8(at + 2), type = c.r8(at + 3), cap_bar = c.r8(at + 4);
    if (type < kCapCommon || type > kCapDevice || have[type]) continue;
    have[type] = true;
    region[type] = {c.r32(at + 8), c.r32(at + 12)};
    DisplayString("virtio-net: cap ");
    DisplayString(kCapName[type]);
    DisplayString(" bar ");
    DisplayUint64(cap_bar);
    DisplayString(" offset ");
    DisplayUint64(region[type].offset);
    DisplayString(" length ");
    DisplayUint64(region[type].length);
    // struct virtio_pci_cap is 16 bytes; the notify capability adds
    // notify_off_multiplier (4.1.4.4).
    if (cap_len < (type == kCapNotify ? 20 : 16)) {
      DisplayString("\n");
      return Refuse("a virtio capability is shorter than its structure");
    }
    if (type == kCapNotify) {
      multiplier = c.r32(at + 16);
      DisplayString(" multiplier ");
      DisplayUint64(multiplier);
    }
    DisplayString("\n");
    if (cap_bar != kVirtioNetBar) return Refuse("a virtio structure is not in BAR 4");
  }
  for (uint8_t t = kCapCommon; t <= kCapDevice; ++t) {
    if (!have[t]) return Refuse("a virtio structure is missing (common, notify, isr, device)");
    if (region[t].offset + region[t].length > size) {
      return Refuse("a virtio structure extends past BAR 4");
    }
  }
  if (multiplier != kVirtioNetNotifyStride) {
    DisplayString("virtio-net: function refused: notify_off_multiplier ");
    DisplayUint64(multiplier);
    DisplayString(" is not the notify stride ");
    DisplayUint64(kVirtioNetNotifyStride);
    DisplayString("\n");
    return false;
  }
  // Long enough for what a driver uses: common up to queue_device, one ISR
  // byte, the MAC (device configuration bytes 0-5, 5.1.4), the notify
  // registers of queues 0 and 1 (2 bytes each, the second one stride bytes
  // in). Aligned for their widest fields (4.1.4.3, 4.1.4.4, 4.1.4.6).
  if (region[kCapCommon].length < kCommonMinBytes || region[kCapIsr].length < 1 ||
      region[kCapDevice].length < 6 ||
      region[kCapNotify].length < uint64_t{kVirtioNetNotifyStride} + 2) {
    return Refuse("a virtio structure is too short");
  }
  if (region[kCapCommon].offset % 4 != 0 || region[kCapDevice].offset % 4 != 0 ||
      region[kCapNotify].offset % 2 != 0) {
    return Refuse("a virtio structure is misaligned");
  }

  // The BAR's registers, uncached at their own addresses; then the device
  // decodes memory. Bus mastering stays off until the IOMMU translates the
  // function's DMA (StartBusMastering, after SetupDMAR).
  MapUncached(bar, bar + size);
  FlushTlbAndCaches();
  uint16_t on = (command | kPCICommandMemoryEnable) & ~kPCICommandBusMasterEnable;
  c.w16(kCfgCommand, on);
  // A read completes only after the write before it (7.2.2's ordering note).
  on = c.r16(kCfgCommand);
  DisplayString("virtio-net: command ");
  DisplayHex(on, 4);
  DisplayString(" (was ");
  DisplayHex(command, 4);
  DisplayString("): memory decoding on, bus mastering off\n");

  // The MAC address, if the device offers one (VIRTIO_NET_F_MAC, in feature
  // word 0), read until config_generation is the same before and after
  // (virtio 1.2, 4.1.4.3.2). Nothing else of the device changes: no status
  // bits, no reset; the unit's driver does that.
  auto* common = reinterpret_cast<volatile uint8_t*>(bar + region[kCapCommon].offset);
  auto* device = reinterpret_cast<volatile uint8_t*>(bar + region[kCapDevice].offset);
  *reinterpret_cast<volatile uint32_t*>(common + kCommonDeviceFeatureSelect) = 0;
  uint32_t features = *reinterpret_cast<volatile uint32_t*>(common + kCommonDeviceFeature);
  if ((features & (1u << kVirtioNetFMac)) == 0) {
    c.w16(kCfgCommand, command);
    return Refuse("the device offers no MAC address (VIRTIO_NET_F_MAC)");
  }
  uint8_t generation;
  int tries = 0;
  do {
    if (++tries > 100) {
      c.w16(kCfgCommand, command);
      return Refuse("its config_generation keeps changing");
    }
    generation = common[kCommonConfigGeneration];
    for (int k = 0; k < 6; ++k) out->mac[k] = device[k];
  } while (common[kCommonConfigGeneration] != generation);
  DisplayString("virtio-net: mac ");
  for (int k = 0; k < 6; ++k) {
    if (k != 0) DisplayString(":");
    DisplayHex(out->mac[k], 2);
  }
  DisplayString("\n");

  KeepRequestsOrderedAndSnooped(c);
  out->cfg = c.base;
  out->bar = bar;
  out->bar_size = size;
  out->common = region[kCapCommon];
  out->notify = region[kCapNotify];
  out->isr = region[kCapIsr];
  out->device = region[kCapDevice];
  out->notify_off_multiplier = multiplier;
  return true;
}

void WalkPci(uint16_t vendor, uint16_t device, PciWalk* w) {
  // GetACPITables requires the MCFG. Its records follow its header, one per
  // range of buses of a segment group.
  uint64_t records = (gMcfg->header.length - sizeof(MCFG)) / sizeof(MCFGRecord);
  const auto* record = reinterpret_cast<const MCFGRecord*>(gMcfg + 1);
  auto ecam = [](const MCFGRecord& r, uint64_t bus) {
    return r.base_address + (bus << 20);
  };
  for (uint64_t i = 0; i < records; ++i) {
    MapUncached(ecam(record[i], record[i].start_bus_number),
                ecam(record[i], uint64_t{record[i].end_bus_number} + 1));
  }
  FlushTlbAndCaches();

  // Every function of every bus of every record: the first match is used,
  // later ones only counted. Every function found has bus mastering turned
  // off on the way (StopBusMastering).
  *w = {};
  for (uint64_t i = 0; i < records; ++i) {
    for (uint64_t bus = record[i].start_bus_number; bus <= record[i].end_bus_number; ++bus) {
      for (uint64_t dev = 0; dev < 32; ++dev) {
        for (uint64_t fn = 0; fn < 8; ++fn) {
          ConfigSpace c = {ecam(record[i], bus) + (dev << 15) + (fn << 12)};
          if (c.r16(kCfgVendor) == 0xFFFF) {  // no such function
            if (fn == 0) break;
            continue;
          }
          ++w->functions;
          if (StopBusMastering(c)) ++w->mastering;
          PciFunctionId id = {record[i].pci_segment_group, static_cast<uint8_t>(bus),
                              static_cast<uint8_t>(dev), static_cast<uint8_t>(fn)};
          if (c.r16(kCfgVendor) == vendor && c.r16(kCfgDevice) == device && w->found++ == 0) {
            w->target = id;
          }
          // The first display controller (base class 03h).
          if (c.r8(offsetof(PCIConfig, baseclass)) == 0x03 && !w->have_display) {
            w->have_display = true;
            w->display = id;
          }
          // The first xHCI controller (class 0Ch, subclass 03h, interface 30h).
          if (c.r8(offsetof(PCIConfig, baseclass)) == 0x0C &&
              c.r8(offsetof(PCIConfig, subclass)) == 0x03 &&
              c.r8(offsetof(PCIConfig, prog_if)) == 0x30 && !w->have_xhci) {
            w->have_xhci = true;
            w->xhci = id;
          }
          // Functions 1-7 exist only in a multi-function device.
          if (fn == 0 && (c.r8(kCfgHeaderType) & 0x80) == 0) break;
        }
      }
    }
  }
  DisplayString("pci: bus mastering off on ");
  DisplayUint64(w->functions);
  DisplayString(" functions (");
  DisplayUint64(w->mastering);
  DisplayString(" had it on)\n");
}

bool FindVirtioNet(VirtioNetFn* out) {
  PciWalk w;
  WalkPci(kVirtioVendor, kVirtioNetModern, &w);
  if (w.found == 0) {
    DisplayString("virtio-net: no function 1af4:1041 found\n");
    return false;
  }
  out->segment = w.target.segment;
  out->bus = w.target.bus;
  out->dev = w.target.dev;
  out->fn = w.target.fn;
  DisplayString("virtio-net: function ");
  DisplayBdf(out->bus, out->dev, out->fn);
  DisplayString(" (1af4:1041)");
  if (w.found > 1) {
    DisplayString(", ");
    DisplayUint64(w.found - 1);
    DisplayString(" more seen and not used");
  }
  DisplayString("\n");
  ConfigSpace c = {EcamFunction(out->segment, out->bus, out->dev, out->fn)};
  return SetupVirtioNet(c, out);
}

BusMastering StartBusMastering(uint16_t segment, uint8_t bus, uint8_t dev, uint8_t fn) {
  // From the function's bus up: the bridge (type 1 header) whose secondary
  // bus that is, then the one above that bridge's own bus, until a bus no
  // bridge leads to (the root bus of a host bridge, which need not be the
  // first bus of the ECAM range: QEMU's pxb-pcie, for one, adds host
  // bridges with their own root buses). A bridge forwards its secondary
  // side's memory requests upstream only while its own Bus Master Enable is
  // set (PCI Express Base Specification 6.0, 7.5.1.1.3), so each bridge on
  // the path needs it as well. QEMU's bridges do (hw/pci/pci.c,
  // pci_set_master: a bridge's bus-master address space, which its
  // devices' DMA goes through, is enabled only with the bit).
  uint64_t records = (gMcfg->header.length - sizeof(MCFG)) / sizeof(MCFGRecord);
  const auto* record = reinterpret_cast<const MCFGRecord*>(gMcfg + 1);
  // The bridge whose secondary bus is b, or a zero ConfigSpace.
  auto bridge_to = [&](uint64_t b) {
    for (uint64_t i = 0; i < records; ++i) {
      if (record[i].pci_segment_group != segment) continue;
      for (uint64_t at = record[i].start_bus_number; at <= record[i].end_bus_number; ++at) {
        for (uint64_t d = 0; d < 32; ++d) {
          for (uint64_t f = 0; f < 8; ++f) {
            ConfigSpace c = {EcamFunction(segment, at, d, f)};
            if (c.r16(kCfgVendor) == 0xFFFF) {
              if (f == 0) break;
              continue;
            }
            uint8_t type = c.r8(kCfgHeaderType);
            if ((type & 0x7F) == 1 && c.r8(kPCIBridgeSecondaryBus) == b && at < b) return c;
            if (f == 0 && (type & 0x80) == 0) break;
          }
        }
      }
    }
    return ConfigSpace{0};
  };
  uint64_t bridges = 0;
  for (uint64_t b = bus; b != 0;) {
    ConfigSpace c = bridge_to(b);
    if (c.base == 0) break;
    c.w16(kCfgCommand, c.r16(kCfgCommand) | kPCICommandBusMasterEnable);
    ++bridges;
    // The bridge's own bus, from its ECAM address.
    b = 0x100;
    for (uint64_t i = 0; i < records && b == 0x100; ++i) {
      uint64_t lo = record[i].base_address + (uint64_t{record[i].start_bus_number} << 20);
      uint64_t hi = record[i].base_address + ((uint64_t{record[i].end_bus_number} + 1) << 20);
      if (record[i].pci_segment_group == segment && lo <= c.base && c.base < hi) {
        b = (c.base - record[i].base_address) >> 20;
      }
    }
    if (b == 0x100) break;
  }
  ConfigSpace c = {EcamFunction(segment, bus, dev, fn)};
  c.w16(kCfgCommand, c.r16(kCfgCommand) | kPCICommandBusMasterEnable);
  uint16_t command = c.r16(kCfgCommand);  // completes the write (7.2.2)
  DisplayString("pci: bus mastering on for ");
  DisplayBdf(bus, dev, fn);
  DisplayString(" (command ");
  DisplayHex(command, 4);
  DisplayString(") and ");
  DisplayUint64(bridges);
  DisplayString(" bridges above it\n");
  return {command, bridges};
}
