/*
 * Kraken EFI stub, x86-64: IA32_PAT, PCI configuration space through ECAM,
 * and the virtio-net and RTL8168 functions raw units drive (see pci_x64.h).
 */
#include "pci_x64.h"
#include "ord_x64.h"  // OnceTry32: the stop's once-flag

#include "acpi.h"
#include "debug.h"
#include "ord_x64.h"
#include "pci.h"
#include "x64.h"
#include "x64_mmu.h"
#include "dmar_x64.h"  // DmarClearIrtesAtEnd

extern MCFG* gMcfg;  // stub_x64.cc (GetACPITables)

constexpr uint64_t kPage = 4096;
// k2M (1 << 21): x64_mmu.h

// Flushes this CPU's TLBs, global entries and every PCID included (a write
// to CR4 that changes PGE does that, Intel SDM vol. 3A, 5.10.4.1), and
// writes back and invalidates its caches. Needed after a change of memory
// type, from cacheable to UC in particular (14.12.4).
static void FlushTlbAndCaches() {
  uint64_t cr4 = readcr4();
  writecr4(cr4 ^ kCr4Pge);
  writecr4(cr4);
  _wbinvd();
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

// Each access is one ord_x64.asm routine, completed before it returns (the
// ECAM completion premise in ord_x64.asm): a write is read back, then
// LFENCE. So the function sees the accesses in the order of the calls.
struct ConfigSpace {
  uint64_t base;  // the function's ECAM page
  uint8_t r8(uint32_t o) const { return CfgRead8(reinterpret_cast<volatile uint8_t*>(base + o)); }
  uint16_t r16(uint32_t o) const { return CfgRead16(reinterpret_cast<volatile uint16_t*>(base + o)); }
  uint32_t r32(uint32_t o) const { return CfgRead32(reinterpret_cast<volatile uint32_t*>(base + o)); }
  void w16(uint32_t o, uint16_t v) const { CfgWrite16Readback(reinterpret_cast<volatile uint16_t*>(base + o), v); }
  void w32(uint32_t o, uint32_t v) const { CfgWrite32Readback(reinterpret_cast<volatile uint32_t*>(base + o), v); }
  // The writes an interrupt or DMA argument rests on (Bus Master Enable,
  // MSI address, data and Enable, MSI-X Enable and Function Mask): one
  // write and one read back (ord_x64.asm, CfgWrite16Verify); true if the
  // bits under mask read back as written, the read in *got. A register that
  // does not is not written again: the caller reports it (stuck) and goes
  // on.
  bool w16v(uint32_t o, uint16_t v, uint16_t mask, uint16_t* got = nullptr) const {
    return CfgWrite16Verify(reinterpret_cast<volatile uint16_t*>(base + o), v, mask, got) != 0;
  }
  bool w32v(uint32_t o, uint32_t v, uint32_t mask) const {
    return CfgWrite32Verify(reinterpret_cast<volatile uint32_t*>(base + o), v, mask) != 0;
  }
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
// UC; see kKrakenPat in x64.h), replacing the firmware's identity mapping in place,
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
      Map2MPage(a, a, PageType::kUncacheable, /*remap_ok=*/true);
      a += k2M;
    } else {
      Map4kPage(a, a, PageType::kUncacheable, /*remap_ok=*/true);
      a += kPage;
    }
  }
}

// Clears the function's Bus Master Enable (PCI Express Base Specification
// 6.0, 7.5.1.1.3: with it clear, the function issues no memory or I/O
// request of its own, so no DMA and no MSI). The firmware may leave it on
// for the devices its drivers used, and until the IOMMU translates (and
// blocks) DMA nothing else stops such a device writing anywhere in memory.
// One write, read back once: returns 0 if it was off, 1 if it was on, 2 if
// it stays on (SayBusMasteringStays). at: the Command register's offset
// (PCI_NEG=ro_bme's fake: pci_x64.h).
static int StopBusMastering(ConfigSpace c, const PciFunctionId& id, uint32_t at = kCfgCommand) {
  uint16_t command = c.r16(at);
  if ((command & kPCICommandBusMasterEnable) == 0) return 0;
  auto* reg = reinterpret_cast<volatile uint16_t*>(c.base + at);
  uint16_t left = CfgWrite16Readback(reg, command & ~kPCICommandBusMasterEnable);
  if ((left & kPCICommandBusMasterEnable) == 0) return 1;
  SayBusMasteringStays(id);
  return 2;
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
 * A function handed to a unit: its memory BAR, sized and mapped
 * -------------------------------------------------------------------- */

// Larger BARs are refused rather than mapped page by page.
constexpr uint64_t kMaxUnitBar = 16ull << 20;

static void DisplayBdf(uint8_t bus, uint8_t dev, uint8_t fn);
// The lines said before a verified write (ord_x64.asm, CfgWrite16Verify);
// each is followed by the write's own line: as written, or stuck.
static void SayBusMasteringOff(const PciFunctionId& f) {
  DisplayString("pci: bus mastering to be turned off for ");
  DisplayBdf(f.bus, f.dev, f.fn);
  DisplayString("\n");
}
static void SayMasking(const PciFunctionId& f) {
  DisplayString("quiesce: masking messages for ");
  DisplayBdf(f.bus, f.dev, f.fn);
  DisplayString("\n");
}
// A verified write to f that did not read back as written: what, and the
// register as read.
static void SayStuck(const PciFunctionId& f, const char* what, uint16_t got) {
  DisplayString("pci: ");
  DisplayBdf(f.bus, f.dev, f.fn);
  DisplayString(" stuck: ");
  DisplayString(what);
  DisplayString(" did not read back as written (read ");
  DisplayHex(got, 4);
  DisplayString(")\n");
}
static void DisplayBdf(uint8_t bus, uint8_t dev, uint8_t fn) {
  DisplayHex(bus, 2);
  DisplayString(":");
  DisplayHex(dev, 2);
  DisplayString(".");
  DisplayHex(fn, 1);
}

// Says why the function `name` (virtio-net, rtl8168) is refused; returns
// false.
static bool Refuse(const char* name, const char* why) {
  DisplayString(name);
  DisplayString(": function refused: ");
  DisplayString(why);
  DisplayString("\n");
  return false;
}

static bool RefuseBar(const char* name, uint32_t index, const char* why) {
  DisplayString(name);
  DisplayString(": function refused: BAR ");
  DisplayUint64(index);
  DisplayString(" ");
  DisplayString(why);
  DisplayString("\n");
  return false;
}

// Sizes memory BAR `index` of the function at c, which must be a 64-bit
// memory BAR, and says where it lies; or refuses the function. Its address
// and the command register are put back as they were. Accepted: a BAR the
// firmware assigned, a power of two from a page to kMaxUnitBar in size,
// aligned to its size.
static bool SizeMemoryBar(ConfigSpace c, uint32_t index, const char* name, uint64_t* bar_out,
                          uint64_t* size_out) {
  const uint32_t bar_lo_at = kCfgBar0 + 4 * index;
  const uint32_t bar_hi_at = bar_lo_at + 4;
  uint32_t lo = c.r32(bar_lo_at), hi = c.r32(bar_hi_at);
  if ((lo & (kPCIBARIsIOspace | kPCIBARTypeMask)) != kPCIBARType64) {
    return RefuseBar(name, index, "is not a 64-bit memory BAR");
  }
  // Size the BAR with memory decoding off, so that the device never decodes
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
  if (mask == 0 || (size & (size - 1)) != 0) return RefuseBar(name, index, "has no valid size");
  DisplayString(name);
  DisplayString(": BAR ");
  DisplayUint64(index);
  DisplayString(" at ");
  DisplayUint64(bar);
  DisplayString(" size ");
  DisplayUint64(size);
  DisplayString("\n");
  if (bar == 0) return RefuseBar(name, index, "has no address (the firmware assigned none)");
  if (size < kPage) return RefuseBar(name, index, "is smaller than a page");
  if (size > kMaxUnitBar) return RefuseBar(name, index, "is larger than 16 MiB");
  if (bar % size != 0) return RefuseBar(name, index, "is not aligned to its size");
  *bar_out = bar;
  *size_out = size;
  return true;
}

// Maps the BAR's registers [bar, bar + size) uncached at their own
// addresses; then the device decodes memory, with the command bits `off`
// (Bus Master Enable, and maybe I/O Space Enable) clear. Says what the
// command register was (`command`) and is. Bus mastering stays off until
// the IOMMU translates the function's DMA (StartBusMastering, after
// SetupDMAR).
static void EnableMemoryDecoding(ConfigSpace c, uint64_t bar, uint64_t size, uint16_t command,
                                 uint16_t off, const char* name) {
  MapUncached(bar, bar + size);
  FlushTlbAndCaches();
  uint16_t on = (command | kPCICommandMemoryEnable) & ~off;
  c.w16(kCfgCommand, on);
  // A read completes only after the write before it (7.2.2's ordering note).
  on = c.r16(kCfgCommand);
  DisplayString(name);
  DisplayString(": command ");
  DisplayHex(on, 4);
  DisplayString(" (was ");
  DisplayHex(command, 4);
  DisplayString("): memory decoding on, ");
  if (off & kPCICommandIOEnable) DisplayString("I/O decoding off, ");
  DisplayString("bus mastering off\n");
}

/* ----------------------------------------------------------------------
 * virtio-net
 * -------------------------------------------------------------------- */

constexpr uint16_t kVirtioVendor = 0x1AF4;
constexpr uint16_t kVirtioNetModern = 0x1041;  // 0x1040 + device ID 1
constexpr uint32_t kVirtioNetBar = 4;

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
  if ((c.r8(kCfgHeaderType) & 0x7F) != 0) return Refuse("virtio-net", "not a type 0 header");
  uint64_t bar, size;
  if (!SizeMemoryBar(c, kVirtioNetBar, "virtio-net", &bar, &size)) return false;
  uint16_t command = c.r16(kCfgCommand);

  // The virtio structures: the first vendor capability (0x09) of each
  // cfg_type 1-4, as the driver should take them (virtio 1.2, 4.1.4.1);
  // other cfg_types are not used (5, PCI configuration access, for one).
  if ((c.r16(kCfgStatus) & kPCIStatusCapabilitiesList) == 0) {
    return Refuse("virtio-net", "no capability list");
  }
  VirtioPciRegion region[5] = {};
  bool have[5] = {};
  uint32_t multiplier = 0;
  uint8_t at = c.r8(kCfgCapPtr) & 0xFC;
  // At most 48 capabilities fit in 0x40-0xFF; more means a loop.
  for (int count = 0; at >= 0x40; at = c.r8(at + 1) & 0xFC) {
    if (++count > 48) return Refuse("virtio-net", "the capability list loops");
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
      return Refuse("virtio-net", "a virtio capability is shorter than its structure");
    }
    if (type == kCapNotify) {
      multiplier = c.r32(at + 16);
      DisplayString(" multiplier ");
      DisplayUint64(multiplier);
    }
    DisplayString("\n");
    if (cap_bar != kVirtioNetBar) return Refuse("virtio-net", "a virtio structure is not in BAR 4");
  }
  for (uint8_t t = kCapCommon; t <= kCapDevice; ++t) {
    if (!have[t]) return Refuse("virtio-net", "a virtio structure is missing (common, notify, isr, device)");
    if (region[t].offset + region[t].length > size) {
      return Refuse("virtio-net", "a virtio structure extends past BAR 4");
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
    return Refuse("virtio-net", "a virtio structure is too short");
  }
  if (region[kCapCommon].offset % 4 != 0 || region[kCapDevice].offset % 4 != 0 ||
      region[kCapNotify].offset % 2 != 0) {
    return Refuse("virtio-net", "a virtio structure is misaligned");
  }

  EnableMemoryDecoding(c, bar, size, command, kPCICommandBusMasterEnable, "virtio-net");

  // The MAC address, if the device offers one (VIRTIO_NET_F_MAC, in feature
  // word 0), read until config_generation is the same before and after
  // (virtio 1.2, 4.1.4.3.2). Nothing else of the device changes: no status
  // bits, no reset; the unit's driver does that.
  auto* common = reinterpret_cast<volatile uint8_t*>(bar + region[kCapCommon].offset);
  auto* device = reinterpret_cast<volatile uint8_t*>(bar + region[kCapDevice].offset);
  // The select write, then the window read, in one routine.
  uint32_t features = MmioSelectRead32(reinterpret_cast<volatile uint32_t*>(common + kCommonDeviceFeatureSelect),
                                       reinterpret_cast<volatile uint32_t*>(common + kCommonDeviceFeature), 0);
  if ((features & (1u << kVirtioNetFMac)) == 0) {
    c.w16(kCfgCommand, command);
    return Refuse("virtio-net", "the device offers no MAC address (VIRTIO_NET_F_MAC)");
  }
  uint8_t generation;
  int tries = 0;
  do {
    if (++tries > 100) {
      c.w16(kCfgCommand, command);
      return Refuse("virtio-net", "its config_generation keeps changing");
    }
    // Each read completed before the next (MmioRead8Drain): reads may
    // otherwise pass one another on the fabric.
    generation = MmioRead8Drain(common + kCommonConfigGeneration);
    for (int k = 0; k < 6; ++k) out->mac[k] = MmioRead8Drain(device + k);
  } while (MmioRead8Drain(common + kCommonConfigGeneration) != generation);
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

// The functions the PCI walk found with Bus Master Enable stuck at 1
// (StopBusMastering returned 2), each listed once: a function whose bus
// mastering cannot be turned off is not handed out (PciBusMasteringStuck).
// Written by the walks and read by the hand-outs, all on the BSP before
// the other CPUs start (SetupPciFunctions). The walk can run more than
// once, so an id already listed is not added again. Once the table is
// full the record is incomplete, and every later query answers stuck.
#if defined(KRAKEN_PCI_STUCK_WHO) && KRAKEN_PCI_STUCK_WHO == 2
constexpr uint64_t kStuckMax = 2;  // PCI_NEG=ro_bme_all: q35 has fewer than 16 functions
#else
constexpr uint64_t kStuckMax = 16;
#endif
static PciFunctionId gStuck[kStuckMax];
static uint64_t gStuckCount = 0;
static bool gStuckFull = false;

static bool SameFunction(const PciFunctionId& a, const PciFunctionId& b) {
  return a.segment == b.segment && a.bus == b.bus && a.dev == b.dev && a.fn == b.fn;
}

[[maybe_unused]] static void RecordStuck(const PciFunctionId& f) {
  for (uint64_t i = 0; i < gStuckCount; ++i) {
    if (SameFunction(gStuck[i], f)) return;
  }
  if (gStuckCount < kStuckMax) {
    gStuck[gStuckCount++] = f;
    return;
  }
  if (!gStuckFull) DisplayString("pci: more stuck functions than recorded: every hand-out refused\n");
  gStuckFull = true;
}

bool PciBusMasteringStuck(const PciFunctionId& f) {
  if (gStuckFull) return true;
  for (uint64_t i = 0; i < gStuckCount; ++i) {
    if (SameFunction(gStuck[i], f)) return true;
  }
  return false;
}

void WalkPci(uint16_t vendor, uint16_t device, PciWalk* w, const PciFunctionId* select) {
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

  // Every function of every bus of every record: the first match (or the
  // selected function) is the target, the matches are counted. Every
  // function found has bus mastering turned off on the way
  // (StopBusMastering).
  *w = {};
  if (select != nullptr) w->target = *select;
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
          PciFunctionId id = {record[i].pci_segment_group, static_cast<uint8_t>(bus),
                              static_cast<uint8_t>(dev), static_cast<uint8_t>(fn)};
          int bm = StopBusMastering(c, id, KRAKEN_PCI_RO_BME_AT(KRAKEN_PCI_RO_BME_WHO(
                                               bus == record[i].start_bus_number && dev == 0 && fn == 0,
                                               (c.r16(kCfgVendor) == vendor && c.r16(kCfgDevice) == device) ||
                                                   (select != nullptr && id.segment == select->segment &&
                                                    id.bus == select->bus && id.dev == select->dev &&
                                                    id.fn == select->fn))));
          w->mastering += bm != 0;
          w->stays += bm == 2;
#if !(defined(KRAKEN_PCI_NEG_NO_RECORD) && KRAKEN_PCI_NEG_NO_RECORD)
          if (bm == 2) RecordStuck(id);
#endif
          bool match = c.r16(kCfgVendor) == vendor && c.r16(kCfgDevice) == device;
          if (match) ++w->found;
#if KRAKEN_D2
          if (match && w->found == 2) {
            w->have_second = true;
            w->second = {record[i].pci_segment_group, static_cast<uint8_t>(bus),
                         static_cast<uint8_t>(dev), static_cast<uint8_t>(fn)};
          }
#endif
          if (select == nullptr ? match && w->found == 1
                                : id.segment == select->segment && id.bus == select->bus &&
                                      id.dev == select->dev && id.fn == select->fn) {
            w->target = id;
            w->have_target = true;
            w->target_matches = match;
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
  DisplayString(" had it on, ");
  DisplayUint64(w->stays);
  DisplayString(" stay on)\n");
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

/* ----------------------------------------------------------------------
 * RTL8168
 * -------------------------------------------------------------------- */

constexpr uint16_t kRealtekVendor = 0x10EC;
#if !defined(KRAKEN_RTL_CHIP) || (KRAKEN_RTL_CHIP != 0x8168 && KRAKEN_RTL_CHIP != 0x8125)
#error "build with runtime/efi/build.sh: it says which Realtek chip the unit drives (RTL_CHIP)"
#endif
// The device ID taken (build.sh, RTL_CHIP): 8168, or 8125 for the RTL8125
// variant (start.h); the names below stay the RTL8168's.
constexpr uint16_t kRtl8168Device = KRAKEN_RTL_CHIP;
#if KRAKEN_RTL_CHIP == 0x8125
#define KRAKEN_RTL_ID "10ec:8125"
#else
#define KRAKEN_RTL_ID "10ec:8168"
#endif
constexpr uint32_t kRtl8168Bar = 2;  // its registers (BAR 0: port I/O, BAR 4: MSI-X)

#if !defined(KRAKEN_RTL_FUNCTION) || !defined(KRAKEN_RTL_FUNCTION_BUS) || \
    !defined(KRAKEN_RTL_FUNCTION_DEV) || !defined(KRAKEN_RTL_FUNCTION_FN)
#error "build with runtime/efi/build.sh: it says which function is the RTL8168 (RTL_FUNCTION)"
#endif
#if !defined(KRAKEN_RTL_MSIX)
#error "build with runtime/efi/build.sh: it says how the RTL8168 interrupts (RTL_IRQ)"
#endif

constexpr PciFunctionId kRtlFunction = {0, KRAKEN_RTL_FUNCTION_BUS, KRAKEN_RTL_FUNCTION_DEV,
                                        KRAKEN_RTL_FUNCTION_FN};

const PciFunctionId* RtlFunctionSelector() { return KRAKEN_RTL_FUNCTION ? &kRtlFunction : nullptr; }

#if KRAKEN_RTL_CHIP == 0x8125
// Shows the 6 bytes at `at` in BAR 2 (bar, mapped uncached), in byte order,
// as "rtl8125: <what> <12 hex digits>"; returns whether they are neither all
// zeros nor all ones.
static bool ShowRtl8125Address(uint64_t bar, const char* what, uint64_t at) {
  bool zeros = true, ones = true;
  DisplayString("rtl8125: ");
  DisplayString(what);
  DisplayString(" ");
  for (uint64_t i = 0; i < 6; ++i) {
    uint8_t b = MmioRead8(reinterpret_cast<volatile uint8_t*>(bar + at + i));
    zeros = zeros && b == 0;
    ones = ones && b == 0xFF;
    DisplayHex(b, 2);
  }
  DisplayString("\n");
  return !zeros && !ones;
}

// The RTL8125's MAC address and MCU register as the firmware left them,
// shown before the unit runs (byte reads only; nothing is written).
// MCU (0xd3): Linux clears its bit 7, NOW_IS_OOB, in rtl_hw_init_8125
// (drivers/net/ethernet/realtek/r8169_main.c); the unit cannot reach it, so
// a set bit 7 (the chip left to its out-of-band firmware) is shown here.
// MAC0 (0x00), which the unit reads and checks, and, when that holds all
// zeros or all ones, MAC0_BKP (0x19e0), where Linux reads the address first
// on this chip (rtl_read_mac_address). The unit does not read MAC0_BKP:
// with no address in MAC0 it ends with status 6.
static void ShowRtl8125Mac(uint64_t bar, uint64_t size) {
  constexpr uint64_t kMcu = 0xd3;
  constexpr uint64_t kMac0Bkp = 0x19e0;
  uint8_t mcu = MmioRead8(reinterpret_cast<volatile uint8_t*>(bar + kMcu));
  DisplayString("rtl8125: MCU ");
  DisplayHex(mcu, 2);
  DisplayString((mcu & 0x80) != 0 && mcu != 0xFF
                    ? " (NOW_IS_OOB set: the unit does not clear it)\n"
                    : "\n");
  if (ShowRtl8125Address(bar, "MAC0", 0)) return;
  if (size < kMac0Bkp + 6) {
    DisplayString("rtl8125: no address in MAC0, and BAR 2 does not reach MAC0_BKP: "
                  "the unit will end with status 6\n");
    return;
  }
  bool bkp = ShowRtl8125Address(bar, "MAC0_BKP", kMac0Bkp);
  DisplayString(bkp ? "rtl8125: no address in MAC0, one in MAC0_BKP, which the unit does not "
                      "read: it will end with status 6\n"
                    : "rtl8125: no address in MAC0 or MAC0_BKP: the unit will end with status 6\n");
}
#endif

// Sets up the function at c (FindRtl8168), or refuses it: says why and
// returns false, with its command register as the firmware left it. No
// register of the chip is written, and none is read except, in the RTL8125
// build, the bytes ShowRtl8125Mac shows: the unit resets and initialises
// it.
static uint8_t FindCapability(ConfigSpace c, uint8_t id);

static bool SetupRtl8168(ConfigSpace c, Rtl8168Fn* out) {
  if ((c.r8(kCfgHeaderType) & 0x7F) != 0) return Refuse("rtl8168", "not a type 0 header");
  // Its interrupts come as MSI (EnableMsi), or with RTL_IRQ=msix as MSI-X
  // (EnableMsix); INTx would need the I/O APIC and the ACPI routing
  // tables, which the stub does not read.
  if (KRAKEN_RTL_MSIX) {
    if (FindCapability(c, kPCICapabilityMSIX) == 0) {
      return Refuse("rtl8168", "no MSI-X capability (RTL_IRQ=msix)");
    }
  } else if (FindCapability(c, kPCICapabilityMSI) == 0) {
    return Refuse("rtl8168", "no MSI capability");
  }
  uint64_t bar, size;
  if (!SizeMemoryBar(c, kRtl8168Bar, "rtl8168", &bar, &size)) return false;
  // Port I/O decoding off as well: the unit uses BAR 2 only.
  EnableMemoryDecoding(c, bar, size, c.r16(kCfgCommand),
                       kPCICommandIOEnable | kPCICommandBusMasterEnable, "rtl8168");
#if KRAKEN_RTL_CHIP == 0x8125
  ShowRtl8125Mac(bar, size);
#endif
  KeepRequestsOrderedAndSnooped(c);
  out->cfg = c.base;
  out->bar = bar;
  out->bar_size = size;
  return true;
}

// The Realtek function FindRtl8168 and FindFnPkgFunction take: walks PCI as
// FindRtl8168 says, fills in *out's address and returns whether there is a
// 10ec:8168 (RTL_CHIP) at it, after saying which function it chose (or why
// not), with its configuration space in *c.
static bool WalkToRtl(const PciFunctionId* select, PciFunctionId* out, ConfigSpace* c_out) {
  PciWalk w;
  WalkPci(kRealtekVendor, kRtl8168Device, &w, select);
  if (!w.have_target && select == nullptr) {
    DisplayString("rtl8168: no function " KRAKEN_RTL_ID " found\n");
    return false;
  }
  out->segment = w.target.segment;
  out->bus = w.target.bus;
  out->dev = w.target.dev;
  out->fn = w.target.fn;
  DisplayString("rtl8168: function ");
  DisplayBdf(out->bus, out->dev, out->fn);
  ConfigSpace c = {EcamFunction(out->segment, out->bus, out->dev, out->fn)};
  *c_out = c;
  if (w.have_target) {
    DisplayString(" (");
    DisplayHex(c.r16(kCfgVendor), 4);
    DisplayString(":");
    DisplayHex(c.r16(kCfgDevice), 4);
    DisplayString(")");
  }
  if (select != nullptr) DisplayString(", selected (RTL_FUNCTION)");
  uint64_t others = w.found - (w.target_matches ? 1 : 0);
  if (others > 0) {
    DisplayString(", ");
    DisplayUint64(others);
    DisplayString(" other " KRAKEN_RTL_ID " seen and not used");
  }
  DisplayString("\n");
  if (!w.have_target) return Refuse("rtl8168", "there is no function at the selected address");
  if (!w.target_matches) return Refuse("rtl8168", "the selected function is not a " KRAKEN_RTL_ID);
  return true;
}

bool FindRtl8168(const PciFunctionId* select, Rtl8168Fn* out) {
  PciFunctionId id;
  ConfigSpace c;
  if (!WalkToRtl(select, &id, &c)) return false;
  out->segment = id.segment;
  out->bus = id.bus;
  out->dev = id.dev;
  out->fn = id.fn;
  return SetupRtl8168(c, out);
}

/* ----------------------------------------------------------------------
 * A function handed out as a window package (RAW_UNIT_START=fnpkg)
 * -------------------------------------------------------------------- */

// Sizes BAR `index` of the function at c for a window package: true with
// its address and size for a memory BAR (32- or 64-bit; *is64 says which)
// that the firmware assigned, a power of two from a page to kMaxUnitBar,
// aligned to its size. Anything else is an empty slot (false), never a
// refusal: a port I/O BAR, an unimplemented one, one without an address,
// one smaller than a page (it may share its page with another function's
// registers), one larger than kMaxUnitBar, or a misaligned one. Says on one
// line what it found. The BAR and the command register are put back as
// they were.
static bool SizeFnPkgBar(ConfigSpace c, uint32_t index, uint64_t* bar_out, uint64_t* size_out,
                         bool* is64) {
  const uint32_t bar_lo_at = kCfgBar0 + 4 * index;
  const uint32_t bar_hi_at = bar_lo_at + 4;
  uint32_t lo = c.r32(bar_lo_at);
  *is64 = false;
  auto empty = [&](const char* why) {
    DisplayString("fnpkg: BAR ");
    DisplayUint64(index);
    DisplayString(": empty (");
    DisplayString(why);
    DisplayString(")\n");
    return false;
  };
  if (lo & kPCIBARIsIOspace) return empty("port I/O");
  uint32_t type = lo & kPCIBARTypeMask;
  if (type != kPCIBARType64 && type != kPCIBARType32) return empty("reserved memory type");
  bool wide = type == kPCIBARType64;
  if (wide && index == kSccPciBars - 1) return empty("a 64-bit BAR in the last slot");
  uint32_t hi = wide ? c.r32(bar_hi_at) : 0;
  uint16_t command = c.r16(kCfgCommand);
  c.w16(kCfgCommand, command & ~(kPCICommandMemoryEnable | kPCICommandIOEnable));
  c.w32(bar_lo_at, 0xFFFFFFFF);
  if (wide) c.w32(bar_hi_at, 0xFFFFFFFF);
  uint64_t mask = (wide ? uint64_t{c.r32(bar_hi_at)} << 32 : 0xFFFFFFFF00000000ull) |
                  (c.r32(bar_lo_at) & ~0xFu);
  c.w32(bar_lo_at, lo);
  if (wide) c.w32(bar_hi_at, hi);
  c.w16(kCfgCommand, command);
  *is64 = wide;
  if ((mask & 0xFFFFFFFFu) == 0) return empty("not implemented");
  uint64_t bar = (uint64_t{hi} << 32) | (lo & ~0xFu);
  uint64_t size = ~mask + 1;
  if ((size & (size - 1)) != 0) return empty("no valid size");
  DisplayString("fnpkg: BAR ");
  DisplayUint64(index);
  DisplayString(wide ? " (64-bit) at " : " (32-bit) at ");
  DisplayUint64(bar);
  DisplayString(" size ");
  DisplayUint64(size);
  DisplayString("\n");
  if (bar == 0) return empty("no address: the firmware assigned none");
  if (size < kPage) return empty("smaller than a page");
  if (size > kMaxUnitBar) return empty("larger than 16 MiB");
  if (bar % size != 0) return empty("not aligned to its size");
  *bar_out = bar;
  *size_out = size;
  return true;
}

BarPieces CutBar(uint64_t size, uint64_t nholes, const uint64_t* hole_lo,
                 const uint64_t* hole_hi) {
  // The holes, clipped to [0, size), empty ones dropped, sorted by start
  // (at most two), then merged where they touch or overlap.
  uint64_t lo[2], hi[2], n = 0;
  for (uint64_t i = 0; i < nholes && i < 2; ++i) {
    uint64_t a = hole_lo[i] < size ? hole_lo[i] : size;
    uint64_t b = hole_hi[i] < size ? hole_hi[i] : size;
    if (a < b) {
      lo[n] = a;
      hi[n] = b;
      ++n;
    }
  }
  if (n == 2 && lo[1] < lo[0]) {
    uint64_t t = lo[0];
    lo[0] = lo[1];
    lo[1] = t;
    t = hi[0];
    hi[0] = hi[1];
    hi[1] = t;
  }
  if (n == 2 && lo[1] <= hi[0]) {
    if (hi[1] > hi[0]) hi[0] = hi[1];
    n = 1;
  }
  BarPieces p = {};
  uint64_t at = 0;
  for (uint64_t i = 0; i < n; ++i) {
    if (at < lo[i]) {
      p.lo[p.n] = at;
      p.hi[p.n] = lo[i];
      ++p.n;
    }
    at = hi[i];
  }
  if (at < size) {
    p.lo[p.n] = at;
    p.hi[p.n] = size;
    ++p.n;
  }
  return p;
}

// Sets up the function at c for a window package (FindFnPkgFunction), or
// refuses it: says why and returns false.
static bool SetupFnPkg(ConfigSpace c, FnPkgFn* out) {
  if ((c.r8(kCfgHeaderType) & 0x7F) != 0) return Refuse("fnpkg", "not a type 0 header");
  // Its interrupts come as MSI or, with RTL_IRQ=msix, MSI-X, as SetupRtl8168.
  if (KRAKEN_RTL_MSIX) {
    if (FindCapability(c, kPCICapabilityMSIX) == 0) {
      return Refuse("fnpkg", "no MSI-X capability (RTL_IRQ=msix)");
    }
  } else if (FindCapability(c, kPCICapabilityMSI) == 0) {
    return Refuse("fnpkg", "no MSI capability");
  }
  uint64_t mapped = 0;
  for (uint32_t i = 0; i < kSccPciBars; ++i) {
    out->bars[i] = {};
    uint64_t bar, size;
    bool is64;
    if (SizeFnPkgBar(c, i, &bar, &size, &is64)) {
      out->bars[i] = {bar, size};
      MapUncached(bar, bar + size);  // the kernel's own mapping, as EnableMemoryDecoding
      ++mapped;
    }
    if (is64) ++i;  // its upper half's slot stays empty (start.h)
  }
  if (mapped == 0) return Refuse("fnpkg", "no usable memory BAR");
  FlushTlbAndCaches();
  // The MSI-X table and PBA, by exact byte ranges, which the pieces leave out.
  out->have_msix = false;
  uint8_t msix = FindCapability(c, kPCICapabilityMSIX);
  if (msix != 0) {
    uint32_t entries = (c.r16(msix + 2) & kPCIMSIXTableSizeMask) + 1;
    uint32_t table = c.r32(msix + 4), pba = c.r32(msix + 8);
    out->have_msix = true;
    out->table_bir = table & kPCIMSIXBirMask;
    out->table_lo = table & ~kPCIMSIXBirMask;
    out->table_hi = out->table_lo + uint64_t{entries} * kPCIMSIXEntryBytes;
    out->pba_bir = pba & kPCIMSIXBirMask;
    out->pba_lo = pba & ~kPCIMSIXBirMask;
    out->pba_hi = out->pba_lo + 8 * ((uint64_t{entries} + 63) / 64);
    DisplayString("fnpkg: MSI-X table BAR ");
    DisplayUint64(out->table_bir);
    DisplayString(" [");
    DisplayUint64(out->table_lo);
    DisplayString(", ");
    DisplayUint64(out->table_hi);
    DisplayString("), PBA BAR ");
    DisplayUint64(out->pba_bir);
    DisplayString(" [");
    DisplayUint64(out->pba_lo);
    DisplayString(", ");
    DisplayUint64(out->pba_hi);
    DisplayString(")\n");
  }
  uint16_t command = c.r16(kCfgCommand);
  uint16_t on = (command | kPCICommandMemoryEnable) &
                ~(kPCICommandIOEnable | kPCICommandBusMasterEnable);
  c.w16(kCfgCommand, on);
  on = c.r16(kCfgCommand);  // completes the write (7.2.2)
  DisplayString("fnpkg: command ");
  DisplayHex(on, 4);
  DisplayString(" (was ");
  DisplayHex(command, 4);
  DisplayString("): memory decoding on, I/O decoding off, bus mastering off\n");
#if KRAKEN_RTL_CHIP == 0x8125
  if (out->bars[kRtl8168Bar].size != 0) {
    ShowRtl8125Mac(out->bars[kRtl8168Bar].bar, out->bars[kRtl8168Bar].size);
  }
#endif
  KeepRequestsOrderedAndSnooped(c);
  out->cfg = c.base;
  return true;
}

bool FindFnPkgFunction(const PciFunctionId* select, FnPkgFn* out) {
  PciFunctionId id;
  ConfigSpace c;
  if (!WalkToRtl(select, &id, &c)) return false;
  out->segment = id.segment;
  out->bus = id.bus;
  out->dev = id.dev;
  out->fn = id.fn;
  return SetupFnPkg(c, out);
}

#if KRAKEN_D2 && KRAKEN_RAW_UNIT_START == 4
#if !defined(KRAKEN_RTL_FUNCTION2_BUS) || !defined(KRAKEN_RTL_FUNCTION2_DEV) || \
    !defined(KRAKEN_RTL_FUNCTION2_FN)
#error "build with runtime/efi/build.sh: RAW_UNIT_START=fnpkg2 needs RTL_FUNCTION2"
#endif
constexpr PciFunctionId kRtlFunction2 = {0, KRAKEN_RTL_FUNCTION2_BUS, KRAKEN_RTL_FUNCTION2_DEV,
                                         KRAKEN_RTL_FUNCTION2_FN};

const PciFunctionId* RtlFunction2Selector() { return &kRtlFunction2; }

bool FindFnPkgFunction2(const FnPkgFn& first, FnPkgFn* out) {
  if (first.segment == kRtlFunction2.segment && first.bus == kRtlFunction2.bus &&
      first.dev == kRtlFunction2.dev && first.fn == kRtlFunction2.fn) {
    return Refuse("fnpkg", "refused: same function (RTL_FUNCTION2 is the first function)");
  }
  DisplayString("fnpkg: second function (RTL_FUNCTION2)\n");
  return FindFnPkgFunction(&kRtlFunction2, out);
}
#endif  // KRAKEN_D2

#if KRAKEN_D2
bool FindVirtioNetSecond(VirtioNetFn* out) {
  PciWalk w;
  WalkPci(kVirtioVendor, kVirtioNetModern, &w);
  if (!w.have_second) {
    DisplayString("virtio-net: no second function 1af4:1041 found\n");
    return false;
  }
  out->segment = w.second.segment;
  out->bus = w.second.bus;
  out->dev = w.second.dev;
  out->fn = w.second.fn;
  DisplayString("virtio-net: second function ");
  DisplayBdf(out->bus, out->dev, out->fn);
  DisplayString(" (1af4:1041, D2)\n");
  ConfigSpace c = {EcamFunction(out->segment, out->bus, out->dev, out->fn)};
  return SetupVirtioNet(c, out);
}
#endif

// The functions StartBusMastering turned bus mastering on for, for
// StopHandedOutBusMastering. A unit gets at most one network function; the
// room for more costs nothing.
static PciFunctionId gMastering[4];
static uint64_t gMasteringCount = 0;

// The bridges between the function on `bus` of `segment` and the root of
// its ECAM range, nearest first: the bridge (type 1 header) whose secondary
// bus `bus` is, then the one above that bridge's own bus, until a bus no
// bridge leads to (the root bus of a host bridge, which need not be the
// first bus of the ECAM range: QEMU's pxb-pcie, for one, adds host bridges
// with their own root buses). Calls visit(c) for each; returns how many.
template <typename F>
static uint64_t ForEachBridgeAbove(uint16_t segment, uint8_t bus, F visit) {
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
    visit(c);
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
  return bridges;
}

bool BehindConventionalBridge(const PciFunctionId& f) {
  bool conventional = false;
  ForEachBridgeAbove(f.segment, f.bus, [&](ConfigSpace c) {
    // A bridge without a PCI Express capability is a PCI-to-PCI bridge, and
    // one whose Device/Port Type (PCI Express capability, bits 7:4 of the
    // capabilities register at +2) is 7 is a PCI Express-to-PCI/PCI-X
    // bridge (PCI Express Base Specification 6.0, 7.5.3.2): either may
    // replace the requester id of what is behind it with its own (VT-d
    // 5.1.1, 3.12.1, 3.12.2).
    uint8_t x = FindCapability(c, kPCICapabilityExpress);
    if (x == 0 || ((c.r16(x + 2) >> 4) & 0xF) == 7) conventional = true;
  });
  return conventional;
}

BusMastering StartBusMastering(uint16_t segment, uint8_t bus, uint8_t dev, uint8_t fn) {
  // Said before the verified writes (ord_x64.asm, CfgWrite16Verify).
  DisplayString("pci: bus mastering to be turned on for ");
  DisplayBdf(bus, dev, fn);
  DisplayString(" and the bridges above it\n");
  // A bridge forwards its secondary side's memory requests upstream only
  // while its own Bus Master Enable is set (PCI Express Base Specification
  // 6.0, 7.5.1.1.3), so each bridge on the path needs it as well. QEMU's
  // bridges do (hw/pci/pci.c, pci_set_master: a bridge's bus-master address
  // space, which its devices' DMA goes through, is enabled only with the
  // bit).
  // A bridge or function whose bit does not read back set is reported and
  // left: no DMA of the function then reaches memory.
  uint64_t stuck_bridges = 0;
  uint64_t bridges = ForEachBridgeAbove(segment, bus, [&](ConfigSpace c) {
    stuck_bridges += !c.w16v(kCfgCommand, c.r16(kCfgCommand) | kPCICommandBusMasterEnable, kPCICommandBusMasterEnable);
  });
  ConfigSpace c = {EcamFunction(segment, bus, dev, fn)};
  uint16_t command = 0;
  if (!c.w16v(kCfgCommand, c.r16(kCfgCommand) | kPCICommandBusMasterEnable, kPCICommandBusMasterEnable, &command)) {
    SayStuck({segment, bus, dev, fn}, "bus mastering on", command);
  }
  if (stuck_bridges != 0) {
    DisplayString("pci: ");
    DisplayUint64(stuck_bridges);
    DisplayString(" bridges above ");
    DisplayBdf(bus, dev, fn);
    DisplayString(" stuck: bus mastering on did not read back as written\n");
  }
  command = c.r16(kCfgCommand);  // completes the write (7.2.2)
  bool known = false;
  for (uint64_t i = 0; i < gMasteringCount; ++i) {
    const PciFunctionId& m = gMastering[i];
    known = known || (m.segment == segment && m.bus == bus && m.dev == dev && m.fn == fn);
  }
  if (!known && gMasteringCount < sizeof gMastering / sizeof gMastering[0]) {
    gMastering[gMasteringCount++] = {segment, bus, dev, fn};
  }
  DisplayString("pci: bus mastering on for ");
  DisplayBdf(bus, dev, fn);
  DisplayString(" (command ");
  DisplayHex(command, 4);
  DisplayString(") and ");
  DisplayUint64(bridges);
  DisplayString(" bridges above it\n");
  return {command, bridges};
}

void StopHandedOutBusMastering() {
  for (uint64_t i = 0; i < gMasteringCount; ++i) {
    const PciFunctionId& m = gMastering[i];
    ConfigSpace c = {EcamFunction(m.segment, m.bus, m.dev, m.fn)};
    if (c.base == 0) continue;
    SayBusMasteringOff(m);
    // One write, one read back: a function that does not take it (stuck, or
    // gone and reading all ones) is reported and the next one is stopped.
    uint16_t command = 0;
    const bool off = c.w16v(KRAKEN_PCI_STOP_AT(kCfgCommand), c.r16(KRAKEN_PCI_STOP_AT(kCfgCommand)) & ~kPCICommandBusMasterEnable,
                            kPCICommandBusMasterEnable, &command);
    DisplayString(off ? "pci: bus mastering off for " : "pci: bus mastering stays on for ");
    DisplayBdf(m.bus, m.dev, m.fn);
    DisplayString(" at the unit's end (command ");
    DisplayHex(command, 4);
    DisplayString(")\n");
  }
}

bool MaskHandedOutMessages() {
  bool any = false;
  for (uint64_t i = 0; i < gMasteringCount; ++i) {
    const PciFunctionId& m = gMastering[i];
    ConfigSpace c = {EcamFunction(m.segment, m.bus, m.dev, m.fn)};
    if (c.base == 0) continue;
    // MSI-X on: its Function Mask (a message raised now sets a Pending bit
    // and is not sent). Else MSI on: MSI Enable := 0 (MSI without
    // per-vector masking). INTx is off already (Interrupt Disable, set with
    // either). The write, its one read back and the LFENCE that holds the
    // caller's STI behind it are one routine (CfgWrite16Verify). A function
    // that does not take the write is reported ("NOT masked") and the next
    // one is masked.
    const char* how = nullptr;
    uint8_t cap = FindCapability(c, kPCICapabilityMSIX);
    uint16_t control = 0;
    bool masked = false;
    if (cap != 0 && (c.r16(cap + 2) & kPCIMSIXEnable) != 0) {
      SayMasking(m);
      masked = c.w16v(cap + 2, c.r16(cap + 2) | kPCIMSIXFunctionMask, kPCIMSIXFunctionMask, &control);
      how = "MSI-X function mask";
    } else if ((cap = FindCapability(c, kPCICapabilityMSI)) != 0 && (c.r16(cap + 2) & kPCIMSIEnable) != 0) {
      SayMasking(m);
      masked = c.w16v(cap + 2, static_cast<uint16_t>(c.r16(cap + 2) & ~kPCIMSIEnable), kPCIMSIEnable, &control);
      how = "MSI off";
    }
    if (how == nullptr) continue;
    any = true;
    DisplayString(masked ? "quiesce: messages masked for " : "quiesce: messages NOT masked for ");
    DisplayBdf(m.bus, m.dev, m.fn);
    DisplayString(" (");
    DisplayString(how);
    DisplayString(", control ");
    DisplayHex(control, 4);
    DisplayString(")\n");
  }
  return any;
}

uint16_t StopBusMastering(const PciFunctionId& f) {
  ConfigSpace c = {EcamFunction(f.segment, f.bus, f.dev, f.fn)};
  if (c.base == 0) return 0xFFFF;  // no configuration space: read as still on
  SayBusMasteringOff(f);
  // One write, one read back; the caller judges the command returned. The
  // line says what the read back showed.
  const bool off = c.w16v(kCfgCommand, c.r16(kCfgCommand) & ~kPCICommandBusMasterEnable, kPCICommandBusMasterEnable);
  uint16_t command = c.r16(kCfgCommand);
  DisplayString(off ? "pci: bus mastering off for " : "pci: bus mastering stays on for ");
  DisplayBdf(f.bus, f.dev, f.fn);
  DisplayString(" (command ");
  DisplayHex(command, 4);
  DisplayString(")\n");
  return command;
}

#if defined(KRAKEN_DOMAINS_K6) && KRAKEN_DOMAINS_K6
bool BusMasteringOn(const PciFunctionId& f) {
  ConfigSpace c = {EcamFunction(f.segment, f.bus, f.dev, f.fn)};
  if (c.base == 0) return true;  // no configuration space: read as still on
  return (c.r16(kCfgCommand) & kPCICommandBusMasterEnable) != 0;
}
#endif

static uint8_t FindCapability(ConfigSpace c, uint8_t id) {
  if ((c.r16(kCfgStatus) & kPCIStatusCapabilitiesList) == 0) return 0;
  uint8_t at = c.r8(kCfgCapPtr) & 0xFC;
  for (int count = 0; at >= 0x40 && count < 48; ++count, at = c.r8(at + 1) & 0xFC) {
    if (c.r8(at) == id) return at;
  }
  return 0;
}

uint8_t FindCapability(const PciFunctionId& f, uint8_t id) {
  return FindCapability(ConfigSpace{EcamFunction(f.segment, f.bus, f.dev, f.fn)}, id);
}

MsiControls DisableMsiAndMsix(const PciFunctionId& f) {
  ConfigSpace c = {EcamFunction(f.segment, f.bus, f.dev, f.fn)};
  MsiControls s = {};
  if (c.base == 0) return s;
  s.msi_cap = FindCapability(c, kPCICapabilityMSI);
  s.msix_cap = FindCapability(c, kPCICapabilityMSIX);
#if !(defined(KRAKEN_STOP_NEG_NO_MSI_OFF) && KRAKEN_STOP_NEG_NO_MSI_OFF)
  // Verified writes (CfgWrite16Verify), one try each: the caller prints its
  // start line first, and the controls read back below (on or off) after.
  if (s.msi_cap != 0) c.w16v(s.msi_cap + 2, static_cast<uint16_t>(c.r16(s.msi_cap + 2) & ~kPCIMSIEnable), kPCIMSIEnable);
  if (s.msix_cap != 0) c.w16v(s.msix_cap + 2, static_cast<uint16_t>(c.r16(s.msix_cap + 2) & ~kPCIMSIXEnable), kPCIMSIXEnable);
#endif
  // Read back: each read completes after the writes before it (7.2.2).
  if (s.msi_cap != 0) s.msi_control = c.r16(s.msi_cap + 2);
  if (s.msix_cap != 0) s.msix_control = c.r16(s.msix_cap + 2);
  return s;
}

// Set by the first StopHandedOutInterrupts: the exit path runs it before its
// reports and HaltUnit runs it again for every ending; only the first acts.
static uint32_t gInterruptsStopped = 0;

void StopHandedOutInterrupts(bool clear_irtes) {
  if (OnceTry32(&gInterruptsStopped) == 0) return;
  for (uint64_t i = 0; i < gMasteringCount; ++i) {
    const PciFunctionId& m = gMastering[i];
    if (EcamFunction(m.segment, m.bus, m.dev, m.fn) == 0) continue;
    // 1. MSI and MSI-X off (Message Control), read back. INTx stays off:
    // EnableMsi and EnableMsix set Interrupt Disable. The read's completion
    // may not pass a posted write the function issued before it (PCI
    // Express Base Specification 6.0, 2.4.1; Relaxed Ordering is off,
    // KeepRequestsOrderedAndSnooped), and a message is a posted memory
    // write: when the read returns, every message the function sent has
    // reached the root complex, and it sends no more.
    DisplayString("stop: turning messages off for ");  // before the writes
    DisplayBdf(m.bus, m.dev, m.fn);
    DisplayString("\n");
    MsiControls s = DisableMsiAndMsix(m);
    // 2. Its IRTEs not present, each one's interrupt entry cache entry
    // invalidated and the invalidation waited for (VT-d 6.5.2.7): a message
    // already at the remapping unit is remapped or blocked before the wait
    // returns (6.5.5, interrupt draining). A message later than that would
    // find a not-present entry: a remapping fault, which the unit records
    // and the fault poll at the unit's end prints, not an interrupt.
    // A hold of the IOMMU's lock by this CPU leaves them (dmar_x64.h).
    uint64_t cleared = 0;
    const bool held_here = clear_irtes && !DmarClearIrtesAtEnd(m, &cleared);
    // Bus mastering goes off next, at every caller (StopHandedOutBusMastering).
    DisplayString("stop: ");
    DisplayBdf(m.bus, m.dev, m.fn);
    DisplayString(s.msi_cap == 0 ? " no MSI" : (s.msi_control & kPCIMSIEnable) ? " MSI on" : " MSI off");
    DisplayString(s.msix_cap == 0 ? ", no MSI-X" : (s.msix_control & kPCIMSIXEnable) ? ", MSI-X on" : ", MSI-X off");
    if (!clear_irtes) {
      DisplayString(", IRTEs not cleared (trap)");
    } else if (held_here) {
      DisplayString(", IRTEs not cleared (IOMMU lock held here)");
    } else {
      DisplayString(", IRTEs cleared ");
      DisplayUint64(cleared);
    }
    DisplayString("\n");
  }
}

MsiState EnableMsi(const PciFunctionId& f, uint32_t address, uint16_t data) {
  ConfigSpace c = {EcamFunction(f.segment, f.bus, f.dev, f.fn)};
  MsiState s = {};
  s.cap = FindCapability(c, kPCICapabilityMSI);
  if (s.cap == 0) return s;
  SaySettingUp(f, "MSI");  // the line: before the verified writes
  // One try per verified write: if one before the enable does not read back
  // as written, MSI Enable is left 0 (the caller prints the control).
  bool took = true;
  uint8_t msix = FindCapability(c, kPCICapabilityMSIX);
  if (msix != 0) {
    uint16_t mc = c.r16(msix + 2);
    if (mc & kPCIMSIXEnable) {
      took = c.w16v(msix + 2, mc & ~kPCIMSIXEnable, kPCIMSIXEnable) && took;
      s.msix_was_on = true;
    }
  }
  c.w16(kCfgCommand, c.r16(kCfgCommand) | kPCICommandInterruptDisable);
  uint16_t control = c.r16(s.cap + 2);
  took = c.w16v(s.cap + 2, control & ~kPCIMSIEnable, kPCIMSIEnable) && took;
  // The message as DmarRemapInterrupt made it (remappable or compatibility
  // format), in the lower 4 GiB: the upper address half, if any, is 0.
  const bool wide = (control & kPCIMSI64BitCapable) != 0;
  const uint32_t data_at = s.cap + (wide ? 0xC : 0x8);
  took = c.w32v(s.cap + 4, address, ~3u) && took;  // bits 1:0 reserved
  if (wide) took = c.w32v(s.cap + 8, 0, ~0u) && took;
  took = c.w16v(data_at, data, 0xFFFF) && took;
  if (took) {
    c.w16v(s.cap + 2, (control & ~kPCIMSIMultipleMessageEnable) | kPCIMSIEnable, kPCIMSIEnable);
  } else {
    SayStuck(f, "MSI set-up (MSI left off)", c.r16(s.cap + 2));
  }
  s.control = c.r16(s.cap + 2);
  s.address = c.r32(s.cap + 4) | (wide ? uint64_t{c.r32(s.cap + 8)} << 32 : 0);
  s.data = c.r16(data_at);
  s.command = c.r16(kCfgCommand);  // completes the writes (7.2.2)
  return s;
}

bool FindMsixTable(const PciFunctionId& f, const char* name, MsixTable* t) {
  ConfigSpace c = {EcamFunction(f.segment, f.bus, f.dev, f.fn)};
  *t = {};
  t->cap = FindCapability(c, kPCICapabilityMSIX);
  if (t->cap == 0) return Refuse(name, "no MSI-X capability");
  t->entries = (c.r16(t->cap + 2) & kPCIMSIXTableSizeMask) + 1;
  uint32_t table = c.r32(t->cap + 4), pba = c.r32(t->cap + 8);
  t->bir = table & kPCIMSIXBirMask;
  t->offset = table & ~kPCIMSIXBirMask;
  t->pba_bir = pba & kPCIMSIXBirMask;
  t->pba_offset = pba & ~kPCIMSIXBirMask;
  if (t->bir > 4) return Refuse(name, "the MSI-X table's BAR index is not 0-4");
  if (!SizeMemoryBar(c, t->bir, name, &t->bar, &t->bar_size)) return false;
  if (uint64_t{t->offset} + uint64_t{t->entries} * kPCIMSIXEntryBytes > t->bar_size) {
    return Refuse(name, "the MSI-X table does not fit in its BAR");
  }
  MapDeviceRegisters(t->bar, t->bar + t->bar_size);
  return true;
}

MsixState EnableMsix(const PciFunctionId& f, const MsixTable& t, uint32_t address,
                     uint32_t data, bool hold) {
  ConfigSpace c = {EcamFunction(f.segment, f.bus, f.dev, f.fn)};
  MsixState s = {};
  SaySettingUp(f, "MSI-X");  // the line: before the verified writes
  // One try per verified write: if one before the Function Mask's clear does
  // not read back as written, the function stays masked (the caller prints
  // the control).
  bool took = true;
  auto entry = [&](uint32_t i, uint32_t word) {
    return reinterpret_cast<volatile uint32_t*>(t.bar + t.offset + i * kPCIMSIXEntryBytes +
                                                4 * word);
  };
  uint8_t msi = FindCapability(c, kPCICapabilityMSI);
  if (msi != 0) {
    uint16_t mc = c.r16(msi + 2);
    if (mc & kPCIMSIEnable) {
      took = c.w16v(msi + 2, mc & ~kPCIMSIEnable, kPCIMSIEnable) && took;
      s.msi_was_on = true;
    }
  }
  c.w16(kCfgCommand, c.r16(kCfgCommand) | kPCICommandInterruptDisable);
  // MSI-X on with every vector masked while the table is written; the
  // table is reachable through the BAR whatever MSI-X Enable says.
  uint16_t control = c.r16(t.cap + 2);
  took = c.w16v(t.cap + 2, control | kPCIMSIXEnable | kPCIMSIXFunctionMask, kPCIMSIXEnable | kPCIMSIXFunctionMask) &&
         took;
  // Every vector masked (posted writes, in order), drained on the BAR path
  // before entry 0 is programmed (MsixEntryProgram drains its own writes)
  // and the Function Mask is cleared through configuration space.
  for (uint32_t i = 0; i < t.entries; ++i) MmioWrite32(entry(i, 3), MmioRead32(entry(i, 3)) | kPCIMSIXVectorMasked);
  MmioRead32Drain(entry(t.entries - 1, 3));
  MsixEntryProgram(entry(0, 0), address, 0, data);
  if (hold) {  // still under the Function Mask: nothing was sent
    MmioWrite32(entry(0, 3), MmioRead32(entry(0, 3)) | kPCIMSIXVectorMasked);
    MmioRead32Drain(entry(0, 3));
  }
  if (took) {
    c.w16v(t.cap + 2, (c.r16(t.cap + 2) | kPCIMSIXEnable) & ~kPCIMSIXFunctionMask, kPCIMSIXEnable | kPCIMSIXFunctionMask);
  } else {
    SayStuck(f, "MSI-X set-up (function left masked)", c.r16(t.cap + 2));
  }
  s.control = c.r16(t.cap + 2);
  s.address = MmioRead32(entry(0, 0)) | (uint64_t{MmioRead32(entry(0, 1))} << 32);
  s.data = MmioRead32(entry(0, 2));
  s.vector_control = MmioRead32(entry(0, 3));
  for (uint32_t i = 1; i < t.entries; ++i) s.masked += MmioRead32(entry(i, 3)) & kPCIMSIXVectorMasked;
  s.command = c.r16(kCfgCommand);  // completes the writes (7.2.2)
  return s;
}

#if KRAKEN_D2
// KRAKEN_D2: every function StartBusMastering granted still has Bus Master Enable
// set. WalkPci clears it on EVERY function, so a second walk after a grant silently cuts the
// first function's DMA and MSI (found twice: the two-function self-test and fnpkg2). One-function builds
// walk once, before any grant, and do not compile this.
void AssertGrantedBusMastering(const char* where) {
  for (uint64_t i = 0; i < gMasteringCount; ++i) {
    const PciFunctionId& m = gMastering[i];
    ConfigSpace c = {EcamFunction(m.segment, m.bus, m.dev, m.fn)};
    if (c.base != 0 && (c.r16(kCfgCommand) & kPCICommandBusMasterEnable) != 0) continue;
    DisplayString("pci: bus mastering LOST for ");
    DisplayBdf(m.bus, m.dev, m.fn);
    DisplayString(" after ");
    DisplayString(where);
    DisplayString("\n");
    PANIC("pci: a granted function lost bus mastering (a later PCI walk cleared it)");
  }
  DisplayString("pci: bus mastering still on for all ");
  DisplayUint64(gMasteringCount);
  DisplayString(" granted functions (");
  DisplayString(where);
  DisplayString(")\n");
}
#endif


#if defined(KRAKEN_DOMAINS_K6) && KRAKEN_DOMAINS_K6
// A device's teardown when its domain dies (pci_x64.h).
bool MsixMasked(const PciFunctionId& f, const MsixTable* t) {
  ConfigSpace c = {EcamFunction(f.segment, f.bus, f.dev, f.fn)};
  if (c.base == 0) return false;
  uint8_t cap = FindCapability(c, kPCICapabilityMSIX);
  if (cap == 0) return true;
  if ((c.r16(cap + 2) & kPCIMSIXFunctionMask) == 0) return false;
  if (t == nullptr) return true;
  for (uint32_t i = 0; i < t->entries; ++i) {
    auto* vc = reinterpret_cast<volatile uint32_t*>(t->bar + t->offset + i * kPCIMSIXEntryBytes + 12);
    if ((MmioRead32(vc) & kPCIMSIXVectorMasked) == 0) return false;
  }
  return true;
}

bool MaskMsix(const PciFunctionId& f, const MsixTable* t) {
  ConfigSpace c = {EcamFunction(f.segment, f.bus, f.dev, f.fn)};
  if (c.base == 0) return false;
  uint8_t cap = FindCapability(c, kPCICapabilityMSIX);
  if (cap == 0) return true;
  SayMasking(f);
  uint16_t control = 0;
  const bool masked = c.w16v(cap + 2, c.r16(cap + 2) | kPCIMSIXFunctionMask, kPCIMSIXFunctionMask, &control);
  DisplayString(masked ? "quiesce: messages masked for " : "quiesce: messages NOT masked for ");
  DisplayBdf(f.bus, f.dev, f.fn);
  DisplayString(" at teardown (control ");
  DisplayHex(control, 4);
  DisplayString(")\n");
  if (t != nullptr) {
    volatile uint32_t* vc = nullptr;
    for (uint32_t i = 0; i < t->entries; ++i) {
      vc = reinterpret_cast<volatile uint32_t*>(t->bar + t->offset + i * kPCIMSIXEntryBytes + 12);
      MmioWrite32(vc, MmioRead32(vc) | kPCIMSIXVectorMasked);
    }
    if (vc != nullptr) MmioRead32Drain(vc);  // the masks landed before MsixMasked's reads
  }
  return MsixMasked(f, t);
}
#endif

// The messages the unit-end mask holds (pci_x64.h). Reads only: the MSI-X
// capability through configuration space, the BAR register, then the
// Pending Bit Array (read-only, reads have no side effect; PCI Express 6.0,
// 7.7.2.5) in the table's BAR, which FindMsixTable mapped uncached at its
// own address. Value-only: nothing branches on what it reads.
void ReportHeldMessages() {
  for (uint64_t i = 0; i < gMasteringCount; ++i) {
    const PciFunctionId& m = gMastering[i];
    ConfigSpace c = {EcamFunction(m.segment, m.bus, m.dev, m.fn)};
    if (c.base == 0) continue;
    uint8_t cap = FindCapability(c, kPCICapabilityMSIX);
    if (cap == 0) continue;
    uint16_t control = c.r16(cap + 2);
    if ((control & kPCIMSIXEnable) == 0 || (control & kPCIMSIXFunctionMask) == 0) continue;
    uint32_t entries = (control & kPCIMSIXTableSizeMask) + 1u;
    uint32_t table = c.r32(cap + 4), pba = c.r32(cap + 8);
    uint32_t bir = pba & kPCIMSIXBirMask;
    DisplayString("quiesce: messages held for ");
    DisplayBdf(m.bus, m.dev, m.fn);
    const char* why = nullptr;
    uint64_t base = 0;
    if (bir != (table & kPCIMSIXBirMask) || bir > 5) {
      why = "the Pending Bit Array is not in the table's BAR";
    } else {
      uint32_t lo = c.r32(0x10 + 4 * bir);
      if ((lo & 1) != 0) {
        why = "an I/O BAR";
      } else {
        base = lo & ~0xFull;
        if ((lo & 6) == 4 && bir < 5) base |= uint64_t{c.r32(0x10 + 4 * bir + 4)} << 32;
        uint64_t first = base + (pba & ~kPCIMSIXBirMask), last = first + ((entries + 31) / 32) * 4 - 1;
        if (base == 0 || !IsMapped4k(first & ~0xFFFull) || !IsMapped4k(last & ~0xFFFull)) why = "its BAR is not mapped";
      }
    }
    if (why != nullptr) {
      DisplayString(": not read (");
      DisplayString(why);
      DisplayString(")\n");
      continue;
    }
    auto words = reinterpret_cast<volatile uint32_t*>(base + (pba & ~kPCIMSIXBirMask));
    uint32_t pending = 0;
    uint32_t bits[(kPCIMSIXTableSizeMask + 1) / 32];
    for (uint32_t w = 0; w < (entries + 31) / 32; ++w) {
      bits[w] = MmioRead32(words + w);
      if (w == (entries - 1) / 32 && entries % 32 != 0) bits[w] &= (1u << (entries % 32)) - 1;
      pending += static_cast<uint32_t>(__builtin_popcount(bits[w]));
    }
    DisplayString(": ");
    DisplayUint64(pending);
    DisplayString(" of ");
    DisplayUint64(entries);
    DisplayString(" pending (entries");
    for (uint32_t e = 0; e < entries; ++e) {
      if ((bits[e / 32] >> (e % 32)) & 1) {
        DisplayString(" ");
        DisplayUint64(e);
      }
    }
    DisplayString(")\n");
  }
}
#if defined(KRAKEN_FNPKG_FUNCTION) && KRAKEN_FNPKG_FUNCTION
// The window package's function test (pci_x64.h).
#if !defined(KRAKEN_FNPKG_FUNCTION_BUS) || !defined(KRAKEN_FNPKG_FUNCTION_DEV) || \
    !defined(KRAKEN_FNPKG_FUNCTION_FN)
#error "build with runtime/efi/build.sh: FNPKG_FUNCTION=BB:DD.F"
#endif
constexpr PciFunctionId kFnPkgFunction = {0, KRAKEN_FNPKG_FUNCTION_BUS, KRAKEN_FNPKG_FUNCTION_DEV,
                                          KRAKEN_FNPKG_FUNCTION_FN};

const PciFunctionId* FnPkgFunctionSelector() { return &kFnPkgFunction; }

bool FindFnPkgFunctionAt(const PciFunctionId* select, FnPkgFn* out) {
#if defined(KRAKEN_KMSI_NEG_VENDOR_WALK) && KRAKEN_KMSI_NEG_VENDOR_WALK
  // The negative control: the Realtek walk, which takes the selected
  // function only if its IDs are the Realtek chip's.
  return FindFnPkgFunction(select, out);
#else
  // No IDs are asked for: a vendor of 0xFFFF reads only where there is no
  // function, so nothing matches and the address alone picks the target.
  // The walk still turns every function's bus mastering off.
  PciWalk w;
  WalkPci(0xFFFF, 0xFFFF, &w, select);
  DisplayString("fnpkg: function ");
  DisplayBdf(select->bus, select->dev, select->fn);
  if (!w.have_target) {
    DisplayString("\n");
    return Refuse("fnpkg", "there is no function at the selected address (FNPKG_FUNCTION)");
  }
  ConfigSpace c = {EcamFunction(select->segment, select->bus, select->dev, select->fn)};
  DisplayString(" (");
  DisplayHex(c.r16(kCfgVendor), 4);
  DisplayString(":");
  DisplayHex(c.r16(kCfgDevice), 4);
  DisplayString("), selected by its address (FNPKG_FUNCTION)\n");
  out->segment = select->segment;
  out->bus = select->bus;
  out->dev = select->dev;
  out->fn = select->fn;
  return SetupFnPkg(c, out);
#endif
}
#endif

#if (defined(KRAKEN_LINE_STORM_LIMIT) && KRAKEN_LINE_STORM_LIMIT) || \
    (defined(KRAKEN_DOMAINS_K6) && KRAKEN_DOMAINS_K6)
#include "msi_mask_x64.h"  // MsiMaskBitsAt, MsiVectorUnmasked
#endif

#if defined(KRAKEN_LINE_STORM_LIMIT) && KRAKEN_LINE_STORM_LIMIT
// K-MSI storm bound (pci_x64.h).
bool MsiGate(const PciFunctionId& f, uint8_t cap, bool on, bool* by_mask_bit) {
  ConfigSpace c = {EcamFunction(f.segment, f.bus, f.dev, f.fn)};
  *by_mask_bit = false;
  if (c.base == 0 || cap == 0) return false;
  const uint16_t control = c.r16(cap + 2);
#if !(defined(KRAKEN_KMSI_NEG_MASKBIT_ONLY) && KRAKEN_KMSI_NEG_MASKBIT_ONLY)
  if ((control & kPCIMSIPerVectorMasking) == 0) {
    // No pending bit: a message the function would send while MSI Enable
    // is 0 is not sent at all (the unit polls for it on re-arm).
    // One verified write (CfgWrite16Verify), one read back: the caller
    // judges the result. A line says where before it.
    SayMsiGate(f, on, nullptr);
    uint16_t got = 0;
    c.w16v(cap + 2, on ? (control | kPCIMSIEnable) : (control & ~kPCIMSIEnable), kPCIMSIEnable, &got);
    SayMsiGate(f, on, &got);
    return ((got & kPCIMSIEnable) != 0) == on;
  }
#endif
  // The negative control MASKBIT_ONLY comes here for every function.
  *by_mask_bit = true;
  const uint32_t at = MsiMaskBitsAt(cap, control);
  const uint32_t bits = c.r32(at);
  c.w32(at, on ? (bits & ~1u) : (bits | 1u));
  return ((c.r32(at) & 1u) == 0) == on;
}

uint16_t PciRead16(const PciFunctionId& f, uint32_t at) {
  ConfigSpace c = {EcamFunction(f.segment, f.bus, f.dev, f.fn)};
  return c.base == 0 ? 0xFFFF : c.r16(at);
}

bool MsiOffUnmasked(const PciFunctionId& f, uint8_t cap) {
  ConfigSpace c = {EcamFunction(f.segment, f.bus, f.dev, f.fn)};
  return c.base == 0 || MsiOffAndUnmasked(c, cap);
}
#endif

#if defined(KRAKEN_DOMAINS_K6) && KRAKEN_DOMAINS_K6
// Teardown's MSI vector unmask (pci_x64.h).
bool UnmaskMsiVector(const PciFunctionId& f, uint8_t cap, uint16_t control) {
  ConfigSpace c = {EcamFunction(f.segment, f.bus, f.dev, f.fn)};
  return c.base == 0 || MsiVectorUnmasked(c, cap, control);
}
#endif

#if defined(KRAKEN_LINE_STORM_LIMIT) && KRAKEN_LINE_STORM_LIMIT
// MsiGate's lines around its verified MSI Enable write (pci_x64.h): without
// `control`, "pci: MSI to be turned on|off for BB:DD.F" before the write;
// with it, "pci: MSI on|off for BB:DD.F (control XXXX)" after.
void SayMsiGate(const PciFunctionId& f, bool on, const uint16_t* control) {
  DisplayString(control == nullptr ? (on ? "pci: MSI to be turned on for " : "pci: MSI to be turned off for ")
                                   : (on ? "pci: MSI on for " : "pci: MSI off for "));
  DisplayBdf(f.bus, f.dev, f.fn);
  if (control != nullptr) {
    DisplayString(" (control ");
    DisplayHex(*control, 4);
    DisplayString(")");
  }
  DisplayString("\n");
}
#endif

// The PCI walk's bus-mastering stop (StopBusMastering) writes once and reads
// back once: a function the walk merely meets may hardwire Bus Master Enable to
// 1 (some host bridges do: "hardwired to a 1. Writes to this bit position have
// no effect"). Such a function is reported here and passed; the walk goes on,
// and records it (WalkPci): it is not handed out. A function that is handed out
// has its own verified write (StartBusMastering and the stops at teardown and
// at the unit's end).
void SayBusMasteringStays(const PciFunctionId& f) {
  DisplayString("pci: bus mastering stays on for ");
  DisplayBdf(f.bus, f.dev, f.fn);
  DisplayString(" (hardwired: the clearing write had no effect)\n");
}

// EnableMsi's and EnableMsix's line, before their verified writes.
void SaySettingUp(const PciFunctionId& f, const char* what) {
  DisplayString("pci: ");
  DisplayString(what);
  DisplayString(" to be set up for ");
  DisplayBdf(f.bus, f.dev, f.fn);
  DisplayString("\n");
}

#if defined(KRAKEN_DOMAINS_K6) && KRAKEN_DOMAINS_K6
// The DOMAINS K6 teardown's function writes, each verified or shown not
// answering (pci_x64.h; ord_x64.asm, CfgUpdate16OrGone, which also makes
// the read the new value is built from, and writes nothing if that read is
// all ones). They use the
// capability offsets recorded at setup (DevMemSetFunction): no capability
// walk, whose reads a function not answering would end at its bound.
static void SayNotAnswering(const PciFunctionId& f, const char* what) {
  DisplayString("devmem: teardown: function ");
  DisplayBdf(f.bus, f.dev, f.fn);
  DisplayString(" not answering (");
  DisplayString(what);
  DisplayString(" FFFF)\n");
}

static uint16_t UpdateOrGone(ConfigSpace c, uint32_t at, uint16_t clear, uint16_t set) {
  return CfgUpdate16OrGone(reinterpret_cast<volatile uint16_t*>(c.base + at), clear, set);
}

// An UpdateOrGone that read back neither FFFFh nor as written (the bits under
// clear 0, those under set 1): the function answers but did not take the
// write (stuck). It is treated as a function not answering: *gone set, the
// caller marks it so and writes it no more, and the teardown's IOMMU steps
// keep it away from memory and interrupts (devmem_x64.cc).
static bool StuckAtTeardown(const PciFunctionId& f, const char* what, uint16_t got, uint16_t clear,
                            uint16_t set, bool* gone) {
  if (got == 0xFFFF || ((got & clear) == 0 && (got & set) == set)) return false;
  *gone = true;
  DisplayString("devmem: teardown: function ");
  DisplayBdf(f.bus, f.dev, f.fn);
  DisplayString(" stuck (");
  DisplayString(what);
  DisplayString(" ");
  DisplayHex(got, 4);
  DisplayString("): marked gone\n");
  return true;
}

// The function gone between its Function Mask and its vectors' masks.
static bool SayVectorsGone(const PciFunctionId& f, bool* gone) {
  *gone = true;
  DisplayString("quiesce: ");
  DisplayBdf(f.bus, f.dev, f.fn);
  DisplayString(" not answering: its vectors not masked at the function\n");
  return true;  // the IRTEs carry it (devmem_x64.cc); nothing of f is read after this
}

uint16_t StopBusMasteringOrGone(const PciFunctionId& f, bool* gone) {
  ConfigSpace c = {EcamFunction(f.segment, f.bus, f.dev, f.fn)};
  if (c.base == 0) return 0xFFFF;  // no configuration space: read as still on
  SayBusMasteringOff(f);
  const uint16_t got = UpdateOrGone(c, KRAKEN_PCI_STOP_AT(kCfgCommand), kPCICommandBusMasterEnable, 0);
  if (got == 0xFFFF) {  // Command bits 15:11 read 0 for a present function
    *gone = true;
    SayNotAnswering(f, "command");
    return got;
  }
  if (StuckAtTeardown(f, "command", got, kPCICommandBusMasterEnable, 0, gone)) return got;
  DisplayString("pci: bus mastering off for ");
  DisplayBdf(f.bus, f.dev, f.fn);
  DisplayString(" (command ");
  DisplayHex(got, 4);
  DisplayString(")\n");
  return got;
}

bool MaskMsixAt(const PciFunctionId& f, uint8_t cap, const MsixTable* t, bool* gone) {
  ConfigSpace c = {EcamFunction(f.segment, f.bus, f.dev, f.fn)};
  if (c.base == 0) return false;
  if (cap == 0) return true;
  SayMasking(f);
  const uint16_t control = UpdateOrGone(c, cap + 2, 0, kPCIMSIXFunctionMask);
  if (control == 0xFFFF) {  // MSI-X Message Control bits 13:11 read 0 for a present function
    *gone = true;
    DisplayString("quiesce: ");
    DisplayBdf(f.bus, f.dev, f.fn);
    DisplayString(" not answering: messages not masked at the function\n");
    return true;  // nothing of the function is read after this (its MMIO would read all ones)
  }
  if (StuckAtTeardown(f, "MSI-X control", control, 0, kPCIMSIXFunctionMask, gone)) return true;
  DisplayString("quiesce: messages masked for ");
  DisplayBdf(f.bus, f.dev, f.fn);
  DisplayString(" at teardown (control ");
  DisplayHex(control, 4);
  DisplayString(")\n");
  if (t == nullptr) return true;  // the Function Mask read back set (verified above)
  // Each entry's Vector Control: bits 15:1 read 0 unless written (PCI
  // Express 6.0, MSI-X Vector Control) and the kernel never writes them, so a read of
  // FFFFFFFFh is the function gone since the Function Mask: nothing more is
  // written (a value made from it could turn bits on) or read.
  volatile uint32_t* vc = nullptr;
  for (uint32_t i = 0; i < t->entries; ++i) {
    vc = reinterpret_cast<volatile uint32_t*>(t->bar + t->offset + i * kPCIMSIXEntryBytes + 12);
    const uint32_t was = MmioRead32(vc);
    if (was == 0xFFFFFFFFu) return SayVectorsGone(f, gone);
    MmioWrite32(vc, was | kPCIMSIXVectorMasked);
  }
  if (vc != nullptr) MmioRead32Drain(vc);  // the masks landed before the reads below
  const uint16_t now = c.r16(cap + 2);
  if (now == 0xFFFF) return SayVectorsGone(f, gone);
  if ((now & kPCIMSIXFunctionMask) == 0) return false;
  for (uint32_t i = 0; i < t->entries; ++i) {
    auto* e = reinterpret_cast<volatile uint32_t*>(t->bar + t->offset + i * kPCIMSIXEntryBytes + 12);
    const uint32_t control = MmioRead32(e);
    if (control == 0xFFFFFFFFu) return SayVectorsGone(f, gone);
    if ((control & kPCIMSIXVectorMasked) == 0) return false;
  }
  return true;
}

bool UnmaskMsiVectorOrGone(const PciFunctionId& f, uint8_t cap, uint16_t control, bool* gone) {
  ConfigSpace c = {EcamFunction(f.segment, f.bus, f.dev, f.fn)};
  if (c.base == 0 || MsiVectorUnmasked(c, cap, control)) return true;
  if (cap != 0 && c.r16(cap + 2) == 0xFFFF) {
    *gone = true;
    SayNotAnswering(f, "MSI control");
    return true;
  }
  return false;
}

MsiControls DisableMsiAndMsixAt(const PciFunctionId& f, uint8_t msi_cap, uint8_t msix_cap, bool* gone) {
  ConfigSpace c = {EcamFunction(f.segment, f.bus, f.dev, f.fn)};
  MsiControls s = {};
  if (c.base == 0) return s;
  s.msi_cap = msi_cap;
  s.msix_cap = msix_cap;
#if !(defined(KRAKEN_STOP_NEG_NO_MSI_OFF) && KRAKEN_STOP_NEG_NO_MSI_OFF)
  // MSI Message Control bits 15:11 and MSI-X's 13:11 read 0 for a present
  // function, so FFFFh is the function not answering.
  // The controls are the values the updates read back (verified), not a
  // later read, which a function gone meanwhile would return as FFFFh.
  if (msi_cap != 0 && (s.msi_control = UpdateOrGone(c, msi_cap + 2, kPCIMSIEnable, 0)) == 0xFFFF) {
    *gone = true;
    SayNotAnswering(f, "MSI control");
    return s;
  }
  if (msi_cap != 0 && StuckAtTeardown(f, "MSI control", s.msi_control, kPCIMSIEnable, 0, gone)) return s;
  if (msix_cap != 0 && (s.msix_control = UpdateOrGone(c, msix_cap + 2, kPCIMSIXEnable, 0)) == 0xFFFF) {
    *gone = true;
    SayNotAnswering(f, "MSI-X control");
    return s;
  }
  if (msix_cap != 0 && StuckAtTeardown(f, "MSI-X control", s.msix_control, kPCIMSIXEnable, 0, gone)) return s;
#else
  if (msi_cap != 0) s.msi_control = c.r16(msi_cap + 2);
  if (msix_cap != 0) s.msix_control = c.r16(msix_cap + 2);
#endif
  return s;
}
#endif

#if defined(KRAKEN_DOMAINS_K6) && KRAKEN_DOMAINS_K6
#include "acs_rule.h"
// The extended capability `id` of c (PCI Express 6.0, 7.6.3: a list from
// 100h, each header's bits 31:20 the next offset), or 0. Bounded by the
// space's size: a list that loops ends.
static uint32_t FindExtCapability(ConfigSpace c, uint16_t id) {
  uint32_t at = 0x100;
  for (int count = 0; at >= 0x100 && count < (4096 - 256) / 4; ++count) {
    const uint32_t header = c.r32(at);
    if (header == 0 || header == 0xFFFFFFFFu) return 0;
    if ((header & 0xFFFF) == id) return at;
    at = (header >> 20) & 0xFFC;
  }
  return 0;
}

static AcsPort AcsPortOf(ConfigSpace c) {
  AcsPort p = {};
  const uint8_t x = FindCapability(c, kPCICapabilityExpress);
  p.pcie = x != 0;
  if (x != 0) p.type = static_cast<uint8_t>((c.r16(x + 2) >> 4) & 0xF);
  const uint32_t acs = p.pcie ? FindExtCapability(c, 0x000D) : 0;
  p.has_acs = acs != 0;
  if (acs != 0) {
    p.cap = c.r16(acs + 4);
    p.ctrl = c.r16(acs + 6);
  }
  return p;
}

static void DisplayBdfOfBase(uint16_t segment, uint64_t base) {
  uint64_t records = (gMcfg->header.length - sizeof(MCFG)) / sizeof(MCFGRecord);
  const auto* record = reinterpret_cast<const MCFGRecord*>(gMcfg + 1);
  for (uint64_t i = 0; i < records; ++i) {
    if (record[i].pci_segment_group != segment || base < record[i].base_address) continue;
    const uint64_t off = base - record[i].base_address;
    DisplayBdf(static_cast<uint8_t>(off >> 20), static_cast<uint8_t>((off >> 15) & 0x1F), static_cast<uint8_t>((off >> 12) & 7));
    return;
  }
  DisplayString("??:??.?");
}

bool PciAcsRefused(const PciFunctionId& f) {
  constexpr int kMax = 8;
  AcsPort bridges[kMax];
  uint64_t bases[kMax];
  int n = 0;
  bool deep = false;
  ForEachBridgeAbove(f.segment, f.bus, [&](ConfigSpace c) {
    if (n == kMax) {
      deep = true;
      return;
    }
    bases[n] = c.base;
    bridges[n++] = AcsPortOf(c);
  });
  const ConfigSpace self_c = {EcamFunction(f.segment, f.bus, f.dev, f.fn)};
  const ConfigSpace fn0 = {EcamFunction(f.segment, f.bus, f.dev, 0)};
  const AcsPort self = AcsPortOf(self_c);
  uint16_t vendor[8];
  for (uint8_t i = 0; i < 8; ++i) {
    const ConfigSpace c = {EcamFunction(f.segment, f.bus, f.dev, i)};
    vendor[i] = c.base != 0 ? c.r16(0) : 0xFFFF;
  }
  const uint32_t sriov = self.pcie ? FindExtCapability(self_c, 0x0010) : 0;  // SR-IOV (7.9.3)
  const bool peers = AcsHasPeers(fn0.base != 0 && (fn0.r8(kCfgHeaderType) & 0x80) != 0, vendor, f.fn, sriov != 0,
                                 sriov != 0 ? self_c.r16(sriov + 0x08) : 0, sriov != 0 ? self_c.r16(sriov + 0x10) : 0);
  const AcsResult r = deep ? AcsResult{kAcsRefuseDeep, kMax - 1} : AcsRule(bridges, n, peers, self);
  if (r.verdict == kAcsPass) {
    // A pass on a platform premise says so, so that a board log shows which
    // case applied.
    if (r.premise == kAcsPremiseRootComplex) {
      DisplayString("devmem: ");
      DisplayBdf(f.bus, f.dev, f.fn);
      DisplayString(": root-complex function: passed on the platform premise (probe: board facts)\n");
    } else if (r.premise == kAcsPremiseRootPortNoAcs) {
      DisplayString("devmem: ");
      DisplayBdf(f.bus, f.dev, f.fn);
      DisplayString(": root port ");
      DisplayBdfOfBase(f.segment, bases[r.at]);
      DisplayString(" without ACS: passed on the platform premise\n");
    }
    return false;
  }
  DisplayString("devmem: ");
  DisplayBdf(f.bus, f.dev, f.fn);
  DisplayString(" refused: peer-to-peer not blocked above it (");
  if (r.at < 0) {
    DisplayString("the function itself, with peers in its device, ACS control ");
    if (self.has_acs) DisplayHex(self.ctrl, 4); else DisplayString("none");
  } else {
    DisplayString("bridge ");
    DisplayBdfOfBase(f.segment, bases[r.at]);
    if (r.verdict == kAcsRefuseConventional) {
      DisplayString(", a conventional or PCI Express to PCI/PCI-X bridge");
    } else if (r.verdict == kAcsRefuseDeep) {
      DisplayString(", more bridges above it than the walk takes");
    } else if (r.verdict == kAcsRefuseNoRoot) {
      DisplayString(", the last bridge the walk reached, with no Root Port above it");
    } else {
      DisplayString(", ACS control ");
      if (bridges[r.at].has_acs) DisplayHex(bridges[r.at].ctrl, 4); else DisplayString("none");
    }
  }
  DisplayString(")\n");
  return true;
}
#endif
