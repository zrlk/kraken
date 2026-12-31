/*
 * Kraken EFI stub, x86-64: the board IOMMU check (build.sh,
 * BOARD_IOMMU_CHECK=1; see board_check_x64.h). For a machine with no serial
 * line: it does to one named PCI function what the stub does to the
 * virtio-net function it hands out, and ends on one summary screen that
 * stays up, every line numbered (I1, I2, ...) so that it can be read out by
 * number.
 */
#include "board_check_x64.h"

#include "debug.h"
#include "devmem_x64.h"
#include "dmar_x64.h"
#include "ord_cpu_x64.h"  // Wbinvd
#include "ord_x64.h"  // CfgRead8/16/32, CfgWrite16Readback, MmioRead8/16/32, MmioWrite32, OrdLoad32, OrdStore32/64, ZeroPages
#include "pci.h"
#include "pci_x64.h"
#include "stub.h"  // halt_forever
#include "x64_mmu.h"  // AllocatePages

#if !defined(KRAKEN_BOARD_IOMMU_CHECK) || !defined(KRAKEN_BOARD_IOMMU_VENDOR) || \
    !defined(KRAKEN_BOARD_IOMMU_DEVICE) || !defined(KRAKEN_BOARD_READOUTS) || \
    !defined(KRAKEN_BOARD_COUNTDOWN_S) || !defined(KRAKEN_BOARD_DMA_TEST)
#error "build with runtime/efi/build.sh: it says whether the board IOMMU check is built"
#endif

void WaitMsec(uint64_t msecs);  // stub_x64.cc
extern uint64_t gTicksPerSecond;  // stub_x64.cc (CalibrateTicks)

namespace {

// Hex, with leading zeros to `digits` digits.
void Hex(uint64_t v, int digits) {
  char s[17];
  for (int i = 0; i < digits; ++i) s[digits - 1 - i] = "0123456789abcdef"[(v >> (4 * i)) & 0xF];
  s[digits] = 0;
  DisplayString(s);
}

// Decimal, for counts and numbers; register values, addresses and IDs are
// printed in hex with a fixed number of digits (Hex above).
void Dec(uint64_t v) {
  char s[21];
  int i = 20;
  s[i] = 0;
  do {
    s[--i] = static_cast<char>('0' + v % 10);
    v /= 10;
  } while (v != 0);
  DisplayString(s + i);
}

void Bdf(const PciFunctionId& f) {
  Hex(f.bus, 2);
  DisplayString(":");
  Hex(f.dev, 2);
  DisplayString(".");
  Hex(f.fn, 1);
}

// Starts summary line <phase><n> (I for the IOMMU check, A for the
// read-outs): its code and label.
void Line(int n, const char* label, const char* phase = "I") {
  DisplayString("\n");
  DisplayString(phase);
  Dec(n);
  DisplayString(n < 10 ? "  " : " ");
  DisplayString(label);
  DisplayString(" ");
}

// A progress mark before a step that could hang: the last one on the
// screen says where.
void Step(const char* what) {
  DisplayString("board check: ");
  DisplayString(what);
  DisplayString("\n");
}

// The screen size the summaries use: glyphs twice as large where 25 rows
// fit, else the usual size.
uint32_t SummaryScale() { return DisplayRows(2) >= 25 ? 2 : 1; }

// Keeps the screen up for `seconds`, with a countdown on the line below
// the summary, redrawn in place once a second (the cursor goes back to the
// start of the line: DisplayChars overwrites what is there).
void Countdown(uint32_t seconds) {
  for (uint32_t left = seconds; left > 0; --left) {
    DisplayString("\r");
    DisplayString("next screen in ");
    Dec(left / 10);
    Dec(left % 10);
    DisplayString(" s ");
    WaitMsec(1000);
  }
  DisplayString("\n");
}

/* ----------------------------------------------------------------------
 * Phase A: read-only read-outs, before anything writes a VT-d register or
 * a device register. Only loads: from configuration space, and from BARs
 * the firmware assigned (their pages mapped uncached first, as the stub
 * maps any device registers). No BAR is sized (sizing writes the BAR).
 * One exception: a 10ec:8168 whose memory decoding the firmware left off
 * gets it turned on for its read-outs (A2-A5), and its command register is
 * then put back as it was (ReadOuts).
 * -------------------------------------------------------------------- */

uint32_t Cfg32(const PciFunctionId& f, uint32_t o) {
  return CfgRead32(reinterpret_cast<volatile uint32_t*>(EcamFunction(f.segment, f.bus, f.dev, f.fn) + o));
}
uint16_t Cfg16(const PciFunctionId& f, uint32_t o) {
  return CfgRead16(reinterpret_cast<volatile uint16_t*>(EcamFunction(f.segment, f.bus, f.dev, f.fn) + o));
}
uint8_t Cfg8(const PciFunctionId& f, uint32_t o) {
  return CfgRead8(reinterpret_cast<volatile uint8_t*>(EcamFunction(f.segment, f.bus, f.dev, f.fn) + o));
}
void SetCfg16(const PciFunctionId& f, uint32_t o, uint16_t v) {
  CfgWrite16Readback(reinterpret_cast<volatile uint16_t*>(EcamFunction(f.segment, f.bus, f.dev, f.fn) + o), v);
}

// The capability with this ID in f's list, or 0.
uint8_t FindCap(const PciFunctionId& f, uint8_t id) {
  if ((Cfg16(f, 0x06) & kPCIStatusCapabilitiesList) == 0) return 0;
  uint8_t at = Cfg8(f, 0x34) & 0xFC;
  for (int count = 0; at >= 0x40 && count < 48; ++count, at = Cfg8(f, at + 1) & 0xFC) {
    if (Cfg8(f, at) == id) return at;
  }
  return 0;
}

// The address of memory BAR `bar` (64-bit or 32-bit, as its type says), or
// 0 if it is not a memory BAR or has no address.
uint64_t BarAddress(const PciFunctionId& f, int bar) {
  uint32_t lo = Cfg32(f, 0x10 + 4 * bar);
  if (lo & kPCIBARIsIOspace) return 0;
  uint64_t a = lo & ~0xFull;
  if ((lo & kPCIBARTypeMask) == kPCIBARType64) a |= uint64_t{Cfg32(f, 0x14 + 4 * bar)} << 32;
  return a;
}

// Maps the page of BAR address `a` + offset `o` uncached and reads it (one
// MmioRead8/16/32, ord_x64.asm).
template <typename T>
T Mmio(uint64_t a, uint64_t o) {
  uint64_t page = (a + o) & ~0xFFFull;
  MapDeviceRegisters(page, page + 4096);
  return MmioReadAt<T>(a + o);
}

// Whether f decodes memory (Memory Space Enable): reading a BAR of a
// function that does not ends in an Unsupported Request (all ones).
bool DecodesMemory(const PciFunctionId& f) { return (Cfg16(f, 0x04) & kPCICommandMemoryEnable) != 0; }

void ReadOuts(const PciWalk& w) {
  Step("A read-outs (read only)");
  DisplayClear(SummaryScale());
  const PciFunctionId& f = w.target;
  // The Realtek NIC's registers (BAR2; offsets as both of its drivers
  // use them): only for 10ec:8168. If the firmware left its memory decoding
  // off (and BAR2 has an address), Memory Space Enable is turned on for
  // A2-A5, with bus mastering off (WalkPci turned it off), and the command
  // register is put back to its exact value afterwards; A14 shows the
  // values. Only loads reach the NIC's registers.
  bool rtl = w.have_target && Cfg16(f, 0) == 0x10ec && Cfg16(f, 2) == 0x8168;
  uint64_t bar2 = rtl ? BarAddress(f, 2) : 0;
  uint16_t command = w.have_target ? Cfg16(f, 0x04) : 0;
  bool decode = rtl && bar2 != 0 && (command & kPCICommandMemoryEnable) == 0;
  DisplayString(decode ? "KRAKEN BOARD READ-OUTS (only the NIC's memory decoding turned on)"
                       : "KRAKEN BOARD READ-OUTS (nothing written)");
  // Display only: the TSC rate, as the RTL8168 package gives it to a unit.
  DisplayString("  TSC ");
  Dec(gTicksPerSecond);
  DisplayString(" ticks/s");
  Line(1, "function / command:", "A");
  if (!w.have_target) {
    DisplayString("NOT FOUND");
  } else {
    Hex(Cfg16(f, 0), 4);
    DisplayString(":");
    Hex(Cfg16(f, 2), 4);
    DisplayString(" at ");
    Bdf(f);
    DisplayString(" / ");
    Hex(command, 4);
  }
  uint16_t decoding = command;
  if (decode) {
    SetCfg16(f, 0x04, (command | kPCICommandMemoryEnable) & ~kPCICommandBusMasterEnable);
    decoding = Cfg16(f, 0x04);  // completes the write
  }
  bool regs = rtl && bar2 != 0 && DecodesMemory(f);
  Line(2, "MAC:", "A");
  if (regs) {
    for (int k = 0; k < 6; ++k) {
      if (k != 0) DisplayString(":");
      Hex(Mmio<uint8_t>(bar2, k), 2);
    }
  } else {
    DisplayString(!rtl ? "not a 10ec:8168: skipped" : bar2 == 0 ? "BAR2 has no address" : "memory decoding off: skipped");
  }
  Line(3, "ChipCmd / IntrMask / IntrStatus:", "A");
  if (regs) {
    Hex(Mmio<uint8_t>(bar2, 0x37), 2);
    DisplayString(" / ");
    Hex(Mmio<uint16_t>(bar2, 0x3c), 4);
    DisplayString(" / ");
    Hex(Mmio<uint16_t>(bar2, 0x3e), 4);
  }
  Line(4, "TxConfig / RxConfig:", "A");
  if (regs) {
    uint32_t tx = Mmio<uint32_t>(bar2, 0x40);
    Hex(tx, 8);
    DisplayString(" (XID ");
    Hex((tx >> 20) & 0x7FF, 3);
    DisplayString(") / ");
    Hex(Mmio<uint32_t>(bar2, 0x44), 8);
  }
  Line(5, "PHYstatus:", "A");
  if (regs) Hex(Mmio<uint8_t>(bar2, 0x6c), 2);
  uint16_t restored = command;
  if (decode) {
    SetCfg16(f, 0x04, command);
    restored = Cfg16(f, 0x04);
  }
  // MSI-X (PCI Express 6.0, 7.7.2.2-7.7.2.4) and Link Control (7.5.3.7).
  Line(6, "MSI-X ctl / table / PBA:", "A");
  uint8_t msix = w.have_target ? FindCap(f, kPCICapabilityMSIX) : 0;
  if (msix != 0) {
    uint16_t ctl = Cfg16(f, msix + 2);
    Hex(ctl, 4);
    DisplayString(" (size ");
    Dec((ctl & 0x7FF) + 1);
    DisplayString((ctl & 0x8000) ? ", on" : ", off");
    DisplayString((ctl & 0x4000) ? ", masked) / " : ") / ");
    Hex(Cfg32(f, msix + 4), 8);
    DisplayString(" / ");
    Hex(Cfg32(f, msix + 8), 8);
  } else {
    DisplayString("no MSI-X capability");
  }
  Line(7, "PCIe link control:", "A");
  uint8_t pcie = w.have_target ? FindCap(f, kPCICapabilityExpress) : 0;
  if (pcie != 0) {
    uint16_t lc = Cfg16(f, pcie + 0x10);
    Hex(lc, 4);
    DisplayString(" (ASPM ");
    Dec(lc & 3);
    DisplayString(")");
  } else {
    DisplayString("no PCIe capability");
  }
  // The display engine as the firmware left it (BAR0 of an Intel display
  // function; offsets from Linux 6.1's i915_reg.h). Display registers need
  // no forcewake on gen12 (always-on range 0x40000-0x1bffff).
  const PciFunctionId& g = w.display;
  bool intel = w.have_display && Cfg16(g, 0) == 0x8086;
  uint64_t bar0 = intel ? BarAddress(g, 0) : 0;
  bool gfx = intel && bar0 != 0 && DecodesMemory(g);
  Line(8, "display:", "A");
  if (w.have_display) {
    Hex(Cfg16(g, 0), 4);
    DisplayString(":");
    Hex(Cfg16(g, 2), 4);
    DisplayString(" at ");
    Bdf(g);
    if (!gfx) DisplayString(!intel ? " (not Intel: A9-A13, A15-A18 skipped)" : " (BAR0 unusable: skipped)");
  } else {
    DisplayString("none");
  }
  Line(9, "DBUF_CTL S0 S1 S2 S3:", "A");
  if (gfx) {
    const uint32_t dbuf[4] = {0x45008, 0x44FE8, 0x44300, 0x44304};
    for (int k = 0; k < 4; ++k) {
      if (k != 0) DisplayString(" ");
      Hex(Mmio<uint32_t>(bar0, dbuf[k]), 8);
    }
  }
  Line(10, "MBUS_CTL:", "A");
  if (gfx) Hex(Mmio<uint32_t>(bar0, 0x4438C), 8);
  Line(11, "PLANE_BUF_CFG_1_A / CUR_BUF_CFG_A:", "A");
  if (gfx) {
    Hex(Mmio<uint32_t>(bar0, 0x7027C), 8);
    DisplayString(" / ");
    Hex(Mmio<uint32_t>(bar0, 0x7017C), 8);
  }
  Line(12, "PLANE_CTL/STRIDE/SURF_1_A:", "A");
  if (gfx) {
    Hex(Mmio<uint32_t>(bar0, 0x70180), 8);
    DisplayString(" ");
    Hex(Mmio<uint32_t>(bar0, 0x70188), 8);
    DisplayString(" ");
    Hex(Mmio<uint32_t>(bar0, 0x7019C), 8);
  }
  // Raw values only, no verdict. GUC_STATUS (0xC000) and HUC_KERNEL_LOAD_INFO
  // (0xC1DC) are in a forcewake (GT) range: without forcewake, which would be
  // a write, a 0 may only mean the GT is asleep. HUC_STATUS2 (0xD3B0) is in
  // an always-on range (Linux 6.1 intel_uncore.c, __gen12_fw_ranges). From
  // graphics version 11 on, Linux judges the HuC by bit 0 of 0xC1DC, not by
  // bit 7 of HUC_STATUS2 (Linux 6.1 gt/uc/intel_huc.c, intel_huc_init_early).
  Line(13, "GUC_STATUS / HUC_STATUS2 / HUC_LOAD_INFO:", "A");
  if (gfx) {
    uint32_t guc = Mmio<uint32_t>(bar0, 0xC000);
    uint32_t huc2 = Mmio<uint32_t>(bar0, 0xD3B0);
    uint32_t hucli = Mmio<uint32_t>(bar0, 0xC1DC);
    Hex(guc, 8);
    DisplayString(" / ");
    Hex(huc2, 8);
    DisplayString(" / ");
    Hex(hucli, 8);
    if (guc == 0 || hucli == 0) DisplayString(" (a 0 in the 1st or 3rd: GT may be asleep)");
  }
  // Plane 1 of pipe A as it scans out, added after A13 (A14 stays the last
  // line, so these come before it). Offsets and fields from the Tiger Lake
  // PRM, vol. 2c (IHD-OS-TGL-Vol 2c-12.21): PLANE_SURFLIVE_1_A 701ACh
  // (p. 845; live surface base, 31:12, p. 848), PLANE_WM_0_1_A 70240h
  // (p. 869; Linux's PLANE_WM(PIPE_A, PLANE_1, 0); enable 31, lines 18:14,
  // blocks 10:0, p. 881-882), PLANE_SIZE_1_A 70190h (p. 828; height - 1 in
  // 28:16, width - 1 in 12:0, p. 830), DOUBLE_BUFFER_CTL 44500h (p. 599;
  // bit 0 disables double-buffered updates globally). The Alchemist PRM,
  // vol. 2c (IHD-OS-ACM-Vol 2c-3.23) gives the same offsets (p. 1212, 1231,
  // 1198, 704). The board's ADL-N has display version 13, as ACM does
  // (TGL: 12); its offsets are taken from these by analogy. All four lie in
  // the display's always-on range: loads only, no forcewake.
  Line(15, "PLANE_SURFLIVE_1_A:", "A");
  if (gfx) Hex(Mmio<uint32_t>(bar0, 0x701AC), 8);
  Line(16, "PLANE_WM_1_A_0:", "A");
  if (gfx) {
    uint32_t wm = Mmio<uint32_t>(bar0, 0x70240);
    Hex(wm, 8);
    DisplayString((wm >> 31) ? " (on, lines " : " (off, lines ");
    Dec((wm >> 14) & 0x1F);
    DisplayString(", blocks ");
    Dec(wm & 0x7FF);
    DisplayString(")");
  }
  Line(17, "PLANE_SIZE_1_A:", "A");
  if (gfx) {
    uint32_t size = Mmio<uint32_t>(bar0, 0x70190);
    Hex(size, 8);
    DisplayString(" (");
    Dec((size & 0x1FFF) + 1);
    DisplayString(" x ");
    Dec(((size >> 16) & 0x1FFF) + 1);
    DisplayString(")");
  }
  Line(18, "DOUBLE_BUFFER_CTL:", "A");
  if (gfx) {
    uint32_t dbc = Mmio<uint32_t>(bar0, 0x44500);
    Hex(dbc, 8);
    DisplayString((dbc & 1) ? " (updates held)" : " (not disabled)");
  }
  Line(14, "phase A:", "A");
  if (!decode) {
    DisplayString("done, nothing written\n");
  } else {
    DisplayString("done, NIC command ");
    Hex(command, 4);
    DisplayString(" -> ");
    Hex(decoding, 4);
    DisplayString(" for A2-A5, put back: ");
    Hex(restored, 4);
    DisplayString(restored == command ? "\n" : " (NOT the value before)\n");
  }
}

/* ----------------------------------------------------------------------
 * Phase C: is DMA blocked? The xHCI controller is made to read memory
 * that its (empty) second-stage table does not map; the remapping unit
 * must record a fault with the controller's source id. Section numbers
 * are those of the eXtensible Host Controller Interface specification,
 * rev. 1.2. Nothing is mapped for the controller, so the first fault may
 * come from any of its first reads (the event ring segment table when its
 * address is written, the command ring when the doorbell rings): the first
 * fault from its source id is the result, whichever it is.
 * -------------------------------------------------------------------- */

struct Xhci {
  uint64_t base;  // BAR0, mapped uncached
  uint64_t op, rt, db;
  uint32_t r32(uint64_t o) const { return MmioRead32(reinterpret_cast<volatile uint32_t*>(base + o)); }
  void w32(uint64_t o, uint32_t v) const { MmioWrite32(reinterpret_cast<volatile uint32_t*>(base + o), v); }
  void w64(uint64_t o, uint64_t v) const {  // low half first (5.1)
    w32(o, static_cast<uint32_t>(v));
    w32(o + 4, static_cast<uint32_t>(v >> 32));
  }
};

constexpr uint64_t kXhciWindow = 0x10000;  // the registers used lie in BAR0's first 64 KiB
constexpr uint32_t kUsbCmdRun = 1u << 0, kUsbCmdReset = 1u << 1;  // 5.4.1
constexpr uint32_t kUsbStsHalted = 1u << 0, kUsbStsHse = 1u << 2;  // 5.4.2
constexpr uint32_t kUsbStsNotReady = 1u << 11, kUsbStsHce = 1u << 12;

// Polls for up to `ms` milliseconds; true if done() held.
template <typename F>
bool WaitFor(F done, uint64_t ms) {
  for (uint64_t i = 0; i <= ms; ++i) {
    if (done()) return true;
    WaitMsec(1);
  }
  return false;
}

// A 16-bit source id (bus:dev.fn) as the fault records hold it.
uint64_t SourceId(const PciFunctionId& f) {
  return uint64_t{f.bus} << 8 | uint64_t{f.dev} << 3 | f.fn;
}

// What the DMA test did and saw, for its screen.
struct DmaResult {
  int failed = 0;  // the first line that failed, or 0
  const char* why = "";
  bool entry = false;
  uint64_t bar = 0;
  bool decodes = false;
  const char* handoff = "";
  const char* reset = "";
  uint64_t dcbaa = 0, ring = 0, erst = 0, events = 0;
  bool ran = false;
  uint32_t usbsts = 0;
  uint64_t before = 0;
  // C11-C14: the same controller through device memory.
  const char* m_why = nullptr;  // why the mapped run did not run, if not
  uint64_t m_ring = 0, m_events = 0, m_scratch = 0;
  bool m_ran = false;
  uint32_t m_type = 0, m_code = 0;  // of the first event (6.4.2.2)
  uint64_t m_trb = 0;               // the command TRB it completes
  uint64_t m_faults = 0;            // faults during the mapped run
  uint64_t m_before = 0;            // faults before the run after the unmap
  // C15-C17: read-only mappings.
  const char* r_why = nullptr;      // why they did not run, if not
  bool r_ran = false;
  uint32_t r_type = 0, r_code = 0;  // of the event for the C15 No Op
  uint64_t r_trb = 0;
  uint64_t r_faults = 0;            // faults during the C15 run
  uint64_t r_before = 0;            // faults before the C16 No Op
  bool r_cycle = false;             // the C16 event's cycle bit
};

// The xHCI's device object, for the device-memory routines (its first word
// is the magic they check; the rest is unused).
alignas(64) uint64_t gXhciObject[8] = {kDeviceObjectMagic};

// Halts and resets the controller (5.4.1: HCRST only while halted) and
// waits until it is ready; false if it does not.
bool HaltAndReset(const Xhci& h) {
  h.w32(h.op, h.r32(h.op) & ~kUsbCmdRun);
  if (!WaitFor([&] { return (h.r32(h.op + 4) & kUsbStsHalted) != 0; }, 100)) return false;
  h.w32(h.op, kUsbCmdReset);
  return WaitFor([&] {
    return (h.r32(h.op) & kUsbCmdReset) == 0 && (h.r32(h.op + 4) & kUsbStsNotReady) == 0;
  }, 1000);
}

// After a reset: bus mastering on, the structures in device memory given
// to the controller, run, and the doorbell for the command ring's first
// TRB; waits up to 100 ms for the first event's cycle bit (6.4.2.2), set
// once the controller wrote it.
void StartMappedRun(const PciFunctionId& x, const Xhci& h, uint64_t dcbaa, uint64_t ring,
                    uint64_t erst, uint64_t events) {
  StartBusMastering(x.segment, x.bus, x.dev, x.fn);
  h.w32(h.op + 0x38, 0);         // CONFIG: no device slots
  h.w64(h.op + 0x30, dcbaa);     // DCBAAP
  h.w64(h.op + 0x18, ring | 1);  // CRCR, ring cycle state 1
  uint64_t ir = h.rt + 0x20;     // interrupter 0
  h.w32(ir + 0x08, 1);           // ERSTSZ
  h.w64(ir + 0x18, events);      // ERDP
  h.w64(ir + 0x10, erst);        // ERSTBA
  h.w32(h.op, kUsbCmdRun);
  WaitFor([&] { return (h.r32(h.op + 4) & kUsbStsHalted) == 0; }, 100);
  h.w32(h.db, 0);
  const auto* ev32 = reinterpret_cast<const uint32_t*>(events);
  WaitFor([&] { return (OrdLoad32(&ev32[3]) & 1) != 0; }, 100);
}

// Stops the controller and turns its bus mastering off.
void StopController(const PciFunctionId& x, const Xhci& h) {
  h.w32(h.op, 0);
  SetCfg16(x, 0x04, Cfg16(x, 0x04) & ~kPCICommandBusMasterEnable);
}

// C11-C14: the controller again, its structures now in device memory that
// the kernel routines of slots 14-16 (devmem_x64.h) create and map for it,
// as a unit's driver would. With them mapped, the No Op must complete with
// no fault; after the command ring's unmap, the controller's next read of
// the ring must fault. The pages are not flushed from the caches: device
// memory is write-back and its DMA coherent, which this checks too.
void RunMappedTest(const PciFunctionId& x, const Xhci& h, DmaResult& d) {
  Step("C11 device memory for the xHCI");
  DevMemReservePool(uint64_t{KRAKEN_DEVMEM_POOL_MB} << 20);
  uint64_t lo, hi;
  DevMemPoolRange(&lo, &hi);
  DmarDomain* dom = DmarDomainOf(x);
  if (lo == hi || dom == nullptr || !DmarPrepareRange(dom, lo, hi)) {
    d.m_why = "no pool, or no domain for it";
    return;
  }
  uint64_t dev = reinterpret_cast<uint64_t>(gXhciObject);
  DevMemAddDevice(dev, dom);
  if ((h.r32(h.op + 0x08) & 1) == 0) {  // PAGESIZE (5.4.3): 4 KiB pages
    d.m_why = "the controller does not take 4 KiB pages";
    return;
  }
  bool ok = true;
  auto make = [&](uint64_t bytes) {
    uint64_t a = SccRtDevmemCreate(dev, bytes, 4096);
    if (a == 0 || SccRtDevmemMap(dev, a) != a) ok = false;
    return a;
  };
  uint64_t dcbaa = make(4096), ring = make(4096), erst = make(4096), events = make(4096);
  // The scratchpad buffers the controller asks for (HCSPARAMS2, 5.3.4),
  // their addresses in an array that DCBAA entry 0 names (4.20, 6.6).
  uint32_t p2 = h.r32(0x08);
  d.m_scratch = ((p2 >> 21) & 0x1F) << 5 | ((p2 >> 27) & 0x1F);
  if (ok && d.m_scratch != 0) {
    uint64_t array = make(4096), pages = make(4096 * d.m_scratch);
    for (uint64_t i = 0; ok && i < d.m_scratch; ++i) {
      OrdStore64(reinterpret_cast<uint64_t*>(array) + i, pages + 4096 * i);
    }
    OrdStore64(reinterpret_cast<uint64_t*>(dcbaa), array);
  }
  if (!ok) {
    d.m_why = "create or map failed";
    return;
  }
  d.m_ring = ring;
  d.m_events = events;
  // The rings' dwords, each one OrdStore32 / OrdLoad32 (ord_x64.asm).
  auto* ring32 = reinterpret_cast<uint32_t*>(ring);
  const auto* ev32 = reinterpret_cast<const uint32_t*>(events);
  auto ev = [&](int i) { return OrdLoad32(&ev32[i]); };
  OrdStore32(&ring32[3], (23u << 10) | 1);  // No Op, cycle 1
  OrdStore64(reinterpret_cast<uint64_t*>(erst), events);
  OrdStore64(reinterpret_cast<uint64_t*>(erst) + 1, 16);

  Step("C12 halt, reset, run, No Op (mapped)");
  if (!HaltAndReset(h)) {
    d.m_why = "the controller did not halt and reset";
    return;
  }
  StartMappedRun(x, h, dcbaa, ring, erst, events);
  d.m_type = (ev(3) >> 10) & 0x3F;
  d.m_code = ev(2) >> 24;
  d.m_trb = ev(0) | uint64_t{ev(1)} << 32;
  d.m_faults = PollDmarFaults("mapped run");

  Step("C13 unmap the command ring, No Op again");
  SccRtDevmemUnmap(dev, ring);
  OrdStore32(&ring32[7], (23u << 10) | 1);  // the next TRB: No Op, cycle 1
  d.m_before = DmarResults().faults;
  h.w32(h.db, 0);
  WaitMsec(100);
  StopController(x, h);
  PollDmarFaults("after the unmap");
  d.m_ran = true;

  // C15-C17: read-only mappings (DevMemMapFor without writable), on a
  // fresh run. The controller only reads its command ring, so with the
  // ring read-only its No Op must complete with no fault. It writes its
  // event ring: with that read-only, the event write must fault (reason
  // 5h, a write, VT-d 7.1.3) and the event must not land. The controller
  // wrote the event ring's page in C12 and C15, so the unit may hold a
  // writable translation of it: the unmap before the read-only map must
  // have invalidated it, or the write would pass.
  Step("C15 command ring read-only, reset, run, No Op");
  if (DevMemMapFor(dev, ring, false) != ring) {
    d.r_why = "the command ring's read-only map failed";
    return;
  }
  ZeroPages(reinterpret_cast<void*>(ring), 1);
  ZeroPages(reinterpret_cast<void*>(events), 1);
  OrdStore32(&ring32[3], (23u << 10) | 1);  // No Op, cycle 1
  if (!HaltAndReset(h)) {
    d.r_why = "the controller did not halt and reset";
    return;
  }
  StartMappedRun(x, h, dcbaa, ring, erst, events);
  d.r_type = (ev(3) >> 10) & 0x3F;
  d.r_code = ev(2) >> 24;
  d.r_trb = ev(0) | uint64_t{ev(1)} << 32;
  d.r_faults = PollDmarFaults("command ring read-only");

  Step("C16 event ring read-only, No Op");
  SccRtDevmemUnmap(dev, events);
  if (DevMemMapFor(dev, events, false) != events) {
    StopController(x, h);
    d.r_why = "the event ring's read-only map failed";
    return;
  }
  OrdStore32(&ring32[7], (23u << 10) | 1);  // the next TRB: No Op, cycle 1
  d.r_before = DmarResults().faults;
  h.w32(h.db, 0);
  WaitMsec(100);
  d.r_cycle = (ev(7) & 1) != 0;  // the second event's cycle bit
  StopController(x, h);
  PollDmarFaults("event ring read-only");
  d.r_ran = true;
}

// Runs the test; prints only progress lines (the screen comes after).
DmaResult RunDmaTest(const PciWalk& w, bool unit_ready) {
  DmaResult d;
  auto fail = [&](int n, const char* reason) {
    if (d.failed == 0) {
      d.failed = n;
      d.why = reason;
    }
  };
  const PciFunctionId& x = w.xhci;
  if (!w.have_xhci) {
    fail(1, "no xHCI controller");
    return d;
  }
  if (!unit_ready) {
    fail(2, "the IOMMU check set up no unit");
    return d;
  }
  Step("C1 context entry for the xHCI");
  d.entry = AddDmarFunction(x);
  if (!d.entry) {
    fail(2, "the xHCI is not under the unit set up");
    return d;
  }
  d.bar = BarAddress(x, 0);
  d.decodes = DecodesMemory(x);
  if (d.bar == 0 || !d.decodes) {
    fail(3, "the xHCI's registers are not reachable");
    return d;
  }
  Xhci h = {};
  MapDeviceRegisters(d.bar, d.bar + kXhciWindow);
  h.base = d.bar;
  h.op = h.r32(0x00) & 0xFF;    // CAPLENGTH (5.3.1)
  h.db = h.r32(0x14) & ~3u;     // DBOFF (5.3.7)
  h.rt = h.r32(0x18) & ~0x1Fu;  // RTSOFF (5.3.8)
  if (h.op + 0x40 > kXhciWindow || h.db + 4 > kXhciWindow || h.rt + 0x40 > kXhciWindow) {
    fail(3, "the xHCI's registers lie beyond 64 KiB of BAR0");
    return d;
  }
  // Pre-OS to OS handoff (4.22.1): the USB Legacy Support capability
  // (7.1), found through HCCPARAMS1.xECP (5.3.6); set OS Owned, wait for
  // the firmware to clear BIOS Owned.
  Step("C2 firmware handoff");
  uint64_t at = uint64_t{(h.r32(0x10) >> 16)} << 2;
  uint64_t legacy = 0;
  for (int n = 0; at != 0 && at + 4 <= kXhciWindow && n < 64; ++n) {
    uint32_t cap = h.r32(at);
    if ((cap & 0xFF) == 1) {
      legacy = at;
      break;
    }
    uint64_t next = (cap >> 8) & 0xFF;
    at = next == 0 ? 0 : at + 4 * next;
  }
  if (legacy == 0) {
    d.handoff = "no legacy support capability";
  } else {
    h.w32(legacy, h.r32(legacy) | (1u << 24));
    bool released = WaitFor([&] { return (h.r32(legacy) & (1u << 16)) == 0; }, 1000);
    d.handoff = released ? "released by the firmware" : "FIRMWARE KEEPS IT";
    if (!released) {
      fail(4, "the firmware did not release the controller");
      return d;
    }
  }
  // Halt, then reset (5.4.1: HCRST only while halted), wait until ready.
  Step("C3 halt and reset");
  h.w32(h.op, h.r32(h.op) & ~kUsbCmdRun);
  bool halted = WaitFor([&] { return (h.r32(h.op + 4) & kUsbStsHalted) != 0; }, 100);
  bool reset = false;
  if (halted) {
    h.w32(h.op, kUsbCmdReset);
    reset = WaitFor([&] {
      return (h.r32(h.op) & kUsbCmdReset) == 0 && (h.r32(h.op + 4) & kUsbStsNotReady) == 0;
    }, 1000);
  }
  d.reset = !halted ? "DID NOT HALT" : reset ? "done" : "RESET DID NOT COMPLETE";
  if (!reset) {
    fail(5, "the controller did not halt and reset");
    return d;
  }
  // The structures (4.2): a device context base address array, a command
  // ring with one No Op command (6.4.3.1), an event ring segment table
  // (6.5) and its one segment, in fresh pages that nothing maps for the
  // controller. No interrupts: polling is allowed (4.2).
  d.dcbaa = AllocatePages(1);
  d.ring = AllocatePages(1);
  d.erst = AllocatePages(1);
  d.events = AllocatePages(1);
  OrdStore32(reinterpret_cast<uint32_t*>(d.ring) + 3, (23u << 10) | 1);  // No Op, cycle 1
  OrdStore64(reinterpret_cast<uint64_t*>(d.erst), d.events);
  OrdStore64(reinterpret_cast<uint64_t*>(d.erst) + 1, 16);
  Wbinvd();  // in memory, for a device that does not snoop
  d.before = DmarResults().faults;
  // Bus mastering on for the controller (and the bridges above it): its
  // context entry exists, so its DMA can only fault.
  Step("C4 rings, run, doorbell");
  StartBusMastering(x.segment, x.bus, x.dev, x.fn);
  h.w32(h.op + 0x38, 0);           // CONFIG: no device slots (5.4.7)
  h.w64(h.op + 0x30, d.dcbaa);     // DCBAAP (5.4.6)
  h.w64(h.op + 0x18, d.ring | 1);  // CRCR, ring cycle state 1 (5.4.5)
  uint64_t ir = h.rt + 0x20;       // interrupter 0 (5.5.2)
  h.w32(ir + 0x08, 1);             // ERSTSZ
  h.w64(ir + 0x18, d.events);      // ERDP
  h.w64(ir + 0x10, d.erst);        // ERSTBA: enables the event ring
  h.w32(h.op, kUsbCmdRun);         // run (5.4.1.1)
  WaitFor([&] { return (h.r32(h.op + 4) & kUsbStsHalted) == 0; }, 100);
  h.w32(h.db, 0);                  // doorbell 0, host controller command (5.6)
  WaitMsec(100);
  d.ran = true;
  d.usbsts = h.r32(h.op + 4);
  // Leave it quiet: stopped, and no bus mastering.
  h.w32(h.op, 0);
  SetCfg16(x, 0x04, Cfg16(x, 0x04) & ~kPCICommandBusMasterEnable);
  PollDmarFaults("DMA test");
  RunMappedTest(x, h, d);
  return d;
}

void DmaTest(const PciWalk& w, bool unit_ready) {
  Step("C DMA test (xHCI)");
  DmaResult d = RunDmaTest(w, unit_ready);
  const PciFunctionId& x = w.xhci;
  DisplayClear(SummaryScale());
  DisplayString("KRAKEN BOARD DMA TEST (unmapped read must fault; mapped must work)");
  Line(1, "xHCI:", "C");
  if (w.have_xhci) {
    Hex(Cfg16(x, 0), 4);
    DisplayString(":");
    Hex(Cfg16(x, 2), 4);
    DisplayString(" at ");
    Bdf(x);
  } else {
    DisplayString("none found");
  }
  Line(2, "context entry (domain 2, empty):", "C");
  if (d.entry) DisplayString("made");
  else if (d.failed == 2) DisplayString(unit_ready ? "NOT made: another unit" : "not made: no unit (see I6)");
  Line(3, "BAR0 / memory decoding:", "C");
  if (d.entry) {
    Hex(d.bar, 12);
    DisplayString(d.decodes ? " / on" : " / OFF");
  }
  Line(4, "firmware handoff:", "C");
  DisplayString(d.handoff);
  Line(5, "halt + reset:", "C");
  DisplayString(d.reset);
  Line(6, "ring / segment table at:", "C");
  if (d.ran) {
    Hex(d.ring, 12);
    DisplayString(" / ");
    Hex(d.erst, 12);
  }
  Line(7, "USBSTS:", "C");
  if (d.ran) {
    Hex(d.usbsts, 8);
    if (d.usbsts & kUsbStsHse) DisplayString(" HSE");
    if (d.usbsts & kUsbStsHce) DisplayString(" HCE");
    if (d.usbsts & kUsbStsHalted) DisplayString(" halted");
  }
  const DmarReport& r = DmarResults();
  Line(8, "faults before / after:", "C");
  if (d.ran) {
    Dec(d.before);
    DisplayString(" / ");
    Dec(r.faults);
  }
  Line(9, "first xHCI fault:", "C");
  bool seen = false;
  for (uint64_t i = d.before; d.ran && i < r.faults && i < 8; ++i) {
    uint64_t hi = r.records[i][0], lo = r.records[i][1];
    if ((hi & 0xFFFF) != SourceId(x)) continue;
    seen = true;
    uint64_t page = lo & ~0xFFFull;
    Hex(page, 12);
    DisplayString(((hi >> 62) & 1) ? " read" : " write");
    DisplayString(" reason ");
    Hex((hi >> 32) & 0xFF, 2);
    DisplayString(page == d.ring ? " (command ring)" : page == d.erst ? " (segment table)" :
                  page == d.dcbaa ? " (context array)" : page == d.events ? " (event ring)" : "");
    break;
  }
  if (!seen) DisplayString(d.ran ? "NONE" : "not run");
  Line(10, "C-RESULT:", "C");
  if (d.failed != 0) {
    DisplayString("NOT RUN at C");
    Dec(d.failed);
    DisplayString(": ");
    DisplayString(d.why);
  } else if (!seen) {
    DisplayString("INCONCLUSIVE: no fault from the xHCI (did it read?)");
  } else {
    DisplayString("PASS: the unmapped read was blocked");
  }
  Line(11, "device memory: ring / events / scratchpads:", "C");
  if (d.m_ring != 0) {
    Hex(d.m_ring, 12);
    DisplayString(" / ");
    Hex(d.m_events, 12);
    DisplayString(" / ");
    Dec(d.m_scratch);
  } else {
    DisplayString(d.m_why != nullptr ? d.m_why : "not run");
  }
  Line(12, "mapped No Op: event type / code / faults:", "C");
  bool completed = d.m_ran && d.m_type == 33 && d.m_code == 1 && d.m_trb == d.m_ring;
  if (d.m_ran) {
    Dec(d.m_type);
    DisplayString(" / ");
    Dec(d.m_code);
    DisplayString(" / ");
    Dec(d.m_faults);
    DisplayString(completed ? " (completed)" : " (NOT COMPLETED)");
  } else {
    DisplayString(d.m_why != nullptr ? d.m_why : "not run");
  }
  Line(13, "after the ring's unmap, first xHCI fault:", "C");
  bool blocked = false;
  for (uint64_t i = d.m_before; d.m_ran && i < r.faults && i < 8; ++i) {
    uint64_t hi = r.records[i][0], lo = r.records[i][1];
    if ((hi & 0xFFFF) != SourceId(x)) continue;
    blocked = (lo & ~0xFFFull) == d.m_ring && ((hi >> 62) & 1) == 1;
    Hex(lo & ~0xFFFull, 12);
    DisplayString(((hi >> 62) & 1) ? " read" : " write");
    DisplayString(blocked ? " (command ring)" : "");
    break;
  }
  if (!d.m_ran) DisplayString("not run");
  else if (d.m_before == r.faults || d.m_before >= 8) DisplayString("NONE");
  Line(14, "M-RESULT:", "C");
  if (!d.m_ran) {
    DisplayString("NOT RUN: ");
    DisplayString(d.m_why != nullptr ? d.m_why : "the first part did not run");
  } else if (!completed || d.m_faults != 0) {
    DisplayString("FAIL: the mapped No Op did not complete cleanly");
  } else if (!blocked) {
    DisplayString("FAIL: no read fault at the command ring after its unmap");
  } else {
    DisplayString("PASS: mapped DMA worked, and the unmap blocked it");
  }
  Line(15, "command ring read-only: event type / code / faults:", "C");
  bool r_completed = d.r_ran && d.r_type == 33 && d.r_code == 1 && d.r_trb == d.m_ring;
  if (d.r_ran) {
    Dec(d.r_type);
    DisplayString(" / ");
    Dec(d.r_code);
    DisplayString(" / ");
    Dec(d.r_faults);
    DisplayString(r_completed ? " (completed)" : " (NOT COMPLETED)");
  } else {
    DisplayString(d.r_why != nullptr ? d.r_why : "not run");
  }
  Line(16, "event ring read-only: first xHCI fault / event:", "C");
  bool r_blocked = false;
  for (uint64_t i = d.r_before; d.r_ran && i < r.faults && i < 8; ++i) {
    uint64_t hi = r.records[i][0], lo = r.records[i][1];
    if ((hi & 0xFFFF) != SourceId(x)) continue;
    uint64_t reason = (hi >> 32) & 0xFF;
    bool write = ((hi >> 62) & 1) == 0;
    r_blocked = (lo & ~0xFFFull) == d.m_events && write && reason == 5;
    Hex(lo & ~0xFFFull, 12);
    DisplayString(write ? " write" : " read");
    DisplayString(" reason ");
    Hex(reason, 2);
    DisplayString((lo & ~0xFFFull) == d.m_events ? " (event ring)" : "");
    break;
  }
  if (!d.r_ran) {
    DisplayString(d.r_why != nullptr ? d.r_why : "not run");
  } else {
    if (d.r_before == r.faults || d.r_before >= 8) DisplayString("NONE");
    DisplayString(d.r_cycle ? " / LANDED" : " / not written");
  }
  Line(17, "R-RESULT:", "C");
  if (!d.r_ran) {
    DisplayString("NOT RUN: ");
    DisplayString(d.r_why != nullptr ? d.r_why : "the parts before did not run");
  } else if (!r_completed || d.r_faults != 0) {
    DisplayString("FAIL: the No Op with a read-only command ring did not complete cleanly");
  } else if (!r_blocked || d.r_cycle) {
    DisplayString("FAIL: the event write to the read-only event ring was not blocked");
  } else {
    DisplayString("PASS: read-only DMA worked, and a write to it was blocked");
  }
  DisplayString("\n");
}

#if defined(KRAKEN_BOARD_INV_TIME) && KRAKEN_BOARD_INV_TIME
// BOARD_INV_TIME=1: after the summary's RESULT, and only if it is PASS, the
// time the unit takes to complete an IOTLB invalidation of the handed-out
// function's domain (the timing lines): kInvRuns page-selective ones, then kInvRuns
// domain-selective ones, each from before the request to after its
// completion (dmar_x64.cc, DmarTimeInvalidate). The samples are static, not
// on the boot CPU's stack. Ticks are the TSC's; ns use the rate the header
// prints, comparable across boots when the TSC is invariant (the first line says).
constexpr uint64_t kInvRuns = 1024;
uint64_t gInvTicks[2][kInvRuns];

void SortTicks(uint64_t* t, uint64_t n) {
  for (uint64_t i = 1; i < n; ++i) {
    uint64_t v = t[i], j = i;
    for (; j > 0 && t[j - 1] > v; --j) t[j] = t[j - 1];
    t[j] = v;
  }
}

void TicksAndNs(const uint64_t* t) {
  const uint64_t pick[3] = {t[kInvRuns / 2], t[kInvRuns * 99 / 100], t[kInvRuns - 1]};
  DisplayString("ticks med/p99/max: ");
  for (int k = 0; k < 3; ++k) {
    if (k) DisplayString(" / ");
    Dec(pick[k]);
  }
  DisplayString("  ns: ");
  for (int k = 0; k < 3; ++k) {
    if (k) DisplayString(" / ");
    Dec(gTicksPerSecond ? pick[k] * 1000000000ull / gTicksPerSecond : 0);
  }
}

void TimeInvalidations(const PciFunctionId& f, bool passed) {
  if (!passed) {
    Line(0, "not run: RESULT not PASS", "T");
    DisplayString("\n");
    return;
  }
  DmarInvUnit u = {};
  const DmarReport& r = DmarResults();
  uint64_t page0 = r.iotlb_page_selective, coarse0 = r.iotlb_coarser;
  bool ok = DmarTimeInvalidate(f, true, kInvRuns, gInvTicks[0], &u) &&
            DmarTimeInvalidate(f, false, kInvRuns, gInvTicks[1], &u);
  if (!ok) {
    Line(0, "not run: the function has no domain", "T");
    DisplayString("\n");
    return;
  }
  uint64_t dp = r.iotlb_page_selective - page0, dc = r.iotlb_coarser - coarse0;
  Line(1, "unit / path / CAP.PSI / MAMV / invariant TSC:", "T");
  Hex(u.base, 8);
  DisplayString(u.queue ? " / QI / " : " / register / ");
  Dec((u.cap >> 39) & 1);
  DisplayString(" / ");
  Dec((u.cap >> 48) & 0x3F);
  DisplayString(" / ");
  Dec(u.invariant_tsc ? 1 : 0);
  SortTicks(gInvTicks[0], kInvRuns);
  SortTicks(gInvTicks[1], kInvRuns);
  Line(2, "P n=1024", "T");
  TicksAndNs(gInvTicks[0]);
  Line(3, "D n=1024", "T");
  TicksAndNs(gInvTicks[1]);
  Line(4, "report deltas page / coarser:", "T");
  Dec(dp);
  DisplayString(" / ");
  Dec(dc);
  DisplayString("\n");
}
#endif

}  // namespace

void BoardIommuCheck() {
  constexpr uint16_t kVendor = KRAKEN_BOARD_IOMMU_VENDOR;
  constexpr uint16_t kDevice = KRAKEN_BOARD_IOMMU_DEVICE;
  int failed = 0;  // the first failing line's number
  const char* why = "";
  auto fail = [&](int n, const char* reason) {
    if (failed == 0) {
      failed = n;
      why = reason;
    }
  };

  Step("1 PCI walk (bus mastering off everywhere)");
  PciWalk w;
  WalkPci(kVendor, kDevice, &w, RtlFunctionSelector());
  if (KRAKEN_BOARD_READOUTS) {
    ReadOuts(w);
    Countdown(KRAKEN_BOARD_COUNTDOWN_S);
    DisplayClear(1);
  }
  PcieDeviceControl ctl = {};
  BusMastering bm = {};
  bool handed = false;
  if (!w.target_matches) {
    fail(2, w.have_target            ? "the selected function is not BOARD_IOMMU_DEVICE"
            : RtlFunctionSelector() ? "there is no function at the selected address"
                                    : "the function was not found");
  } else {
    Step("2 device control");
    ctl = KeepRequestsOrderedAndSnooped(w.target);
    Step("3 DMA remapping (DMAR, root table, context entry, translation)");
    handed = SetupDMAR(&w.target, w.have_display ? &w.display : nullptr);
    if (handed) {
      Step("4 bus mastering on");
      bm = StartBusMastering(w.target.segment, w.target.bus, w.target.dev, w.target.fn);
      WaitMsec(100);
      PollDmarFaults("bus mastering on");
    }
  }
  Step("5 summary");
  const DmarReport& r = DmarResults();

  DisplayClear(SummaryScale());
  DisplayString("KRAKEN BOARD IOMMU CHECK");
  // Display only: the firmware's IA32_PAT, which ProgramPat replaced.
  DisplayString("  firmware IA32_PAT ");
  Hex(gFirmwarePat, 16);
  Line(1, "PCI functions / bus master was on:");
  Dec(w.functions);
  DisplayString(" / ");
  Dec(w.mastering);
  Line(2, "function");
  Hex(kVendor, 4);
  DisplayString(":");
  Hex(kDevice, 4);
  if (w.target_matches) {
    DisplayString(" at ");
    Bdf(w.target);
    if (RtlFunctionSelector()) DisplayString(" (selected)");
  } else if (w.have_target) {
    DisplayString(" NOT AT ");
    Bdf(w.target);
    DisplayString(" (selected; ");
    Hex(Cfg16(w.target, 0), 4);
    DisplayString(":");
    Hex(Cfg16(w.target, 2), 4);
    DisplayString(" there)");
  } else if (RtlFunctionSelector()) {
    DisplayString(" NOT FOUND at ");
    Bdf(w.target);
    DisplayString(" (selected)");
  } else {
    DisplayString(" NOT FOUND");
  }
  Line(3, "display function:");
  if (w.have_display) {
    Bdf(w.display);
  } else {
    DisplayString("none");
  }
  Line(4, "DMAR units:");
  Dec(r.units);
  for (uint64_t i = 0; i < r.units && i < 4; ++i) {
    DisplayString(i == 0 ? " = " : ", ");
    Hex(r.unit_base[i], 8);
    if (r.unit_all[i]) DisplayString(" (all)");
  }
  Line(5, "unit of display:");
  if (r.keep_off_unit != 0) {
    Hex(r.keep_off_unit, 8);
    DisplayString(" (left alone)");
  } else {
    DisplayString("none");
  }
  Line(6, "unit of function:");
  if (r.target_unit != 0) Hex(r.target_unit, 8); else DisplayString("none");
  if (w.target_matches && r.target_unit == 0) fail(6, "no remapping unit covers the function");
  if (r.target_unit != 0 && r.target_unit == r.keep_off_unit) {
    DisplayString(" SAME AS DISPLAY: not enabled");
    fail(6, "the function shares the display's unit");
  }
  Line(7, "RMRRs / one names function:");
  Dec(r.rmrrs);
  DisplayString(r.rmrr_names_target ? " / YES" : " / no");
  if (r.rmrr_names_target) fail(7, "a reserved memory region names the function");
  Line(8, "CAP:");
  Hex(r.cap, 16);
  Line(9, "ECAP:");
  Hex(r.ecap, 16);
  DisplayString((r.ecap & 1) ? " (C=1 coherent)" : " (C=0 flushes)");
  Line(10, "caching mode (CAP.CM):");
  Dec((r.cap >> 7) & 1);
  Line(11, "root table + context entry:");
  DisplayString(r.installed ? "installed" : "NOT installed");
  if (w.target_matches && !r.installed) fail(11, "the context entry was not installed");
  Line(12, "GSTS (TES = bit 31):");
  Hex(r.gsts, 8);
  bool tes = (r.gsts >> 31) & 1;
  DisplayString(tes ? " translation ON" : " translation off");
  if (r.installed && !tes) fail(12, "translation did not turn on");
  Line(13, "bus master on: command / bridges:");
  if (handed) {
    Hex(bm.command, 4);
    DisplayString(" / ");
    Dec(bm.bridges);
    if ((bm.command & 4) == 0) fail(13, "bus mastering did not turn on");
  } else {
    DisplayString("not done");
  }
  Line(14, "PCIe device control before -> after:");
  if (ctl.present) {
    Hex(ctl.before, 4);
    DisplayString(" -> ");
    Hex(ctl.after, 4);
    DisplayString((ctl.before & 0x10) ? " RO was 1," : " RO was 0,");
    DisplayString((ctl.before & 0x800) ? " NS was 1" : " NS was 0");
    if ((ctl.after & 0x810) != 0) fail(14, "relaxed ordering or no snoop still on");
  } else {
    DisplayString(w.target_matches ? "no PCIe capability" : "not done");
  }
  Line(15, "FSTS:");
  Hex(r.fsts, 8);
  Line(16, "faults / first (hi lo):");
  Dec(r.faults);
  if (r.faults != 0) {
    DisplayString(" / ");
    Hex(r.first_fault_hi, 16);
    DisplayString(" ");
    Hex(r.first_fault_lo, 16);
    fail(16, "the unit recorded DMA faults");
  }
  Line(17, "display still alive:");
  DisplayString("yes (you are reading this)");
  Line(18, "RESULT:");
  if (failed == 0) {
    DisplayString("PASS");
  } else {
    DisplayString("FAIL at I");
    Dec(failed);
    DisplayString(": ");
    DisplayString(why);
  }
  DisplayString("\n");
#if defined(KRAKEN_BOARD_INV_TIME) && KRAKEN_BOARD_INV_TIME
  TimeInvalidations(w.target, failed == 0);
#endif
  if (KRAKEN_BOARD_DMA_TEST) {
    Countdown(KRAKEN_BOARD_COUNTDOWN_S);
    DmaTest(w, r.installed);
  }
  halt_forever();
}
