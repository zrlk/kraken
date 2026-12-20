/*
 * Kraken EFI stub, x86-64: the GFX read-out image (gfx_readout_x64.h).
 * The board Io below is the only code here that touches the machine: it
 * maps pages uncached and loads from them. It has no store to a device;
 * review checks that it has none.
 */
#include "gfx_readout_x64.h"

#include "acpi.h"
#include "debug.h"
#include "dmar_x64.h"
#include "pci_x64.h"
#include "ord_x64.h"   // CfgRead32, MmioRead32, MmioWrite32, OrdLoad64
#include "stub.h"  // halt_forever
#include "x64.h"   // rdtsc

#if !defined(KRAKEN_BOARD_GFX_READOUT) || !defined(KRAKEN_GFXRO_HOLD_S) || !defined(KRAKEN_GFXRO_CYCLES)
#error "build with runtime/efi/build.sh: it says whether the GFX read-out is built"
#endif

void WaitMsec(uint64_t msecs);    // stub_x64.cc
extern uint64_t gTicksPerSecond;  // stub_x64.cc (CalibrateTicks)
extern DMAR* gDmar;               // stub_x64.cc

gfxro::GopInfo gGfxGop;  // filled by GFXRO_RECORD_GOP (debug.h) in InitVideo

namespace {

// Ranges already mapped uncached, so that each page is mapped once.
struct Mapped {
  uint64_t lo, hi;
};
Mapped gMapped[8];
int gMappedCount = 0;

void Map(uint64_t lo, uint64_t hi) {
  for (int i = 0; i < gMappedCount; ++i)
    if (gMapped[i].lo <= lo && hi <= gMapped[i].hi) return;
  MapDeviceRegisters(lo, hi);  // kernel page tables only
  if (gMappedCount < 8) gMapped[gMappedCount++] = {lo, hi};
}

class BoardIo {
 public:
  explicit BoardIo(uint64_t ecam) : ecam_(ecam) {
    if (ecam_ != 0) Map(ecam_, ecam_ + 4096);
  }
  uint32_t Cfg32(uint32_t off) {
    if (ecam_ == 0 || off > 0xFC) return 0xFFFFFFFF;
    return CfgRead32(reinterpret_cast<volatile uint32_t*>(ecam_ + off));
  }
  uint32_t Mmio32(uint64_t phys) {
    uint64_t page = phys & ~0xFFFull;
    Map(page, page + 4096);
    return MmioRead32(reinterpret_cast<volatile uint32_t*>(phys));
  }
  // The IOMMU's root and context tables: ordinary memory, read once.
  uint64_t Mem64(uint64_t phys) {
    uint64_t page = phys & ~0xFFFull;
    Map(page, page + 4096);
    return OrdLoad64(reinterpret_cast<const uint64_t*>(phys));
  }
  uint64_t Ticks() { return rdtsc(); }
  uint64_t TicksPerSecond() { return gTicksPerSecond; }
  void WaitMs(uint32_t ms) { WaitMsec(ms); }

 private:
  uint64_t ecam_;
};

gfxro::Record gRecord;

void Decimal2(uint32_t v) {
  char s[3] = {static_cast<char>('0' + v / 10 % 10), static_cast<char>('0' + v % 10), 0};
  DisplayString(s);
}

// One full-height page: a header with page k/3 and the record digest, the
// lines with their checks, blank rows to the bottom, and the hold row.
void ShowPage(int p, uint32_t scale, const char* state) {
  DisplayClear(scale);
  DisplayString("GB-1 page ");
  Decimal2(p + 1);
  DisplayString("/03 digest ");
  DisplayHex(gfxro::Digest(gRecord), 4);
  DisplayString("  zero-write read-out; c NN = byte sum mod 97\n");
  uint32_t rows = DisplayRows(scale);
  uint32_t used = 1;
  for (int i = 0; i < gRecord.count[p]; ++i, ++used) {
    DisplayString(gRecord.lines[p][i].text);
    DisplayString(" c ");
    Decimal2(gfxro::LineCheck(gRecord.lines[p][i]));
    DisplayString("\n");
  }
  for (; used + 1 < rows; ++used) DisplayString("\n");
  DisplayString(state);
}

void Hold(uint32_t seconds, uint32_t cycle, uint32_t cycles) {
  for (uint32_t left = seconds; left > 0; --left) {
    DisplayString("\rhold ");
    Decimal2(left);
    DisplayString(" s, cycle ");
    Decimal2(cycle);
    DisplayString("/");
    Decimal2(cycles);
    DisplayString(" ");
    WaitMsec(1000);
  }
}

}  // namespace

void BoardGfxReadout() {
  DisplayString("GB-1: GFX read-out (zero writes to the device)\n");
  BoardIo io(EcamFunction(0, 0, 2, 0));
  uint64_t dmar = gDmar != nullptr ? DmarCoveringUnitBase(PciFunctionId{0, 0, 2, 0}) : 0;
  if (dmar != 0) Map(dmar, dmar + 4096);
  // BAR0 (16 MiB: registers, then the GGTT) mapped as one range before any
  // read, so that the GGTT walk does not map page by page. A mapping is not
  // an access: the core reads BAR0 only if memory decoding is on.
  uint64_t bar0 = (uint64_t{io.Cfg32(0x14)} << 32) | (io.Cfg32(0x10) & ~0xFu);
  if (bar0 != 0 && io.Cfg32(0x10) != 0xFFFFFFFF) Map(bar0, bar0 + (16ull << 20));
  gfxro::BuildRecord(io, gGfxGop, dmar, &gRecord);
  int most = 0;
  for (int p = 0; p < gfxro::kPages; ++p) most = gRecord.count[p] > most ? gRecord.count[p] : most;
  uint32_t scale = DisplayRows(2) >= static_cast<uint32_t>(most) + 3 ? 2 : 1;
  for (uint32_t c = 1; c <= KRAKEN_GFXRO_CYCLES; ++c) {
    for (int p = 0; p < gfxro::kPages; ++p) {
      ShowPage(p, scale, "");
      Hold(KRAKEN_GFXRO_HOLD_S, c, KRAKEN_GFXRO_CYCLES);
    }
  }
  // The plane compare last: the DSM page its PTE names is mapped uncached for this
  // read only; a fault or a hang here is the result, the pages above are
  // already photographed.
  ShowPage(2, scale, "plane compare: reading the plane through BAR2 and its physical address ...");
  gfxro::PlaneCompare(io, &gRecord);
  ShowPage(2, scale, "final page (digest includes the plane compare): stays up; nothing else runs; power off");
  halt_forever();
}
