/*
 * Kraken EFI stub, x86-64: the GFX forcewake-page read-out image
 * (BOARD_GFX_READOUT=2, build.sh). It provides the same two symbols as
 * the zero-write read-out (gfx_readout_x64.h), so the hooks in debug.h
 * and stub_x64.cc are the same; what is read is decided in
 * gfx_fwpage_core.h. The board Io below is the only code here that touches
 * the machine: it maps pages uncached, loads from them, and has one store,
 * the GT forcewake request or release in ForcewakeGt; every load and the
 * store are routines of gfx_mmio_x64.asm (one MOV each, so the device sees
 * them in call order). runtime/efi/test/check_gfx_fw.sh checks this file
 * for any other store and for any device access outside those routines.
 */
#include "gfx_fwpage_core.h"
#include "gfx_readout_x64.h"

#include "debug.h"
#include "gfx_mmio_x64.h"
#include "pci_x64.h"
#include "stub.h"  // halt_forever
#include "x64.h"   // rdtsc

#if !defined(KRAKEN_BOARD_GFX_READOUT) || KRAKEN_BOARD_GFX_READOUT < 2 || !defined(KRAKEN_GFXRO_HOLD_S) || \
    !defined(KRAKEN_GFXRO_CYCLES)
#error "build with runtime/efi/build.sh BOARD_GFX_READOUT=2 or 3"
#endif
constexpr int kPages = KRAKEN_BOARD_GFX_READOUT == 3 ? 3 : 1;  // =3: gfx_fwpage_core.h ReadMore, WalkGgtt

void WaitMsec(uint64_t msecs);    // stub_x64.cc
extern uint64_t gTicksPerSecond;  // stub_x64.cc (CalibrateTicks)

gfxro::GopInfo gGfxGop;  // filled by GFXRO_RECORD_GOP (debug.h); not shown by this image

namespace {

uint64_t gMappedLo = 0, gMappedHi = 0;

void Map(uint64_t lo, uint64_t hi) {
  if (gMappedLo <= lo && hi <= gMappedHi && gMappedHi != 0) return;
  MapDeviceRegisters(lo, hi);  // kernel page tables only
  gMappedLo = lo;
  gMappedHi = hi;
}

class BoardIo {
 public:
  explicit BoardIo(uint64_t ecam) : ecam_(ecam) {
    if (ecam_ != 0) MapDeviceRegisters(ecam_, ecam_ + 4096);
  }
  uint32_t Cfg32(uint32_t off) {
    if (ecam_ == 0 || off > 0xFC) return 0xFFFFFFFF;
    return GfxRoLoad32(ecam_ + off);
  }
  uint32_t Mmio32(uint64_t phys) {
    return GfxRoLoad32(phys);
  }
  // The one store: FORCEWAKE_GT, masked bit 0 on or off.
  void ForcewakeGt(bool on) {
    GfxRoPut32(bar0_ + gfxfw::kFwReq, on ? gfxfw::kFwOn : gfxfw::kFwOff);
  }
  bool More() { return kPages == 3; }
  uint64_t Ticks() { return rdtsc(); }
  uint64_t TicksPerSecond() { return gTicksPerSecond; }
  void SetBar0(uint64_t b) { bar0_ = b; }

 private:
  uint64_t ecam_;
  uint64_t bar0_ = 0;
};

gfxro::Record gRecord;

void Decimal2(uint32_t v) {
  char s[3] = {static_cast<char>('0' + v / 10 % 10), static_cast<char>('0' + v % 10), 0};
  DisplayString(s);
}

// One full-height page: the header with the record digest, the lines with
// their checks, blank rows to the bottom, and the state row.
void ShowPage(int p, uint32_t scale, const char* state) {
  DisplayClear(scale);
  DisplayString(kPages == 3 ? "GB-1c page " : "GB-1b page ");
  Decimal2(p + 1);
  DisplayString(kPages == 3 ? "/03 digest " : "/01 digest ");
  DisplayHex(gfxro::Digest(gRecord), 4);
  DisplayString("  forcewake-page read-out; c NN = byte sum mod 97\n");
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
  DisplayString("GB-1b: GFX forcewake-page read-out (one request and its release)\n");
  BoardIo io(EcamFunction(0, 0, 2, 0));
  // BAR0's register half mapped before any access (a mapping is not an
  // access; the core touches BAR0 only for an ADL-N GPU with decoding on).
  uint64_t bar0 = (uint64_t{io.Cfg32(0x14)} << 32) | (io.Cfg32(0x10) & ~0xFu);
  if (bar0 != 0 && io.Cfg32(0x10) != 0xFFFFFFFF) Map(bar0, bar0 + (uint64_t{kPages == 3 ? 16 : 8} << 20));  // GGTT: 8M+
  io.SetBar0(bar0);
  gfxfw::BuildFwRecord(io, &gRecord);
  if (kPages == 3 && gRecord.mmio) gfxfw::WalkGgtt(io, &gRecord);
  uint32_t scale = DisplayRows(2) >= static_cast<uint32_t>(gRecord.count[0]) + 3 ? 2 : 1;
  for (uint32_t c = 1; c <= KRAKEN_GFXRO_CYCLES; ++c) {
    for (int p = 0; p < kPages; ++p) {
      ShowPage(p, scale, "");
      Hold(KRAKEN_GFXRO_HOLD_S, c, KRAKEN_GFXRO_CYCLES);
    }
  }
  ShowPage(kPages - 1, scale, "final page: stays up; nothing else runs; power off");
  halt_forever();
}
