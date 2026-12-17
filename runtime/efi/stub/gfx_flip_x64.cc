/*
 * Kraken EFI stub, x86-64: the page-flip test image (gfx_flip_x64.h;
 * BOARD_GFX_FLIP=1, build.sh). Test code: it runs instead of a unit and
 * halts at the end.
 *
 * Every device access goes through gfx_ord_x64.asm (one MOV each, the
 * fills and flushes as their instruction sequences); the order of the
 * calls is the order of the accesses (the routines are opaque NASM objects
 * and the image is linked without LTO). The words the interrupt handler
 * writes are written and read with OrdStore32/OrdLoad32 (ord_x64.asm);
 * the handler and the main loop run on the same CPU (the vector is routed
 * to the BSP), so no cross-CPU ordering is involved.
 *
 * Registers: Alder Lake-N / Tiger Lake display and GT (Linux i915 names);
 * the interrupt sequence is Linux's (master off, read and ack the pipe's
 * IIR, master on).
 */
#include "gfx_flip_x64.h"

#include "debug.h"
#include "dmar_x64.h"
#include "gfx_ord_x64.h"
#include "gfx_readout_core.h"  // gfxro::DsmBytes, gfxro::GsmBytes, gfxro::PteAddr
#include "irq_x64.h"
#include "ord_x64.h"
#include "pci_x64.h"
#include "stub.h"  // halt_forever
#include "x64.h"   // rdtsc, __cpuid
#include "x64_mmu.h"  // AllocatePages, MapWriteCombining

#if !defined(KRAKEN_BOARD_GFX_FLIP) || !KRAKEN_BOARD_GFX_FLIP || !defined(KRAKEN_GB2_TEST)
#error "build with runtime/efi/build.sh BOARD_GFX_FLIP=1"
#endif

void WaitMsec(uint64_t msecs);    // stub_x64.cc
extern uint64_t gTicksPerSecond;  // stub_x64.cc (CalibrateTicks)

namespace {

constexpr PciFunctionId kGpu = {0, 0, 2, 0};

// Configuration space: vendor/device, BAR0 (GTTMMADR), BAR2 (GMADR), GGC,
// BDSM (as gfx_readout_core.h).
constexpr uint32_t kCfgId = 0x00, kCfgClass = 0x08, kCfgBar0 = 0x10, kCfgBar2 = 0x18, kCfgGgc = 0x50;
constexpr uint32_t kCfgBsmLo = 0xC0, kCfgBsmHi = 0xC4;
constexpr uint64_t kBar0Bytes = 16ull << 20;
constexpr uint64_t kGgtt = 8ull << 20;  // the GGTT in BAR0
// The aperture pages this image uses lie in its first 256 MiB, the smallest
// aperture the display function decodes (gfxdev's GFX_BAR2_SIZE too).
constexpr uint64_t kAperturePages = (256ull << 20) >> 12;

// Display and GT registers in BAR0.
constexpr uint32_t kPlaneStride = 0x70188, kPlaneSize = 0x70190, kPlaneSurf = 0x7019C;
constexpr uint32_t kPipeImr = 0x44404, kPipeIir = 0x44408, kPipeIer = 0x4440C;
constexpr uint32_t kDisplayIntCtl = 0x44200, kMasterIntr = 0x190010, kFlushCntl = 0x101008;
constexpr uint32_t kFrmCnt = 0x70040, kFlipCnt = 0x70044;
constexpr uint32_t kStolenReservedLo = 0x1082C0, kStolenReservedHi = 0x1082C4;
constexpr uint32_t kVblank = 1u << 0, kFlipDone = 1u << 3, kEnable = 1u << 31;

// Patterns: kP1 on page X, kP1b on the partner page X', kP2 written through
// the aperture; the buffer is filled with two red XRGB8888 pixels per word.
constexpr uint64_t kP1 = 0x5AA5C33C5AA5C33Cull, kP1b = 0x3CC3A55A3CC3A55Aull;
constexpr uint32_t kP2 = 0x0F0F1E1Eu;
constexpr uint64_t kFill = 0x00FF000000FF0000ull;

constexpr uint64_t kFlipIfBit = 1ull << 9;
constexpr uint32_t kFlips = 120;
// A flip is late when the pipe's own frame counter moves kFlipTimeoutFrames
// past the last flip-done without another one (each flip needs one frame);
// kFlipTimeoutMs is the backstop for a pipe whose frame counter stops.
constexpr uint32_t kFlipTimeoutFrames = 8;
constexpr uint64_t kVblankWindowMs = 10000, kFlipTimeoutMs = 1000, kC1Ms = 100;
constexpr uint64_t kMaxDsmPages = (256ull << 20) >> 12;  // the part of the DSM searched

struct Flip {
  bool ready;
  uint64_t ecam, bar0, aperture;
  uint64_t dsm, dsm_pages, rsv_lo, rsv_hi;  // the DSM and its stolen-reserved part (pages)
  uint32_t surf0, stride, size, vector;
  uint32_t imr0, ier0, dic0, mstr0;
  uint64_t plane_pages;
  uint64_t g;                          // the negative's GGTT index
  uint64_t b_index, b_pages, b_dsm;    // the buffer: first GGTT index, pages, first page
  bool b_ram;                          // the buffer is RAM (no reserved region covers the DSM)
};
Flip gFlip;

// Written by the handler, read by the main loop (OrdStore32/OrdLoad32).
uint32_t gFlipDone, gFlipsLeft, gVblanks, gSpurious, gGone, gShowingB, gEntries;
// Flip-done TSC stamps: written by the handler, read after the handler is
// disarmed (same CPU).
uint64_t gStamp[kFlips];
uint64_t gUsed[kMaxDsmPages / 64];  // DSM pages a present GGTT entry points at

uint32_t R(uint32_t off) { return GfxMmioRead32(gFlip.bar0 + off); }
void W(uint32_t off, uint32_t v) { GfxMmioWrite32(gFlip.bar0 + off, v); }
uint32_t Cfg(uint32_t off) { return GfxMmioRead32(gFlip.ecam + off); }
uint64_t PteAt(uint64_t i) {
  uint64_t a = gFlip.bar0 + kGgtt + 8 * i;
  return GfxMmioRead32(a) | uint64_t{GfxMmioRead32(a + 4)} << 32;
}
void SetPte(uint64_t i, uint64_t v) { GfxMmioWrite64(gFlip.bar0 + kGgtt + 8 * i, v); }
void FlushGgtt() { W(kFlushCntl, 1); }
uint32_t BSurf() { return static_cast<uint32_t>(gFlip.b_index << 12); }

void Say(const char* s) { DisplayString(s); }
void SayHex(const char* s, uint64_t v, const char* tail = "\n") {
  DisplayString(s);
  DisplayUint64(v);
  DisplayString(tail);
}

// A function that is gone reads all ones; an all-ones register is only a
// hint (PCI Express 6.0, implementation note "Data value of all 1's"), so
// the vendor id, a known value, decides.
bool GpuGone() { return (Cfg(kCfgId) & 0xFFFF) == 0xFFFF; }

KRAKEN_SCC_ABI void FlipHandler(uint64_t, uint64_t) {
  OrdStore32(&gEntries, OrdLoad32(&gEntries) + 1);
  W(kMasterIntr, 0);
  uint32_t iir = R(kPipeIir);
  if (iir == 0xFFFFFFFFu) {  // master stays off; the main loop checks the vendor id
    OrdStore32(&gGone, 1);
    return;
  }
  W(kPipeIir, iir);
  if (iir & kVblank) OrdStore32(&gVblanks, OrdLoad32(&gVblanks) + 1);
  if (iir & kFlipDone) {
    uint32_t n = OrdLoad32(&gFlipDone);
    if (n < kFlips) gStamp[n] = rdtsc();
    OrdStore32(&gFlipDone, n + 1);
    uint32_t left = OrdLoad32(&gFlipsLeft);
    if (left != 0) {
      uint32_t b = OrdLoad32(&gShowingB) ^ 1;
      OrdStore32(&gShowingB, b);
      OrdStore32(&gFlipsLeft, left - 1);
      W(kPlaneSurf, b != 0 ? BSurf() : gFlip.surf0);
    }
  }
  if ((iir & (kVblank | kFlipDone)) == 0) OrdStore32(&gSpurious, OrdLoad32(&gSpurious) + 1);
  W(kMasterIntr, kEnable);
}

bool Used(uint64_t page) { return (gUsed[page / 64] >> (page % 64)) & 1; }

// Marks the DSM pages every present GGTT entry points at.
void WalkGgtt(uint64_t entries) {
  for (uint64_t i = 0; i < entries; ++i) {
    uint64_t pte = PteAt(i);
    if ((pte & 1) == 0) continue;
    uint64_t pa = gfxro::PteAddr(pte);
    if (pa < gFlip.dsm || pa >= gFlip.dsm + (gFlip.dsm_pages << 12)) continue;
    uint64_t p = (pa - gFlip.dsm) >> 12;
    gUsed[p / 64] |= 1ull << (p % 64);
  }
}

// The first run of n DSM pages that no present entry uses, outside the
// stolen-reserved range; dsm_pages if none.
uint64_t FreeDsmRun(uint64_t n) {
  uint64_t run = 0;
  for (uint64_t p = 0; p < gFlip.dsm_pages; ++p) {
    bool free = !Used(p) && (p < gFlip.rsv_lo || p >= gFlip.rsv_hi);
    run = free ? run + 1 : 0;
    if (run == n) return p + 1 - n;
  }
  return gFlip.dsm_pages;
}

bool InPlane(uint64_t i) {
  uint64_t s = gFlip.surf0 >> 12;
  return i >= s && i < s + gFlip.plane_pages;
}

// The highest run of n non-present GGTT entries below the aperture limit,
// starting on a 64-entry (256 KiB) boundary, outside the plane and below
// `below`; 0 if none.
uint64_t FreeGgttRun(uint64_t n, uint64_t below) {
  if (below < n + 64) return 0;
  for (uint64_t start = (below - n) & ~63ull; start >= 64; start -= 64) {
    bool ok = true;
    for (uint64_t i = start; i < start + n && ok; ++i) ok = (PteAt(i) & 1) == 0 && !InPlane(i);
    if (ok) return start;
  }
  return 0;
}

// The aperture negative (N-a) and its positive partner. True if the run
// may go on.
bool ApertureTest() {
  uint64_t x = AllocatePages(1), xp = AllocatePages(1);
  GfxFillFlushPage(x, kP1);
  GfxFillFlushPage(xp, kP1b);
  if (KRAKEN_GB2_TEST == 2) DmarTestMapPage(kGpu, x);  // mutant: the negative page mapped too
  uint64_t g = gFlip.g, old = PteAt(g), ap = gFlip.aperture + (g << 12);
  SayHex("gb2: aperture test: GGTT entry ", g, "");
  SayHex(" (was ", old, ")");
  SayHex(", page X ", x, "");
  SayHex(", partner X' ", xp);
  PollDmarFaults("before the aperture test");
  SetPte(g, x | 1);
  FlushGgtt();
  bool leak = false;
  for (uint64_t k = 0; k < 16; ++k) leak = leak || GfxMmioRead32(ap + 4 * k) == static_cast<uint32_t>(kP1);
  GfxMmioWrite32(ap, kP2);
  // The write is posted: the read of the same aperture address after it
  // returns only once the write has been carried out (a read does not pass
  // a posted write on the path, PCI Express 6.0 Table 2-4), so the direct
  // read of X below sees whatever the write did.
  (void)GfxMmioRead32(ap);
  uint32_t xv = GfxFlushRead32(x);
  uint64_t faults = PollDmarFaults("after the aperture negative");
  bool intact = xv == static_cast<uint32_t>(kP1);
  SayHex("gb2: negative: P1 read through the aperture ", leak ? 1 : 0, "");
  SayHex(", X after the write ", xv, "");
  SayHex(", remapping faults ", faults);
  if (KRAKEN_GB2_TEST != 1) DmarTestMapPage(kGpu, xp);
  SetPte(g, xp | 1);
  FlushGgtt();
  bool seen = true;
  for (uint64_t k = 0; k < 16; ++k) seen = seen && GfxMmioRead32(ap + 4 * k) == static_cast<uint32_t>(kP1b);
  GfxMmioWrite32(ap, kP2);
  (void)GfxMmioRead32(ap);  // as for X: the posted write is done
  uint32_t xpv = GfxFlushRead32(xp);
  bool partner = seen && xpv == kP2;
  SetPte(g, old);
  FlushGgtt();
  PollDmarFaults("after the aperture partner");
  SayHex("gb2: partner: P1' read through the aperture ", seen ? 1 : 0, "");
  SayHex(", X' after the write ", xpv);
  bool confined = !leak && intact;
  Say(confined ? "gb2: APERTURE CONFINED yes" : "gb2: APERTURE CONFINED NO");
  Say(faults != 0 ? " (remapping fault recorded)\n" : " (no remapping fault recorded)\n");
  Say(partner ? "gb2: partner PASS\n" : "gb2: partner FAIL\n");
  return confined && partner;
}

// Builds buffer B: free DSM pages behind free GGTT entries, filled through
// the aperture.
bool BuildBuffer() {
  uint64_t n = gFlip.plane_pages;
  uint64_t index = FreeGgttRun(n, gFlip.g & ~63ull);
  if (index == 0) {
    SayHex("gb2: no free GGTT entries for a buffer of pages ", n);
    return false;
  }
  if (DmarReservedOverlaps(gFlip.dsm, gFlip.dsm + (gFlip.dsm_pages << 12))) {
    // The board: the stolen memory is reserved memory the remapping unit
    // maps for 00:02.0, so the buffer is free stolen pages.
    WalkGgtt(gfxro::GsmBytes(Cfg(kCfgGgc)) / 8);
    uint64_t first = FreeDsmRun(n);
    if (first == gFlip.dsm_pages) {
      SayHex("gb2: no free stolen memory for a buffer of pages ", n);
      return false;
    }
    gFlip.b_dsm = gFlip.dsm + (first << 12);
  } else {
    // No reserved memory region covers the stolen memory (QEMU's DMAR has
    // none), so the unit does not map it: the buffer is RAM, mapped for
    // 00:02.0 page by page with the test mapping.
    gFlip.b_dsm = AllocatePages(n);
    gFlip.b_ram = true;
    for (uint64_t i = 0; i < n; ++i) DmarTestMapPage(kGpu, gFlip.b_dsm + (i << 12));
    Say("gb2: stolen memory not in a reserved region: the buffer is RAM with test mappings\n");
  }
  gFlip.b_index = index;
  gFlip.b_pages = n;
  for (uint64_t i = 0; i < n; ++i) SetPte(index + i, (gFlip.b_dsm + (i << 12)) | 1);
  FlushGgtt();
  MapWriteCombining(gFlip.aperture + (index << 12), n << 12);
  if (gFlip.b_ram) {
    // QEMU: each aperture store is one message to the device model, too
    // slow for the whole buffer; the CPU fills the RAM pages (flushed, the
    // model reads memory) and only the first page goes through the
    // aperture.
    for (uint64_t i = 1; i < n; ++i) GfxFillFlushPage(gFlip.b_dsm + (i << 12), kFill);
    GfxWcFillSfence(gFlip.aperture + (index << 12), kFill, 512);
  } else {
    GfxWcFillSfence(gFlip.aperture + (index << 12), kFill, n * 512);
  }
  SayHex("gb2: buffer at GGTT entry ", index, "");
  SayHex(", pages ", n, "");
  SayHex(", stolen memory ", gFlip.b_dsm);
  return true;
}

void Bind() {
  uint32_t eax, ebx, ecx, edx;
  __cpuid(1, eax, ebx, ecx, edx);
  DmarMsiMessage m = DmarRemapInterrupt(kGpu, static_cast<uint8_t>(gFlip.vector), static_cast<uint8_t>(ebx >> 24));
  StartBusMastering(kGpu.segment, kGpu.bus, kGpu.dev, kGpu.fn);  // an MSI is a memory write
  EnableMsi(kGpu, m.address, static_cast<uint16_t>(m.data));
  W(kPipeIir, R(kPipeIir));  // stale bits
  W(kPipeImr, gFlip.imr0 & ~(kVblank | kFlipDone));
  W(kPipeIer, gFlip.ier0 | kVblank | kFlipDone);
  W(kDisplayIntCtl, kEnable);
  W(kMasterIntr, kEnable);
}

void Restore() {
  W(kMasterIntr, 0);
  W(kPipeIer, gFlip.ier0);
  W(kPipeImr, gFlip.imr0);
  W(kDisplayIntCtl, gFlip.dic0);
  W(kPlaneSurf, gFlip.surf0);
  WaitMsec(50);  // the surface latches at the next vblank
  DisableMsiAndMsix(kGpu);
  DmarClearIrtes(kGpu);
  for (uint64_t i = 0; i < gFlip.b_pages; ++i) SetPte(gFlip.b_index + i, 0);
  FlushGgtt();
  W(kMasterIntr, gFlip.mstr0 & kEnable);
}

uint64_t Ms(uint64_t ticks) { return gTicksPerSecond != 0 ? ticks * 1000 / gTicksPerSecond : 0; }

bool Gone(const char* where) {
  if (OrdLoad32(&gGone) == 0 && R(kPipeIir) != 0xFFFFFFFFu) return false;
  if (!GpuGone()) return false;
  Say("gb2: gpu not answering (");
  Say(where);
  Say(")\n");
  return true;
}

// How the flips ended: all done, the GPU gone (reported by Gone), or a
// timeout. Only after kSettled is the plane in a state C1 can judge.
enum class FlipEnd { kSettled, kGone, kTimeout };

// The flips: each issued from the previous one's flip-done interrupt.
FlipEnd Flips() {
  uint32_t frm0 = R(kFrmCnt), flip0 = R(kFlipCnt);
  OrdStore32(&gFlipsLeft, kFlips - 1);
  OrdStore32(&gShowingB, 1);
  uint64_t t0 = rdtsc();
  W(kPlaneSurf, BSurf());
  uint32_t seen = 0, last_frm = frm0;
  FlipEnd end = FlipEnd::kSettled;
  uint64_t last = rdtsc(), limit = gTicksPerSecond * kFlipTimeoutMs / 1000;
  while (seen < kFlips) {
    uint32_t n = OrdLoad32(&gFlipDone);
    if (n != seen) {
      seen = n;
      last = rdtsc();
      last_frm = R(kFrmCnt);
    } else if (R(kFrmCnt) - last_frm > kFlipTimeoutFrames || rdtsc() - last > limit) {
      // A gone GPU's frame counter reads all ones and trips this test too.
      if (Gone("during the flips")) return FlipEnd::kGone;
      // No further flips from the handler: a late flip done must not
      // issue one. The handler runs on this CPU (Bind aims the MSI at its
      // APIC id), so it runs wholly before or wholly after this store.
      OrdStore32(&gFlipsLeft, 0);
      end = FlipEnd::kTimeout;
      SayHex("gb2: flip timeout after flips ", seen, "");
      SayHex(", frames since the last ", R(kFrmCnt) - last_frm, "");
      SayHex(", IIR ", R(kPipeIir), "");
      SayHex(", master ", R(kMasterIntr), "");
      SayHex(", handler entries ", OrdLoad32(&gEntries));
      break;
    }
    if (Gone("during the flips")) return FlipEnd::kGone;
  }
  uint32_t frm = R(kFrmCnt) - frm0, flips = R(kFlipCnt) - flip0;
  uint64_t lo = ~0ull, hi = 0, sum = 0;
  for (uint32_t i = 1; i < seen && i < kFlips; ++i) {
    uint64_t d = gStamp[i] - gStamp[i - 1];
    lo = d < lo ? d : lo;
    hi = d > hi ? d : hi;
    sum += d;
  }
  SayHex("gb2: flip-done interrupts ", seen, "");
  SayHex(", FLIPCNT delta ", flips, "");
  SayHex(", frames ", frm, "");
  SayHex(", ms ", Ms(rdtsc() - t0));
  if (seen > 1) {
    SayHex("gb2: flip interval ticks min ", lo, "");
    SayHex(" mean ", sum / (seen - 1), "");
    SayHex(" max ", hi);
  }
  return end;
}

// C1: a stride write alone does not arm a flip.
void C1() {
  uint32_t n = OrdLoad32(&gFlipDone);
  W(kPlaneStride, gFlip.stride);
  WaitMsec(kC1Ms);
  Say(OrdLoad32(&gFlipDone) == n ? "gb2: C1 disarmed\n" : "gb2: C1 ARMED (a flip followed the stride write)\n");
}

[[noreturn]] void End(const char* why) {
  Say("gb2: ");
  Say(why);
  Say("\nfinal page: stays up; nothing else runs; power off\n");
  halt_forever();
}

}  // namespace

void GfxFlipSetup() {
  gFlip.ecam = EcamFunction(kGpu.segment, kGpu.bus, kGpu.dev, kGpu.fn);
  if (gFlip.ecam == 0) {
    Say("gb2: no configuration space for 00:02.0: run left out\n");
    return;
  }
  MapDeviceRegisters(gFlip.ecam, gFlip.ecam + 4096);
  uint32_t id = Cfg(kCfgId);
  if ((id & 0xFFFF) != 0x8086 || (Cfg(kCfgClass) >> 24) != 0x03) {
    SayHex("gb2: 00:02.0 is not an Intel display function (id ", id, "): run left out\n");
    return;
  }
  gFlip.bar0 = (Cfg(kCfgBar0) & ~0xFull) | uint64_t{Cfg(kCfgBar0 + 4)} << 32;
  gFlip.aperture = (Cfg(kCfgBar2) & ~0xFull) | uint64_t{Cfg(kCfgBar2 + 4)} << 32;
  MapDeviceRegisters(gFlip.bar0, gFlip.bar0 + kBar0Bytes);
  gFlip.dsm = (Cfg(kCfgBsmLo) & ~0xFFFFFu) | uint64_t{Cfg(kCfgBsmHi)} << 32;
  gFlip.dsm_pages = gfxro::DsmBytes(Cfg(kCfgGgc)) >> 12;
  if (gFlip.dsm_pages > kMaxDsmPages) gFlip.dsm_pages = kMaxDsmPages;
  uint64_t rsv = R(kStolenReservedLo) | uint64_t{R(kStolenReservedHi)} << 32;
  if (rsv & 1) {  // GEN6_STOLEN_RESERVED_ENABLE; base 63:20, size 8:7 = 1, 2, 4 or 8 MiB (Linux icl_get_stolen_reserved)
    uint64_t base = rsv & (0xFFFFFFFFFFFull << 20), bytes = (1ull << 20) << ((rsv >> 7) & 3);
    gFlip.rsv_lo = base > gFlip.dsm ? (base - gFlip.dsm) >> 12 : 0;
    gFlip.rsv_hi = gFlip.rsv_lo + (bytes >> 12);
  }
  gFlip.surf0 = R(kPlaneSurf) & ~0xFFFu;
  gFlip.stride = R(kPlaneStride);
  gFlip.size = R(kPlaneSize);
  uint64_t bytes = uint64_t{gFlip.stride & 0xFFF} * 64 * ((gFlip.size >> 16) + 1);
  gFlip.plane_pages = (bytes + 4095) >> 12;
  gFlip.imr0 = R(kPipeImr);
  gFlip.ier0 = R(kPipeIer);
  gFlip.dic0 = R(kDisplayIntCtl);
  gFlip.mstr0 = R(kMasterIntr);
  // The negative's page: the highest non-present entry inside the aperture
  // and outside the plane.
  for (uint64_t i = kAperturePages - 1; i > 0 && gFlip.g == 0; --i) {
    if ((PteAt(i) & 1) == 0 && !InPlane(i)) gFlip.g = i;
  }
  if (gFlip.g == 0 || gFlip.plane_pages == 0) {
    Say("gb2: no free GGTT entry in the aperture, or no plane: run left out\n");
    return;
  }
  MapDeviceRegisters(gFlip.aperture + (gFlip.g << 12), gFlip.aperture + (gFlip.g << 12) + 4096);
  gFlip.vector = IrqAllocate(&FlipHandler, 0, "gfx");
  SayHex("gb2: 00:02.0 id ", id, "");
  SayHex(", registers ", gFlip.bar0, "");
  SayHex(", aperture ", gFlip.aperture, "");
  SayHex(", plane surface ", gFlip.surf0, "");
  SayHex(" stride ", gFlip.stride, "");
  SayHex(" size ", gFlip.size, "");
  SayHex(", stolen memory ", gFlip.dsm, "");
  SayHex(" pages ", gFlip.dsm_pages, "");
  SayHex(", vector ", gFlip.vector);
  gFlip.ready = gFlip.vector != 0;
}

// GB2_TEST=4, the peer-to-peer probe:
// a GGTT entry is pointed at a sibling function's register page, which the
// graphics unit does not map; the CPU reads 16 dwords through the aperture,
// then stores one dword at +04h (HCSPARAMS1 of an xHC, read-only). Both
// accesses are DMA by 00:02.0 and must leave a remapping fault record with
// its source id, the target page and the access type. The data read through
// the aperture must differ from the target's own registers, and the target's
// first 16 bytes must be the same before and after the store.
// The targets come from the build (BOARD_P2P_TARGETS: the board's sibling
// BARs, from its board facts); the source holds no board addresses.
#if (KRAKEN_GB2_TEST == 4 || KRAKEN_GB2_TEST == 6) && !defined(KRAKEN_P2P_TARGETS)
#error "GB2_TEST=4 and 6 need BOARD_P2P_TARGETS (runtime/efi/build.sh)"
#endif
#ifndef KRAKEN_P2P_TARGETS
#define KRAKEN_P2P_TARGETS 0
#endif
constexpr uint64_t kP2pTargets[] = {KRAKEN_P2P_TARGETS};
static_assert(sizeof kP2pTargets / sizeof kP2pTargets[0] <= 8, "at most 8 peer-to-peer targets");
constexpr uint64_t kSidGpu = uint64_t{kGpu.bus} << 8 | kGpu.dev << 3 | kGpu.fn;

// Whether the last fault poll holds a record from 00:02.0 for `page` of the
// given type (VT-d FRCD_REG: SID bits 79:64, type bit 126 = read, FI 63:12).
bool FaultFor(uint64_t n, uint64_t page, bool read) {
  const DmarReport& r = DmarResults();
  for (uint64_t i = 0; i < n && i < 8; ++i) {
    uint64_t hi = r.last[i][0], lo = r.last[i][1];
    bool sid = (hi & 0xFFFF) == kSidGpu, type = ((hi >> 62) & 1) == (read ? 1u : 0u);
    if (sid && type && (lo & ~0xFFFull) == page) return true;
  }
  return false;
}

// Polls the fault records for a record from 00:02.0 for `page` of the given
// type; if the poll has none (no record, or only others), waits and polls
// once more, so a record the unit writes a little after the access is not
// missed.
bool FaultSeen(const char* where, uint64_t page, bool read) {
  if (FaultFor(PollDmarFaults(where), page, read)) return true;
  WaitMsec(10);
  return FaultFor(PollDmarFaults(where), page, read);
}

// The target's own dword k: a register read, or (GB2_TEST=5, a RAM page) a
// read after flushing the line, so the CPU sees what DMA wrote.
uint32_t TargetRead(uint64_t target, bool ram, uint64_t k) {
  return ram ? GfxFlushRead32(target + 4 * k) : GfxMmioRead32(target + 4 * k);
}

// Each probed target's outcome, repeated together just above the final line
// (P2pSummary): the screen wraps to the top rather than scrolling, so a
// target's own lines may be drawn over by later ones.
struct P2pOutcome {
  uint64_t target;
  bool absent, same, read_fault, write_fault, unchanged, pass;
};
constexpr uint64_t kP2pMax = 8;  // build.sh refuses more targets
P2pOutcome gP2p[kP2pMax];
uint64_t gP2pCount;

void P2pRecord(const P2pOutcome& o) {
  if (gP2pCount < kP2pMax) gP2p[gP2pCount++] = o;
}

void P2pSummary() {
  for (uint64_t i = 0; i < gP2pCount; ++i) {
    const P2pOutcome& o = gP2p[i];
    SayHex("gb2: p2p ", o.target, ": ");
    if (o.absent) {
      Say("absent, REFUSE\n");
      continue;
    }
    Say(o.read_fault ? "read rec Y" : "read rec N");
    Say(o.write_fault ? ", write rec Y" : ", write rec N");
    Say(o.same ? ", data same" : ", data differ");
    Say(o.unchanged ? ", target unchanged" : ", target changed");
    Say(o.pass ? ", PASS\n" : ", REFUSE\n");
  }
}

bool P2pProbe(uint64_t target, bool ram) {
  uint64_t g = gFlip.g, old = PteAt(g), ap = gFlip.aperture + (g << 12);
  if (!ram) MapDeviceRegisters(target, target + 4096);
  uint32_t cap[4], before[4], after[4];
  for (uint64_t k = 0; k < 4; ++k) cap[k] = TargetRead(target, ram, k);
  SayHex("gb2: p2p target ", target, "");
  SayHex(" cap ", cap[0], "");
  SayHex(" ", cap[1]);
  // A target that reads all ones or all zeros is absent or not decoding
  // (PCI Express 6.0, "Data value of all 1's"): no read through the
  // aperture can be compared with it, so that target is refused.
  if (cap[0] == 0xFFFFFFFFu || cap[0] == 0) {
    SayHex("gb2: p2p target absent: REFUSE ", target);
    P2pRecord({target, true, false, false, false, false, false});
    return false;
  }
  PollDmarFaults("before the p2p read");
  SetPte(g, target | 1);
  FlushGgtt();
  bool same = true;
  for (uint64_t k = 0; k < 16; ++k) {
    uint32_t v = GfxMmioRead32(ap + 4 * k);
    if (k < 4 && v != cap[k]) same = false;
  }
  bool read_fault = FaultSeen("after the p2p read", target, true);
  for (uint64_t k = 0; k < 4; ++k) before[k] = TargetRead(target, ram, k);
  GfxMmioWrite32(ap + 4, 0);
  (void)GfxMmioRead32(ap + 4);  // the posted store is done before the read returns
  bool write_fault = FaultSeen("after the p2p write", target, false);
  bool unchanged = true;
  for (uint64_t k = 0; k < 4; ++k) {
    after[k] = TargetRead(target, ram, k);
    unchanged = unchanged && after[k] == before[k];
  }
  SetPte(g, old);
  FlushGgtt();
  PollDmarFaults("after the p2p restore");
  Say(same ? "gb2: p2p data SAME as the target's registers" : "gb2: p2p data differ");
  Say(read_fault ? ", read fault recorded" : ", NO read fault");
  Say(write_fault ? ", write fault recorded" : ", NO write fault");
  Say(unchanged ? ", target unchanged\n" : ", TARGET CHANGED\n");
  bool pass = !same && read_fault && write_fault && unchanged;
  SayHex(pass ? "gb2: p2p PASS " : "gb2: p2p REFUSE ", target);
  P2pRecord({target, false, same, read_fault, write_fault, unchanged, pass});
  return pass;
}

void GfxFlipRun() {
  if (!gFlip.ready) return;
  if (!ApertureTest()) End("the run stops after the aperture test");
  if (KRAKEN_GB2_TEST == 4) {
    bool all = true;
    for (uint64_t t : kP2pTargets) all = P2pProbe(t, false) && all;
    P2pSummary();
    End(all ? "p2p probe: every target PASS; the run stops" : "p2p probe: REFUSE; the run stops");
  }
  if (KRAKEN_GB2_TEST == 6) {  // negative control: a target address with nothing behind it
    bool all = true;
    for (uint64_t t : kP2pTargets) all = P2pProbe(t, false) && all;
    P2pSummary();
    End(all ? "p2p probe: every target PASS; the run stops" : "p2p probe: REFUSE; the run stops");
  }
  if (KRAKEN_GB2_TEST == 5) {  // negative control: the target is a RAM page the unit maps
    uint64_t t = AllocatePages(1);
    GfxFillFlushPage(t, kP1);
    DmarTestMapPage(kGpu, t);
    bool all = P2pProbe(t, true);
    P2pSummary();
    End(all ? "p2p probe: every target PASS; the run stops" : "p2p probe: REFUSE; the run stops");
  }
  if (!BuildBuffer()) End("no buffer: the run stops");
  Bind();
  // The hook runs with interrupts masked; the vblank and flip interrupts
  // need them on (ord_x64.asm IrqSaveCli/IrqRestore), until Restore.
  uint64_t rflags = IrqSaveCli();
  IrqRestore(rflags | kFlipIfBit);
  uint32_t v0 = OrdLoad32(&gVblanks);
  WaitMsec(kVblankWindowMs);
  SayHex("gb2: vblank interrupts in 10 s ", OrdLoad32(&gVblanks) - v0);
  if (!Gone("vblank window")) {
    FlipEnd end = Flips();
    if (end == FlipEnd::kSettled) {
      C1();
    } else if (end == FlipEnd::kTimeout) {
      Say("gb2: C1 skipped (flip timeout)\n");
    }
  }
  SayHex("gb2: spurious ", OrdLoad32(&gSpurious));
  IrqSaveCli();
  Restore();
  IrqRestore(rflags);
  PollDmarFaults("at the end of the flip test");
  End("plane restored; flip test done");
}

#if defined(KRAKEN_BOARD_GFX_CURSOR) && KRAKEN_BOARD_GFX_CURSOR
#include "gfx_cursor_x64.inc"  // the cursor test, on this file's helpers
#endif
