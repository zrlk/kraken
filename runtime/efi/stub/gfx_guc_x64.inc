/*
 * Kraken EFI stub, x86-64: the GuC test (BOARD_GFX_GUC=1 with
 * BOARD_GFX_FLIP=1, build.sh; test code). TEST IMAGE ONLY: the firmware
 * blob is linked into the image at build time (gfx_guc_blob_x64.asm); the
 * product path to a GuC blob is IMG-B. Included at the end of
 * gfx_flip_x64.cc, whose discovery, aperture test, buffer, interrupt
 * binding and restore it reuses; without the knob it is not compiled and
 * the flip image is unchanged.
 *
 * Steps, the order of the board kit's runs 4 and 5 (runtime/board/guc,
 * from Linux 6.1's GuC load), after ExitBootServices:
 *   P  checks, reads only: the flip image's guards (a GuC loaded since the
 *      last reset stops the run), the blob's SHA-256 over KRAKEN_GUC_BYTES
 *      bytes against the build's pin, its CSS sizes, the stolen-reserved
 *      range (raw bytes, gfx_guc_core.h RsvOk) and the RMRR containment of
 *      each run (DmarReservedContains).
 *   W  one carve: buffer B (BuildBuffer), then one window of T GGTT entries
 *      over T free stolen pages, cut UC part first (CT descriptors, G2H
 *      ring, SLPC data, status page), then the WC part (blob copy, ADS,
 *      H2G ring, context image, ring, PPGTT tables; gfx_guc_core.h
 *      MakeLayout). No allocation after it.
 *   L  forcewake, the copy engine's setup, GuC reset, WOPCM, ADS,
 *      parameters, RSA, firmware DMA, READY wait.
 *   C  interrupts (GuC-to-host, copy engine user interrupt), CT buffers,
 *      the start-up services, SLPC with min = max = RP0.
 *   B  one copy engine context through the GuC: a black square, nine
 *      coloured blocks and one XY_SRC_COPY_BLT moving block 1 by 80 px
 *      right and down onto itself, into buffer B through the PPGTT; then
 *      flush, breadcrumb, user interrupt; disable and deregister.
 *   F  flip to B, hold for the photo, flip back.
 *   T  GuC reset (no GuC or engine DMA after it), interrupts off,
 *      forcewake released; every window entry cleared; then the flip
 *      image's Restore (plane, interrupts, B's entries).
 * GB5_TEST=1 leaves the PPGTT entry of the square's first row out (a CAT
 * error, the context banned); 2 assembles the copy routine without its
 * SFENCE (build.sh); 3 flips one bit of the pin (the blob is refused before
 * any GT write); 4 asks for kAperturePages more entries (no window, before
 * any GT write).
 *
 * CPU memory type, one per page (SDM Vol. 3A section 14.12.4): the CPU reaches
 * the window only through the aperture, the UC part mapped with
 * MapDeviceRegisters and read and written with GfxMmioRead32/Write32, the
 * WC part mapped with MapWriteCombining and only written, with
 * GfxWcCopySfence/GfxWcFillSfence (each ends with SFENCE, before the MMIO
 * write that hands the data over). The WC part is built in WB staging
 * pages and copied out. The device writes two WC objects the CPU never
 * reads: the context image (saved at each switch-out) and the ADS's
 * private data (the GuC's own). The CPU writes the H2G ring and the ring
 * again between messages and submissions, each time followed by the SFENCE
 * and then the doorbell or the H2G tail.
 *
 * Handler and main loop run on the same CPU (see the top of
 * gfx_flip_x64.cc); the shared words go through OrdStore32/OrdLoad32.
 * Every wait is bounded; a timeout prints its line and goes to the
 * teardown. Power off after the run: the WOPCM registers stay locked until
 * then.
 */

#if !defined(KRAKEN_GB5_TEST) || !defined(KRAKEN_GB5_CT_DROP) || !defined(KRAKEN_GUC_BYTES) || !defined(KRAKEN_GUC_SHA256)
#error "build with runtime/efi/build.sh BOARD_GFX_GUC=1 BOARD_GFX_GUC_FILE=... BOARD_GFX_GUC_BYTES=... BOARD_GFX_GUC_SHA256=..."
#endif

#include "gfx_guc_core.h"
#include "gfx_sha256_core.h"

extern "C" const uint8_t kGucBlob[];     // gfx_guc_blob_x64.asm
extern "C" const uint8_t kGucBlobEnd[];

namespace {
namespace gb5 {

// The build's pin; GB5_TEST=3 flips one bit of it here, after build.sh's check.
constexpr uint8_t kPinBuild[32] = {KRAKEN_GUC_SHA256};
constexpr uint64_t kBlobBytes = KRAKEN_GUC_BYTES;

// GuC registers (runtime/board/guc/guc.c; Linux uc/intel_guc_reg.h).
constexpr uint32_t kGdrst = 0x941C, kGucHeaderInfo = 0xC014, kShim = 0xC064, kSoftScratch = 0xC180;
constexpr uint32_t kRsaScratch = 0xC200, kDmaAddr0Lo = 0xC300, kDmaAddr0Hi = 0xC304, kDmaAddr1Lo = 0xC308;
constexpr uint32_t kDmaAddr1Hi = 0xC30C, kDmaSize = 0xC310, kDmaCtrl = 0xC314, kGtPmConfig = 0x13816C;
// GT interrupts (Linux gt/intel_gt_regs.h, gt/intel_gt_irq.c): GT_INTR_DW0, the
// copy engine's enable and mask, the GuC's, the identity handshake.
constexpr uint32_t kGtDw0 = 0x190018, kRcsBcsEn = 0x190030, kGucIntrEn = 0x190038, kIdentity0 = 0x190060;
constexpr uint32_t kSelector0 = 0x190070, kBcsMask = 0x1900A0, kGucIntrMask = 0x1900E8;
constexpr uint32_t kHostIntr = 0x1901F0, kMmioScratch = 0x190240;
constexpr uint32_t kDw0Bcs = 1u << 15, kDw0Guc = 1u << 25, kIdValid = 1u << 31;
// GT power, media fuse, doorbells, frequency, faults.
constexpr uint32_t kFwGt = 0xA188, kFwAckGt = 0x130044, kMediaFuse = 0x9140, kDistDbs = 0x0D08;
constexpr uint32_t kRpnSwReq = 0xA008, kRpControl = 0xA024, kRpStateCap = 0x145998, kRpStat1 = 0x1381B4;
constexpr uint32_t kRingFault = 0xCEC4, kFaultData0 = 0xCEB8, kFaultData1 = 0xCEBC;
// The copy engine (runtime/board/guc/bcs.c).
constexpr uint32_t kBcsHwsPga = 0x22080, kBcsHwstam = 0x22098, kBcsMiMode = 0x2209C, kBcsImr = 0x220A8;
constexpr uint32_t kBcsElStatus = 0x22234, kBcsGfxMode = 0x2229C, kBcsCsbPtr = 0x223A0;
constexpr uint32_t kEvUser = 1u << 0;
// The WOPCM the kit programs (guc.c:107-108, run 4).
constexpr uint32_t kWopcmSize = 0x00100000, kWopcmOff = 0x00080000;
// HXG actions (uc/abi/guc_actions_abi.h, guc_actions_slpc_abi.h).
constexpr uint32_t kASelfCfg = 0x0508, kAPolicy = 0x0506, kAModeSet = 0x1001, kAModeDone = 0x1002;
constexpr uint32_t kACtxPol = 0x100B, kASlpc = 0x3003, kAGucRc = 0x3004, kAHuc = 0x4000, kACtb = 0x4509;
constexpr uint32_t kARegister = 0x4502, kADereg = 0x4503, kADeregDone = 0x4600, kAUtil = 0x550A;
constexpr uint32_t kCatError = 0x6000;
constexpr uint32_t Evt(uint32_t a) { return 1u << 28 | a; }
constexpr uint32_t Ok(uint32_t d) { return 0xF0000000u | d; }
constexpr uint32_t kCtxId = 5;
// The ADS (uc/intel_guc_ads.c; guc.c ads_build): byte offsets from its base.
constexpr uint32_t kPol = 4572, kSysinfo = kPol + 96, kUsage = kSysinfo + 640, kRegset = kUsage + 16384;
constexpr uint32_t kH2gDw = 1024, kG2hDw = 4096, kSlpcBytes = 8192;
// Blits: buffer B through the PPGTT at kVa; run 5's legend.
constexpr uint64_t kVa = 0x10000000;
constexpr uint32_t kBlock = 160, kGap = 32, kSquare = 3 * kBlock + 4 * kGap, kOx = 100, kOy = 100, kMove = 80;
constexpr uint32_t kColour[9] = {0x00FF0000u, 0x0000FF00u, 0x000000FFu, 0x00FFFFFFu, 0x00FFFF00u,
                                 0x0000FFFFu, 0x00FF00FFu, 0x00FF8000u, 0x00808080u};
constexpr uint32_t kBreadcrumb = 0x00D4A3C0u;
// Bounds: READY 20 s (run 4), MMIO reply 1 s, identity 1 ms, G2H 1 s, a
// batch 1 s, forcewake and resets 100 ms; the photo hold.
constexpr uint64_t kReadyMs = 20000, kReplyMs = 1000, kG2hMs = 1000, kBatchMs = 1000, kPollMs = 100;
// SLPC: RUNNING (3) comes after the reset's reply; Linux waits up to 5 ms
// for it (uc/intel_guc_slpc.c slpc_reset, SLPC_RESET_TIMEOUT_MS).
constexpr uint64_t kSlpcMs = 5;
constexpr uint32_t kSlpcRunning = 3;
constexpr uint64_t kHoldS = 10;
constexpr uint64_t kMinGgtt = 2048;  // GuC objects above the WOPCM and the plane's entries (R-FB3)

// One engine of this GT in intel_engine_id order: GuC class, instance, MMIO base.
struct Eng {
  uint8_t gclass, inst;
  uint32_t base;
};
constexpr Eng kEngs[5] = {{0, 0, 0x002000}, {3, 0, 0x022000}, {1, 0, 0x1C0000}, {1, 2, 0x1D0000}, {2, 0, 0x1C8000}};

// Written by the handler, read by the main loop.
uint32_t gGucIrqs, gGucId, gBcsIrqs, gBcsId;

struct Win {
  gfxguc::Layout l;
  gfxguc::Css css;
  uint64_t g, pages, dsm;       // first GGTT entry, T, first physical page
  uint64_t ap;                  // aperture address of entry g
  bool ram;                     // RAM with test mappings (no reserved region covers the stolen memory)
  uint32_t ads_bytes, golden, cap, priv;
  uint32_t present[5];
  uint32_t h2g_tail, g2h_head, fence;
  uint32_t old_swreq, old_rpctl;
  bool freq_raised, fw_held;
  bool ready, ct, slpc, ctx_on, breadcrumb, cat, off, rp0_set;
  uint32_t g2h_events, cleared;
  uint32_t ct_retries;  // CtEnable's SELF_CFG retries, for the summary
  uint32_t *ads, *h2g, *lrc, *ring, *ppgtt;  // WB staging
};
Win gW;
#if defined(KRAKEN_BOARD_GFX_RCS)
void RcsGrow(uint64_t b_pages);  // gfx_rcs_x64.inc (GB-6)
#endif
#if defined(KRAKEN_BOARD_GFX_WIN)
void WinGrow(uint64_t b_pages);  // gfx_win_x64.inc (GB-7c)
#endif

uint32_t Ggtt(uint64_t page_off) { return static_cast<uint32_t>((gW.g + page_off) << 12); }
uint64_t Phys(uint64_t page_off) { return gW.dsm + (page_off << 12); }
uint32_t Uc32(uint64_t page_off, uint32_t byte) { return GfxMmioRead32(gW.ap + (page_off << 12) + byte); }
void UcW32(uint64_t page_off, uint32_t byte, uint32_t v) { GfxMmioWrite32(gW.ap + (page_off << 12) + byte, v); }
// Where the CPU writes a WC-part page: through the aperture (WC); with the
// window in RAM (QEMU) the page itself, as BuildBuffer fills B (each
// aperture store is one message to the device model, too slow for the
// blob and the ADS).
uint64_t Dst(uint64_t page_off) { return gW.ram ? Phys(page_off) : gW.ap + (page_off << 12); }
#if defined(KRAKEN_GB_FORCE_DSM) && KRAKEN_GB_FORCE_DSM
// GB_FORCE_DSM=1 (QEMU rows only): the window's stolen pages are RAM there
// (kept out of the frames, frame_alloc_x64.cc), and each aperture store is
// one message to the device model, too slow for the window's megabytes. So,
// as the flip test fills B through its pages and only the first page through
// the aperture (gfx_flip_x64.cc, BuildBuffer), the CPU's bulk writes into the
// window go to its pages when they are identity-mapped write-back (said at
// the carve), and the window's coverage page (its first WC page: the blob's
// first page, which the GuC reads back when it verifies the blob) is written
// through the aperture as well. Reads (Uc32) still go through the aperture.
bool gFdsmPhys;
uint64_t FdsmCoverPage() { return gW.l.uc_pages << 12; }
void WinWcCopy(uint64_t dst, uint64_t src, uint64_t qwords) {
  if (!gFdsmPhys || dst < gW.ap || dst - gW.ap >= (gW.pages << 12)) return GfxWcCopySfence(dst, src, qwords);
  uint64_t off = dst - gW.ap, end = off + qwords * 8, c = FdsmCoverPage();
  GfxWcCopySfence(gW.dsm + off, src, qwords);
  uint64_t lo = off > c ? off : c, hi = end < c + 4096 ? end : c + 4096;
  if (lo < hi) GfxWcCopySfence(gW.ap + lo, src + (lo - off), (hi - lo) / 8);
}
void WinWcFill(uint64_t dst, uint64_t v, uint64_t qwords) {
  if (!gFdsmPhys || dst < gW.ap || dst - gW.ap >= (gW.pages << 12)) return GfxWcFillSfence(dst, v, qwords);
  uint64_t off = dst - gW.ap, end = off + qwords * 8, c = FdsmCoverPage();
  GfxWcFillSfence(gW.dsm + off, v, qwords);
  uint64_t lo = off > c ? off : c, hi = end < c + 4096 ? end : c + 4096;
  if (lo < hi) GfxWcFillSfence(gW.ap + lo, v, (hi - lo) / 8);
}
#define WIN_WC_COPY WinWcCopy
#define WIN_WC_FILL WinWcFill
#else
#define WIN_WC_COPY GfxWcCopySfence
#define WIN_WC_FILL GfxWcFillSfence
#endif
// Staging pages [first, first + n) of an object copied to window pages at page_off.
void Put(uint64_t page_off, const uint32_t* src, uint64_t first, uint64_t n) {
  WIN_WC_COPY(Dst(page_off + first), reinterpret_cast<uint64_t>(src) + (first << 12), n * 512);
}
// Window pages [page_off, page_off + n) zeroed (RAM: the CPU fills and
// flushes the pages, as BuildBuffer does: each aperture store is one
// message to the device model, too slow for megabytes).
void Zero(uint64_t page_off, uint64_t n) {
  if (gW.ram) {
    for (uint64_t i = 0; i < n; ++i) GfxFillFlushPage(Phys(page_off + i), 0);
  } else {
    WIN_WC_FILL(gW.ap + (page_off << 12), 0, n * 512);
  }
}
uint32_t* Staging(uint64_t pages) {
  uint64_t p = AllocatePages(pages);
  auto* w = reinterpret_cast<uint32_t*>(p);
  for (uint64_t i = 0; i < pages * 1024; ++i) w[i] = 0;
  return w;
}

uint64_t Ticks(uint64_t ms) { return gTicksPerSecond * ms / 1000; }

// A bounded wait: by the TSC when its rate is known (the board); else
// (QEMU's TCG can report rate 0) by a count of polls, each an MMIO read, as
// the board kit's guc.c bounds its waits: 10000 a millisecond, generous for
// a device model that answers late under load (still finite).
struct Bound {
  uint64_t t0, limit, n = 0, polls;
  explicit Bound(uint64_t ms) : t0(rdtsc()), limit(Ticks(ms)), polls(ms * 10000) {}
  bool Over() { return gTicksPerSecond != 0 ? rdtsc() - t0 > limit : ++n > polls; }
};

// The identity handshake for one GT_INTR_DW0 bit (gt/intel_gt_irq.c): select, wait
// for the valid bit (1 ms cap), clear it, clear the bit.
uint32_t Identity(uint32_t bit) {
  W(kSelector0, bit);
  Bound b(1);
  uint32_t id = R(kIdentity0);
  while ((id & kIdValid) == 0 && !b.Over()) id = R(kIdentity0);
  if (id & kIdValid) W(kIdentity0, kIdValid);
  W(kGtDw0, bit);
  return id;
}

#if defined(KRAKEN_GB7_URUN)
// GB7_URUN=1: one pipe underrun counted a frame, in gUnderruns while
// gUrunArmed, else in gUnderrunsOut (gfx_flip_x64.cc); true when the
// interrupt had one.
bool UrunTake(uint32_t iir) {
  if ((iir & kVblank) && OrdLoad32(&gUnderrunMasked) != 0) {
    W(kPipeImr, R(kPipeImr) & ~kUnderrun);
    OrdStore32(&gUnderrunMasked, 0);
  }
  if ((iir & kUnderrun) == 0) return false;
  uint32_t* n = OrdLoad32(&gUrunArmed) != 0 ? &gUnderruns : &gUnderrunsOut;
  OrdStore32(n, OrdLoad32(n) + 1);
  W(kPipeImr, R(kPipeImr) | kUnderrun);
  OrdStore32(&gUnderrunMasked, 1);
  return true;
}
#endif

KRAKEN_SCC_ABI void GucHandler(uint64_t, uint64_t) {
  OrdStore32(&gEntries, OrdLoad32(&gEntries) + 1);
  W(kMasterIntr, 0);
  uint32_t iir = R(kPipeIir);
  if (iir == 0xFFFFFFFFu) {  // master stays off; the main loop checks the vendor id
    OrdStore32(&gGone, 1);
    return;
  }
  W(kPipeIir, iir);
  bool any = (iir & (kVblank | kFlipDone)) != 0;
  if (iir & kVblank) OrdStore32(&gVblanks, OrdLoad32(&gVblanks) + 1);
  if (iir & kFlipDone) OrdStore32(&gFlipDone, OrdLoad32(&gFlipDone) + 1);
#if defined(KRAKEN_GB7_URUN)
  if (UrunTake(iir)) any = true;
#endif
  uint32_t dw0 = R(kGtDw0);
  if (dw0 & kDw0Guc) {
    OrdStore32(&gGucId, Identity(kDw0Guc));
    OrdStore32(&gGucIrqs, OrdLoad32(&gGucIrqs) + 1);
    any = true;
  }
  if (dw0 & kDw0Bcs) {
    OrdStore32(&gBcsId, OrdLoad32(&gBcsId) | (Identity(kDw0Bcs) & 0xFFFF));
    OrdStore32(&gBcsIrqs, OrdLoad32(&gBcsIrqs) + 1);
    any = true;
  }
  if (!any) OrdStore32(&gSpurious, OrdLoad32(&gSpurious) + 1);
  W(kMasterIntr, kEnable);
}

void SayHash(const char* s, const uint8_t d[32]) {
  char h[65];
  for (int i = 0; i < 32; ++i) {
    h[2 * i] = "0123456789abcdef"[d[i] >> 4];
    h[2 * i + 1] = "0123456789abcdef"[d[i] & 15];
  }
  h[64] = 0;
  Say(s);
  Say(h);
  Say("\n");
}

[[noreturn]] void GucEnd(const char* why) {
  Say("gb5: ");
  Say(why);
  Say("\nfinal page: stays up; nothing else runs; power off\n");
  halt_forever();
}

// P: the blob, read only (no GT write before it passes).
bool BlobOk() {
  uint8_t pin[32], d[32];
  for (int i = 0; i < 32; ++i) pin[i] = kPinBuild[i];
  if (KRAKEN_GB5_TEST == 3) pin[0] ^= 1;  // mutant: the image must refuse the blob
  uint64_t linked = static_cast<uint64_t>(kGucBlobEnd - kGucBlob);
  SayHex("gb5: blob bytes ", kBlobBytes, "");
  SayHex(", linked ", linked);
  SayHash("gb5: blob pin    ", pin);
  if (linked != gfxguc::Ceil8(kBlobBytes)) {
    Say("gb5: blob refused: the linked size is not the pinned size padded to 8\n");
    return false;
  }
  gfxsha::Digest(kGucBlob, kBlobBytes, d);
  SayHash("gb5: blob sha256 ", d);
  bool same = true;
  for (int i = 0; i < 32; ++i) same = same && d[i] == pin[i];
  if (!same) {
    Say("gb5: blob refused: hash\n");
    return false;
  }
  for (uint64_t i = kBlobBytes; i < linked; ++i) {
    if (kGucBlob[i] != 0) {
      Say("gb5: blob refused: the pad past the pinned size is not zero\n");
      return false;
    }
  }
  int c = gfxguc::CssParse(kGucBlob, kBlobBytes, &gW.css);
  if (c != 0) {
    SayHex("gb5: blob refused: CSS sizes, code ", c);
    return false;
  }
  uint32_t sw = gW.css.sw_version;
  SayHex("gb5: CSS sw_version ", sw >> 16 & 0xFF, "");
  SayHex(".", sw >> 8 & 0xFF, "");
  SayHex(".", sw & 0xFF, "");
  SayHex(", vf_version ", gW.css.vf_version, "");
  SayHex(", uCode bytes ", gW.css.ucode_bytes, "");
  SayHex(", RSA bytes ", gW.css.rsa_bytes, "");
  SayHex(", private data bytes ", gW.css.private_bytes);
  if ((gfxguc::kCssBytes + gW.css.ucode_bytes) % 64 != 0) {
    Say("gb5: blob refused: header and uCode not a multiple of 64 bytes (the DMA copies 64-byte units)\n");
    return false;
  }
  return true;
}

// P: stolen-reserved and RMRR containment (raw physical bytes). In QEMU no
// reserved region covers the stolen memory: both print and pass (the
// window is RAM with test mappings, as GB-2's buffer).
bool RegionsOk(bool board) {
  uint64_t rsv = R(kStolenReservedLo) | uint64_t{R(kStolenReservedHi)} << 32;
  uint64_t dsm_bytes = gFlip.dsm_pages << 12;
  SayHex("gb5: stolen reserved ", rsv, "");
  SayHex(" (base ", gfxguc::RsvBase(rsv), "");
  SayHex(", bytes ", gfxguc::RsvBytes(rsv), ")\n");
  if (!board) {
    Say("gb5: stolen memory not in a reserved region (QEMU): the reserved-range and RMRR checks do not apply\n");
    return true;
  }
  switch (gfxguc::RsvOk(rsv, gFlip.dsm, dsm_bytes, kWopcmSize)) {
    case 0: return true;
    case 1: Say("gb5: stolen reserved not enabled: the WOPCM cannot be placed: the run stops\n"); return false;
    case 2: Say("gb5: reserved range outside the stolen memory: the run stops\n"); return false;
    default: Say("gb5: reserved range smaller than the WOPCM: the run stops\n"); return false;
  }
}

// [lo, hi) inside one RMRR whose device scope names 00:02.0 (board only).
bool Contained(const char* what, uint64_t lo, uint64_t hi) {
  uint64_t base = 0, limit = 0;
  bool in = DmarReservedContains(kGpu, lo, hi, &base, &limit);
  Say("gb5: ");
  Say(what);
  SayHex(" run ", lo, "");
  SayHex("-", hi, "");
  SayHex(in ? ": inside reserved region " : ": not inside a reserved region of 00:02.0: the run stops (", base, "");
  SayHex(in ? "-" : "", limit, in ? ", scope 00:02.0 yes\n" : ")\n");
  return in;
}

// W: the one carve (after BuildBuffer). False, after saying why, before any
// GT write.
bool Carve(bool board) {
  uint64_t b_pages = gFlip.b_pages;
  gW.l = gfxguc::MakeLayout(kBlobBytes, gW.css.private_bytes, b_pages);
#if defined(KRAKEN_BOARD_GFX_RCS)
  RcsGrow(b_pages);
#endif
#if defined(KRAKEN_BOARD_GFX_WIN)
  WinGrow(b_pages);
#endif
  uint64_t t = gW.l.total + (KRAKEN_GB5_TEST == 4 ? kAperturePages : 0);  // mutant: more than the aperture
  gW.pages = t;
  SayHex("gb5: window pages T ", t, "");
  SayHex(" (UC ", gW.l.uc_pages, "");
  SayHex(", WC ", gW.l.wc_pages, "");
  SayHex(", ADS ", gfxguc::AdsPages(gW.css.private_bytes), ")\n");
  uint64_t g = FreeGgttRun(t, gFlip.b_index & ~63ull);
  uint64_t first = gFlip.dsm_pages;
  if (g != 0 && (board || KRAKEN_GB_FORCE_DSM)) {
    // B's pages are in use now (gUsed holds the plane's, PrepareFree).
    for (uint64_t i = 0; i < b_pages; ++i) MarkUsed(((gFlip.b_dsm - gFlip.dsm) >> 12) + i);
    first = FreeDsmRun(t);
  }
  if (g == 0 || ((board || KRAKEN_GB_FORCE_DSM) && first == gFlip.dsm_pages)) {
    SayHex("gb5: no free stolen memory (GGTT entries) for pages ", t, ": the run stops\n");
    return false;
  }
  if (g < kMinGgtt) {
    SayHex("gb5: the window's first GGTT entry is below 2048: ", g, ": the run stops\n");
    return false;
  }
  gW.g = g;
  gW.ap = gFlip.aperture + (g << 12);
  // The window's entries are cleared at the end, not restored: they are
  // reusable entries (not the plane's, none into the stolen-reserved part)
  // that nothing reads once the display's other readers and the engines are
  // off (PrepareFree), and power off follows the run. Their count is
  // printed so the board shows what was dropped.
  uint64_t before = 0;
  for (uint64_t i = 0; i < t; ++i) before += PteAt(g + i) & 1;
  SayHex("gb5: window entries present before the carve ", before, "");
  SayHex(" of ", t);
  if (board || KRAKEN_GB_FORCE_DSM) {
    gW.dsm = gFlip.dsm + (first << 12);
    uint64_t rsv = R(kStolenReservedLo) | uint64_t{R(kStolenReservedHi)} << 32;
    if (board && gfxguc::Overlaps(gW.dsm, gW.dsm + (t << 12), gfxguc::RsvBase(rsv),
                                  gfxguc::RsvBase(rsv) + gfxguc::RsvBytes(rsv))) {
      Say("gb5: the window overlaps the stolen reserved range: the run stops\n");
      return false;
    }
    if (board) {
      if (!Contained("buffer B", gFlip.b_dsm, gFlip.b_dsm + (b_pages << 12))) return false;
      if (!Contained("window", gW.dsm, gW.dsm + (t << 12))) return false;
    } else {
      for (uint64_t i = 0; i < t; ++i) DmarTestMapPage(kGpu, Phys(i));
      Say("gb5: GB_FORCE_DSM: the stolen-memory path with test mappings (QEMU only)\n");
#if defined(KRAKEN_GB_FORCE_DSM) && KRAKEN_GB_FORCE_DSM
      gFdsmPhys = IdentityMappedWriteBack(gW.dsm, gW.dsm + (t << 12));
      SayHex(gFdsmPhys ? "gb5: GB_FORCE_DSM: bulk writes to the window's pages, page " : "gb5: GB_FORCE_DSM: the window's pages are not identity-mapped write-back: every write through the aperture; page ",
             gW.l.uc_pages, gFdsmPhys ? " through the aperture too\n" : " (coverage page)\n");
#endif
    }
  } else {
    gW.dsm = AllocatePages(t);
    gW.ram = true;
    for (uint64_t i = 0; i < t; ++i) DmarTestMapPage(kGpu, Phys(i));
    Say("gb5: stolen memory not in a reserved region: the window is RAM with test mappings\n");
  }
  for (uint64_t i = 0; i < t; ++i) SetPte(g + i, Phys(i) | 1);
  FlushGgtt();
  MapDeviceRegisters(gW.ap, gW.ap + (gW.l.uc_pages << 12));
  MapWriteCombining(gW.ap + (gW.l.uc_pages << 12), gW.l.wc_pages << 12);
  SayHex("gb5: window at GGTT entry ", g, "");
  SayHex(", memory ", gW.dsm, "");
  SayHex(", blob at GGTT ", Ggtt(gW.l.blob), "");
  SayHex(", ADS at GGTT ", Ggtt(gW.l.ads));
  return true;
}

// Teardown helper: every window entry cleared (from every exit after Carve).
void ClearWindow() {
  for (uint64_t i = 0; i < gW.pages; ++i) SetPte(gW.g + i, 0);
  FlushGgtt();
  uint64_t present = 0;
  for (uint64_t i = 0; i < gW.pages; ++i) present += PteAt(gW.g + i) & 1;
  gW.cleared = static_cast<uint32_t>(gW.pages - present);
  SayHex("gb5: window GGTT entries cleared ", gW.cleared, "");
  SayHex(" of ", gW.pages);
}

bool Poll(uint32_t reg, uint32_t mask, uint32_t want, uint64_t ms) {
  Bound b(ms);
  while ((R(reg) & mask) != want) {
    if (b.Over()) return false;
  }
  return true;
}

uint32_t FreqMhz() { return ((R(kRpStat1) >> 11 & 0x1FF) * 50 + 1) / 3; }

// L: forcewake and the copy engine (bcs.c engine_init, bcs_guc_setup).
bool Engine() {
  W(kFwGt, 0x00010001u);
  gW.fw_held = true;
  if (!Poll(kFwAckGt, 1, 1, kPollMs)) {
    Say("gb5: forcewake: no ack\n");
    return false;
  }
  W(kGdrst, 1u << 2);
  if (!Poll(kGdrst, 1u << 2, 0, kPollMs)) {
    Say("gb5: copy engine reset: not done\n");
    return false;
  }
  W(kBcsHwstam, 0xFFFFFFFFu);
  W(kBcsGfxMode, 0x00080008u);  // masked: legacy mode off
  W(kBcsMiMode, 0x01000000u);   // masked: stop rings off
  for (uint32_t i = 0; i < 1024; ++i) UcW32(gW.l.hwsp, 4 * i, 0);
  W(kBcsHwsPga, Ggtt(gW.l.hwsp));
  W(kBcsCsbPtr, 0xFFFF0B0Bu);
  // Under GuC submission only MI_USER_INTERRUPT (gt/intel_gt_irq.c:263-304).
  W(kRcsBcsEn, kEvUser << 16 | kEvUser);
  W(kBcsMask, ~(kEvUser << 16));
  W(kBcsImr, ~kEvUser);
  SayHex("gb5: copy engine: GFX_MODE ", R(kBcsGfxMode), "");
  SayHex(", EXECLIST_STATUS ", R(kBcsElStatus), "");
  SayHex(", MI_MODE ", R(kBcsMiMode));
  return true;
}

// RP0 for the load (uc/intel_uc.c:476-480; guc.c freq_raise), put back after it.
void FreqRaise() {
  uint32_t cap = R(kRpStateCap), rp0 = (cap & 0xFF) * 3;
  gW.old_swreq = R(kRpnSwReq);
  gW.old_rpctl = R(kRpControl);
  SayHex("gb5: RP_STATE_CAP ", cap, "");
  SayHex(", actual MHz ", FreqMhz());
  if (rp0 == 0) return;
  W(kRpControl, 2u << 9);
  W(kRpnSwReq, rp0 << 23);
  W(kRpControl, 0);
  gW.freq_raised = true;
}
void FreqRestore() {
  if (!gW.freq_raised) return;
  W(kRpControl, 2u << 9);
  W(kRpnSwReq, gW.old_swreq);
  W(kRpControl, gW.old_rpctl);
  gW.freq_raised = false;
}

// The ADS in staging (guc.c ads_build), addresses in the GGTT.
uint32_t RegSet(uint32_t at, uint32_t base) {
  uint32_t r[47], n = 0;
  r[n++] = base + 0x29C;
  r[n++] = base + 0x80;
  r[n++] = base + 0xA8;
  for (uint32_t i = 0; i < 12; ++i) r[n++] = base + 0x4D0 + 4 * i;
  for (uint32_t i = 0; i < 32; ++i) r[n++] = 0xB020 + 4 * i;
  for (uint32_t i = 1; i < n; ++i) {
    for (uint32_t j = i; j > 0 && r[j - 1] > r[j]; --j) {
      uint32_t t = r[j];
      r[j] = r[j - 1];
      r[j - 1] = t;
    }
  }
  for (uint32_t i = 0; i < n; ++i) {
    gW.ads[(at + 16 * i) / 4] = r[i];
    gW.ads[(at + 16 * i + 8) / 4] = r[i] == base + 0x29C ? 1 : 0;  // GUC_REGSET_MASKED
  }
  return n;
}
uint32_t Logical(uint32_t i) { return i == 3 ? gW.present[2] : 0; }
void AdsByte(uint32_t at, uint8_t v) { reinterpret_cast<uint8_t*>(gW.ads)[at] = v; }
void AdsWord(uint32_t at, uint32_t v) { gW.ads[at / 4] = v; }

void BuildAds() {
  uint32_t a0 = Ggtt(gW.l.ads);
  uint32_t fuse = ~R(kMediaFuse), vdbox = fuse & 5, vebox = fuse >> 16 & 1, mask[4] = {1, vdbox, vebox, 1};
  gW.present[0] = gW.present[1] = 1;
  gW.present[2] = vdbox & 1;
  gW.present[3] = vdbox >> 2 & 1;
  gW.present[4] = vebox & 1;
  uint32_t nreg = 0, gsize = 0;
  for (uint32_t i = 0; i < 5; ++i) nreg += gW.present[i] ? 47 : 0;
  gW.golden = (kRegset + 16 * nreg + 4095) & ~4095u;
  for (uint32_t k = 0; k < 4; ++k) gsize += mask[k] ? (k == 0 ? 14u : 2u) * 4096 : 0;
  uint32_t waklv = gW.golden + gsize;
  gW.cap = waklv + 4096;
  gW.priv = gW.cap + 4096;
  gW.ads_bytes = gW.priv + ((gW.css.private_bytes + 4095) & ~4095u);
  AdsWord(kPol + 64, 500000);
  AdsWord(kPol + 72, 15);
  AdsWord(kPol + 76, 0);
  AdsWord(kPol + 68, 1);
  for (uint32_t i = 0; i < 512; ++i) AdsByte(kSysinfo + i, 32);
  for (uint32_t i = 0; i < 5; ++i) {
    if (gW.present[i]) AdsByte(kSysinfo + kEngs[i].gclass * 32u + Logical(i), kEngs[i].inst);
  }
  for (uint32_t k = 0; k < 4; ++k) AdsWord(kSysinfo + 512 + 4 * k, mask[k]);
  AdsWord(kSysinfo + 576, 1);
  AdsWord(kSysinfo + 580, vdbox);
  AdsWord(kSysinfo + 584, (R(kDistDbs) >> 16 & 0xFF) + 1);
  for (uint32_t k = 0, a = gW.golden; k < 4; ++k) {
    uint32_t size = (k == 0 ? 14u : 2u) * 4096;
    if (!mask[k]) continue;
    AdsWord(4180 + 4 * k, size - (4096 + 80 * 4));
    AdsWord(4116 + 4 * k, a0 + a);
    a += size;
  }
  for (uint32_t i = 0; i < 2; ++i) {
    for (uint32_t k = 0; k < 16; ++k) {
      AdsWord(4252 + 4 * (16 * i + k), a0 + gW.cap);
      AdsWord(4380 + 4 * (16 * i + k), a0 + gW.cap);
    }
    AdsWord(4508 + 4 * i, a0 + gW.cap);
  }
  AdsWord(4100, a0 + kPol);
  AdsWord(4104, a0 + kSysinfo);
  for (uint32_t i = 0, a = kRegset; i < 5; ++i) {
    if (!gW.present[i]) continue;
    uint32_t n = RegSet(a, kEngs[i].base);
    AdsWord((kEngs[i].gclass * 32u + kEngs[i].inst) * 8, a0 + a);
    AdsWord((kEngs[i].gclass * 32u + kEngs[i].inst) * 8 + 4, n);
    a += 16 * n;
  }
  AdsWord(4244, a0 + gW.priv);
  Zero(gW.l.ads, gfxguc::AdsPages(gW.css.private_bytes));
  Put(gW.l.ads, gW.ads, 0, gW.golden >> 12);
  SayHex("gb5: ADS bytes ", gW.ads_bytes, "");
  SayHex(", registers ", nreg, "");
  SayHex(", golden ", gW.golden, "");
  SayHex(", private ", gW.priv, "");
  SayHex(", engines vcs ", vdbox, "");
  SayHex(" vecs ", vebox);
}

// guc_load_done (uc/intel_guc_fw.c:106-150): 1 READY, -1 a failure code, 0 loading.
int LoadDone(uint32_t st) {
  uint32_t uk = st >> 8 & 0xFF, br = st >> 1 & 0x7F;
  if (uk == 0xF0) return 1;
  switch (uk) {
    case 0x02: case 0x03: case 0x04: case 0x07: case 0x60:
    case 0x70: case 0x71: case 0x73: case 0x74: case 0x75: return -1;
  }
  switch (br) {
    case 0x13: case 0x50: case 0x73: case 0x74: case 0x75:
    case 0x77: case 0x79: case 0x7A: case 0x7E: case 0x2B: return -1;
  }
  return 0;
}

// L: GuC reset, WOPCM, ADS, parameters, RSA, DMA, READY (guc.c boot).
bool Load() {
  FreqRaise();
  W(kGdrst, 1u << 3);
  if (!Poll(kGdrst, 1u << 3, 0, kPollMs) || R(kGucStatus) != 1) {
    SayHex("gb5: GuC reset: not done, status ", R(kGucStatus));
    return false;
  }
  W(kGucWopcmSize, kWopcmSize);
  W(kGucWopcmOffset, kWopcmOff);
  if (R(kGucWopcmSize) != (kWopcmSize | 1) || R(kGucWopcmOffset) != (kWopcmOff | 1)) {
    SayHex("gb5: WOPCM not locked as written: size ", R(kGucWopcmSize), "");
    SayHex(", offset ", R(kGucWopcmOffset));
    return false;
  }
  // The blob into the window (WC), whole words; the pad lands inside the carve.
  GfxWcCopySfence(Dst(gW.l.blob), reinterpret_cast<uint64_t>(kGucBlob), gfxguc::Ceil8(kBlobBytes) / 8);
  BuildAds();
  uint32_t sw = gW.css.sw_version & 0xFFFFFF, p[6];
  p[0] = 0;
  p[1] = 1u << 18 | 1u << 14 | (sw >= (70u << 16 | 7u << 8) ? 1u << 22 : 0);
  p[2] = 1u << 2;
  p[3] = 1u << 6;
  p[4] = (Ggtt(gW.l.ads) >> 12) << 1;
  p[5] = (Cfg(kCfgId) & 0xFFFF0000u) | (Cfg(kCfgClass) & 0xFF);
  W(kSoftScratch, 0);
  for (uint32_t i = 0; i < 14; ++i) W(kSoftScratch + 4 * (1 + i), i < 6 ? p[i] : 0);
  SayHex("gb5: parameters wa ", p[1], "");
  SayHex(" feature ", p[2], "");
  SayHex(" debug ", p[3], "");
  SayHex(" ads ", p[4], "");
  SayHex(" devid ", p[5]);
  W(kShim, 1u << 0 | 1u << 1 | 1u << 2 | 1u << 9 | 1u << 10 | 1u << 15);
  W(kGtPmConfig, 1);
  const uint8_t* rsa = kGucBlob + gfxguc::kCssBytes + gW.css.ucode_bytes;
  for (uint32_t i = 0; i < 64; ++i) W(kRsaScratch + 4 * i, i < gW.css.key_dw ? gfxguc::Le32(rsa + 4 * i) : 0);
  W(kDmaAddr0Lo, Ggtt(gW.l.blob));
  W(kDmaAddr0Hi, 0);
  W(kDmaAddr1Lo, 0x2000);
  W(kDmaAddr1Hi, 7u << 16);  // WOPCM space
  W(kDmaSize, static_cast<uint32_t>(gfxguc::kCssBytes + gW.css.ucode_bytes));
  W(kDmaCtrl, 0x00110011u);  // masked: UOS_MOVE | START
  bool dma = Poll(kDmaCtrl, 1, 0, kPollMs);
  W(kDmaCtrl, 0x00100000u);
  if (!dma) Say("gb5: firmware DMA: START did not clear\n");
  uint64_t t0 = rdtsc();
  uint32_t last = ~0u, st = 0, shown = 0;
  int done = 0;
  Bound b(kReadyMs);
  while (done == 0 && !b.Over()) {
    st = R(kGucStatus);
    if (st != last && shown < 32) {
      SayHex("gb5: GUC_STATUS +ms ", Ms(rdtsc() - t0), "");
      SayHex(" ", st);
      ++shown;
    }
    last = st;
    done = LoadDone(st);
    if (st == 0xFFFFFFFFu && Gone("GuC load")) break;
  }
  FreqRestore();
  if (done != 1) {
    SayHex(done == 0 ? "gb5: GuC load timeout, status " : "gb5: GuC load failed, status ", st, "");
    SayHex(", header ", R(kGucHeaderInfo), "");
    SayHex(", EIP ", R(kSoftScratch + 4 * 13));
    return false;
  }
  SayHex("gb5: GuC READY after ms ", Ms(rdtsc() - t0), "");
  SayHex(", status ", st);
  gW.ready = true;
  return true;
}

// MMIO messages (uc/intel_guc.c:474-576): the reply, or 0 after 1 s.
uint32_t Mmio(uint32_t d0, uint32_t d1, uint32_t d2, uint32_t d3) {
  W(kMmioScratch, d0);
  W(kMmioScratch + 4, d1);
  W(kMmioScratch + 8, d2);
  W(kMmioScratch + 12, d3);
  W(kHostIntr, 1);
  Bound b(kReplyMs);
  while (!b.Over()) {
    uint32_t v = R(kMmioScratch);
    if ((v & 0x80000000u) && (v >> 28 & 7) != 3) return v;  // from the GuC, not BUSY
  }
  return 0;
}

// CT (uc/intel_guc_ct.c:291-343): registered by six SELF_CFG keys, enabled
// by CONTROL_CTB; then the GuC-to-host interrupt.
bool CtEnable() {
  for (uint32_t i = 0; i < 1024; ++i) UcW32(gW.l.ct_desc, 4 * i, 0);
  for (uint32_t i = 0; i < kG2hDw; ++i) UcW32(gW.l.g2h, 4 * i, 0);
  Put(gW.l.h2g, gW.h2g, 0, 1);
  gW.h2g_tail = gW.g2h_head = 0;
  uint32_t ct = Ggtt(gW.l.ct_desc);
  // The first key (the G2H buffer) is sent again, once, when its reply times
  // out (Mmio's 0): under QEMU a GuC model that is late around READY has lost
  // that first message, and CT was then never registered. SELF_CFG of a key
  // sets it to the value given, so a second send of the same key is harmless
  // if the first one did arrive. A late first reply that lands after the
  // second send's scratch write is taken as the second's reply: right only
  // because it is the same key with the same value (do not copy this to a
  // message that is not idempotent). Every later key keeps the single send.
  // GB5_CT_DROP=1 (test) drops the first reply, the GuC having taken the key;
  // GB5_CT_DROP=2 (test) leaves out the first send, the GuC never seeing it.
  // The line names the first reply (0: timed out), so that a failure tells a
  // lost message from an error reply, which is not retried.
  uint32_t r = 0, retries = 0;
#if KRAKEN_GB5_CT_DROP != 2
  r = Mmio(kASelfCfg, 0x0905u << 16 | 2, Ggtt(gW.l.g2h), 0);
#endif
#if KRAKEN_GB5_CT_DROP != 0
  r = 0;
#endif
  uint32_t first = r;
  if (r == 0) {
    ++retries;
    r = Mmio(kASelfCfg, 0x0905u << 16 | 2, Ggtt(gW.l.g2h), 0);
  }
  SayHex("gb5: CT: SELF_CFG retry ", retries, "");
  gW.ct_retries = retries;
  SayHex(", first reply ", first);
  bool ok = r == Ok(1);
  ok = Mmio(kASelfCfg, 0x0906u << 16 | 2, ct + 0x800, 0) == Ok(1) && ok;
  ok = Mmio(kASelfCfg, 0x0907u << 16 | 1, kG2hDw * 4, 0) == Ok(1) && ok;
  ok = Mmio(kASelfCfg, 0x0902u << 16 | 2, Ggtt(gW.l.h2g), 0) == Ok(1) && ok;
  ok = Mmio(kASelfCfg, 0x0903u << 16 | 2, ct, 0) == Ok(1) && ok;
  ok = Mmio(kASelfCfg, 0x0904u << 16 | 1, kH2gDw * 4, 0) == Ok(1) && ok;
  uint32_t en = Mmio(kACtb, 1, 0, 0);
  SayHex("gb5: CT: SELF_CFG all success ", ok ? 1 : 0, "");
  SayHex(", CONTROL_CTB reply ", en);
  if (!ok || en != Ok(0)) return false;
  W(kGtDw0, kDw0Guc);  // stale
  W(kGucIntrEn, (1u << 15) << 16);
  W(kGucIntrMask, ~((1u << 15) << 16));
  gW.ct = true;
  return true;
}

// One H2G message: the dwords into the staging mirror, the touched words to
// the WC ring (SFENCE inside), then the UC tail and the doorbell.
void H2g(uint32_t f, const uint32_t* hxg, uint32_t n) {
  uint32_t start = gW.h2g_tail;
  gW.h2g[gW.h2g_tail] = f << 16 | n;
  gW.h2g_tail = (gW.h2g_tail + 1) % kH2gDw;
  for (uint32_t i = 0; i < n; ++i) {
    gW.h2g[gW.h2g_tail] = hxg[i];
    gW.h2g_tail = (gW.h2g_tail + 1) % kH2gDw;
  }
  if (gW.h2g_tail > start) {
    uint32_t lo = start & ~1u, hi = (gW.h2g_tail + 1) & ~1u;
    GfxWcCopySfence(Dst(gW.l.h2g) + 4 * lo, reinterpret_cast<uint64_t>(gW.h2g + lo), (hi - lo) / 2);
  } else {
    Put(gW.l.h2g, gW.h2g, 0, 1);  // wrapped: the whole page
  }
  UcW32(gW.l.ct_desc, 4, gW.h2g_tail);
  W(kHostIntr, 1);
}

void CatReport(const uint32_t* m, uint32_t n) {
  SayHex("gb5: G2H NOTIFY_MEMORY_CAT_ERROR context ", m[2], n >= 4 ? "" : "\n");
  if (n >= 4) SayHex(" type ", m[3]);
  SayHex("gb5: fault RING_FAULT ", R(kRingFault), "");
  SayHex(" data ", R(kFaultData0), "");
  SayHex(" ", R(kFaultData1));
  gW.cat = true;
}

// One G2H message (header first) within 1 s: its dword count, or 0.
uint32_t G2h(uint32_t* m) {
  Bound b(kG2hMs);
  while (Uc32(gW.l.ct_desc, 0x800 + 4) == gW.g2h_head) {
    if (b.Over()) return 0;
  }
  uint32_t n = (Uc32(gW.l.g2h, 4 * gW.g2h_head) & 0xFF) + 1, i = 0;
  for (; i < n && i < 8; ++i) m[i] = Uc32(gW.l.g2h, 4 * ((gW.g2h_head + i) % kG2hDw));
  gW.g2h_head = (gW.g2h_head + n) % kG2hDw;
  UcW32(gW.l.ct_desc, 0x800, gW.g2h_head);
  ++gW.g2h_events;
  if (i >= 3 && (m[1] & 0xFFFF) == kCatError) CatReport(m, i);
  return n;
}

uint32_t Request(const uint32_t* hxg, uint32_t n) {
  uint32_t m[8];
  gW.fence = (gW.fence + 1) & 0xFFFF;
  H2g(gW.fence, hxg, n);
  if (G2h(m) != 2 || m[0] >> 16 != gW.fence) return 0;
  return m[1];
}
void Event2(uint32_t a, uint32_t d1) {
  uint32_t m[2] = {Evt(a), d1};
  H2g(0, m, 2);
}
void Event3(uint32_t a, uint32_t d1, uint32_t d2) {
  uint32_t m[3] = {Evt(a), d1, d2};
  H2g(0, m, 3);
}
bool G2hIs(uint32_t a, uint32_t d1, uint32_t d2, uint32_t n) {
  uint32_t m[8];
  for (int tries = 0; tries < 4; ++tries) {  // a CAT error may come first
    uint32_t got = G2h(m);
    if (got == 0) return false;
    if (got >= 3 && (m[1] & 0xFFFF) == kCatError) continue;
    return got == n && m[1] == (0x80000000u | 1u << 28 | a) && m[2] == d1 && (n < 4 || m[3] == d2);
  }
  return false;
}

// C: what Linux sends after CT enable (guc.c services), then SLPC min = max = RP0.
void Services() {
  // SLPC shared data (uc/intel_guc_slpc.c:392-415): UC, the GuC writes it.
  static const uint32_t kVal[6] = {1, 0, 0, 1, 0, 1};
  for (uint32_t i = 0; i < kSlpcBytes / 4; ++i) UcW32(gW.l.slpc, 4 * i, 0);
  UcW32(gW.l.slpc, 0, kSlpcBytes);
  UcW32(gW.l.slpc, 192, 0x3F);
  for (uint32_t i = 0; i < 6; ++i) UcW32(gW.l.slpc, 224 + 4 * i, kVal[i]);
  // Engine usage records: context index ~0 (uc/intel_guc_submission.c:1585-1601).
  for (uint32_t i = 0; i < 5; ++i) {
    if (!gW.present[i]) continue;
    uint32_t r = kUsage + (kEngs[i].gclass * 32u + Logical(i)) * 32u;
    AdsWord(r, 0xFFFFFFFFu);
    AdsWord(r + 4, 0);
    AdsWord(r + 12, 0);
  }
  Put(gW.l.ads, gW.ads, kUsage >> 12, ((kUsage + 16384 + 4095) >> 12) - (kUsage >> 12));
  uint32_t slpc = Ggtt(gW.l.slpc), a0 = Ggtt(gW.l.ads);
  uint32_t huc[2] = {kAHuc, 0x1000}, util[3] = {kAUtil, a0 + kUsage, 0};
  uint32_t reset[4] = {kASlpc, 0u << 8 | 2, slpc, 0}, rc[2] = {kAGucRc, 1};
  SayHex("gb5: AUTHENTICATE_HUC without a HuC: reply ", Request(huc, 2));
  SayHex("gb5: SET_ENG_UTIL_BUFF reply ", Request(util, 3));
  uint32_t r = Request(reset, 4);
  uint64_t t0 = rdtsc();
  uint32_t state = Uc32(gW.l.slpc, 4);
  uint32_t first = state;
  if (r == Ok(0)) {  // the global state (header dword 1) goes to RUNNING after the reply
    // The deadline is sampled before each read, as Linux's _wait_for does: a stall
    // (an SMI on the board, a late model under load) is always followed by one read.
    Bound b(kSlpcMs);
    for (bool over = false; state != kSlpcRunning && !over;) {
      over = b.Over();
      state = Uc32(gW.l.slpc, 4);
    }
  }
  uint64_t us = gTicksPerSecond != 0 ? (rdtsc() - t0) * 1000000 / gTicksPerSecond : 0;
  SayHex("gb5: SLPC reset reply ", r, "");
  SayHex(", global_state ", first, "");
  SayHex(state == kSlpcRunning ? ", RUNNING (3) after us " : ", not RUNNING after us ", us, "");
  SayHex(" (last state ", state, ")\n");
  gW.slpc = r == Ok(0) && state == kSlpcRunning;
  uint32_t rp0 = (R(kRpStateCap) & 0xFF) * 50;  // MHz
  if (rp0 != 0) {
    uint32_t mn[4] = {kASlpc, 6u << 8 | 2, 6, rp0}, mx[4] = {kASlpc, 6u << 8 | 2, 7, rp0};
    uint32_t a = Request(mx, 4), b = Request(mn, 4);
    gW.rp0_set = a == Ok(0) && b == Ok(0);
    SayHex("gb5: SLPC min = max = RP0 MHz ", rp0, "");
    SayHex(", replies ", a, "");
    SayHex(" ", b);
  }
  SayHex("gb5: SETUP_PC_GUCRC reply ", Request(rc, 2));
  uint32_t pol[2] = {Evt(kAPolicy), a0 + kPol};
  H2g(0, pol, 2);
}

// B: the PPGTT over buffer B (4 KiB pages at kVa), the context image and
// the ring, built in staging and copied to the window.
void BuildPpgtt() {
  uint64_t pml4 = Phys(gW.l.ppgtt), pdpt = pml4 + 4096, pd = pml4 + 8192;
  uint64_t* t = reinterpret_cast<uint64_t*>(gW.ppgtt);
  t[0] = pdpt | 3;
  t[512] = pd | 3;
  uint64_t pts = (gFlip.b_pages + 511) / 512;
  uint64_t skip = (uint64_t{kOy} * (gFlip.stride & 0xFFF) * 64 + kOx * 4) >> 12;  // GB5_TEST=1: the square's first page
  for (uint64_t k = 0; k < pts; ++k) {
    t[1024 + (kVa >> 21) + k] = (pd + 4096 * (1 + k)) | 3;
    for (uint64_t i = 0; i < 512 && k * 512 + i < gFlip.b_pages; ++i) {
      if (KRAKEN_GB5_TEST == 1 && k * 512 + i == skip) continue;
      t[1536 + 512 * k + i] = (gFlip.b_dsm + ((k * 512 + i) << 12)) | 3;
    }
  }
  Put(gW.l.ppgtt, gW.ppgtt, 0, 3 + pts);
}

// The ring: the square, the nine blocks, a flush, the overlapping move,
// then flush + breadcrumb + user interrupt (guc.c guc_blit, fill).
uint32_t BuildRing() {
  uint32_t* rp = gW.ring;
  uint32_t pitch = (gFlip.stride & 0xFFF) * 64;
  auto colour = [&](uint32_t x, uint32_t y, uint32_t w, uint32_t h, uint32_t c) {
    *rp++ = (2u << 29) | (0x50u << 22) | (3u << 20) | 5;  // XY_COLOR_BLT, 32 bpp
    *rp++ = (3u << 24) | (0xF0u << 16) | pitch;
    *rp++ = y << 16 | x;
    *rp++ = (y + h) << 16 | (x + w);
    *rp++ = static_cast<uint32_t>(kVa);
    *rp++ = 0;
    *rp++ = c;
  };
  auto flush = [&](bool notify) {
    *rp++ = (0x26u << 23) | (1u << 21) | (1u << 14) | (notify ? 1u << 8 : 0) | 2;  // MI_FLUSH_DW, store index
    *rp++ = 0x100 | 4;
    *rp++ = 0;
    *rp++ = notify ? kBreadcrumb : kBreadcrumb - 1;
  };
  colour(kOx, kOy, kSquare, kSquare, 0);
  for (uint32_t i = 0; i < 9; ++i) {
    colour(kOx + kGap + (i % 3) * (kBlock + kGap), kOy + kGap + (i / 3) * (kBlock + kGap), kBlock, kBlock, kColour[i]);
  }
  flush(false);
  // XY_SRC_COPY_BLT (T2i:58005-58116): block 1 moved by kMove right and
  // down onto itself (same base and pitch; the engine picks the direction).
  uint32_t sx = kOx + kGap, sy = kOy + kGap, dx = sx + kMove, dy = sy + kMove;
  *rp++ = (2u << 29) | (0x53u << 22) | (3u << 20) | 8;
  *rp++ = (3u << 24) | (0xCCu << 16) | pitch;
  *rp++ = dy << 16 | dx;
  *rp++ = (dy + kBlock) << 16 | (dx + kBlock);
  *rp++ = static_cast<uint32_t>(kVa);
  *rp++ = 0;
  *rp++ = sy << 16 | sx;
  *rp++ = pitch;
  *rp++ = static_cast<uint32_t>(kVa);
  *rp++ = 0;
  flush(true);
  *rp++ = 0x02u << 23;  // MI_USER_INTERRUPT
  if ((rp - gW.ring) & 1) *rp++ = 0;
  Put(gW.l.ring, gW.ring, 0, 1);
  SayHex("gb5: blits: square at ", kOx, "");
  SayHex(",", kOy, "");
  SayHex(" size ", kSquare, "");
  SayHex(", block 1 moved to ", dx, "");
  SayHex(",", dy, "");
  SayHex(", pitch ", pitch);
  return static_cast<uint32_t>(rp - gW.ring) * 4;
}

// The context image (bcs.c lrc_init): CSFE layout, two LRI blocks, the
// PML4 in PDP0.
void BuildLrc(uint32_t tail) {
  static const uint16_t kNames[][2] = {
      {2, 0x244},     {4, 0x034},     {6, 0x030},     {8, 0x038},     {0xA, 0x03C},   {0xC, 0x168},
      {0xE, 0x140},   {0x10, 0x110},  {0x12, 0x1C0},  {0x14, 0x1C4},  {0x16, 0x1C8},  {0x18, 0x180},
      {0x1A, 0x2B4},  {0x22, 0x3A8},  {0x24, 0x28C},  {0x26, 0x288},  {0x28, 0x284},  {0x2A, 0x280},
      {0x2C, 0x27C},  {0x2E, 0x278},  {0x30, 0x274},  {0x32, 0x270},  {0x60, 0x09C},
  };
  uint32_t* s = gW.lrc + 1024;
  s[0x01] = 0x11081019u;
  s[0x21] = 0x11081011u;
  for (const auto& n : kNames) s[n[0]] = 0x22000u + n[1];
  s[0x34] = (0x0Au << 23) | 1u;  // MI_BATCH_BUFFER_END
  s[0x03] = 0x00090009u;         // inhibit sync switch and the engine restore
  s[0x05] = 0;
  s[0x07] = tail;
  s[0x09] = Ggtt(gW.l.ring);
  s[0x0B] = 1;
  uint64_t pml4 = Phys(gW.l.ppgtt);
  s[0x31] = static_cast<uint32_t>(pml4 >> 32);
  s[0x33] = static_cast<uint32_t>(pml4);
  Put(gW.l.lrc, gW.lrc, 0, 2);
}

bool WaitBreadcrumb() {
  Bound b(kBatchMs);
  while (Uc32(gW.l.hwsp, 0x100) != kBreadcrumb) {
    if (b.Over()) return false;
  }
  return true;
}

// B: register, enable (the first submission), wait, disable, deregister.
void Blits() {
  BuildPpgtt();
  uint32_t tail = BuildRing();
  BuildLrc(tail);
  UcW32(gW.l.hwsp, 0x100, 0);
  uint32_t lrca = Ggtt(gW.l.lrc);
  uint32_t reg[12] = {Evt(kARegister), 1, kCtxId, 3, 1, 0, 0, 0, 0, 0, lrca | 1u | 3u << 3 | 1u << 8, 0};
  uint32_t pol[8] = {Evt(kACtxPol), kCtxId, 0x2001u << 16 | 1, 1000, 0x2002u << 16 | 1, 640000, 0x2003u << 16 | 1, 2};
  uint64_t t0 = rdtsc();
  H2g(0, reg, 12);
  H2g(0, pol, 8);
  Event3(kAModeSet, kCtxId, 1);
  gW.ctx_on = G2hIs(kAModeDone, kCtxId, 1, 4);
  gW.breadcrumb = WaitBreadcrumb();
  uint64_t t1 = rdtsc();
  WaitMsec(20);
  uint32_t m[8];
  if (!gW.cat && Uc32(gW.l.ct_desc, 0x800 + 4) != gW.g2h_head) (void)G2h(m);  // a CAT error after the breadcrumb
  Event3(kAModeSet, kCtxId, 0);
  Event2(kADereg, kCtxId);
  gW.off = G2hIs(kAModeDone, kCtxId, 0, 4);
  gW.off = G2hIs(kADeregDone, kCtxId, 0, 3) && gW.off;
  Say(gW.ctx_on ? "gb5: context enabled" : "gb5: no MODE_DONE(enable)");
  Say(gW.breadcrumb ? ", breadcrumb landed" : ", no breadcrumb");
  Say(gW.cat ? ", CAT error" : "");
  Say(gW.off ? ", disabled and deregistered\n" : ", disable/deregister not confirmed\n");
  SayHex("gb5: blit batch us ", gTicksPerSecond != 0 ? (t1 - t0) * 1000000 / gTicksPerSecond : 0, "");
  SayHex(", GT MHz ", FreqMhz(), "");
  SayHex(", BCS user interrupts ", OrdLoad32(&gBcsIrqs), "");
  SayHex(" (identity ", OrdLoad32(&gBcsId), ")\n");
  SayHex("gb5: GuC interrupts ", OrdLoad32(&gGucIrqs), "");
  SayHex(" (identity ", OrdLoad32(&gGucId), ")\n");
}

bool WaitFlip(uint32_t n) {
  Bound b(kFlipTimeoutMs);
  uint32_t frm = R(kFrmCnt);
  while (OrdLoad32(&gFlipDone) == n) {
    if (b.Over() || R(kFrmCnt) - frm > kFlipTimeoutFrames) return false;
  }
  return true;
}

#if defined(KRAKEN_BOARD_GFX_WIN)
#define KRAKEN_FLIPB_WAIT WaitFlip
#else
// FlipB's wait (the GuC images without the window test): a flip done,
// allowing a late one, as WinWaitFlip (gfx_win_x64.inc) does: WaitFlip's
// bound (8 frames or 1 s) up to four times. A loaded QEMU host can deliver
// the display interrupt late (gb5_waitflip_result_v1); on the board it comes
// at the next vblank. The count of late ones is printed.
uint32_t gFlipBLate;
bool FlipBWait(uint32_t n) {
  for (uint32_t i = 0; i < 4; ++i) {
    if (WaitFlip(n)) {
      if (i != 0) ++gFlipBLate;
      return true;
    }
  }
  return false;
}
#define KRAKEN_FLIPB_WAIT FlipBWait
#endif
// F: flip to B, hold, flip back.
void FlipB() {
  uint32_t n = OrdLoad32(&gFlipDone);
  W(kPlaneSurf, BSurf());
  bool to_b = KRAKEN_FLIPB_WAIT(n);
  SayHex(to_b ? "gb5: showing buffer B; held for the photo, seconds " : "gb5: flip to B: no flip done, seconds ", kHoldS);
  WaitMsec(kHoldS * 1000);
  n = OrdLoad32(&gFlipDone);
  W(kPlaneSurf, gFlip.surf0);
  Say(KRAKEN_FLIPB_WAIT(n) ? "gb5: flipped back\n" : "gb5: flip back: no flip done\n");
#if !defined(KRAKEN_BOARD_GFX_WIN)
  SayHex("gb5: late flip dones ", gFlipBLate);
#endif
}
#undef KRAKEN_FLIPB_WAIT

// T: no GuC or engine DMA after the reset; interrupts off; forcewake off.
void Teardown() {
  W(kGucIntrEn, 0);
  W(kGucIntrMask, 0xFFFFFFFFu);
  W(kRcsBcsEn, 0);
  W(kBcsMask, 0xFFFFFFFFu);
  W(kGdrst, 1u << 3);
  bool guc = Poll(kGdrst, 1u << 3, 0, kPollMs);
  W(kGdrst, 1u << 2);
  bool bcs = Poll(kGdrst, 1u << 2, 0, kPollMs);
  FreqRestore();
  if (gW.fw_held) W(kFwGt, 0x00010000u);
  SayHex("gb5: teardown: GuC reset ", guc ? 1 : 0, "");
  SayHex(", copy engine reset ", bcs ? 1 : 0, "");
  SayHex(", GuC status ", R(kGucStatus));
}

#if defined(KRAKEN_BOARD_GFX_RCS)
#include "gfx_rcs_x64.inc"  // GB-6 (BOARD_GFX_RCS=1): the render engine test on this file's GuC path
#endif
#if defined(KRAKEN_BOARD_GFX_WIN)
#include "gfx_win_x64.inc"  // GB-7c (BOARD_GFX_WIN=1): the window test on this file's GuC path
#endif

#if defined(KRAKEN_GB7_KEYS) || defined(KRAKEN_GB7_WM_MBOX)
}  // namespace gb5
}  // namespace
const char* GucTail(uint64_t rflags);  // below, after GfxGucRun
namespace {
namespace gb5 {
// GB7_KEYS=1: 0 no console thread, 1 running, 2 done; the waiter at the
// unit's exit (0 none yet, 1 the thread done first, else its TCB).
uint32_t gConState;
uint64_t gConWaiter;
[[noreturn]] KRAKEN_SCC_ABI void ConsoleThread(uint64_t) {
#if defined(KRAKEN_GB7_WM_MBOX)
  bool ok = WmLive();  // the window manager fed by the mailbox (gfx_wm_x64.inc)
#else
  bool ok = WinTypeMailbox();
#endif
  ConHold("step 4 final scene", kHold4S);
  WinEnd(ok);
  uint64_t f = IrqSaveCli();
  IrqRestore(f);
  const char* why = GucTail(f);
  Say("gb5: ");
  Say(why);
  Say("\ngb7: console thread done; the unit's exit goes on\n");
  OrdStore32(&gConState, 2);
  uint64_t w = Xchg64(&gConWaiter, 1);
  if (w > 1) ThreadUnparkTcb(reinterpret_cast<SccTcb*>(w));
  for (;;) GfxPark();
}
#endif

}  // namespace gb5
}  // namespace

#if defined(KRAKEN_GB7_KEYS) || defined(KRAKEN_GB7_WM_MBOX)
// The unit's exit (SccRtExitProcess) runs inside slot 7's entry, on this
// CPU's kernel stack, so its wait is a block at the entry (the rule in
// runtime_x64.h): SccRtPark called directly, as slot 3's entry calls it.
// A park that blocks keeps no kernel frame and resumes at the routine's
// return into the unit, which an exit does not have: the word there (the
// unit's return address, at the rsp slot 7's entry saved) is first set to
// GfxConExitAgain, which calls slot 7's entry again with the same status.
// Exit never returns, so the unit's frame is not needed after it.
extern "C" {
uint64_t gConExitStatus;
const void* gConExitEntry;
uint32_t gConExitSaid;
void GfxConExitAgain();
}
__asm__(
    ".text\n.globl GfxConExitAgain\nGfxConExitAgain:\n"
    "  movq gConExitStatus(%rip), %rdi\n"
    "  callq *gConExitEntry(%rip)\n"
    "  ud2\n");
void GfxConsoleWait(uint64_t status) {
  using namespace gb5;
  if (OrdLoad32(&gConState) == 0) return;
  if (gConExitSaid == 0) {
    gConExitSaid = 1;
    Say("gb7: the unit's exit waits for the console thread\n");
  }
  gConExitStatus = status;
  gConExitEntry = gKabi.routine[kSccRtExitProcess];
  uint64_t* ret;  // the unit's return address, at its rsp in the TCB (thread_rsp, %fs:216)
  __asm__ volatile("movq %%fs:216, %0" : "=r"(ret));
  (void)Xchg64(&gConWaiter, reinterpret_cast<uint64_t>(GfxCurrentTcb()));
  while (OrdLoad32(&gConState) != 2) {
    *ret = reinterpret_cast<uint64_t>(&GfxConExitAgain);
    SccRtPark();  // a normal return: a permit (stale, or the thread's wake)
  }
}
#endif

void GfxGucRun() {
  using namespace gb5;
  if (!gFlip.ready) return;
  Say("gb5: GuC test image (test image only; the product path is IMG-B)\n");
#if defined(KRAKEN_BOARD_GFX_RCS)
  Say("gb6: render engine test (test image only; the product path is IMG-B)\n");
#endif
#if defined(KRAKEN_BOARD_GFX_WIN)
  Say("gb7: window test (test image only; the product path is a driver unit)\n");
#endif
  // P: reads only. PrepareFree also stops on a GuC loaded since the last reset (X1).
  if (!PrepareFree()) GucEnd("the run stops before any write");
  if (!BlobOk()) GucEnd("the run stops before any GT write");
#if defined(KRAKEN_BOARD_GFX_RCS)
  if (!KernelsOk()) GucEnd("the run stops before any GT write");
#endif
  bool board = DmarReservedOverlaps(gFlip.dsm, gFlip.dsm + (gFlip.dsm_pages << 12)) && !KRAKEN_GB_FORCE_DSM;
  if (!RegionsOk(board)) GucEnd("the run stops before any write");
  if (!ApertureTest()) GucEnd("the run stops after the aperture test");
  if (!BuildBuffer()) GucEnd("no buffer: the run stops");
  if (!Carve(board)) {
    RestoreEntries();
    GucEnd("the run stops before any GT write");
  }
#if defined(KRAKEN_BOARD_GFX_WIN) && defined(KRAKEN_GB7_STATS)
  StatsAperture();  // G's GGTT run and its WC mapping while interrupts are still off
#endif
  gW.ads = Staging(gfxguc::kAdsHeadPages);
  gW.h2g = Staging(1);
  gW.lrc = Staging(2);
  gW.ring = Staging(1);
  gW.ppgtt = Staging(gfxguc::PpgttPages(gFlip.b_pages));
  gFlip.vector = IrqAllocate(&GucHandler, 0, "gfx guc");
  if (gFlip.vector == 0) {
    ClearWindow();
    RestoreEntries();
    GucEnd("no interrupt vector: the run stops");
  }
  Bind();
  uint64_t rflags = IrqSaveCli();
  IrqRestore(rflags | kFlipIfBit);
#if defined(KRAKEN_BOARD_GFX_RCS)
  bool ok = Engine() && RcsEngine() && Load() && CtEnable();
#else
  bool ok = Engine() && Load() && CtEnable();
#endif
  if (ok) {
    Services();
    Blits();
#if defined(KRAKEN_BOARD_GFX_RCS)
    RcsRun();
#endif
#if defined(KRAKEN_BOARD_GFX_WIN)
    WinRun();  // its frames end with the plane back on the firmware's surface
#else
    FlipB();
#endif
  }
#if defined(KRAKEN_GB7_KEYS) || defined(KRAKEN_GB7_WM_MBOX)
  if (ok && gConLive) {
    // The console thread types from the mailbox beside the unit, then
    // ends the test (WinEnd, GucTail) and parks; the unit's exit waits for
    // it (GfxConsoleWait). The hook returns with interrupts as it found
    // them, as the cursor's mailbox image does.
    OrdStore32(&gConState, 1);
    KernelSpawnDetached(reinterpret_cast<const void*>(&ConsoleThread), 0);
    Say("gb7: console thread started; the unit runs next\n");
    IrqSaveCli();
    IrqRestore(rflags);
    return;
  }
  GucEnd(GucTail(rflags));
}

// The end of the GuC test (after the frames; GB7_KEYS=1: also on the
// console thread): teardown, restore, the summaries; returns the final
// line's text. Without GB7_KEYS this is GfxGucRun's own tail.
const char* GucTail(uint64_t rflags) {
  using namespace gb5;
#endif
  bool gone = Gone("GuC test");
#if defined(KRAKEN_BOARD_GFX_RCS)
  if (!gone) {
    Teardown();
    RcsTeardown();
  }
#else
  if (!gone) Teardown();
#endif
  SayHex("gb5: spurious ", OrdLoad32(&gSpurious));
  IrqSaveCli();
  ClearWindow();
  Restore();
  IrqRestore(rflags);
  PollDmarFaults("at the end of the GuC test");
  Say("gb5: summary: READY ");
  Say(gW.ready ? "yes" : "no");
  Say(", CT ");
  Say(gW.ct ? "yes" : "no");
  Say(", SLPC ");
  Say(gW.slpc ? "running" : "no");
  Say(gW.rp0_set ? " (min = max = RP0)" : "");
  Say(", context ");
  Say(gW.ctx_on ? "enabled" : "no");
  Say(", breadcrumb ");
  Say(gW.breadcrumb ? "yes" : "no");
  Say(", CAT ");
  Say(gW.cat ? "yes" : "no");
  SayHex(", G2H messages ", gW.g2h_events, "");
  SayHex(", cleared entries ", gW.cleared, "");
  SayHex(" of ", gW.pages, "");
  SayHex(", SELF_CFG retries ", gW.ct_retries);
#if defined(KRAKEN_BOARD_GFX_RCS)
  RcsSummary();
#endif
#if defined(KRAKEN_BOARD_GFX_WIN)
  WinSummary();
#endif
  // A gone GPU drops the entry writes: the count above says how many read
  // back clear; power off resets them either way.
#if defined(KRAKEN_GB7_KEYS) || defined(KRAKEN_GB7_WM_MBOX)
  return gone ? "gpu not answering; window and plane restore attempted; power off"
              : "GuC test done; window cleared, plane restored; power off (the WOPCM stays locked until then)";
#else
  GucEnd(gone ? "gpu not answering; window and plane restore attempted; power off"
              : "GuC test done; window cleared, plane restored; power off (the WOPCM stays locked until then)");
#endif
}
