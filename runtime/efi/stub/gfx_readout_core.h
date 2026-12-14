/*
 * Kraken EFI stub: the GFX read-out's core (BOARD_GFX_READOUT=1, build.sh;
 * see gfx_readout_x64.h). Header only, with no runtime dependency, so that
 * runtime/efi/test/gfx_readout_test.cc compiles it for the host.
 *
 * It decides what is read and how each value is printed. Every access to
 * the machine goes through the template parameter Io, which has reads only:
 *   uint32_t Cfg32(uint32_t off)    00:02.0's configuration space
 *   uint32_t Mmio32(uint64_t phys)  an aligned 32-bit uncached load
 *   uint64_t Mem64(uint64_t phys)   a 64-bit load of ordinary memory
 *   uint64_t Ticks(), TicksPerSecond(); void WaitMs(uint32_t)
 * An Io with any member named like a store is refused at compile time
 * (NoWriteApi below), so the core cannot write a device.
 *
 * Register offsets: Linux 7.4 drivers/gpu/drm/i915 (cited per entry as
 * file:line) and the Alchemist PRM vol. 2c, which has display version 13
 * as the board's ADL-N does. None of the registers read has a read side
 * effect that the PRM states: the interrupt identity registers clear on a
 * write of 1, not on a read; counters only count [I for each entry: the
 * PRM's register pages give the access type, not a read-effect sentence].
 */
#ifndef KRAKEN_EFI_GFX_READOUT_CORE_H_
#define KRAKEN_EFI_GFX_READOUT_CORE_H_

#include <stdint.h>

namespace gfxro {

/* ---- write-API refusal ------------------------------------------------ */

template <class T>
struct NoWriteApi {
  template <class U> static char W8(decltype(&U::Write8));
  template <class U> static long W8(...);
  template <class U> static char W16(decltype(&U::Write16));
  template <class U> static long W16(...);
  template <class U> static char W32(decltype(&U::Write32));
  template <class U> static long W32(...);
  template <class U> static char W64(decltype(&U::Write64));
  template <class U> static long W64(...);
  template <class U> static char Sc(decltype(&U::SetCfg16));
  template <class U> static long Sc(...);
  template <class U> static char Sc32(decltype(&U::SetCfg32));
  template <class U> static long Sc32(...);
  template <class U> static char St(decltype(&U::Store32));
  template <class U> static long St(...);
  static constexpr bool value = sizeof(W8<T>(nullptr)) != 1 && sizeof(W16<T>(nullptr)) != 1 &&
                                sizeof(W32<T>(nullptr)) != 1 && sizeof(W64<T>(nullptr)) != 1 &&
                                sizeof(Sc<T>(nullptr)) != 1 && sizeof(Sc32<T>(nullptr)) != 1 &&
                                sizeof(St<T>(nullptr)) != 1;
};

/* ---- the record ------------------------------------------------------- */

constexpr int kPages = 3;
constexpr int kMaxLines = 40;  // per page; plus the header, the hold row and padding
constexpr int kLineChars = 120;

struct Line {
  char text[kLineChars];
  int len;
};

struct Record {
  Line lines[kPages][kMaxLines];
  int count[kPages];
  int plane_line;  // the line on page 3 that PlaneCompare fills
  uint64_t bar0, bar2;
  bool mmio;  // BAR0 usable (memory decoding on, an Intel ADL-N function)
  uint32_t plane_surf, plane_ptes;
};

// GOP state recorded before ExitBootServices (debug.cc, under the knob).
struct GopMode {
  uint32_t w, h, stride, format;
};
constexpr int kGopModes = 32;
struct GopInfo {
  uint32_t max_mode, current;
  uint64_t fb_base, fb_size;
  int count;
  GopMode modes[kGopModes];
};

class Out {
 public:
  Out(Record* r, int page) : r_(r), page_(page) {}
  // Starts the next line of this page, numbered G<page>.<n> (n from 1).
  Out& Start() {
    int n = r_->count[page_];
    if (n >= kMaxLines) n = kMaxLines - 1;  // the last line is overwritten
    else r_->count[page_] = n + 1;
    return Reuse(n);
  }
  // Rewrites line `n` (0-based) of this page, keeping its number.
  Out& Reuse(int n) {
    cur_ = &r_->lines[page_][n];
    cur_->len = 0;
    return S("G").D(page_ + 1).S(".").D(n + 1).S(n + 1 < 10 ? "  " : " ");
  }
  Out& S(const char* s) {
    while (*s && cur_->len < kLineChars - 1) cur_->text[cur_->len++] = *s++;
    cur_->text[cur_->len] = 0;
    return *this;
  }
  Out& H(uint64_t v, int digits) {
    char s[17];
    for (int i = 0; i < digits; ++i) s[digits - 1 - i] = "0123456789abcdef"[(v >> (4 * i)) & 0xF];
    s[digits] = 0;
    return S(s);
  }
  Out& D(uint64_t v) {
    char s[21];
    int i = 20;
    s[i] = 0;
    do {
      s[--i] = static_cast<char>('0' + v % 10);
      v /= 10;
    } while (v != 0);
    return S(s + i);
  }
  int Index() const { return r_->count[page_] - 1; }

 private:
  Record* r_;
  int page_;
  Line* cur_ = nullptr;
};

// The per-line check: the sum of the line's bytes mod 97 (as GB-L's).
inline uint32_t LineCheck(const Line& l) {
  uint32_t s = 0;
  for (int i = 0; i < l.len; ++i) s += static_cast<uint8_t>(l.text[i]);
  return s % 97;
}

// The record digest: FNV-1a 32 over every line's text and a newline,
// folded to 16 bits.
inline uint32_t Digest(const Record& r) {
  uint32_t h = 2166136261u;
  for (int p = 0; p < kPages; ++p) {
    for (int i = 0; i < r.count[p]; ++i) {
      const Line& l = r.lines[p][i];
      for (int k = 0; k <= l.len; ++k) {
        h ^= k < l.len ? static_cast<uint8_t>(l.text[k]) : '\n';
        h *= 16777619u;
      }
    }
  }
  return (h >> 16) ^ (h & 0xFFFF);
}

/* ---- the read set ----------------------------------------------------- */

struct Reg {
  const char* name;
  uint32_t off;
  bool gt;  // in the GT range, read without forcewake: printed "nofw"
};

// Page 2: the essential (starred) display set of the GB-1 decode note.
// L = drivers/gpu/drm/i915/display/; A2b/A2a = ACM PRM vol. 2c parts.
constexpr Reg kPage2[] = {
    {"PLANE_CTL", 0x70180, false},     // skl_universal_plane_regs.h:31
    {"PLANE_STRIDE", 0x70188, false},  // :102
    {"PLANE_POS", 0x7018C, false},     // A2b:40088
    {"PLANE_SIZE", 0x70190, false},    // :124
    {"PLANE_SURF", 0x7019C, false},    // :153
    {"PLANE_SURFLV", 0x701AC, false},  // A2b:41910
    {"PLANE_BUF", 0x7027C, false},     // :485
    {"PLANE_WM0", 0x70240, false},     // :431 (+4 per level)
    {"PLANE_WM1", 0x70244, false},
    {"PLANE_WM2", 0x70248, false},
    {"PLANE_WM3", 0x7024C, false},
    {"PLANE_WM4", 0x70250, false},
    {"PLANE_WM5", 0x70254, false},
    {"PLANE_WMSAGV", 0x70258, false},  // :444
    {"PLANE_WMTRANS", 0x70268, false},  // :460
    {"CUR_CTL", 0x70080, false},       // intel_cursor_regs.h:11
    {"CUR_BASE", 0x70084, false},      // :43
    {"CUR_POS", 0x70088, false},       // :46
    {"CUR_BUF", 0x7017C, false},       // :98
    {"CUR_WM0", 0x70140, false},       // :78
    {"PIPE_SRCSZ", 0x6001C, false},    // intel_display_regs.h:533
    {"PIPE_SCANLN", 0x70000, false},   // A2b:36040
    {"TRANS_HTOT", 0x60000, false},    // intel_display_regs.h:485
    {"TRANS_HBLK", 0x60004, false},    // A2b:65943
    {"TRANS_HSYNC", 0x60008, false},   // A2b:66013
    {"TRANS_VTOT", 0x6000C, false},    // A2b:67225
    {"TRANS_VBLK", 0x60010, false},    // A2b:66589
    {"TRANS_VSYNC", 0x60014, false},   // A2b:67089
    {"TRANS_CONF", 0x70008, false},    // intel_display_regs.h:869
    {"TRANS_DDI", 0x60400, false},     // A2b TRANS_DDI_FUNC_CTL_A
    {"DDI_BUF_A", 0x64000, false},     // A2a DDI_BUF_CTL; B 0x64100 (A2a:15093-15095)
    {"DDI_BUF_B", 0x64100, false},
    {"DDI_BUF_C", 0x64200, false},
    {"DDI_BUF_TC1", 0x64300, false},
    {"DDI_BUF_TC2", 0x64400, false},
    {"DDI_BUF_TC3", 0x64500, false},
    {"DDI_BUF_TC4", 0x64600, false},
    {"DDI_BUF_D", 0x64700, false},
    {"DDI_BUF_E", 0x64800, false},
    {"PWR_WELL1", 0x45400, false},     // A2b:50604
    {"PWR_WELL2", 0x45404, false},     // A2b:50613
    {"DC_STATE_EN", 0x45504, false},   // intel_display_regs.h:3086
    {"DMC_MAIN0", 0x8F000, false},     // TGL_MAIN_MMIO_START (DMC loaded if non-zero)
    {"DMC_HTP", 0x8F004, false},
    {"DMC_SSP", 0x8F074, false},
    {"DBL_BUF_CTL", 0x44500, false},   // A2a:25714
    {"DBUF_S0", 0x45008, false},       // skl_watermark_regs.h:56-59
    {"DBUF_S1", 0x44FE8, false},
    {"DBUF_S2", 0x44300, false},
    {"DBUF_S3", 0x44304, false},
    {"MBUS_CTL", 0x4438C, false},      // skl_watermark_regs.h:35
    {"DE_PIPE_ISR", 0x44400, false},   // A2b DE_PIPE_ISR_A (read: no effect)
    {"DE_PIPE_IMR", 0x44404, false},
    {"DE_PIPE_IIR", 0x44408, false},   // cleared by writing 1s, not by reading
    {"DE_PIPE_IER", 0x4440C, false},
    {"WM_LINETIME", 0x45270, false},   // intel_display_regs.h:3114
    {"ARB_CTL2", 0x45004, false},      // intel_display_regs.h:1714
    {"GFX_MSTR_IRQ", 0x190010, true},  // intel_gmd_interrupt_regs.h:71-76
    {"RPSTAT1", 0x1381B4, true},       // gt/intel_gt_regs.h:1555
    {"RC6_RES", 0x138108, true},       // gt/intel_gt_regs.h:1545
    {"RP_STATE_CAP", 0x145998, true},  // 0x140000 + 0x5998 (GEN6_RP_STATE_CAP in the GT's 0x140000 window)
    {"FW_ACK_GT", 0x130044, true},     // gt/intel_gt_regs.h:1497
    {"FW_ACK_RND", 0x0D84, true},      // gt/intel_gt_regs.h:56
};
constexpr int kPage2Count = sizeof(kPage2) / sizeof(kPage2[0]);

// Other BAR0 offsets.
constexpr uint32_t kStolenReserved = 0x1082C0;  // i915_reg.h:125
constexpr uint32_t kFrmCnt = 0x70040, kFlipCnt = 0x70044;  // intel_display_regs.h:1104, :1107
constexpr uint32_t kTimestamp = 0x44070;  // A2b:64481 TIMESTAMP_CTR (a write resets it; read only)
// The GGTT lies in BAR0's upper half (intel_ggtt.c:1192, :1210: offset =
// BAR0 size / 2); BAR0 is 16 MiB on the board (BF lspci, Region 0).
constexpr uint64_t kGttOffset = 8ull << 20;
// Data stolen memory base. Gen11 and later keep it in configuration DW0
// 0xC0 (bits 31:20) and DW1 0xC4 (bits 63:32), not in INTEL_BSM 0x5C
// (i915_drm.h:97-100; early-quirks.c:344-352 gen11_stolen_base); the board
// reads 0x5C as 0 and 0xC0 as 0x7c800001 (gfxdev cfg_board.h, rows 50, c0).
constexpr uint32_t kBsmLegacy = 0x5C, kBsmDw0 = 0xC0, kBsmDw1 = 0xC4;
template <class Io>
uint64_t DsmBase(Io& io) {
  return (io.Cfg32(kBsmDw0) & ~0xFFFFFu) | (uint64_t{io.Cfg32(kBsmDw1)} << 32);  // INTEL_BSM_MASK
}
// VT-d remapping unit registers (dmar_x64.cc kCapReg..kRtaddrReg; VT-d 11.4).
constexpr uint32_t kVtdVer = 0x0, kVtdCap = 0x8, kVtdEcap = 0x10, kVtdGsts = 0x1C, kVtdRtaddr = 0x20;

inline const char* Bit(uint32_t v, int b, const char* on, const char* off) {
  return ((v >> b) & 1) ? on : off;
}

/* ---- page 1: GOP, configuration space, the remapping unit -------------- */

template <class Io>
void Page1(Io& io, const GopInfo& g, uint64_t dmar, Record* r) {
  Out o(r, 0);
  o.Start().S("gop mode ").D(g.current).S(" of ").D(g.max_mode).S(" fb ").H(g.fb_base, 12)
      .S(" size ").H(g.fb_size, 8);
  for (int i = 0; i < g.count; i += 4) {
    o.Start().S("modes");
    for (int k = i; k < i + 4 && k < g.count; ++k) {
      o.S(" ").D(k).S(":").D(g.modes[k].w).S("x").D(g.modes[k].h).S("/").D(g.modes[k].stride)
          .S(g.modes[k].format == 0 ? "r" : g.modes[k].format == 1 ? "b" : "?");
    }
  }
  uint32_t id = io.Cfg32(0x00), cmd = io.Cfg32(0x04);
  o.Start().S("00:02.0 id ").H(id & 0xFFFF, 4).S(":").H(id >> 16, 4).S(" cmd ").H(cmd & 0xFFFF, 4)
      .S(Bit(cmd, 1, " mse", " MSE-OFF")).S(Bit(cmd, 2, " BME-ON", " bme0"));
  uint32_t b0l = io.Cfg32(0x10), b0h = io.Cfg32(0x14), b2l = io.Cfg32(0x18), b2h = io.Cfg32(0x1C);
  r->bar0 = (uint64_t{b0h} << 32) | (b0l & ~0xFu);
  r->bar2 = (uint64_t{b2h} << 32) | (b2l & ~0xFu);
  o.Start().S("bar0 ").H(r->bar0, 12).S(" bar2 ").H(r->bar2, 12);
  // SNB_GMCH_CTRL 0x50 (i915_drm.h:47); the pre-gen11 INTEL_BSM 0x5c (:97),
  // shown to confirm it is unused; the gen11 pair 0xc0/0xc4 (DsmBase). No
  // GSM base is read: on the board 0x70 is the PCI Express capability's
  // header (cfg_board.h: 0x34 -> 0x40 -> 0x70, id 0x10), not a GSM base.
  uint32_t ggc = io.Cfg32(0x50) & 0xFFFF, bsm5c = io.Cfg32(kBsmLegacy);
  o.Start().S("ggc ").H(ggc, 4).S(" bsm5c ").H(bsm5c, 8).S(" bsm c0 ").H(io.Cfg32(kBsmDw0), 8)
      .S(" c4 ").H(io.Cfg32(kBsmDw1), 8);
  bool vendor_ok = (id & 0xFFFF) == 0x8086, decode = (cmd & 2) != 0;
  r->mmio = vendor_ok && decode && r->bar0 != 0;
  if (!r->mmio) {
    o.Start().S(!vendor_ok ? "not an Intel GPU at 00:02.0: BAR0 pages skipped"
                                 : !decode ? "memory decoding off as found: BAR0 pages skipped (nothing set)"
                                           : "BAR0 has no address: BAR0 pages skipped");
  } else {
    o.Start().S("stolen_rsvd ").H(io.Mmio32(r->bar0 + kStolenReserved), 8).S(" nofw");
  }
  if (dmar == 0) {
    o.Start().S("dmar: no unit covers 00:02.0");
    return;
  }
  uint32_t gsts = io.Mmio32(dmar + kVtdGsts);
  uint64_t cap = io.Mmio32(dmar + kVtdCap) | (uint64_t{io.Mmio32(dmar + kVtdCap + 4)} << 32);
  uint64_t ecap = io.Mmio32(dmar + kVtdEcap) | (uint64_t{io.Mmio32(dmar + kVtdEcap + 4)} << 32);
  uint64_t rta = io.Mmio32(dmar + kVtdRtaddr) | (uint64_t{io.Mmio32(dmar + kVtdRtaddr + 4)} << 32);
  o.Start().S("dmar ").H(dmar, 8).S(" ver ").H(io.Mmio32(dmar + kVtdVer), 2).S(" cap ").H(cap, 16)
      .S(" ecap ").H(ecap, 16);
  // GSTS (VT-d 11.4.4.2): 31 TES, 30 RTPS, 26 QIES, 25 IRES, 24 IRTPS, 23 CFIS.
  o.Start().S("dmar gsts ").H(gsts, 8).S(Bit(gsts, 31, " TES", " tes0")).S(Bit(gsts, 25, " IRES", " ires0"))
      .S(Bit(gsts, 26, " QIES", " qies0")).S(" rtaddr ").H(rta, 16);
  // Root entry for bus 0 (16 bytes; bit 0 present, 63:12 context table),
  // context entry dev 2 fn 0 = index 16 (VT-d 9.1, 9.3): legacy format.
  uint64_t root = rta & ~0xFFFull;
  if (root == 0 || ((rta >> 10) & 3) != 0) {
    o.Start().S("ctx 00:02.0: root table ").S(root == 0 ? "none" : "not legacy (TTM != 0): not walked");
    return;
  }
  uint64_t re = io.Mem64(root);
  uint64_t ctab = re & ~0xFFFull;
  o.Start().S("root[0] ").H(re, 16);
  if ((re & 1) && ctab != 0) {
    uint64_t lo = io.Mem64(ctab + 16 * 16), hi = io.Mem64(ctab + 16 * 16 + 8);
    o.S(" ctx[02.0] ").H(lo, 16).S(" ").H(hi, 16).S((lo & 1) ? " present" : " absent")
        .S(" tt ").D((lo >> 2) & 3).S(" did ").D((hi >> 8) & 0xFFFF);
  } else {
    o.S(" (bus 0 not present)");
  }
}

/* ---- page 2: the essential register set -------------------------------- */

template <class Io>
void Page2(Io& io, Record* r) {
  Out o(r, 1);
  if (!r->mmio) {
    o.Start().S("BAR0 unusable (see page 1): no registers read");
    return;
  }
  for (int i = 0; i < kPage2Count; i += 3) {
    o.Start();
    for (int k = i; k < i + 3 && k < kPage2Count; ++k) {
      o.S(" ").S(kPage2[k].name).S(" ").H(io.Mmio32(r->bar0 + kPage2[k].off), 8);
      if (kPage2[k].gt) o.S(" nofw");
    }
  }
}

/* ---- page 3: refresh rate, the GGTT, and the plane-compare line ------------- */

// DSM size from GGC's GMS field (15:8): early-quirks.c:447-459 gen9_stolen_size.
inline uint64_t DsmBytes(uint32_t ggc) {
  uint32_t gms = (ggc >> 8) & 0xFF;
  return gms < 0xF0 ? uint64_t{gms} * (32ull << 20) : uint64_t{gms - 0xF0 + 1} * (4ull << 20);
}
// GSM size from GGMS (7:6): 1 << GGMS MiB (intel_ggtt.c:1155-1158).
inline uint64_t GsmBytes(uint32_t ggc) {
  uint32_t ggms = (ggc >> 6) & 3;
  return ggms == 0 ? 0 : (1ull << ggms) << 20;
}
inline uint64_t PteAddr(uint64_t pte) { return pte & 0x3FFFFFFFF000ull; }  // GEN12_GGTT_PTE_ADDR_MASK 45:12 (intel_gtt.h:100)

template <class Io>
uint64_t Pte(Io& io, const Record* r, uint64_t index) {
  uint64_t a = r->bar0 + kGttOffset + 8 * index;
  return io.Mmio32(a) | (uint64_t{io.Mmio32(a + 4)} << 32);
}

template <class Io>
void Page3(Io& io, Record* r) {
  Out o(r, 2);
  if (!r->mmio) {
    o.Start().S("BAR0 unusable (see page 1): no registers read");
    r->plane_line = -1;
    return;
  }
  uint64_t tps = io.TicksPerSecond();
  uint32_t f1 = io.Mmio32(r->bar0 + kFrmCnt), l1 = io.Mmio32(r->bar0 + kFlipCnt);
  uint64_t t1 = io.Ticks();
  io.WaitMs(1000);
  uint32_t f2 = io.Mmio32(r->bar0 + kFrmCnt), l2 = io.Mmio32(r->bar0 + kFlipCnt);
  uint64_t t2 = io.Ticks();
  uint64_t dt = t2 - t1, frames = static_cast<uint32_t>(f2 - f1);
  uint64_t hz100 = dt == 0 ? 0 : frames * 100 * tps / dt;
  o.Start().S("frmcnt ").H(f1, 8).S(" ").H(f2, 8).S(" flipcnt ").H(l1, 8).S(" ").H(l2, 8).S(" ms ")
      .D(tps == 0 ? 0 : dt * 1000 / tps).S(" hz ").D(hz100 / 100).S(".").D(hz100 / 10 % 10).D(hz100 % 10);
  o.Start().S("timestamp_ctr ").H(io.Mmio32(r->bar0 + kTimestamp), 8).S(" ggtt at bar0+8M (assumes the 16M bar0)");
  uint32_t ggc = io.Cfg32(0x50) & 0xFFFF;
  uint64_t dsm = DsmBase(io), dsm_end = dsm + DsmBytes(ggc);
  uint64_t entries = GsmBytes(ggc) / 8;
  auto in_dsm = [&](uint64_t a) { return a >= dsm && a < dsm_end; };
  // The plane's pages: PLANE_SURF 31:12 is its GGTT address; linear stride
  // in 64-byte units, height - 1 in PLANE_SIZE 28:16.
  uint32_t surf = io.Mmio32(r->bar0 + 0x7019C), stride = io.Mmio32(r->bar0 + 0x70188) & 0xFFF;
  uint32_t height = ((io.Mmio32(r->bar0 + 0x70190) >> 16) & 0x1FFF) + 1;
  uint64_t first = (surf & ~0xFFFu) >> 12, pages = (uint64_t{stride} * 64 * height + 4095) / 4096;
  r->plane_surf = surf & ~0xFFFu;
  r->plane_ptes = static_cast<uint32_t>(pages);
  uint64_t p0 = entries > first ? Pte(io, r, first) : 0;
  o.Start().S("dsm ").H(dsm, 8).S("-").H(dsm_end, 8).S(" gsm entries ").D(entries).S(" plane pte ")
      .D(first).S("+").D(pages).S(" pte0 ").H(p0, 16).S(in_dsm(PteAddr(p0)) ? " in-dsm" : " NOT-dsm");
  // The 64 entries after the plane's (U21).
  uint64_t present = 0, indsm = 0, firstv = 0;
  for (uint64_t i = first + pages; i < first + pages + 64 && i < entries; ++i) {
    uint64_t e = Pte(io, r, i);
    if (i == first + pages) firstv = e;
    if (e & 1) ++present;
    if ((e & 1) && in_dsm(PteAddr(e))) ++indsm;
  }
  o.Start().S("after-plane 64: present ").D(present).S(" in-dsm ").D(indsm).S(" first ").H(firstv, 16);
  // One entry per MiB of GGTT space (every 256th entry) to the end of the GSM.
  uint64_t sp = 0, sd = 0, so = 0, shown = 0;
  o.Start();
  for (uint64_t i = 0; i < entries; i += 256) {
    uint64_t e = Pte(io, r, i);
    if (!(e & 1)) continue;
    ++sp;
    if (in_dsm(PteAddr(e))) {
      ++sd;
    } else {
      ++so;
    }
  }
  o.S("samples ").D(entries / 256).S(": present ").D(sp).S(" in-dsm ").D(sd).S(" other ").D(so);
  o.Start().S("other addrs");
  for (uint64_t i = 0; i < entries && shown < 4; i += 256) {
    uint64_t e = Pte(io, r, i);
    if ((e & 1) && !in_dsm(PteAddr(e))) {
      o.S(" ").D(i).S(":").H(PteAddr(e), 10);
      ++shown;
    }
  }
  if (shown == 0) o.S(" none");
  o.Start().S("plane via bar2 vs pte address: not yet compared (after the hold cycles)");
  r->plane_line = o.Index();
}

// PlaneCompare: 16 dwords of the plane through the GGTT aperture (BAR2 at PLANE_SURF)
// and through the GOP framebuffer. Fills the reserved line.
//
// It never reads the stolen memory (DSM) at the physical address the plane's PTE names.
// An earlier version did, and the board reset during that compare. Linux likewise
// reaches stolen memory only through the aperture, except on Meteor Lake (i915_utils.c
// Wa_22018444074, i915_gem_stolen.c).
//
// The framebuffer side is read with io.Fb32, through the mapping the stub already draws
// with: no page is remapped and nothing is flushed. When the aperture address is the
// framebuffer's (as on the board), the aperture side is read that way too, so the
// compare changes no page table; the earlier version also remapped that live page
// uncached and flushed the caches before its first read, the other change it made just
// before the reset. With one address "equal16" shows only that the aperture is readable.
template <class Io>
void PlaneCompare(Io& io, const GopInfo& g, Record* r) {
  if (r->plane_line < 0) return;
  Out o(r, 2);
  uint64_t pte = Pte(io, r, r->plane_surf >> 12);
  if (!(pte & 1) || PteAddr(pte) == 0) {  // GEN8_PAGE_PRESENT (intel_gtt.h:152)
    o.Reuse(r->plane_line).S("plane pte ").H(pte, 16).S(" not present: compare skipped");
    return;
  }
  if (g.fb_base == 0 || g.fb_size < 64) {
    o.Reuse(r->plane_line).S("no GOP framebuffer recorded: compare skipped");
    return;
  }
  uint64_t ap = r->bar2 + r->plane_surf;
  bool same = ap == g.fb_base;
  uint32_t a[16], b[16];
  int diff = -1;
  for (int i = 0; i < 16; ++i) {
    a[i] = same ? io.Fb32(4 * i) : io.Mmio32(ap + 4 * i);
    b[i] = io.Fb32(4 * i);
    if (diff < 0 && a[i] != b[i]) diff = i;
  }
  o.Reuse(r->plane_line).S("plane bar2+surf ").H(ap, 10).S(same ? " = gop fb " : " gop fb ")
      .H(g.fb_base, 10).S(" ").H(a[0], 8).S(" ").H(b[0], 8);
  if (diff < 0) o.S(" equal16");
  else o.S(" DIFFER at ").D(diff);
}

template <class Io>
void BuildRecord(Io& io, const GopInfo& g, uint64_t dmar, Record* r) {
  static_assert(NoWriteApi<Io>::value, "the GFX read-out's Io must have no write member");
  *r = Record{};
  r->plane_line = -1;
  Page1(io, g, dmar, r);
  Page2(io, r);
  Page3(io, r);
}

}  // namespace gfxro

#endif  // KRAKEN_EFI_GFX_READOUT_CORE_H_
