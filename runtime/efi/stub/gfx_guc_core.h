/*
 * Kraken EFI stub: the GuC test image's pure helpers (BOARD_GFX_GUC=1,
 * build.sh; gfx_guc_x64.inc). Header only, no I/O and no ordering, so that
 * runtime/efi/test/gfx_guc_core_test.cc compiles it for the host:
 * - CssParse: the blob's CSS header sizes, checked as Linux checks them
 *   (Linux 6.1 uc/intel_uc_fw.c:490-520: the header proper is 128 bytes; then the
 *   uCode, (size_dw - header_dw) dwords, then the RSA key, key_dw dwords,
 *   at most 64, the UOS_RSA_SCRATCH registers), here with the total equal
 *   to the file size n exactly;
 * - RsvOk: GEN6_STOLEN_RESERVED (0x1082C0, 64 bits) read as raw physical
 *   bytes (Linux icl_get_stolen_reserved: base bits 63:20, size field bits
 *   8:7 = 1, 2, 4, 8 MiB; enable bit 0), inside the stolen memory and at
 *   least the WOPCM the kit programs;
 * - RangeInside: [lo, hi) inside a region with an inclusive limit (a DMAR
 *   RMRR, VT-d 8.4);
 * - MakeLayout: the page offsets of every object in the one carved window
 *   (UC part first, then the WC part), and its total T.
 */
#ifndef KRAKEN_EFI_GFX_GUC_CORE_H_
#define KRAKEN_EFI_GFX_GUC_CORE_H_

#include <stdint.h>

namespace gfxguc {

constexpr uint64_t kPage = 4096;
constexpr uint64_t kCssBytes = 128;
constexpr uint64_t kRsaMaxDw = 64;
constexpr uint64_t kBlobMaxBytes = 2097152;  // build.sh's BYTES cap

static inline uint64_t Pages(uint64_t bytes) { return (bytes + kPage - 1) / kPage; }
static inline uint64_t Ceil8(uint64_t bytes) { return (bytes + 7) & ~7ull; }

static inline uint32_t Le32(const uint8_t* p) {
  return (uint32_t)p[0] | (uint32_t)p[1] << 8 | (uint32_t)p[2] << 16 | (uint32_t)p[3] << 24;
}

struct Css {
  uint32_t header_dw, size_dw, key_dw, modulus_dw, exponent_dw;
  uint32_t sw_version, vf_version, private_bytes;
  uint64_t ucode_bytes, rsa_bytes;
};

/* 0 when the header's sizes give exactly n bytes; else a refusal code:
 * 1 shorter than the header, 2 header proper not 128 bytes, 3 size_dw below
 * header_dw, 4 RSA key larger than 64 dwords, 5 total not n. */
static inline int CssParse(const uint8_t* b, uint64_t n, Css* c) {
  if (n < kCssBytes) return 1;
  c->header_dw = Le32(b + 4 * 1);
  c->size_dw = Le32(b + 4 * 6);
  c->key_dw = Le32(b + 4 * 7);
  c->modulus_dw = Le32(b + 4 * 8);
  c->exponent_dw = Le32(b + 4 * 9);
  c->sw_version = Le32(b + 4 * 16);
  c->vf_version = Le32(b + 4 * 17);
  c->private_bytes = Le32(b + 4 * 30);
  uint64_t proper = (uint64_t)c->header_dw - c->modulus_dw - c->key_dw - c->exponent_dw;
  if ((uint64_t)c->modulus_dw + c->key_dw + c->exponent_dw > c->header_dw || proper * 4 != kCssBytes) return 2;
  if (c->size_dw < c->header_dw) return 3;
  if (c->key_dw > kRsaMaxDw) return 4;
  c->ucode_bytes = ((uint64_t)c->size_dw - c->header_dw) * 4;
  c->rsa_bytes = (uint64_t)c->key_dw * 4;
  if (kCssBytes + c->ucode_bytes + c->rsa_bytes != n) return 5;
  return 0;
}

/* 0 when STOLEN_RESERVED is enabled, lies inside [dsm, dsm + dsm_bytes)
 * and holds at least wopcm bytes; else 1 not enabled, 2 outside the stolen
 * memory, 3 smaller than the WOPCM. Every value is a physical byte address
 * or a byte count. */
static inline uint64_t RsvBase(uint64_t rsv) { return rsv & (0xFFFFFFFFFFFull << 20); }
static inline uint64_t RsvBytes(uint64_t rsv) { return (1ull << 20) << ((rsv >> 7) & 3); }
static inline int RsvOk(uint64_t rsv, uint64_t dsm, uint64_t dsm_bytes, uint64_t wopcm) {
  if ((rsv & 1) == 0) return 1;
  uint64_t base = RsvBase(rsv), bytes = RsvBytes(rsv);
  if (base < dsm || base - dsm > dsm_bytes || bytes > dsm_bytes - (base - dsm)) return 2;
  if (bytes < wopcm) return 3;
  return 0;
}

/* [a_lo, a_hi) and [b_lo, b_hi) share a byte. */
static inline bool Overlaps(uint64_t a_lo, uint64_t a_hi, uint64_t b_lo, uint64_t b_hi) {
  return a_lo < b_hi && b_lo < a_hi;
}

/* [lo, hi), hi > lo, inside [base, limit_incl]. */
static inline bool RangeInside(uint64_t lo, uint64_t hi, uint64_t base, uint64_t limit_incl) {
  return hi > lo && base <= lo && hi - 1 <= limit_incl;
}

/*
 * The ADS as the run-4 kit builds it (runtime/board/guc/guc.c ads_build,
 * from Linux 6.1 uc/intel_guc_ads.c): the header structures up to the
 * register save list (21692 bytes) plus 16 bytes for each of at most 5 x 47
 * registers, page-aligned; the golden contexts (render 14 pages, video,
 * video enhancement and copy 2 each, all counted); one page of
 * workaround KLVs; one page of capture lists; then the firmware's private
 * data (CSS dword 30, page-aligned). Upper bounds, so the window never
 * depends on the fuses read later.
 */
constexpr uint64_t kAdsHeadPages = (21692 + 16 * 5 * 47 + kPage - 1) / kPage;
constexpr uint64_t kAdsGoldenPages = 14 + 2 + 2 + 2;
static inline uint64_t AdsPages(uint32_t private_bytes) {
  return kAdsHeadPages + kAdsGoldenPages + 1 + 1 + Pages(private_bytes);
}

/* Page offsets from the window's first entry g (and page d). */
struct Layout {
  // UC part: the CPU and the GuC or an engine both write these.
  uint64_t ct_desc, g2h, slpc, hwsp, status;
  // WC part: the CPU writes them once before the first GPU or GuC use.
  uint64_t blob, ads, h2g, lrc, ring, batch, ppgtt;
  uint64_t uc_pages, wc_pages, total;
};
constexpr uint64_t kCtDescPages = 1, kG2hPages = 4, kSlpcPages = 2, kHwspPages = 1, kStatusPages = 1;
constexpr uint64_t kH2gPages = 1, kLrcPages = 4, kRingPages = 1, kBatchPages = 1;
static inline uint64_t PpgttPages(uint64_t b_pages) { return 3 + (b_pages + 511) / 512; }

static inline Layout MakeLayout(uint64_t blob_bytes, uint32_t private_bytes, uint64_t b_pages) {
  Layout l;
  uint64_t at = 0;
  l.ct_desc = at; at += kCtDescPages;
  l.g2h = at; at += kG2hPages;
  l.slpc = at; at += kSlpcPages;
  l.hwsp = at; at += kHwspPages;
  l.status = at; at += kStatusPages;
  l.uc_pages = at;
  l.blob = at; at += Pages(blob_bytes);
  l.ads = at; at += AdsPages(private_bytes);
  l.h2g = at; at += kH2gPages;
  l.lrc = at; at += kLrcPages;
  l.ring = at; at += kRingPages;
  l.batch = at; at += kBatchPages;
  l.ppgtt = at; at += PpgttPages(b_pages);
  l.wc_pages = at - l.uc_pages;
  l.total = at;
  return l;
}

}  // namespace gfxguc

#endif  // KRAKEN_EFI_GFX_GUC_CORE_H_
