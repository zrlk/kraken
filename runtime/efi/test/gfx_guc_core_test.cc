// Host test of gfx_sha256_core.h and gfx_guc_core.h (the GuC test image's
// pure helpers): FIPS 180-4 examples, files named on the command line
// against their sha256sum digests, the CSS size check, the stolen-reserved
// and RMRR containment arithmetic, the window layout and the blob pad.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "../stub/gfx_guc_core.h"
#include "../stub/gfx_sha256_core.h"

static int failures = 0;

static void Expect(bool ok, const char* what) {
  printf("%s %s\n", ok ? "ok" : "FAIL", what);
  if (!ok) ++failures;
}

static void Hex(const uint8_t d[32], char out[65]) {
  for (int i = 0; i < 32; ++i) snprintf(out + 2 * i, 3, "%02x", d[i]);
}

static bool DigestIs(const uint8_t* m, uint64_t n, const char* want) {
  uint8_t d[32];
  char h[65];
  gfxsha::Digest(m, n, d);
  Hex(d, h);
  return strcmp(h, want) == 0;
}

static uint8_t* ReadFile(const char* path, uint64_t* n) {
  FILE* f = fopen(path, "rb");
  if (f == nullptr) return nullptr;
  fseek(f, 0, SEEK_END);
  long len = ftell(f);
  fseek(f, 0, SEEK_SET);
  uint8_t* b = (uint8_t*)malloc(len > 0 ? (size_t)len : 1);
  *n = fread(b, 1, (size_t)len, f) == (size_t)len ? (uint64_t)len : ~0ull;
  fclose(f);
  return b;
}

static void Put32(uint8_t* b, int dw, uint32_t v) {
  for (int i = 0; i < 4; ++i) b[4 * dw + i] = (uint8_t)(v >> (8 * i));
}

int main(int argc, char** argv) {
  // FIPS 180-4 examples (NIST CSRC SHA256.pdf, SHA2_Additional): "", "abc",
  // the 448-bit message, 1 000 000 x "a"; plus the 55/56/63/64-byte padding
  // edges against Python hashlib values.
  Expect(DigestIs((const uint8_t*)"", 0, "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
         "sha256 empty");
  Expect(DigestIs((const uint8_t*)"abc", 3, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
         "sha256 abc");
  const char* m448 = "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq";
  Expect(DigestIs((const uint8_t*)m448, 56, "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"),
         "sha256 448-bit message");
  static uint8_t ma[1000000];
  memset(ma, 'a', sizeof ma);
  Expect(DigestIs(ma, sizeof ma, "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"),
         "sha256 1000000 x a");
  Expect(DigestIs(ma, 55, "9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318"), "sha256 55 x a");
  Expect(DigestIs(ma, 56, "b35439a4ac6f0948b6d6f9e3c6af0f5f590ce20f1bde7090ef7970686ec6738a"), "sha256 56 x a");
  Expect(DigestIs(ma, 63, "7d3e74a05d7db15bce4ad9ec0658ea98e3f06eeecf16b4c6fff2da457ddc2f34"), "sha256 63 x a");
  Expect(DigestIs(ma, 64, "ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb"), "sha256 64 x a");

  // Files: argv pairs FILE HEX (the script passes sha256sum's digest).
  for (int i = 1; i + 1 < argc; i += 2) {
    uint64_t n = 0;
    uint8_t* b = ReadFile(argv[i], &n);
    char what[96];
    snprintf(what, sizeof what, "sha256 file %d (%llu bytes) = sha256sum", (i + 1) / 2, (unsigned long long)n);
    Expect(b != nullptr && n != ~0ull && DigestIs(b, n, argv[i + 1]), what);
    free(b);
  }

  // CSS: a fake header with the board blob's shape (header_dw 161, key 64,
  // modulus 64, exponent 1), uCode 334976 bytes: total 335360.
  static uint8_t css[335360 + 8];
  memset(css, 0, sizeof css);
  Put32(css, 1, 161);
  Put32(css, 6, 161 + 334976 / 4);
  Put32(css, 7, 64);
  Put32(css, 8, 64);
  Put32(css, 9, 1);
  Put32(css, 30, 8392704);
  gfxguc::Css c;
  Expect(gfxguc::CssParse(css, 335360, &c) == 0 && c.ucode_bytes == 334976 && c.rsa_bytes == 256,
         "css: 128 + uCode + RSA = n accepted");
  Expect(gfxguc::CssParse(css, 335364, &c) == 5, "css: n 4 bytes larger refused");
  Expect(gfxguc::CssParse(css, 335356, &c) == 5, "css: n 4 bytes smaller refused");
  Expect(gfxguc::CssParse(css, 127, &c) == 1, "css: shorter than the header refused");
  Put32(css, 7, 65);
  Put32(css, 1, 162);
  Put32(css, 6, 162 + 334976 / 4);
  Expect(gfxguc::CssParse(css, 335364, &c) == 4, "css: RSA key of 65 dwords refused");
  Put32(css, 7, 64);
  Put32(css, 1, 161);
  Put32(css, 6, 100);
  Expect(gfxguc::CssParse(css, 335360, &c) == 3, "css: size_dw below header_dw refused");
  Put32(css, 1, 170);
  Put32(css, 6, 170 + 334976 / 4);
  Expect(gfxguc::CssParse(css, 335360, &c) == 2, "css: header proper not 128 bytes refused");

  // Stolen reserved, in bytes: DSM 60 MiB at 0x7c800000 (the board's), reserved
  // 1, 2, 4 and 8 MiB fields; the WOPCM the kit programs is 1 MiB.
  const uint64_t dsm = 0x7c800000ull, dsm_bytes = 60ull << 20, wopcm = 1ull << 20;
  const uint64_t top2 = dsm + dsm_bytes - (2ull << 20);
  Expect(gfxguc::RsvOk(top2 | (1u << 7) | 1, dsm, dsm_bytes, wopcm) == 0, "rsv: 2 MiB at the top accepted");
  Expect(gfxguc::RsvBytes(top2 | (1u << 7)) == (2ull << 20) && gfxguc::RsvBase(top2 | 0xff) == top2,
         "rsv: base and size fields");
  Expect(gfxguc::RsvOk(top2 | (1u << 7), dsm, dsm_bytes, wopcm) == 1, "rsv: bit 0 clear refused");
  Expect(gfxguc::RsvOk((dsm - (1ull << 20)) | 1, dsm, dsm_bytes, wopcm) == 2,
         "rsv: base below the stolen memory refused (no clamp)");
  Expect(gfxguc::RsvOk((top2 + (1ull << 20)) | (1u << 7) | 1, dsm, dsm_bytes, wopcm) == 2,
         "rsv: range past the stolen memory end refused");
  Expect(gfxguc::RsvOk((dsm + dsm_bytes) | 1, dsm, dsm_bytes, wopcm) == 2, "rsv: base at the end refused");
  Expect(gfxguc::RsvOk((dsm + dsm_bytes - (1ull << 20)) | 1, dsm, dsm_bytes, wopcm) == 0,
         "rsv: 1 MiB exact fit at the top accepted");
  Expect(gfxguc::RsvOk((dsm + dsm_bytes - (1ull << 20)) | 1, dsm, dsm_bytes, 2ull << 20) == 3,
         "rsv: smaller than the WOPCM refused");
  Expect(gfxguc::Overlaps(10, 20, 19, 30) && !gfxguc::Overlaps(10, 20, 20, 30) && !gfxguc::Overlaps(20, 30, 10, 20),
         "overlap: half-open edges");

  // RMRR containment, inclusive limit.
  Expect(gfxguc::RangeInside(0x1000, 0x3000, 0x1000, 0x2fff), "rmrr: hi - 1 = limit accepted");
  Expect(!gfxguc::RangeInside(0x1000, 0x3001, 0x1000, 0x2fff), "rmrr: hi - 1 = limit + 1 refused");
  Expect(!gfxguc::RangeInside(0xfff, 0x2000, 0x1000, 0x2fff), "rmrr: lo below base refused");
  Expect(!gfxguc::RangeInside(0x2000, 0x2000, 0x1000, 0x2fff), "rmrr: empty range refused");

  // Layout: disjoint, ordered, UC part first; the board blob gives T 2183.
  gfxguc::Layout l = gfxguc::MakeLayout(335360, 8392704, 2025);
  bool ordered = l.ct_desc == 0 && l.g2h == 1 && l.slpc == 5 && l.hwsp == 7 && l.status == 8 && l.uc_pages == 9 &&
                 l.blob == 9 && l.ads == l.blob + 82 && l.h2g == l.ads + gfxguc::AdsPages(8392704) &&
                 l.lrc == l.h2g + 1 && l.ring == l.lrc + 4 && l.batch == l.ring + 1 && l.ppgtt == l.batch + 1 &&
                 l.total == l.ppgtt + 3 + 4 && l.wc_pages + l.uc_pages == l.total;
  Expect(ordered, "layout: fixed order, disjoint, UC part first");
  printf("layout T %llu (ADS %llu pages)\n", (unsigned long long)l.total,
         (unsigned long long)gfxguc::AdsPages(8392704));
  Expect(l.total == 2183, "layout: T for the board blob and a 2025-page buffer B");

  // The pad: a 13-byte blob is linked as 16 bytes, zero past n; the
  // kit hashes n bytes and copies Ceil8(n) / 8 words.
  const uint8_t orig[13] = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13};
  uint8_t padded[16] = {0};
  memcpy(padded, orig, 13);
  uint8_t d1[32], d2[32];
  gfxsha::Digest(orig, 13, d1);
  gfxsha::Digest(padded, 13, d2);
  Expect(memcmp(d1, d2, 32) == 0 && gfxguc::Ceil8(13) == 16 && gfxguc::Ceil8(13) / 8 == 2 && gfxguc::Ceil8(16) == 16,
         "pad: hash over n of the padded copy = the original's; 2 words");

  printf("%s\n", failures ? "gfx_guc_core_test: FAIL" : "gfx_guc_core_test: PASS");
  return failures ? 1 : 0;
}
