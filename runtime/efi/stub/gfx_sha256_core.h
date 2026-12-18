/*
 * Kraken EFI stub: SHA-256 (FIPS 180-4 section 6.2) for the GuC test image
 * (BOARD_GFX_GUC=1, build.sh; gfx_guc_x64.inc checks the linked blob's hash
 * against the build-time pin before any GT write). Header only, pure: no
 * I/O, no allocation, no ordering, so that
 * runtime/efi/test/gfx_guc_core_test.cc compiles it for the host and
 * checks it against FIPS 180-4's examples, sha256sum, and
 * Scc/Cert/Sha256.lean on the same inputs.
 *
 * The constants: K is FIPS 180-4 section 4.2.2, the initial hash value
 * FIPS 180-4 section 5.3.3; the same as Scc/Cert/Sha256.lean's k and h0.
 */
#ifndef KRAKEN_EFI_GFX_SHA256_CORE_H_
#define KRAKEN_EFI_GFX_SHA256_CORE_H_

#include <stdint.h>

namespace gfxsha {

static inline uint32_t Rotr(uint32_t x, unsigned n) { return (x >> n) | (x << (32 - n)); }

static inline void Block(uint32_t h[8], const uint8_t* m) {
  static const uint32_t kK[64] = {
      0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u,
      0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
      0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u,
      0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
      0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu,
      0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
      0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u,
      0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
      0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u,
      0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
      0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u,
      0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
      0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u,
      0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
      0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u,
      0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u};
  uint32_t w[64];
  for (int t = 0; t < 16; ++t) {
    w[t] = (uint32_t)m[4 * t] << 24 | (uint32_t)m[4 * t + 1] << 16 | (uint32_t)m[4 * t + 2] << 8 |
           (uint32_t)m[4 * t + 3];
  }
  for (int t = 16; t < 64; ++t) {
    uint32_t s0 = Rotr(w[t - 15], 7) ^ Rotr(w[t - 15], 18) ^ (w[t - 15] >> 3);
    uint32_t s1 = Rotr(w[t - 2], 17) ^ Rotr(w[t - 2], 19) ^ (w[t - 2] >> 10);
    w[t] = w[t - 16] + s0 + w[t - 7] + s1;
  }
  uint32_t a = h[0], b = h[1], c = h[2], d = h[3], e = h[4], f = h[5], g = h[6], k = h[7];
  for (int t = 0; t < 64; ++t) {
    uint32_t t1 = k + (Rotr(e, 6) ^ Rotr(e, 11) ^ Rotr(e, 25)) + ((e & f) ^ (~e & g)) + kK[t] + w[t];
    uint32_t t2 = (Rotr(a, 2) ^ Rotr(a, 13) ^ Rotr(a, 22)) + ((a & b) ^ (a & c) ^ (b & c));
    k = g;
    g = f;
    f = e;
    e = d + t1;
    d = c;
    c = b;
    b = a;
    a = t1 + t2;
  }
  h[0] += a;
  h[1] += b;
  h[2] += c;
  h[3] += d;
  h[4] += e;
  h[5] += f;
  h[6] += g;
  h[7] += k;
}

/* out = SHA-256 of the n bytes at m (big-endian digest bytes). */
static inline void Digest(const uint8_t* m, uint64_t n, uint8_t out[32]) {
  uint32_t h[8] = {0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au, 0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u};
  uint64_t full = n / 64;
  for (uint64_t i = 0; i < full; ++i) Block(h, m + 64 * i);
  /* The tail, the 0x80 byte, zeros and the 64-bit bit length (FIPS 180-4 section 5.1.1):
   * one block, or two when the tail leaves fewer than 9 bytes. */
  uint8_t last[128] = {0};
  uint64_t r = n - 64 * full;
  for (uint64_t i = 0; i < r; ++i) last[i] = m[64 * full + i];
  last[r] = 0x80;
  uint64_t blocks = r < 56 ? 1 : 2;
  uint64_t bits = n << 3;
  for (int i = 0; i < 8; ++i) last[64 * blocks - 1 - i] = (uint8_t)(bits >> (8 * i));
  for (uint64_t i = 0; i < blocks; ++i) Block(h, last + 64 * i);
  for (int i = 0; i < 8; ++i) {
    out[4 * i] = (uint8_t)(h[i] >> 24);
    out[4 * i + 1] = (uint8_t)(h[i] >> 16);
    out[4 * i + 2] = (uint8_t)(h[i] >> 8);
    out[4 * i + 3] = (uint8_t)h[i];
  }
}

}  // namespace gfxsha

#endif  // KRAKEN_EFI_GFX_SHA256_CORE_H_
