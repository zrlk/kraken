// Host test of gfx_ord_x64.asm (assembled as ELF64; System V on both sides):
// each routine on ordinary memory leaves what its comment says.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern "C" {
uint32_t GfxMmioRead32(uint64_t p);
void GfxMmioWrite32(uint64_t p, uint32_t v);
void GfxMmioWrite64(uint64_t p, uint64_t v);
void GfxWcFillSfence(uint64_t dst, uint64_t pattern, uint64_t words);
void GfxFillFlushPage(uint64_t page, uint64_t pattern);
uint32_t GfxFlushRead32(uint64_t p);
void GfxWcCopySfence(uint64_t dst, uint64_t src, uint64_t words);
}

static int failures = 0;

static void Expect(bool ok, const char* what) {
  printf("%s %s\n", ok ? "ok" : "FAIL", what);
  if (!ok) ++failures;
}

static uint64_t A(void* p) { return reinterpret_cast<uint64_t>(p); }

int main() {
  alignas(4096) static uint64_t page[512 + 8];
  memset(page, 0xEE, sizeof page);

  GfxMmioWrite32(A(&page[0]), 0x12345678u);
  Expect(GfxMmioRead32(A(&page[0])) == 0x12345678u && (page[0] >> 32) == 0xEEEEEEEEu, "write32/read32: one dword");
  GfxMmioWrite64(A(&page[1]), 0x0123456789ABCDEFull);
  Expect(page[1] == 0x0123456789ABCDEFull && page[2] == 0xEEEEEEEEEEEEEEEEull, "write64: one quadword");

  GfxWcFillSfence(A(&page[3]), 0x1111222233334444ull, 5);
  bool fill = page[8] == 0xEEEEEEEEEEEEEEEEull && page[2] == 0xEEEEEEEEEEEEEEEEull;
  for (int i = 3; i < 8; ++i) fill = fill && page[i] == 0x1111222233334444ull;
  Expect(fill, "wc fill: exactly count words");

  GfxFillFlushPage(A(page), 0xA5A5A5A5DEADBEEFull);
  bool all = page[512] == 0xEEEEEEEEEEEEEEEEull;
  for (int i = 0; i < 512; ++i) all = all && page[i] == 0xA5A5A5A5DEADBEEFull;
  Expect(all, "fill+flush: the whole page, nothing past it");
  Expect(GfxFlushRead32(A(&page[7])) == 0xDEADBEEFu, "flush+read: the stored value");

  // Copy: exactly count words, the source unchanged, nothing past dst.
  static uint64_t src[513], dst[513 + 2];
  for (int i = 0; i < 513; ++i) src[i] = 0x0101010101010101ull * (uint64_t)(i & 0xFF) ^ (uint64_t)i << 40;
  memset(dst, 0xEE, sizeof dst);
  GfxWcCopySfence(A(&dst[1]), A(src), 1);
  Expect(dst[1] == src[0] && dst[0] == 0xEEEEEEEEEEEEEEEEull && dst[2] == 0xEEEEEEEEEEEEEEEEull, "wc copy: one word");
  memset(dst, 0xEE, sizeof dst);
  GfxWcCopySfence(A(&dst[1]), A(src), 513);
  bool copy = dst[0] == 0xEEEEEEEEEEEEEEEEull && dst[514] == 0xEEEEEEEEEEEEEEEEull;
  for (int i = 0; i < 513; ++i) {
    copy = copy && dst[i + 1] == src[i] && src[i] == (0x0101010101010101ull * (uint64_t)(i & 0xFF) ^ (uint64_t)i << 40);
  }
  Expect(copy, "wc copy: 513 words, source unchanged, nothing past dst");

  printf("%s\n", failures ? "gfx_ord_test: FAIL" : "gfx_ord_test: PASS");
  return failures ? 1 : 0;
}
