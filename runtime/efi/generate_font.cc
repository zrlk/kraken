// Converts a GNU Unifont .hex font (on standard input) into the stub's font
// tables, with the C library only: no C++ standard library header and no
// libstdc++ at link (build.sh passes -nostdlib++), so the tool builds with
// any host clang++ whose C headers work, whatever C++ library is installed.
//
// Usage: generate_font OFFSETS_OUT BITS_OUT < unifont_all-17.0.05.hex
//   (runtime/efi/build.sh pipes in the gunzipped
//   runtime/efi/stub/unifont_all-17.0.05.hex.gz)
//
// Input: one glyph per line, "CODEPOINT:BITMAP" in hex, code points
// ascending; BITMAP is 32 hex digits (8x16 pixels, 16 bytes) or 64 (16x16,
// 32 bytes), one byte per two digits, rows top to bottom.
//
// Output, little-endian:
//   OFFSETS_OUT: uint64 run count, uint64 largest code point, then per run
//     uint32 first code point, uint32 offset into BITS_OUT of its first
//     glyph, with bit 31 set for a run of 16x16 glyphs.
//   BITS_OUT: the glyph bitmaps, back to back.
// A run is a maximal sequence of consecutive code points of the same width,
// so the glyph of code point c in the run starting at s is at
// offset + (c - s) * (16 or 32). make_binaries.cpp started runs only at a
// change of width; this also starts one after each gap in the code points
// (the file skips unassigned ranges), where that arithmetic would otherwise
// land on the wrong glyph. The format is the same.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

namespace {

// A growable byte buffer (realloc); the tool exits on allocation failure.
struct Buf {
  unsigned char* data = nullptr;
  size_t size = 0;
  size_t cap = 0;
};

void Put(Buf* b, unsigned char c) {
  if (b->size == b->cap) {
    size_t cap = b->cap != 0 ? 2 * b->cap : 4096;
    unsigned char* data = static_cast<unsigned char*>(realloc(b->data, cap));
    if (data == nullptr) {
      fprintf(stderr, "out of memory\n");
      exit(1);
    }
    b->data = data;
    b->cap = cap;
  }
  b->data[b->size++] = c;
}

// Little-endian, the low n bytes of v.
void PutLe(Buf* b, uint64_t v, int n) {
  for (int i = 0; i < n; i++) Put(b, static_cast<unsigned char>(v >> (8 * i)));
}

int HexDigit(char c) {
  if (c >= '0' && c <= '9') return c - '0';
  if (c >= 'a' && c <= 'f') return c - 'a' + 10;
  if (c >= 'A' && c <= 'F') return c - 'A' + 10;
  return -1;
}

// s[0, n) as hex digits only, no sign or prefix, value below 2^32.
bool ParseHex(const char* s, size_t n, uint32_t* out) {
  if (n == 0) return false;
  uint64_t v = 0;
  for (size_t i = 0; i < n; i++) {
    int d = HexDigit(s[i]);
    if (d < 0) return false;
    v = v * 16 + static_cast<uint64_t>(d);
    if (v > 0xFFFFFFFFu) return false;
  }
  *out = static_cast<uint32_t>(v);
  return true;
}

bool WriteFile(const char* path, const void* data, size_t size) {
  FILE* f = fopen(path, "wb");
  if (!f) {
    perror(path);
    return false;
  }
  bool ok = fwrite(data, 1, size, f) == size;
  ok = fclose(f) == 0 && ok;
  if (!ok) perror(path);
  return ok;
}

}  // namespace

int main(int argc, char** argv) {
  if (argc != 3) {
    fprintf(stderr, "usage: %s OFFSETS_OUT BITS_OUT < font.hex\n", argv[0]);
    return 2;
  }
  int narrow = 0;
  int wide = 0;
  Buf runs;  // per run: uint32 first code point, uint32 offset (little-endian)
  size_t n_runs = 0;
  Buf bits;
  size_t last_size = 0;
  uint64_t max_char = 0;
  bool first = true;
  char* line = nullptr;
  size_t line_cap = 0;
  ssize_t got;
  for (int line_no = 1; (got = getline(&line, &line_cap, stdin)) >= 0;
       line_no++) {
    size_t len = static_cast<size_t>(got);
    if (len != 0 && line[len - 1] == '\n') len--;
    if (len != 0 && line[len - 1] == '\r') len--;
    if (len == 0) continue;
    const char* colon = static_cast<const char*>(memchr(line, ':', len));
    uint32_t char_val;
    if (colon == nullptr ||
        !ParseHex(line, static_cast<size_t>(colon - line), &char_val)) {
      fprintf(stderr, "line %d: bad char code\n", line_no);
      return 1;
    }
    if (!first && char_val <= max_char) {
      fprintf(stderr, "line %d: code point %X not ascending\n", line_no,
              char_val);
      return 1;
    }
    const char* glyph = colon + 1;
    size_t glyph_len = len - static_cast<size_t>(glyph - line);
    if (glyph_len == 32) {
      narrow++;
    } else if (glyph_len == 64) {
      wide++;
    } else {
      fprintf(stderr, "line %d: weird length: %zu\n", line_no, glyph_len);
      return 1;
    }
    if (first || glyph_len != last_size || char_val != max_char + 1) {
      PutLe(&runs, char_val, 4);
      PutLe(&runs, (glyph_len == 64 ? 0x80000000u : 0) | bits.size, 4);
      n_runs++;
    }
    first = false;
    last_size = glyph_len;
    max_char = char_val;
    for (size_t b = 0; b < glyph_len; b += 2) {
      uint32_t out;
      if (!ParseHex(glyph + b, 2, &out)) {
        fprintf(stderr, "line %d: weird character data\n", line_no);
        return 1;
      }
      Put(&bits, static_cast<unsigned char>(out));
    }
  }
  free(line);
  if (ferror(stdin)) {
    perror("standard input");
    return 1;
  }
  if (first) {
    fprintf(stderr, "no glyphs on standard input\n");
    return 1;
  }
  if (bits.size >= 0x80000000) {
    fprintf(stderr, "font too large: %zu bytes of bitmaps\n", bits.size);
    return 1;
  }
  fprintf(stderr, "%d single-width, %d chonks, %zu runs, %zu bytes\n", narrow,
          wide, n_runs, bits.size);

  Buf table;
  PutLe(&table, n_runs, 8);
  PutLe(&table, max_char, 8);
  for (size_t i = 0; i < runs.size; i++) Put(&table, runs.data[i]);
  return WriteFile(argv[1], table.data, table.size) &&
                 WriteFile(argv[2], bits.data, bits.size)
             ? 0
             : 1;
}
