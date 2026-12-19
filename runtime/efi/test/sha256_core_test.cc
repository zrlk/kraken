// Host test of sha256_core.h (IMG-B's SHA-256): FIPS 180-4 examples, the
// padding edges, and files named on the command line against their
// sha256sum digests.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "../stub/sha256_core.h"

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
  ksha::Digest(m, n, d);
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
  printf("sha256_core_test: failures %d\n", failures);
  return failures == 0 ? 0 : 1;
}
