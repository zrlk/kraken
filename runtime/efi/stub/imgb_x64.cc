/*
 * Kraken EFI stub, x86-64: IMG-B's capture, seal and check (imgb_x64.h;
 * build.sh IMGB=1). Test-only branches: IMGB_NEG (KRAKEN_IMGB_NEG) 1 short
 * (Read asks one byte less), 2 selftest (one SHA-256 self-test vector
 * corrupted), 3 nofs (no file system found), 4 noseal (ImgbSeal does
 * nothing), 5 nordonly (pages left as the firmware mapped them), 6 memtype
 * (the files in EfiBootServicesData pages); 7-10 are the self-test's stores
 * (imgb_selftest_x64.cc); 11 apcheck (the last AP sees another root);
 * 12 postseal (one byte of the first file changed before it is made
 * read-only, which the post-seal re-hash must catch).
 */
#include "imgb_x64.h"

#include <efi.h>
#include <stdint.h>  // clang's own header

#include "debug.h"
#include "devmem_x64.h"  // DevMemPoolRange
#include "ord_x64.h"     // OrdLoad64, OrdStore64, Xadd64
#include "sha256_core.h"
#include "stub.h"         // memset
#include "windows_x64.h"  // kColours, kColourShift
#include "x64.h"
#include "x64_mmu.h"

#ifndef KRAKEN_IMGB_MAX_FILES
#define KRAKEN_IMGB_MAX_FILES 16
#endif
#ifndef KRAKEN_IMGB_MAX_BYTES
#define KRAKEN_IMGB_MAX_BYTES (8ull << 20)
#endif
#ifndef KRAKEN_IMGB_NEG
#define KRAKEN_IMGB_NEG 0
#endif

extern "C" const uint8_t __ImageBase[];
extern "C" uint32_t gCpuCount;  // stub_x64.cc: the CPUs started, set before the APs start

namespace {

constexpr uint64_t kPage = 4096;
constexpr uint64_t kBelow4G = 0xFFFFFFFFull;  // the frames' ceiling, as the stub's own image

struct Entry {
  char name[16];  // 8.3, NUL-terminated
  uint64_t n;     // bytes
  uint8_t h[32];  // SHA-256, taken once at capture
  uint64_t pa;    // first frame (identity address)
  uint64_t pages;
};
struct Index {
  uint64_t count;
  Entry e[KRAKEN_IMGB_MAX_FILES];
};
constexpr uint64_t kIndexPages = (sizeof(Index) + kPage - 1) / kPage;

// The index's page, written only by ImgbCapture, read-only after ImgbSeal.
Index* gIndex = nullptr;
// 0 until ImgbSeal's check passes; ImgbApCheck may put it back to 0.
uint64_t gSealed = 0;
uint64_t gSealCr3 = 0;  // the boot CPU's page-table root at the seal
uint64_t gApArrived = 0;  // APs that reached ImgbApCheck
uint64_t gApWalks = 0;   // APs that reached the walk gate (the first walks)
uint64_t gApPassed = 0;  // APs whose check passed
uint64_t gApFailed = 0;  // APs whose check failed (sticky: the flag stays 0)

void Sha8(const uint8_t h[32]) {
  DisplayHex(uint64_t{h[0]} << 24 | uint64_t{h[1]} << 16 | uint64_t{h[2]} << 8 | h[3], 8);
}

bool Equal(const uint8_t* a, const uint8_t* b, uint64_t n) {
  for (uint64_t i = 0; i < n; ++i) {
    if (a[i] != b[i]) return false;
  }
  return true;
}

bool NameEqual(const char* a, const char* b) {
  for (uint64_t i = 0; i < 16; ++i) {
    if (a[i] != b[i]) return false;
    if (a[i] == 0) return true;
  }
  return false;
}

#if defined(KRAKEN_IMGB_SELFTEST) && KRAKEN_IMGB_SELFTEST
// FIPS 180-4's examples: "abc", the 448-bit message, the empty string.
bool ShaSelfTest() {
  static const char* const kMsg[3] = {"abc", "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq", ""};
  static const uint64_t kLen[3] = {3, 56, 0};
  static const uint8_t kWant[3][32] = {
      {0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22, 0x23,
       0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c, 0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad},
      {0x24, 0x8d, 0x6a, 0x61, 0xd2, 0x06, 0x38, 0xb8, 0xe5, 0xc0, 0x26, 0x93, 0x0c, 0x3e, 0x60, 0x39,
       0xa3, 0x3c, 0xe4, 0x59, 0x64, 0xff, 0x21, 0x67, 0xf6, 0xec, 0xed, 0xd4, 0x19, 0xdb, 0x06, 0xc1},
      {0xe3, 0xb0, 0xc4, 0x42, 0x98, 0xfc, 0x1c, 0x14, 0x9a, 0xfb, 0xf4, 0xc8, 0x99, 0x6f, 0xb9, 0x24,
       0x27, 0xae, 0x41, 0xe4, 0x64, 0x9b, 0x93, 0x4c, 0xa4, 0x95, 0x99, 0x1b, 0x78, 0x52, 0xb8, 0x55}};
  uint64_t bad = 0;
  for (int i = 0; i < 3; ++i) {
    uint8_t d[32];
    ksha::Digest(reinterpret_cast<const uint8_t*>(kMsg[i]), kLen[i], d);
    uint8_t want[32];
    for (int j = 0; j < 32; ++j) want[j] = kWant[i][j];
    if (KRAKEN_IMGB_NEG == 2 && i == 0) want[31] ^= 1;  // IMGB_NEG=selftest
    if (!Equal(d, want, 32)) ++bad;
  }
  DisplayString(bad == 0 ? "imgb: sha256 self-test: ok\n" : "imgb: sha256 self-test: FAILED\n");
  return bad == 0;
}
#endif

// Plain 8.3 (C2): base 1-8 and extension 0-3 characters from the FAT
// short-name set (upper case, digits, $ % ' - _ @ ~ ` ! ( ) { } ^ # &), at
// most one dot, not first. Copies the name as ASCII into out.
bool Name83(const CHAR16* s, char out[16]) {
  uint64_t base = 0, ext = 0, len = 0;
  bool dot = false;
  for (; s[len] != 0; ++len) {
    CHAR16 c = s[len];
    if (len >= 12) return false;
    if (c == '.') {
      if (dot || base == 0) return false;
      dot = true;
    } else {
      bool ok = (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9');
      for (const char* p = "$%'-_@~`!(){}^#&"; *p != 0 && !ok; ++p) ok = c == static_cast<CHAR16>(*p);
      if (!ok) return false;
      if (dot) {
        if (++ext > 3) return false;
      } else if (++base > 8) {
        return false;
      }
    }
    out[len] = static_cast<char>(c);
  }
  out[len] = 0;
  return base > 0 && !(dot && ext == 0);
}

void Refused(const char* name, const char* why) {
  DisplayString("imgb: capture ");
  DisplayString(name);
  DisplayString(" refused: ");
  DisplayString(why);
  DisplayString("\n");
}

void Name16(const CHAR16* s, char out[16]) {  // for the refusal line only
  uint64_t i = 0;
  for (; i < 15 && s[i] != 0; ++i) out[i] = s[i] >= 0x20 && s[i] < 0x7F ? static_cast<char>(s[i]) : '?';
  out[i] = 0;
}

// The stub's own LoadedImage: the one whose ImageBase is ours (efi_main's
// image handle is not kept, and stub.cc stays as it is).
EFI_LOADED_IMAGE_PROTOCOL* OwnLoadedImage(EFI_BOOT_SERVICES* bs) {
  EFI_GUID li_guid = EFI_LOADED_IMAGE_PROTOCOL_GUID;
  UINTN count = 0;
  EFI_HANDLE* handles = nullptr;
  if (EFI_ERROR(bs->LocateHandleBuffer(ByProtocol, &li_guid, nullptr, &count, &handles))) return nullptr;
  EFI_LOADED_IMAGE_PROTOCOL* found = nullptr;
  for (UINTN i = 0; i < count && found == nullptr; ++i) {
    EFI_LOADED_IMAGE_PROTOCOL* li = nullptr;
    if (!EFI_ERROR(bs->HandleProtocol(handles[i], &li_guid, reinterpret_cast<void**>(&li))) && li != nullptr &&
        li->ImageBase == static_cast<const void*>(__ImageBase)) {
      found = li;
    }
  }
  bs->FreePool(handles);
  return found;
}

// \EFI\KRAKEN on the device the stub was loaded from, or nullptr after one line.
EFI_FILE_PROTOCOL* OpenDir(EFI_BOOT_SERVICES* bs) {
  EFI_LOADED_IMAGE_PROTOCOL* li = OwnLoadedImage(bs);
  if (li == nullptr) {
    DisplayString("imgb: capture: no LoadedImage for the stub; no files\n");
    return nullptr;
  }
  EFI_GUID fs_guid = EFI_SIMPLE_FILE_SYSTEM_PROTOCOL_GUID;
  EFI_SIMPLE_FILE_SYSTEM_PROTOCOL* fs = nullptr;
  if (KRAKEN_IMGB_NEG == 3 ||  // IMGB_NEG=nofs
      EFI_ERROR(bs->HandleProtocol(li->DeviceHandle, &fs_guid, reinterpret_cast<void**>(&fs))) || fs == nullptr) {
    DisplayString("imgb: capture: no file system on the boot device; no files\n");
    return nullptr;
  }
  EFI_FILE_PROTOCOL* root = nullptr;
  if (EFI_ERROR(fs->OpenVolume(fs, &root)) || root == nullptr) {
    DisplayString("imgb: capture: the boot volume does not open; no files\n");
    return nullptr;
  }
  EFI_FILE_PROTOCOL* dir = nullptr;
  EFI_STATUS s = root->Open(root, &dir, const_cast<CHAR16*>(reinterpret_cast<const CHAR16*>(u"\\EFI\\KRAKEN")),
                            EFI_FILE_MODE_READ, 0);
  root->Close(root);
  if (EFI_ERROR(s) || dir == nullptr) {
    DisplayString("imgb: capture: no \\EFI\\KRAKEN; no files\n");
    return nullptr;
  }
  return dir;
}

}  // namespace

void ImgbCapture(EFI_SYSTEM_TABLE* st) {
  EFI_BOOT_SERVICES* bs = st->BootServices;
  uint64_t t0 = rdtsc();
#if defined(KRAKEN_IMGB_SELFTEST) && KRAKEN_IMGB_SELFTEST
  if (!ShaSelfTest()) {
    DisplayString("imgb: capture refused: the sha256 self-test failed; no files\n");
    return;
  }
#endif
  EFI_FILE_PROTOCOL* dir = OpenDir(bs);
  if (dir == nullptr) return;
  EFI_PHYSICAL_ADDRESS ia = kBelow4G;
  if (EFI_ERROR(bs->AllocatePages(AllocateMaxAddress, EfiLoaderData, kIndexPages, &ia))) {
    DisplayString("imgb: capture: no page for the index; no files\n");
    dir->Close(dir);
    return;
  }
  Index* index = reinterpret_cast<Index*>(ia);
  memset(index, 0, kIndexPages * kPage);
  uint64_t bytes = 0, refused = 0;
  bool stop = false;
  alignas(8) uint8_t buf[1024];
  while (!stop) {
    UINTN size = sizeof(buf);
    EFI_STATUS s = dir->Read(dir, &size, buf);
    if (EFI_ERROR(s)) {
      // A buffer too small means an entry over 1 KB, which no FAT entry is;
      // the walk cannot step over it, so it ends here.
      DisplayString("imgb: capture: a directory read failed; the rest refused\n");
      ++refused;
      break;
    }
    if (size == 0) break;  // the end of the directory
    const EFI_FILE_INFO* fi = reinterpret_cast<const EFI_FILE_INFO*>(buf);
    const CHAR16* fname = fi->FileName;
    if (fname[0] == '.' && (fname[1] == 0 || (fname[1] == '.' && fname[2] == 0))) continue;
    char name[16];
    if ((fi->Attribute & EFI_FILE_DIRECTORY) != 0) {
      Name16(fname, name);
      Refused(name, "a subdirectory");
      ++refused;
      continue;
    }
    if (!Name83(fname, name)) {
      Name16(fname, name);
      Refused(name, "not a plain 8.3 name");
      ++refused;
      continue;
    }
    uint64_t n = fi->FileSize;
    if (index->count >= KRAKEN_IMGB_MAX_FILES) {
      Refused(name, "over IMGB_MAX_FILES; the rest refused");
      ++refused;
      stop = true;
      continue;
    }
    if (n > KRAKEN_IMGB_MAX_BYTES - bytes) {
      Refused(name, "over IMGB_MAX_BYTES; the rest refused");
      ++refused;
      stop = true;
      continue;
    }
    if (n == 0) {
      Refused(name, "empty");
      ++refused;
      continue;
    }
    uint64_t pages = (n + kPage - 1) / kPage;
    EFI_PHYSICAL_ADDRESS pa = kBelow4G;
    EFI_MEMORY_TYPE type = KRAKEN_IMGB_NEG == 6 ? EfiBootServicesData : EfiLoaderData;  // 6: IMGB_NEG=memtype
    if (EFI_ERROR(bs->AllocatePages(AllocateMaxAddress, type, pages, &pa))) {
      Refused(name, "no pages; the rest refused");
      ++refused;
      stop = true;
      continue;
    }
    uint8_t* p = reinterpret_cast<uint8_t*>(pa);
    memset(p, 0, pages * kPage);
    EFI_FILE_PROTOCOL* f = nullptr;
    UINTN got = KRAKEN_IMGB_NEG == 1 ? n - 1 : n;  // 1: IMGB_NEG=short
    if (EFI_ERROR(dir->Open(dir, &f, const_cast<CHAR16*>(fname), EFI_FILE_MODE_READ, 0)) || f == nullptr) {
      bs->FreePages(pa, pages);
      Refused(name, "does not open");
      ++refused;
      continue;
    }
    bool read_ok = !EFI_ERROR(f->Read(f, &got, p)) && got == n;
    f->Close(f);
    if (!read_ok) {
      bs->FreePages(pa, pages);
      Refused(name, "a short read");
      ++refused;
      continue;
    }
    Entry* e = &index->e[index->count];
    for (int i = 0; i < 16; ++i) e->name[i] = name[i];
    e->n = n;
    e->pa = pa;
    e->pages = pages;
    ksha::Digest(p, n, e->h);  // the capture digest; ImgbSeal hashes the bytes again once they are read-only
    ++index->count;
    bytes += n;
    DisplayString("imgb: captured ");
    DisplayString(name);
    DisplayString(", ");
    DisplayUint64(n);
    DisplayString(" bytes, sha256 ");
    Sha8(e->h);
    DisplayString("\n");
  }
  dir->Close(dir);
  gIndex = index;
  DisplayString("imgb: capture: files ");
  DisplayUint64(index->count);
  DisplayString(", bytes ");
  DisplayUint64(bytes);
  DisplayString(", refused ");
  DisplayUint64(refused);
  DisplayString(", tsc ticks ");
  DisplayUint64(rdtsc() - t0);
  DisplayString("\n");
}

namespace {

// Why the page at pa fails the seal check, or nullptr if it passes.
const char* PageFails(uint64_t pa, uint64_t pool_lo, uint64_t pool_hi) {
  uint64_t e = Leaf4kRaw(pa);
  if ((e & 1) == 0 || (e & 0x000FFFFFFFFFF000ull) != pa) return "missing";
  if ((e & kPteWritable) != 0) return "writable";
  for (uint64_t c = 1; c < kColours; ++c) {
    if (Leaf4kRaw(pa | (c << kColourShift)) != e) return "alias";
  }
  if (pa >= pool_lo && pa < pool_hi) return "devmem";
  if (MemoryMapTypeOf(pa) != EfiLoaderData) return "type";
  return nullptr;
}

// Runs fn(pa) over the index's pages and every captured page.
template <typename F>
void EachPage(F fn) {
  if (gIndex == nullptr) return;
  uint64_t ia = reinterpret_cast<uint64_t>(gIndex);
  for (uint64_t i = 0; i < kIndexPages; ++i) fn(ia + i * kPage);
  for (uint64_t k = 0; k < gIndex->count; ++k) {
    for (uint64_t i = 0; i < gIndex->e[k].pages; ++i) fn(gIndex->e[k].pa + i * kPage);
  }
}

// The seal check (imgb_x64.h): the number of failing pages, each with one line.
uint64_t SealCheck() {
  uint64_t lo = 0, hi = 0, bad = 0;
  DevMemPoolRange(&lo, &hi);
  if ((readcr0() & kCr0Wp) == 0) {
    DisplayString("imgb: seal refused: CR0.WP is clear\n");
    ++bad;
  }
  EachPage([&](uint64_t pa) {
    const char* why = PageFails(pa, lo, hi);
    if (why == nullptr) return;
    if (bad < 4) {
      DisplayString("imgb: seal refused: ");
      DisplayHex(pa, 9);
      DisplayString(" ");
      DisplayString(why);
      DisplayString("\n");
    }
    ++bad;
  });
  return bad;
}

// The post-seal re-hash (imgb_x64.h): every captured file hashed again
// through its identity address, now read-only, and compared with the digest
// taken at capture. The number that differ, each with one line (at most 4),
// then one line with the totals and the time.
uint64_t RehashCheck() {
  if (gIndex == nullptr) return 0;
  uint64_t t0 = rdtsc(), bad = 0, bytes = 0;
  for (uint64_t k = 0; k < gIndex->count; ++k) {
    const Entry& e = gIndex->e[k];
    uint8_t h[32];
    ksha::Digest(reinterpret_cast<const uint8_t*>(e.pa), e.n, h);
    bytes += e.n;
    if (Equal(h, e.h, 32)) continue;
    if (bad < 4) {
      DisplayString("imgb: seal refused: ");
      DisplayString(e.name);
      DisplayString(" changed since capture, sha256 now ");
      Sha8(h);
      DisplayString("\n");
    }
    ++bad;
  }
  DisplayString("imgb: post-seal re-hash: files ");
  DisplayUint64(gIndex->count);
  DisplayString(", bytes ");
  DisplayUint64(bytes);
  DisplayString(", differing ");
  DisplayUint64(bad);
  DisplayString(", tsc ticks ");
  DisplayUint64(rdtsc() - t0);
  DisplayString("\n");
  return bad;
}

}  // namespace

void ImgbSeal() {
  if (KRAKEN_IMGB_NEG == 4) {  // IMGB_NEG=noseal
    DisplayString("imgb: seal skipped (IMGB_NEG=noseal)\n");
    return;
  }
  uint64_t t0 = rdtsc(), pages = 0;
  // No leaf changes unless every page is mapped: SetPageReadOnlyNoExecute
  // PANICs on one that is not. An unmapped page is left so, and the check
  // below refuses it ("missing").
  bool mapped = true;
  EachPage([&](uint64_t pa) {
    uint64_t bytes;
    if (LeafRaw(pa, &bytes) == 0) mapped = false;
    ++pages;
  });
  if (mapped) {
    EachPage([&](uint64_t pa) {
      if (KRAKEN_IMGB_NEG == 12 && gIndex->count != 0 && pa == gIndex->e[0].pa) {  // 12: IMGB_NEG=postseal
        OrdStore64(reinterpret_cast<uint64_t*>(pa), OrdLoad64(reinterpret_cast<uint64_t*>(pa)) ^ 1);  // byte 0, bit 0
        DisplayString("imgb: IMGB_NEG=postseal: one byte of the first file changed before the seal\n");
      }
      if (KRAKEN_IMGB_NEG != 5) SetPageReadOnlyNoExecute(pa);  // 5: IMGB_NEG=nordonly
    });
  }
  uint64_t bad = SealCheck();
  if (bad == 0) bad = RehashCheck();  // the pages are read-only now: what is hashed is what is served
  gSealCr3 = readcr3() & ~0xFFFull;
  if (bad == 0) OrdStore64(&gSealed, 1);
  DisplayString(bad == 0 ? "imgb: sealed: pages " : "imgb: seal refused: every blob refused; pages ");
  DisplayUint64(pages);
  DisplayString(", failing ");
  DisplayUint64(bad);
  DisplayString(", tsc ticks ");
  DisplayUint64(rdtsc() - t0);
  DisplayString("\n");
}

void ImgbApCheck() {
  uint64_t aps = gCpuCount - 1;
  uint64_t root = readcr3() & ~0xFFFull;
  if (Xadd64(&gApArrived, 1) + 1 == aps && KRAKEN_IMGB_NEG == 11) {
    root ^= kPage;  // 11: IMGB_NEG=apcheck, the last AP to arrive sees another root
  }
  // Whole lines, one string each (the boot CPU prints meanwhile).
  const char* why = root != gSealCr3             ? "imgb: seal refused on an AP: another page-table root\n"
                    : (readcr0() & kCr0Wp) == 0 ? "imgb: seal refused on an AP: CR0.WP is clear\n"
                                                : nullptr;
  // The APs share the root (checked just above), so one walk of its leaves
  // covers them all: the first AP here does it.
  uint64_t bad = 0;
  if (why == nullptr && Xadd64(&gApWalks, 1) == 0 && OrdLoad64(&gSealed) != 0) bad = SealCheck();
  if (why != nullptr || bad != 0) {
    OrdStore64(&gSealed, 0);
    Xadd64(&gApFailed, 1);
    DisplayString(why != nullptr ? why : "imgb: seal refused on an AP: the leaves\n");
    return;
  }
  if (Xadd64(&gApPassed, 1) + 1 != aps) return;
  // The last AP to pass: every started AP has run its check. One string, so
  // that the boot CPU's output does not split the line.
  char line[64];
  uint64_t k = 0;
  for (const char* p = "imgb: AP seal check: ok, APs "; *p != 0; ++p) line[k++] = *p;
  char digits[20];  // decimal: the one count on this screen not in hex
  uint64_t nd = 0;
  for (uint64_t v = aps; nd == 0 || v != 0; v /= 10) digits[nd++] = static_cast<char>('0' + v % 10);
  while (nd != 0) line[k++] = digits[--nd];
  line[k++] = '\n';
  line[k] = 0;
  DisplayString(line);
#if defined(KRAKEN_IMGB_SELFTEST) && KRAKEN_IMGB_SELFTEST
  ImgbSelfTestAp();
#endif
}

bool ImgbApsChecked() {
  return OrdLoad64(&gApPassed) + OrdLoad64(&gApFailed) == uint64_t{gCpuCount} - 1;
}

const uint8_t* ImgbBlob(const char* name, const uint8_t h[32], uint64_t n) {
  const char* why = nullptr;
  const Entry* e = nullptr;
  if (OrdLoad64(&gSealed) == 0 || OrdLoad64(&gApFailed) != 0 ||
      OrdLoad64(&gApPassed) != uint64_t{gCpuCount} - 1) {
    why = "unsealed";  // not sealed, or not yet (or not) checked on every AP
  } else {
    for (uint64_t k = 0; gIndex != nullptr && k < gIndex->count && e == nullptr; ++k) {
      if (NameEqual(gIndex->e[k].name, name)) e = &gIndex->e[k];
    }
    if (e == nullptr) {
      why = "missing";
    } else if (e->n != n) {
      why = "size";
    } else if (!Equal(e->h, h, 32)) {
      why = "hash";
    }
  }
  if (why == nullptr) return reinterpret_cast<const uint8_t*>(e->pa);
  DisplayString("imgb: ");
  DisplayString(name);
  DisplayString(" refused: ");
  DisplayString(why);
  DisplayString(", want ");
  Sha8(h);
  DisplayString(" got ");
  if (e != nullptr) {
    Sha8(e->h);
  } else {
    DisplayString("none");
  }
  DisplayString("\n");
  return nullptr;
}

#if defined(KRAKEN_IMGB_SELFTEST) && KRAKEN_IMGB_SELFTEST
void ImgbTestPages(uint64_t* index_page, uint64_t* file_page) {
  *index_page = reinterpret_cast<uint64_t>(gIndex);
  *file_page = gIndex != nullptr && gIndex->count != 0 ? gIndex->e[0].pa : 0;
}
#endif
