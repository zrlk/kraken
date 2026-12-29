/*
 * Kraken EFI stub, x86-64: IMG-B's self-test (build.sh IMGB_SELFTEST=1;
 * imgb_x64.h). Not trusted code: it only calls ImgbBlob, as a unit would,
 * and prints what came back; runtime/efi/imgb_test.sh decides, per build,
 * what each line must say. The two files are tools/imgb/test/IMGBT*.TXT,
 * shipped by tools/imgb/imgb.tsv, whose rows cite the constants below.
 * Lines start "imgb selftest: ". IMGB_NEG=write1-4 (KRAKEN_IMGB_NEG 7-10)
 * then store to the first captured page through its own address (1) and a
 * colour alias (2), or to the index's page the same two ways (3, 4): each
 * must end the run with a page-fault trap frame. The DMA rows (with the
 * virtio-net function, qemu_smoke's NIC): DmarMapIdentity on the function's
 * domain for the first captured page must refuse (the page is outside the
 * domain's range, the device-memory pool). With QEMU's edu device too (its
 * DMA engine; hw/misc/edu.c), edu gets a domain of its own with one
 * writable page of this file's: a DMA write there must land (the rig
 * works), and the same write aimed at the first captured page must be
 * blocked by the IOMMU, with a fault, the bytes unchanged and the file's
 * re-hash equal.
 */
#include <stdint.h>  // clang's own header

#include "debug.h"
#include "dmar_x64.h"  // DmarDomainOf, DmarMapIdentity
#include "imgb_x64.h"
#include "ord_x64.h"   // OrdLoad32/64, OrdStore32/64, CfgRead16/32
#include "pci_x64.h"   // VirtioNetFn, PciFunctionId, EcamFunction, StartBusMastering, MapDeviceRegisters
#include "x64.h"       // disable_interrupts
#include "sha256_core.h"
#include "windows_x64.h"  // kColourShift
#include "x64_mmu.h"

void WaitMsec(uint64_t msecs);  // stub_x64.cc

namespace {

// kImgbT1Hash: IMGBT1.TXT, 6000 bytes.
constexpr uint64_t kImgbT1Bytes = 6000;
constexpr uint8_t kImgbT1Hash[32] = {
    0xea, 0xa4, 0x81, 0xc0, 0x6a, 0xd4, 0x41, 0x94, 0x2b, 0x5a, 0xe8, 0xea, 0x55, 0xb6, 0xc8, 0xf0,
    0x44, 0xac, 0xe9, 0x64, 0x48, 0xfc, 0x17, 0x42, 0xbe, 0xec, 0x0d, 0x2b, 0x94, 0x3f, 0xec, 0x7d};
// kImgbT2Hash: IMGBT2.TXT, 58 bytes.
constexpr uint64_t kImgbT2Bytes = 58;
constexpr uint8_t kImgbT2Hash[32] = {
    0x75, 0xff, 0xe5, 0xc6, 0xbd, 0x5f, 0x6d, 0x21, 0xb8, 0xf9, 0x89, 0x71, 0x1a, 0x69, 0x77, 0xad,
    0x79, 0x29, 0xed, 0x6b, 0x52, 0xc0, 0x88, 0x33, 0x07, 0xb9, 0xcb, 0xf2, 0x94, 0x52, 0x06, 0xbe};

// edu's BAR 0 registers (QEMU docs/specs/edu.rst): the DMA engine's source,
// destination, count and command (bit 0 run, bit 1 direction: 1 from its
// buffer to the bus address); its buffer is at 40000h in its own space.
constexpr uint64_t kEduDmaSrc = 0x80, kEduDmaDst = 0x88, kEduDmaCount = 0x90, kEduDmaCmd = 0x98;
constexpr uint64_t kEduDmaRun = 1, kEduDmaToBus = 2, kEduBuffer = 0x40000;
constexpr uint32_t kPattern = 0x5AA5C33Cu;
alignas(4096) uint8_t gEduPage[4096];  // edu's own page (the stub image, identity-mapped)

bool EduDma(uint64_t bar, uint64_t src, uint64_t dst, uint64_t direction) {
  OrdStore64(reinterpret_cast<uint64_t*>(bar + kEduDmaSrc), src);
  OrdStore64(reinterpret_cast<uint64_t*>(bar + kEduDmaDst), dst);
  OrdStore64(reinterpret_cast<uint64_t*>(bar + kEduDmaCount), 4);
  OrdStore64(reinterpret_cast<uint64_t*>(bar + kEduDmaCmd), kEduDmaRun | direction);
  for (int i = 0; i < 1000; ++i) {
    if ((OrdLoad64(reinterpret_cast<const uint64_t*>(bar + kEduDmaCmd)) & kEduDmaRun) == 0) return true;
    WaitMsec(1);
  }
  return false;
}

// The edu rows (above); file_page is the first captured page of IMGBT1.TXT.
void EduRows(uint64_t file_page) {
  PciFunctionId e = {};
  bool found = false;
  for (uint8_t dev = 0; dev < 32 && !found; ++dev) {
    uint64_t cfg = EcamFunction(0, 0, dev, 0);
    if (cfg != 0 && CfgRead32(reinterpret_cast<volatile uint32_t*>(cfg)) == 0x11E81234u) {
      e = {0, 0, dev, 0};
      found = true;
    }
  }
  if (!found) {
    DisplayString("imgb selftest: N15 edu: no edu device\n");
    return;
  }
  uint64_t cfg = EcamFunction(e.segment, e.bus, e.dev, e.fn);
  uint64_t bar = CfgRead32(reinterpret_cast<volatile uint32_t*>(cfg + 0x10)) & ~0xFull;
  MapDeviceRegisters(bar, bar + 4096);
  // Memory decoding as the firmware left it (it assigned BAR 0); this test
  // writes no config register but Bus Master Enable (StartBusMastering).
  if ((CfgRead16(reinterpret_cast<volatile uint16_t*>(cfg + 4)) & 2) == 0) {
    DisplayString("imgb selftest: N15 edu: memory decoding off\n");
    return;
  }
  uint64_t own = reinterpret_cast<uint64_t>(gEduPage);
  DmarDomain* d = AddDmarFunction(e) ? DmarDomainOf(e) : nullptr;
  if (d == nullptr || !DmarPrepareRange(d, own, own + 4096) || !DmarMapIdentity(d, own, own + 4096, true)) {
    DisplayString("imgb selftest: N15 edu: its page cannot be mapped for it\n");
    return;
  }
  StartBusMastering(e.segment, e.bus, e.dev, e.fn);
  (void)PollDmarFaults("imgb selftest");
  // The pattern into edu's buffer, then back out to its own page: the rig works.
  auto* own_word = reinterpret_cast<uint32_t*>(own);
  OrdStore32(own_word, kPattern);
  bool ok1 = EduDma(bar, own, kEduBuffer, 0);
  OrdStore32(own_word, 0);
  ok1 = ok1 && EduDma(bar, kEduBuffer, own, kEduDmaToBus);
  bool landed = ok1 && OrdLoad32(own_word) == kPattern && PollDmarFaults("imgb selftest") == 0;
  DisplayString(landed ? "imgb selftest: N15 edu DMA to its own page: written\n"
                       : "imgb selftest: N15 edu DMA to its own page: NOT written\n");
  // The same write aimed at the captured page.
  bool refused_map = !DmarMapIdentity(d, file_page, file_page + 4096, true);
  auto* word = reinterpret_cast<const uint32_t*>(file_page);
  uint32_t before = OrdLoad32(word);
  bool done = EduDma(bar, kEduBuffer, file_page, kEduDmaToBus);
  __asm__ volatile("sti" ::: "memory");  // as the interrupt remapping self-test: faults are recorded meanwhile
  WaitMsec(10);
  disable_interrupts();
  uint64_t faults = PollDmarFaults("imgb selftest");
  uint32_t after = OrdLoad32(word);
  uint8_t h[32];
  ksha::Digest(reinterpret_cast<const uint8_t*>(file_page), kImgbT1Bytes, h);
  bool same = true;
  for (int i = 0; i < 32; ++i) same = same && h[i] == kImgbT1Hash[i];
  bool blocked = refused_map && done && faults >= 1 && after == before && before != kPattern && same;
  DisplayString(blocked ? "imgb selftest: N15 edu DMA to a captured page: blocked, faults "
                        : "imgb selftest: N15 edu DMA to a captured page: NOT BLOCKED, faults ");
  DisplayUint64(faults);
  DisplayString(after == before ? ", bytes unchanged" : ", bytes CHANGED");
  DisplayString(same ? ", rehash equal, page " : ", rehash DIFFERENT, page ");
  DisplayHex(file_page, 9);
  DisplayString("\n");
}

void Row(const char* what, bool served) {
  DisplayString("imgb selftest: ");
  DisplayString(what);
  DisplayString(served ? ": served\n" : ": refused\n");
}

}  // namespace

void ImgbSelfTest(bool have_nic, const VirtioNetFn* nic) {
  // The APs check the seal at their start-up, which may still be running.
  for (int i = 0; i < 5000 && !ImgbApsChecked(); ++i) WaitMsec(1);
  DisplayString(ImgbApsChecked() ? "imgb selftest: every AP checked\n" : "imgb selftest: APs NOT all checked\n");
  const uint8_t* p = ImgbBlob("IMGBT1.TXT", kImgbT1Hash, kImgbT1Bytes);
  Row("T1 match", p != nullptr);
  if (p != nullptr) {
    uint8_t d[32];
    ksha::Digest(p, kImgbT1Bytes, d);
    bool same = true;
    for (int i = 0; i < 32; ++i) same = same && d[i] == kImgbT1Hash[i];
    DisplayString(same ? "imgb selftest: T1 rehash: equal\n" : "imgb selftest: T1 rehash: DIFFERENT\n");
    uint64_t e = Leaf4kRaw(reinterpret_cast<uint64_t>(p));
    DisplayString((e & kPteWritable) == 0 ? "imgb selftest: T1 page: read-only\n" : "imgb selftest: T1 page: WRITABLE\n");
    DisplayString(!gHaveNx              ? "imgb selftest: T1 page: no NX on this CPU\n"
                  : (e & kPteXd) != 0 ? "imgb selftest: T1 page: execute-disable\n"
                                      : "imgb selftest: T1 page: EXECUTABLE\n");
  }
  Row("T2 match", ImgbBlob("IMGBT2.TXT", kImgbT2Hash, kImgbT2Bytes) != nullptr);
  uint8_t h[32];
  for (int i = 0; i < 32; ++i) h[i] = kImgbT1Hash[i];
  h[3] ^= 1;  // within the refusal line's sha8
  Row("N1 hash one bit off", ImgbBlob("IMGBT1.TXT", h, kImgbT1Bytes) != nullptr);
  Row("N2 size + 1", ImgbBlob("IMGBT1.TXT", kImgbT1Hash, kImgbT1Bytes + 1) != nullptr);
  Row("N2 size - 1", ImgbBlob("IMGBT1.TXT", kImgbT1Hash, kImgbT1Bytes - 1) != nullptr);
  Row("N3 missing", ImgbBlob("NOSUCH.BIN", kImgbT1Hash, kImgbT1Bytes) != nullptr);
  uint64_t index_page = 0, file_page = 0;
  ImgbTestPages(&index_page, &file_page);
  if (!have_nic) {
    DisplayString("imgb selftest: N15: no virtio-net function\n");
  } else {
    DmarDomain* d = DmarDomainOf({nic->segment, nic->bus, nic->dev, nic->fn});
    bool mapped = d != nullptr && file_page != 0 && DmarMapIdentity(d, file_page, file_page + 4096, true);
    DisplayString(d == nullptr        ? "imgb selftest: N15: the function has no domain\n"
                  : file_page == 0    ? "imgb selftest: N15: no captured page\n"
                  : mapped            ? "imgb selftest: N15 DmarMapIdentity on a captured page: MAPPED\n"
                                      : "imgb selftest: N15 DmarMapIdentity on a captured page: refused\n");
    if (file_page != 0) EduRows(file_page);
  }
  DisplayString("imgb selftest: done\n");
#if KRAKEN_IMGB_NEG >= 7 && KRAKEN_IMGB_NEG <= 10
  uint64_t a = KRAKEN_IMGB_NEG <= 8 ? file_page : index_page;
  if ((KRAKEN_IMGB_NEG & 1) == 0) a |= uint64_t{1} << kColourShift;  // 8, 10: colour 1
  DisplayString("imgb selftest: store to ");
  DisplayHex(a, 12);
  DisplayString("\n");
  if (a != 0) {
    auto* q = reinterpret_cast<uint64_t*>(a);
    OrdStore64(q, OrdLoad64(q));  // the same word back: only the fault can stop it
  }
  DisplayString("imgb selftest: store NOT refused\n");
#endif
}

// One DisplayString per line: the boot CPU prints meanwhile, and whole
// strings do not mix with its output.
void ImgbSelfTestAp() {
  DisplayString(ImgbBlob("IMGBT1.TXT", kImgbT1Hash, kImgbT1Bytes) != nullptr ? "imgb selftest: AP T1 match: served\n"
                                                                             : "imgb selftest: AP T1 match: refused\n");
}
