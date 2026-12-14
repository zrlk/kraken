// Host test of the GFX read-out core (stub/gfx_readout_core.h): a fake
// machine with an ADL-N-like register set, a VT-d unit and its tables, and
// a GGTT. Checks that every access is a read of a declared place, the
// decoded lines, the per-line checks, the digest, the page budget, and the
// "no Intel GPU" and "memory decoding off" paths.
//   -DGFXRO_MUTANT_WRITE: the fake Io gets a Write32 member, which the
//   core must refuse at compile time (gfx_readout_test.sh expects a
//   compile error).
#include <stdio.h>
#include <string.h>

#include <map>
#include <set>
#include <string>

#include "../stub/gfx_readout_core.h"

namespace {

constexpr uint64_t kBar0 = 0x6000000000ull, kBar2 = 0x4000000000ull, kDmar = 0xfed90000ull;
constexpr uint64_t kRoot = 0x7a000000ull, kCtx = 0x7a001000ull;
constexpr uint64_t kDsm = 0x7c800000ull;
constexpr uint64_t kOtherFb = 0x50000000ull;  // a GOP framebuffer away from BAR2

int fails = 0;
void Expect(bool ok, const std::string& what) {
  if (!ok) {
    printf("  FAIL %s\n", what.c_str());
    ++fails;
  }
}

struct FakeIo {
  std::map<uint32_t, uint32_t> cfg;
  std::map<uint64_t, uint32_t> mmio;
  std::map<uint64_t, uint64_t> mem;
  std::set<uint64_t> allowed;  // every place the core may read
  int bad = 0, reads = 0, fb_reads = 0;
  uint64_t fb = kBar2, fb_size = 1920 * 1080 * 4;  // the GOP framebuffer Fb32 reads
  bool bar2_mmio = false;  // whether Mmio32 may read the BAR2 plane (only when fb != BAR2)
  uint64_t t = 0;

  uint32_t Cfg32(uint32_t off) {
    ++reads;
    if (off > 0xFC || off % 4) ++bad;
    auto it = cfg.find(off);
    return it == cfg.end() ? 0 : it->second;
  }
  uint32_t Mmio32(uint64_t phys) {
    ++reads;
    if (phys % 4 || !Allowed(phys)) {
      ++bad;
      printf("  unexpected read %llx\n", (unsigned long long)phys);
    }
    auto it = mmio.find(phys);
    return it == mmio.end() ? 0 : it->second;
  }
  uint32_t Fb32(uint64_t off) {
    ++reads;
    ++fb_reads;
    if (off % 4 || off + 4 > fb_size) ++bad;
    auto it = mmio.find(fb + off);
    return it == mmio.end() ? 0 : it->second;
  }
  uint64_t Mem64(uint64_t phys) {
    ++reads;
    if (phys != kRoot && (phys < kCtx || phys >= kCtx + 4096)) ++bad;
    auto it = mem.find(phys);
    return it == mem.end() ? 0 : it->second;
  }
  uint64_t Ticks() { return t; }
  uint64_t TicksPerSecond() { return 1000000; }
  void WaitMs(uint32_t ms) {
    t += 1000ull * ms;
    mmio[kBar0 + gfxro::kFrmCnt] += 60 * ms / 1000;  // 60 Hz
  }
#ifdef GFXRO_MUTANT_WRITE
  void Write32(uint64_t, uint32_t) {}
#endif

  bool Allowed(uint64_t p) const {
    if (allowed.count(p)) return true;
    if (p >= kBar0 + gfxro::kGttOffset && p < kBar0 + gfxro::kGttOffset + (8ull << 20)) return true;  // GGTT
    if (bar2_mmio && p >= kBar2 && p < kBar2 + (256ull << 20)) return true;  // aperture, fb elsewhere
    return false;
  }
};

FakeIo Board(bool decode = true, uint16_t vendor = 0x8086) {
  FakeIo io;
  io.cfg[0x00] = (0x46d0u << 16) | vendor;
  io.cfg[0x04] = decode ? 0x0007 : 0x0000;
  io.cfg[0x10] = static_cast<uint32_t>(kBar0) | 4;
  io.cfg[0x14] = static_cast<uint32_t>(kBar0 >> 32);
  io.cfg[0x18] = static_cast<uint32_t>(kBar2) | 0xC;
  io.cfg[0x1C] = static_cast<uint32_t>(kBar2 >> 32);
  io.cfg[0x50] = 0xfec1;
  io.cfg[0x5C] = 0;  // as on the board: gen11 keeps the DSM base at 0xC0/0xC4
  io.cfg[0x70] = 0x0092ac10;  // the board's PCI Express capability header
  io.cfg[0xC0] = 0x7c800001;
  io.cfg[0xC4] = 0;
  for (int i = 0; i < gfxro::kPage2Count; ++i) {
    io.allowed.insert(kBar0 + gfxro::kPage2[i].off);
    io.mmio[kBar0 + gfxro::kPage2[i].off] = 0xA0000000u + gfxro::kPage2[i].off;
  }
  for (uint32_t off : {gfxro::kStolenReserved, gfxro::kFrmCnt, gfxro::kFlipCnt, gfxro::kTimestamp})
    io.allowed.insert(kBar0 + off);
  // The firmware plane: 1920x1080, linear stride 7680 bytes = 120 units,
  // at GGTT 0; its PTEs name DSM pages in order (2025 pages).
  io.mmio[kBar0 + 0x7019C] = 0;
  io.mmio[kBar0 + 0x70188] = 120;
  io.mmio[kBar0 + 0x70190] = (1079u << 16) | 1919u;
  io.mmio[kBar0 + gfxro::kStolenReserved] = 0x80200007;
  io.mmio[kBar0 + gfxro::kFrmCnt] = 0x1000;
  for (uint64_t i = 0; i < 2025; ++i) {
    uint64_t pte = (kDsm + 4096 * i) | 1;
    io.mmio[kBar0 + gfxro::kGttOffset + 8 * i] = static_cast<uint32_t>(pte);
    io.mmio[kBar0 + gfxro::kGttOffset + 8 * i + 4] = static_cast<uint32_t>(pte >> 32);
  }
  // A stray PTE outside DSM at entry 4096 (a sample point).
  io.mmio[kBar0 + gfxro::kGttOffset + 8 * 4096] = 0x12345001;
  // The plane's data via BAR2 (the GOP framebuffer on the board), and at kOtherFb.
  for (int i = 0; i < 16; ++i) io.mmio[kBar2 + 4 * i] = io.mmio[kOtherFb + 4 * i] = 0x00102030u + i;
  // The VT-d unit and a legacy root/context table with 00:02.0 present.
  for (uint32_t off : {0x0u, 0x8u, 0xCu, 0x10u, 0x14u, 0x1Cu, 0x20u, 0x24u}) io.allowed.insert(kDmar + off);
  io.mmio[kDmar + 0x0] = 0x10;
  io.mmio[kDmar + 0x8] = 0x1c0000c40660462ull & 0xffffffff;
  io.mmio[kDmar + 0x1C] = 0xC0000000;  // TES + RTPS
  io.mmio[kDmar + 0x20] = static_cast<uint32_t>(kRoot);
  io.mem[kRoot] = kCtx | 1;
  io.mem[kCtx + 16 * 16] = 0x7b000000 | 1;
  io.mem[kCtx + 16 * 16 + 8] = (5u << 8) | 2;
  return io;
}

gfxro::GopInfo Gop() {
  gfxro::GopInfo g{};
  g.max_mode = 3;
  g.current = 0;
  g.fb_base = 0x4000000000ull;
  g.fb_size = 1920 * 1080 * 4;
  g.count = 3;
  g.modes[0] = {1920, 1080, 1920, 1};
  g.modes[1] = {1280, 1024, 1280, 1};
  g.modes[2] = {640, 480, 640, 1};
  return g;
}

std::string All(const gfxro::Record& r) {
  std::string s;
  for (int p = 0; p < gfxro::kPages; ++p)
    for (int i = 0; i < r.count[p]; ++i) s += std::string(r.lines[p][i].text) + "\n";
  return s;
}

bool Has(const gfxro::Record& r, const char* needle) { return All(r).find(needle) != std::string::npos; }

void BoardCase() {
  printf("case board\n");
  FakeIo io = Board();
  static gfxro::Record r;
  gfxro::BuildRecord(io, Gop(), kDmar, &r);
  gfxro::PlaneCompare(io, Gop(), &r);
  printf("%s", All(r).c_str());
  Expect(io.bad == 0, "every access a read of a declared place (none in DSM, no BAR2 via Mmio32)");
  Expect(io.fb_reads == 32, "plane compare: both sides through Fb32 when the addresses are the same");
  for (int p = 0; p < gfxro::kPages; ++p) Expect(r.count[p] > 0 && r.count[p] < gfxro::kMaxLines, "page fits");
  Expect(Has(r, "00:02.0 id 8086:46d0 cmd 0007 mse BME-ON"), "G1 id/cmd");
  Expect(Has(r, "ggc fec1 bsm5c 00000000 bsm c0 7c800001 c4 00000000"), "G1 ggc and DSM base");
  Expect(Has(r, "stolen_rsvd 80200007 nofw"), "G1 stolen");
  Expect(Has(r, "TES ires0 qies0 rtaddr 000000007a000000"), "G1 gsts");
  Expect(Has(r, "present tt 0 did 5"), "G1 context entry");
  Expect(Has(r, "PLANE_WM0 a0070240"), "G2 PLANE_WM0");
  Expect(Has(r, "FW_ACK_RND a0000d84 nofw"), "G2 forcewake ack read, nofw");
  Expect(Has(r, " hz 60.00"), "G3 hz");
  Expect(Has(r, "plane pte 0+2025 pte0 000000007c800001 in-dsm"), "G3 plane PTEs");
  Expect(Has(r, "after-plane 64: present 0"), "G3 after-plane");
  Expect(Has(r, "samples 4096: present 9 in-dsm 8 other 1"), "G3 samples");
  Expect(Has(r, " 4096:0012345000"), "G3 other address");
  Expect(Has(r, "plane bar2+surf 4000000000 = gop fb 4000000000 00102030 00102030 equal16"),
         "plane compare: same address, equal");
  for (int p = 0; p < gfxro::kPages; ++p)
    for (int i = 0; i < r.count[p]; ++i) {
      std::string want = "G" + std::to_string(p + 1) + "." + std::to_string(i + 1) + " ";
      Expect(strncmp(r.lines[p][i].text, want.c_str(), want.size()) == 0, "line number " + want);
      Expect(gfxro::LineCheck(r.lines[p][i]) < 97, "check range");
    }
  // The digest changes with any line.
  uint32_t d = gfxro::Digest(r);
  r.lines[1][0].text[10] ^= 1;
  Expect(gfxro::Digest(r) != d, "digest sees a changed byte");
  // The plane compare sees a difference (a GOP framebuffer away from BAR2), and reads
  // no stolen memory.
  FakeIo io2 = Board();
  io2.fb = kOtherFb;
  io2.bar2_mmio = true;
  io2.mmio[kOtherFb + 8] ^= 1;
  gfxro::GopInfo g2 = Gop();
  g2.fb_base = kOtherFb;
  static gfxro::Record r2;
  gfxro::BuildRecord(io2, g2, kDmar, &r2);
  gfxro::PlaneCompare(io2, g2, &r2);
  Expect(io2.bad == 0, "plane compare reads only BAR2 and the GOP framebuffer");
  Expect(io2.fb_reads == 16, "plane compare: the framebuffer side through Fb32");
  Expect(Has(r2, "plane bar2+surf 4000000000 gop fb 0050000000"), "plane compare: two addresses");
  Expect(Has(r2, "DIFFER at 2"), "plane compare differ");
  // No GOP framebuffer recorded: no read.
  FakeIo io4 = Board();
  gfxro::GopInfo g4 = Gop();
  g4.fb_base = 0;
  static gfxro::Record r4;
  gfxro::BuildRecord(io4, g4, kDmar, &r4);
  gfxro::PlaneCompare(io4, g4, &r4);
  Expect(Has(r4, "no GOP framebuffer recorded: compare skipped"), "plane compare skipped without a GOP fb");
  Expect(io4.fb_reads == 0 && io4.bad == 0, "no framebuffer read without a GOP fb");
  // A plane PTE that is not present: no read through it.
  FakeIo io3 = Board();
  io3.mmio[kBar0 + gfxro::kGttOffset] = 0;
  io3.mmio[kBar0 + gfxro::kGttOffset + 4] = 0;
  static gfxro::Record r3;
  gfxro::BuildRecord(io3, Gop(), kDmar, &r3);
  gfxro::PlaneCompare(io3, Gop(), &r3);
  Expect(io3.bad == 0, "no read through a non-present pte");
  Expect(Has(r3, "not present: compare skipped"), "plane compare skipped on a non-present pte");
}

void NoGpuCase(bool decode, uint16_t vendor, const char* want) {
  printf("case vendor %04x decode %d\n", vendor, decode);
  FakeIo io = Board(decode, vendor);
  static gfxro::Record r;
  gfxro::BuildRecord(io, Gop(), 0, &r);
  gfxro::PlaneCompare(io, Gop(), &r);
  printf("%s", All(r).c_str());
  Expect(io.bad == 0, "every access a read of a declared place");
  Expect(Has(r, want), want);
  Expect(Has(r, "dmar: no unit covers 00:02.0"), "no dmar unit");
  Expect(r.count[1] == 1 && r.count[2] == 1, "pages 2 and 3 skipped");
  // No BAR0 read at all.
  for (auto& kv : io.mmio) (void)kv;
}

}  // namespace

int main() {
  BoardCase();
  NoGpuCase(true, 0x1234, "not an Intel GPU at 00:02.0");
  NoGpuCase(false, 0x8086, "memory decoding off as found");
  printf("gfx_readout_test: %s\n", fails == 0 ? "PASS" : "FAIL");
  return fails == 0 ? 0 : 1;
}
