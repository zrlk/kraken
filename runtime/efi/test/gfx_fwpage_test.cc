// Host test of the GFX forcewake-page core (stub/gfx_fwpage_core.h): a fake
// ADL-N whose GT ack follows the forcewake request. For every case it checks
// the stores made (none, or the request and then the release, in that order,
// with their exact values), that every read is of a declared place, and that
// no GT-range register is read while the GT ack is clear.
//   -DGFXFW_MUTANT_WRITE: the fake Io gets a Write32 member, which the core
//   must refuse at compile time (gfx_fwpage_test.sh expects that error).
#include <stdio.h>

#include <map>
#include <string>
#include <vector>

#include "../stub/gfx_fwpage_core.h"

namespace {

constexpr uint64_t kBar0 = 0x6000000000ull;
int fails = 0;
void Expect(bool ok, const std::string& what) {
  if (!ok) {
    printf("  FAIL %s\n", what.c_str());
    ++fails;
  }
}

bool GtRange(uint32_t off) {  // the GT reads of the core
  return off == gfxfw::kGucStatus || off == gfxfw::kWopcmSize || off == gfxfw::kWopcmOffset ||
         (off >= gfxfw::kPat && off < gfxfw::kPat + 32) || (off >= gfxfw::kMocs && off < gfxfw::kMocs + 256) ||
         off == gfxfw::kRcControl || off == gfxfw::kRcState || off == gfxfw::kBlitCctl;
}

struct FakeIo {
  std::map<uint32_t, uint32_t> cfg;
  std::map<uint32_t, uint32_t> reg;  // BAR0 offset -> value
  uint32_t ack = 0;                  // the GT ack word
  int ack_after = 3;                 // polls until the ack follows the request (-1: never)
  bool release_sticks = false;       // the ack never clears after the release
  int pending = -1;
  std::vector<uint32_t> stores;
  int bad = 0, gt_reads = 0, gt_asleep_reads = 0;
  uint64_t t = 0;

  uint32_t Cfg32(uint32_t off) {
    auto it = cfg.find(off);
    return it == cfg.end() ? 0 : it->second;
  }
  uint32_t Mmio32(uint64_t phys) {
    t += 1;  // 1 us per access
    if (phys < kBar0 || phys >= kBar0 + (8ull << 20) || phys % 4) {
      ++bad;
      return 0;
    }
    uint32_t off = static_cast<uint32_t>(phys - kBar0);
    if (off == gfxfw::kFwAckGt) {
      if (pending > 0 && --pending == 0) {
        bool on = !stores.empty() && stores.back() == gfxfw::kFwOn;
        if (on) ack |= 1;
        else if (!release_sticks) ack &= ~1u;
      }
      return ack;
    }
    if (off == gfxfw::kFwAckRender) return 0;
    if (!GtRange(off)) {
      ++bad;
      printf("  unexpected read %x\n", off);
      return 0;
    }
    ++gt_reads;
    if (!(ack & 1)) ++gt_asleep_reads;
    auto it = reg.find(off);
    return it == reg.end() ? 0 : it->second;
  }
  void ForcewakeGt(bool on) {
    stores.push_back(on ? gfxfw::kFwOn : gfxfw::kFwOff);
    pending = on ? ack_after : 2;
  }
  uint64_t Ticks() { return t; }
  uint64_t TicksPerSecond() { return 1000000; }
#ifdef GFXFW_MUTANT_WRITE
  void Write32(uint64_t, uint32_t) {}
#endif
};

FakeIo Board(uint32_t device = 0x46d0, uint16_t vendor = 0x8086, bool decode = true) {
  FakeIo io;
  io.cfg[0x00] = (device << 16) | vendor;
  io.cfg[0x04] = decode ? 0x0007 : 0;
  io.cfg[0x10] = static_cast<uint32_t>(kBar0) | 4;
  io.cfg[0x14] = static_cast<uint32_t>(kBar0 >> 32);
  io.reg[gfxfw::kGucStatus] = 0x00000001;
  io.reg[gfxfw::kWopcmSize] = 0;
  io.reg[gfxfw::kWopcmOffset] = 0;
  for (int i = 0; i < 8; ++i) io.reg[gfxfw::kPat + 4 * i] = 0x3u - (i & 3);
  for (int i = 0; i < 64; ++i) io.reg[gfxfw::kMocs + 4 * i] = 0x30 + i;
  io.reg[gfxfw::kRcControl] = 0x80040000;
  io.reg[gfxfw::kRcState] = 0x00040000;
  io.reg[gfxfw::kBlitCctl] = 0x00000303;
  return io;
}

std::string All(const gfxro::Record& r) {
  std::string s;
  for (int i = 0; i < r.count[0]; ++i) s += std::string(r.lines[0][i].text) + "\n";
  return s;
}

// Runs one case: the expected stores (0 or 2, in request-release order) and
// a text the record must contain.
void Case(const char* name, FakeIo io, bool expect_stores, bool expect_gt, const char* want) {
  printf("case %s\n", name);
  static gfxro::Record r;
  gfxfw::Stores s = gfxfw::BuildFwRecord(io, &r);
  std::string all = All(r);
  printf("%s", all.c_str());
  Expect(io.bad == 0, std::string(name) + ": every read of a declared place");
  Expect(io.gt_asleep_reads == 0, std::string(name) + ": no GT read with the ack clear");
  if (expect_stores) {
    Expect(io.stores.size() == 2 && io.stores[0] == 0x00010001u && io.stores[1] == 0x00010000u,
           std::string(name) + ": stores are the request then the release");
    Expect(s.count == 2, std::string(name) + ": core counts 2 stores");
  } else {
    Expect(io.stores.empty() && s.count == 0, std::string(name) + ": no store");
  }
  Expect((io.gt_reads > 0) == expect_gt, std::string(name) + ": GT reads as expected");
  Expect(all.find(want) != std::string::npos, std::string(name) + ": has '" + want + "'");
  Expect(r.count[0] > 0 && r.count[0] < gfxro::kMaxLines, std::string(name) + ": page fits");
  for (int i = 0; i < r.count[0]; ++i) {
    std::string n = "G1." + std::to_string(i + 1) + " ";
    Expect(all.find(n) != std::string::npos, std::string(name) + ": line " + n);
  }
}

}  // namespace

int main() {
  Case("normal", Board(), true, true, "release ok");
  {
    static gfxro::Record r;
    FakeIo io = Board();
    gfxfw::BuildFwRecord(io, &r);
    std::string a = All(r);
    Expect(a.find("mocs56 00000068") != std::string::npos, "normal: mocs line 56");
    Expect(a.find("pat0-3 00000003 00000002 00000001 00000000") != std::string::npos, "normal: pat line");
    Expect(a.find("rc6-en hw-en") != std::string::npos, "normal: rc decode");
    Expect(a.find("blit_cctl 00000303 dst 3 src 3") != std::string::npos, "normal: blit decode");
    Expect(a.find("wopcm size 00000000 offset 00000000 unlocked") != std::string::npos, "normal: wopcm");
  }
  {
    FakeIo io = Board();
    io.ack_after = -1;
    Case("timeout", io, true, false, "fw timeout: nothing read in the GT range");
  }
  {
    FakeIo io = Board();
    io.reg[gfxfw::kWopcmSize] = 0x00100001;
    io.reg[gfxfw::kWopcmOffset] = 0x00004001;
    Case("wopcm locked", io, true, true, "WOPCM LOCKED (GuC loaded since reset)");
  }
  {
    FakeIo io = Board();
    io.ack = 0xFFFFFFFF;
    Case("ack ffffffff", io, false, false, "MMIO unreliable, no store");
  }
  {
    FakeIo io = Board();
    io.ack = 0x00008001;
    Case("ack set as found", io, false, false, "ack gt 00008001");
  }
  Case("vendor 1234", Board(0x1111, 0x1234), false, false, "not an ADL-N GPU");
  Case("decode off", Board(0x46d0, 0x8086, false), false, false, "memory decoding off as found");
  Case("not ADL-N 46a6", Board(0x46a6), false, false, "not an ADL-N GPU");
  {
    FakeIo io = Board();
    io.release_sticks = true;
    Case("release sticks", io, true, true, "ACK STILL SET");
  }
  printf("gfx_fwpage_test: %s\n", fails == 0 ? "PASS" : "FAIL");
  return fails == 0 ? 0 : 1;
}
