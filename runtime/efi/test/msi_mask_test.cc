/* Host test of the MSI vector unmask at teardown (stub/msi_mask_x64.h,
   MsiVectorUnmasked) and of the torn re-arm's undo (MsiOffAndUnmasked):
   the configuration-space accesses they make, in order, for each kind of
   MSI capability. QEMU's xHCI has no per-vector masking,
   so this is the only check of the mask-bit branch short of a board.
   Build and run: runtime/efi/test/msi_mask_test.sh, which also builds the
   mutants that must fail. */
#include <stdint.h>
#include <stdio.h>

#include "../stub/msi_mask_x64.h"

static int gFail = 0, gChecks = 0;
static void Check(bool ok, const char* what) {
  ++gChecks;
  if (!ok) {
    ++gFail;
    printf("FAIL %s\n", what);
  }
}

// A function's configuration space as 32-bit registers, recording every
// access: 'r' or 'w' (32-bit), 'R' or 'W' (16-bit), the offset, the value.
struct Access {
  char kind;
  uint32_t at, value;
};
struct FakeConfig {
  mutable uint32_t reg[64] = {};
  mutable Access log[16] = {};
  // The index of the first access of this kind at this offset, or -1.
  int First(char kind, uint32_t at) const {
    for (int i = 0; i < n && i < 16; ++i) {
      if (log[i].kind == kind && log[i].at == at) return i;
    }
    return -1;
  }
  mutable int n = 0;
  bool stuck_bit0 = false;    // the mask bit ignores writes (a broken function)
  bool stuck_enable = false;  // MSI Enable ignores writes (a broken function)
  uint16_t r16(uint32_t at) const {
    const uint16_t v = static_cast<uint16_t>(reg[at / 4] >> ((at & 2) * 8));
    Record('R', at, v);
    return v;
  }
  void w16(uint32_t at, uint16_t v) const {
    Record('W', at, v);
    const uint32_t shift = (at & 2) * 8;
    uint16_t keep = stuck_enable ? (r16quiet(at) & kPCIMSIEnable) : 0;
    reg[at / 4] = (reg[at / 4] & ~(0xFFFFu << shift)) | (uint32_t{static_cast<uint16_t>(v | keep)} << shift);
  }
  uint16_t r16quiet(uint32_t at) const { return static_cast<uint16_t>(reg[at / 4] >> ((at & 2) * 8)); }
  uint32_t r32(uint32_t at) const {
    Record('r', at, reg[at / 4]);
    return reg[at / 4];
  }
  void w32(uint32_t at, uint32_t v) const {
    Record('w', at, v);
    reg[at / 4] = stuck_bit0 ? (v | (reg[at / 4] & 1u)) : v;
  }
  void Record(char kind, uint32_t at, uint32_t v) const {
    if (n < 16) log[n] = {kind, at, v};
    ++n;
  }
  bool Is(int i, char kind, uint32_t at, uint32_t v) const {
    return i < n && log[i].kind == kind && log[i].at == at && log[i].value == v;
  }
};

constexpr uint8_t kCap = 0x50;
// Message Control with MSI Enable already read back 0.
constexpr uint16_t kMasking64 = kPCIMSIPerVectorMasking | kPCIMSI64BitCapable;
constexpr uint16_t kMasking32 = kPCIMSIPerVectorMasking;

int main() {
  // 1. 64-bit capability with per-vector masking: Mask Bits at cap + 0x10.
  // Bit 0 is cleared, the other bits are kept, and the read-back follows
  // the write.
  {
    FakeConfig c;
    c.reg[(kCap + 0x10) / 4] = 0xF0000003u;
    bool ok = MsiVectorUnmasked(c, kCap, kMasking64);
    Check(ok, "64-bit: unmasked");
    Check(c.n == 3, "64-bit: three accesses");
    Check(c.Is(0, 'r', kCap + 0x10, 0xF0000003u), "64-bit: reads Mask Bits at cap + 0x10");
    Check(c.Is(1, 'w', kCap + 0x10, 0xF0000002u), "64-bit: writes bit 0 clear, other bits kept");
    Check(c.Is(2, 'r', kCap + 0x10, 0xF0000002u), "64-bit: reads it back after the write");
    Check(c.reg[(kCap + 0x0C) / 4] == 0, "64-bit: the message data is not touched");
  }
  // 2. 32-bit capability with per-vector masking: Mask Bits at cap + 0x0C.
  {
    FakeConfig c;
    c.reg[(kCap + 0x0C) / 4] = 1u;
    bool ok = MsiVectorUnmasked(c, kCap, kMasking32);
    Check(ok, "32-bit: unmasked");
    Check(c.n == 3 && c.Is(1, 'w', kCap + 0x0C, 0u), "32-bit: writes Mask Bits at cap + 0x0C");
    Check(c.reg[(kCap + 0x10) / 4] == 0 && c.reg[(kCap + 0x08) / 4] == 0, "32-bit: nothing else written");
  }
  // 3. No per-vector masking, or no MSI capability: nothing to clear, no
  // access at all.
  {
    FakeConfig c;
    Check(MsiVectorUnmasked(c, kCap, kPCIMSI64BitCapable) && c.n == 0, "no masking: true, no access");
    Check(MsiVectorUnmasked(c, 0, kMasking64) && c.n == 0, "no capability: true, no access");
  }
  // 4. MSI Enable still reads 1: refused, nothing written, so the vector is
  // never unmasked while the function may still send.
  {
    FakeConfig c;
    c.reg[(kCap + 0x10) / 4] = 1u;
    Check(!MsiVectorUnmasked(c, kCap, kMasking64 | kPCIMSIEnable), "enabled: false");
    Check(c.n == 0 && c.reg[(kCap + 0x10) / 4] == 1u, "enabled: no access, still masked");
  }
  // 5. A mask bit that does not clear: the read-back reports it.
  {
    FakeConfig c;
    c.stuck_bit0 = true;
    c.reg[(kCap + 0x10) / 4] = 1u;
    Check(!MsiVectorUnmasked(c, kCap, kMasking64), "stuck bit: false");
  }
  // 6. The undo of a torn re-arm, on a 64-bit capability with per-vector
  // masking, MSI on and the vector masked: MSI Enable cleared and read
  // back first, then the mask bit cleared, other bits kept, read back.
  {
    FakeConfig c;
    c.reg[kCap / 4] = (uint32_t{kMasking64 | kPCIMSIEnable} << 16) | 0x0005u;
    c.reg[(kCap + 0x10) / 4] = 0xF0000001u;
    Check(MsiOffAndUnmasked(c, kCap), "undo: true");
    Check(c.r16quiet(kCap + 2) == kMasking64, "undo: MSI Enable 0, the rest of Message Control kept");
    Check(c.reg[(kCap + 0x10) / 4] == 0xF0000000u, "undo: the vector unmasked, other bits kept");
    const int we = c.First('W', kCap + 2), wm = c.First('w', kCap + 0x10);
    Check(we >= 0 && wm > we, "undo: MSI Enable written before the mask bit");
    Check(c.Is(we + 1, 'R', kCap + 2, kMasking64), "undo: MSI Enable read back before the mask bit");
  }
  // 7. The undo after teardown's step 2b (MSI off, the vector unmasked):
  // it must leave the vector unmasked, never set the mask bit again.
  {
    FakeConfig c;
    c.reg[kCap / 4] = (uint32_t{kMasking64} << 16) | 0x0005u;
    Check(MsiOffAndUnmasked(c, kCap), "undo after 2b: true");
    bool set = false;
    for (int i = 0; i < c.n && i < 16; ++i) set |= c.log[i].kind == 'w' && (c.log[i].value & 1u) != 0;
    Check(!set && c.reg[(kCap + 0x10) / 4] == 0, "undo after 2b: the mask bit never written 1");
  }
  // 8. The undo without per-vector masking: MSI Enable only, no mask access.
  {
    FakeConfig c;
    c.reg[kCap / 4] = (uint32_t{kPCIMSI64BitCapable | kPCIMSIEnable} << 16) | 0x0005u;
    Check(MsiOffAndUnmasked(c, kCap), "undo, no masking: true");
    Check(c.r16quiet(kCap + 2) == kPCIMSI64BitCapable, "undo, no masking: MSI Enable 0");
    Check(c.First('r', kCap + 0x10) < 0 && c.First('w', kCap + 0x10) < 0, "undo, no masking: no Mask Bits access");
  }
  // 9. MSI Enable that does not clear: false, and the vector left masked.
  {
    FakeConfig c;
    c.stuck_enable = true;
    c.reg[kCap / 4] = (uint32_t{kMasking64 | kPCIMSIEnable} << 16) | 0x0005u;
    c.reg[(kCap + 0x10) / 4] = 1u;
    Check(!MsiOffAndUnmasked(c, kCap), "undo, stuck enable: false");
    Check(c.First('w', kCap + 0x10) < 0 && c.reg[(kCap + 0x10) / 4] == 1u, "undo, stuck enable: no Mask Bits write");
  }
  printf("msi_mask_test: %d checks, %d failed\n", gChecks, gFail);
  return gFail == 0 ? 0 : 1;
}
