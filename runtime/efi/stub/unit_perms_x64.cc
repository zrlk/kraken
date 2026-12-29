/*
 * Kraken EFI stub, x86-64: W1, the raw unit's page permissions (build.sh
 * UNIT_PERMS=1; x64_mmu.h). UnitPermsCheck runs at the end of LoadRawUnit,
 * on the boot CPU before the APs start: CR0.WP still set and EFER.NXE set
 * exactly when the CPU has NX (gHaveNx), then every page of every PT_LOAD
 * read back through all eight colour aliases of the unit window. One line,
 * "unit perms: rx N, r N, rw N, kabi ro N, wx N, mismatches N, alias
 * mismatches N, nx 0|1", then a PANIC unless wx, mismatches and alias
 * mismatches are all 0 and the routine-table page is read-only and, with NX,
 * execute-disable. Without NX every page is executable by hardware: the
 * pages are classed by their segment's PF_X, and only the write bits can
 * disagree. UNIT_PERM_SELFTEST=1..8: UnitPermsTest, at the boot
 * CPU's entry (the stub's IDT is live; at load the firmware's still is),
 * stores to the unit's read-only data (1), calls into it (2), stores to its
 * text (3), stores to, then calls into, writable data (4), stores to the
 * read-only data through its identity mapping (5) or calls into it there (6),
 * or stores to the text's first page through its identity mapping (7) or
 * calls into it there (8): error 3/0x11/3/0x11/3/0x11/3/0x11.
 * UnitPermsApCheck: each AP at start-up, CR0.WP set and EFER.NXE set exactly
 * when the CPU has NX (ApEferOr in ap_entry.asm; UNIT_PERMS_NEG=no_ap_nxe
 * leaves NXE clear and, on a CPU with NX, must PANIC here).
 */
#include <stdint.h>  // clang's own header

#include "debug.h"
#include "windows_x64.h"  // kColours, kColourShift
#include "x64.h"
#include "x64_mmu.h"

namespace {
uint64_t gTestRo = 0, gTestText = 0;  // the unit's first read-only data page and its text
void Line(const char* what, uint64_t v, bool last = false) {
  DisplayString(what);
  DisplayUint64(v);
  DisplayString(last ? "\n" : ",");
}
}  // namespace

void UnitPermsCheck(const uint8_t* b, uint64_t base) {
  if ((readcr0() & kCr0Wp) == 0) PANIC("unit perms: CR0.WP is clear after the unit is mapped");
  bool nxe = (rdmsr(kMsrEfer) & kEferNxe) != 0;
  if (gHaveNx && !nxe) PANIC("unit perms: EFER.NXE is clear after the unit is mapped");
  if (!gHaveNx && nxe) PANIC("unit perms: EFER.NXE is set on a CPU without NX");
  auto u16 = [&](uint64_t o) { return *reinterpret_cast<const uint16_t*>(b + o); };
  auto u32 = [&](uint64_t o) { return *reinterpret_cast<const uint32_t*>(b + o); };
  auto u64 = [&](uint64_t o) { return *reinterpret_cast<const uint64_t*>(b + o); };
  constexpr uint32_t kPtLoad = 1, kPfX = 1, kPfW = 2;
  uint64_t phoff = u64(0x20);
  uint16_t phentsize = u16(0x36), phnum = u16(0x38);
  uint64_t rx = 0, r = 0, rw = 0, kabi_ro = 0, wx = 0, bad = 0, alias_bad = 0;
  uint64_t ro_data = 0, text = 0;  // for the self-test (UnitPermsTest)
  bool kabi_seen = false;
  for (uint16_t i = 0; i < phnum; ++i) {
    uint64_t h = phoff + uint64_t{i} * phentsize;
    if (u32(h) != kPtLoad) continue;
    uint32_t flags = u32(h + 4);
    uint64_t vaddr = u64(h + 16), memsz = u64(h + 40);
    bool kabi_segment = (flags & kPfW) != 0 && !kabi_seen;
    if (kabi_segment) kabi_seen = true;
    if ((flags & (kPfW | kPfX)) == 0 && ro_data == 0) ro_data = base + vaddr;
    if ((flags & kPfX) != 0) text = base + vaddr;
    for (uint64_t p = 0; p < memsz; p += 4096) {
      uint64_t va = base + vaddr + p;
      uint64_t e = Leaf4kRaw(va);
      for (uint64_t c = 1; c < kColours; ++c) {
        if (Leaf4kRaw(va | (c << kColourShift)) != e) ++alias_bad;
      }
      bool w = (e & kPteWritable) != 0, x = (e & kPteXd) == 0;
      bool xc = gHaveNx ? x : (flags & kPfX) != 0;  // the class: without NX, the segment's PF_X
      if (w && xc) ++wx;
      bool want_w = (flags & kPfW) != 0, want_x = (flags & kPfX) != 0 || !gHaveNx;
      if (kabi_segment && p == 0) {
        want_w = false;  // the routine table, read-only after FillUnitKabi
        if (!w && !xc) ++kabi_ro;
      } else if (!w && xc) {
        ++rx;
      } else if (!w && !xc) {
        ++r;
      } else if (w && !xc) {
        ++rw;
      }
      if ((e & 1) == 0 || w != want_w || x != want_x) ++bad;
    }
  }
  DisplayString("unit perms: ");
  Line("rx ", rx);
  Line(" r ", r);
  Line(" rw ", rw);
  Line(" kabi ro ", kabi_ro);
  Line(" wx ", wx);
  Line(" mismatches ", bad);
  Line(" alias mismatches ", alias_bad);
  Line(" nx ", gHaveNx ? 1 : 0, true);
  if (wx != 0 || bad != 0 || alias_bad != 0 || kabi_ro != 1) {
    PANIC("unit perms: a unit page is writable and executable, disagrees with its segment or its aliases");
  }
  gTestRo = ro_data;
  gTestText = text;
}

void UnitPermsApCheck() {
  if ((readcr0() & kCr0Wp) == 0) PANIC("unit perms: an AP's CR0.WP is clear");
  bool nxe = (rdmsr(kMsrEfer) & kEferNxe) != 0;
  if (gHaveNx && !nxe) PANIC("unit perms: an AP's EFER.NXE is clear");
  if (!gHaveNx && nxe) PANIC("unit perms: an AP's EFER.NXE is set on a CPU without NX");
}

void UnitPermsTest() {
#if defined(KRAKEN_UNIT_PERM_SELFTEST) && KRAKEN_UNIT_PERM_SELFTEST
  uint64_t a = KRAKEN_UNIT_PERM_SELFTEST == 3 ? gTestText : gTestRo;
#if KRAKEN_UNIT_PERM_SELFTEST == 5 || KRAKEN_UNIT_PERM_SELFTEST == 6
  a = Leaf4kRaw(gTestRo) & 0x000FFFFFFFFFF000ull;  // the page's identity address: its physical page
#endif
#if KRAKEN_UNIT_PERM_SELFTEST == 7 || KRAKEN_UNIT_PERM_SELFTEST == 8
  a = Leaf4kRaw(gTestText) & 0x000FFFFFFFFFF000ull;  // the text's first page at its identity address
#endif
#if KRAKEN_UNIT_PERM_SELFTEST == 4
  // The first page above the text that is writable and execute-disable:
  // a writable segment's page past the routine table (a unit whose writable
  // segment is one page has none, and the test then says NOT refused).
  a = 0;
  for (uint64_t p = 0; p < 4096 && gTestText != 0 && a == 0; ++p) {
    uint64_t e = Leaf4kRaw(gTestText + p * 4096);
    if ((e & 1) != 0 && (e & kPteWritable) != 0 && (e & kPteXd) != 0) a = gTestText + p * 4096;
  }
#endif
  DisplayString(KRAKEN_UNIT_PERM_SELFTEST == 1   ? "unit perms: test 1: store to read-only data at "
                : KRAKEN_UNIT_PERM_SELFTEST == 2 ? "unit perms: test 2: call into read-only data at "
                : KRAKEN_UNIT_PERM_SELFTEST == 3 ? "unit perms: test 3: store to text at "
                : KRAKEN_UNIT_PERM_SELFTEST == 4 ? "unit perms: test 4: store to then call into writable data at "
                : KRAKEN_UNIT_PERM_SELFTEST == 5 ? "unit perms: test 5: store to read-only data through its identity mapping at "
                : KRAKEN_UNIT_PERM_SELFTEST == 6 ? "unit perms: test 6: call into read-only data through its identity mapping at "
                : KRAKEN_UNIT_PERM_SELFTEST == 7 ? "unit perms: test 7: store to text through its identity mapping at "
                                                 : "unit perms: test 8: call into text through its identity mapping at ");
  DisplayUint64(a);
  DisplayString("\n");
  if (a != 0) {
    if (KRAKEN_UNIT_PERM_SELFTEST == 2 || KRAKEN_UNIT_PERM_SELFTEST == 6 || KRAKEN_UNIT_PERM_SELFTEST == 8) {
      reinterpret_cast<void (*)()>(a)();
    } else {
      auto* q = reinterpret_cast<volatile uint8_t*>(a);
      *q = *q;
      if (KRAKEN_UNIT_PERM_SELFTEST == 4) {
        *q = 0xc3;  // ret: the store must work; the call must fault (XD), never run it
        DisplayString("unit perms: test 4: store done\n");
        reinterpret_cast<void (*)()>(a)();
      }
    }
  }
  DisplayString("unit perms: test: NOT refused\n");
#endif
}
