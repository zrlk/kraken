// The MTRR memory type of physical RAM ranges: a
// pure core, no MSR reads, so that test/mtrr_ram_test.cc runs it on the host
// against the bare-metal kit's evaluator (runtime/board/hwval/bm/src/paging.c
// mtrr_type_of). x64_mmu.cc fills a State from this CPU's own MSRs.
#ifndef KRAKEN_EFI_MTRR_RAM_CORE_H_
#define KRAKEN_EFI_MTRR_RAM_CORE_H_

#include <stdint.h>

namespace mtrr_ram {

constexpr uint32_t kMaxVar = 32;  // variable ranges read; a CPU with more is refused
constexpr int kUc = 0, kWc = 1, kWt = 4, kWp = 5, kWb = 6, kUndefined = -1;

// One CPU's MTRRs (SDM Vol. 3A 14.11), as the kit's struct mtrr_state.
struct State {
  bool present;        // CPUID.1:EDX[12]
  bool enabled;        // IA32_MTRR_DEF_TYPE.E
  bool fixed_enabled;  // IA32_MTRR_DEF_TYPE.FE and IA32_MTRRCAP.FIX
  uint64_t def_type;   // IA32_MTRR_DEF_TYPE
  uint64_t fixed[11];  // 0x250, 0x258, 0x259, 0x268..0x26F
  uint32_t nvar;
  uint64_t base[kMaxVar + 1], mask[kMaxVar + 1];  // + 1: MTRR_NEG=uc_ram's range
  uint64_t phys_mask;  // the address bits below MAXPHYADDR, 4 KiB aligned
};

// The type of physical address pa: WB with no MTRRs (the PAT decides alone),
// UC with the MTRRs disabled, the fixed range's byte below 1 MiB, else the
// variable ranges that hold pa (any UC: UC; only WT and WB: WT if any WT,
// else WB; one other type alone: that type; else kUndefined), else the
// default type (SDM 14.11.4.1). The kit's mtrr_type_of, ported.
inline int TypeOf(const State& m, uint64_t pa) {
  if (!m.present) return kWb;
  if (!m.enabled) return kUc;
  if (m.fixed_enabled && pa < 0x100000) {
    uint64_t idx, sub;
    if (pa < 0x80000) {
      idx = 0;
      sub = pa >> 16;
    } else if (pa < 0xC0000) {
      idx = 1 + ((pa - 0x80000) >> 17);
      sub = ((pa - 0x80000) >> 14) & 7;
    } else {
      idx = 3 + ((pa - 0xC0000) >> 15);
      sub = ((pa - 0xC0000) >> 12) & 7;
    }
    return static_cast<int>((m.fixed[idx] >> (8 * sub)) & 0xFF);
  }
  bool found = false, any_uc = false, any_wt = false, any_wb = false;
  int other = -2;
  for (uint32_t n = 0; n < m.nvar; ++n) {
    if (((m.mask[n] >> 11) & 1) == 0) continue;
    uint64_t mask = m.mask[n] & m.phys_mask, base = m.base[n] & m.phys_mask;
    if ((pa & mask) != (base & mask)) continue;
    int t = static_cast<int>(m.base[n] & 0xFF);
    found = true;
    if (t == kUc) {
      any_uc = true;
    } else if (t == kWt) {
      any_wt = true;
    } else if (t == kWb) {
      any_wb = true;
    } else if (other == -2 || other == t) {
      other = t;
    } else {
      other = -1;
    }
  }
  if (!found) return static_cast<int>(m.def_type & 0xFF);
  if (any_uc) return kUc;
  if (other == -2) return any_wt ? kWt : kWb;
  if (!any_wt && !any_wb && other >= 0) return other;
  return kUndefined;
}

// Variable range n's [start, end), if it is enabled and its mask's set bits
// are contiguous (a size-aligned power of two); false otherwise.
inline bool VarRange(const State& m, uint32_t n, uint64_t* start, uint64_t* end) {
  if (((m.mask[n] >> 11) & 1) == 0) return false;
  uint64_t mask = m.mask[n] & m.phys_mask;
  uint64_t size = (~mask & m.phys_mask) + 0x1000;
  if ((size & (size - 1)) != 0) return false;
  *start = m.base[n] & mask;
  *end = *start + size;
  return true;
}

// The first enabled variable range whose mask is not contiguous (whose range
// is not one interval, so the split below would not hold), or m.nvar.
inline uint32_t FirstNonContiguous(const State& m) {
  for (uint32_t n = 0; n < m.nvar; ++n) {
    uint64_t s, e;
    if (((m.mask[n] >> 11) & 1) != 0 && !VarRange(m, n, &s, &e)) return n;
  }
  return m.nvar;
}

// The end of the piece of [a, e) that starts at a and has one type: the next
// fixed sub-range boundary below 1 MiB, or the next variable range start or
// end above a, or e. Needs FirstNonContiguous(m) == m.nvar.
inline uint64_t NextBoundary(const State& m, uint64_t a, uint64_t e) {
  uint64_t next = e;
  if (!m.present || !m.enabled) return next;
  if (m.fixed_enabled && a < 0x100000) {
    uint64_t g = a < 0x80000 ? 0x10000 : a < 0xC0000 ? 0x4000 : 0x1000;
    uint64_t b = (a & ~(g - 1)) + g;
    return b < e ? b : e;
  }
  for (uint32_t n = 0; n < m.nvar; ++n) {
    uint64_t s, x;
    if (!VarRange(m, n, &s, &x)) continue;
    if (s > a && s < next) next = s;
    if (x > a && x < next) next = x;
  }
  return next;
}

// WB and WT are accepted for RAM; UC, WC, WP (the kernel's stores to it would
// not be cached as written), reserved encodings and an undefined
// overlap are not.
inline bool Accepted(int t) { return t == kWb || t == kWt; }

inline const char* TypeName(int t) {
  switch (t) {
    case kUc: return "UC";
    case kWc: return "WC";
    case kWt: return "WT";
    case kWp: return "WP";
    case kWb: return "WB";
    case kUndefined: return "undefined (overlap)";
    default: return "reserved";
  }
}

// Whether every piece of [s, e) has an accepted type; if not, the first
// refused piece [*at, *end) and its type. Evaluated once per piece, at its
// start. Needs FirstNonContiguous(m) == m.nvar.
inline bool RangeOk(const State& m, uint64_t s, uint64_t e, uint64_t* at, uint64_t* end,
                    int* type) {
  for (uint64_t a = s; a < e;) {
    int t = TypeOf(m, a);
    uint64_t n = NextBoundary(m, a, e);
    if (!Accepted(t)) {
      *at = a;
      *end = n;
      *type = t;
      return false;
    }
    a = n;
  }
  return true;
}

}  // namespace mtrr_ram

#endif  // KRAKEN_EFI_MTRR_RAM_CORE_H_
