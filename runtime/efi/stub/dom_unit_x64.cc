/*
 * Kraken EFI stub, x86-64: memory domains, K7b c1: the dom unit's carrier
 * at load (dom_unit_x64.h; checks 7b and 7c). TRUSTED SURFACE.
 * Everything here reads the unit FILE b[0 .. size) with checked arithmetic;
 * nothing is mapped or written but gDomUnit.
 */
#include "dom_unit_x64.h"

#include "debug.h"  // DisplayString, DisplayUint64

DomUnitTables gDomUnit = {0, 0, 0};

namespace {

constexpr uint64_t kMagicU = 0x31554d4f44434353ull;  // "SCCDOMU1" (.scc_dom)
constexpr uint64_t kMagicP = 0x31504d4f44434353ull;  // "SCCDOMP1" (scc_dom_desc)
constexpr uint32_t kShtProgbits = 1, kShtStrtab = 3;
constexpr uint64_t kShfAlloc = 2;
constexpr uint32_t kPtLoad = 1, kPfX = 1, kPfW = 2;
constexpr char kDomName[] = ".scc_dom";  // 8 characters and the NUL

// The file's little-endian words; every caller has bounded o first. Byte copies, not
// typed loads: a hostile file may put any field at any offset.
template <typename W>
W Rd(const uint8_t* b, uint64_t o) {
  W w;
  __builtin_memcpy(&w, b + o, sizeof w);
  return w;
}
uint16_t U16(const uint8_t* b, uint64_t o) { return Rd<uint16_t>(b, o); }
uint32_t U32(const uint8_t* b, uint64_t o) { return Rd<uint32_t>(b, o); }
uint64_t U64(const uint8_t* b, uint64_t o) { return Rd<uint64_t>(b, o); }

// Whether [o, o + n) lies in the file (no wrap).
bool InFile(uint64_t size, uint64_t o, uint64_t n) { return o <= size && n <= size - o; }

// a + rel (rel signed), false on overflow either way.
bool AddRel(uint64_t a, int64_t rel, uint64_t* out) { return !__builtin_add_overflow(a, rel, out); }

// The read-only, non-executable, file-backed PT_LOAD segments (memsz == filesz:
// LoadRawUnit refused any other read-only segment).
struct Seg {
  uint64_t vaddr, off, filesz;
};

// The R-only segment index holding [va, va + n), or -1. Bounds:
// filesz >= n first, then va - vaddr <= filesz - n (never va + n <= end).
int64_t RoSegOf(const uint8_t* b, uint64_t size, uint64_t va, uint64_t n, Seg* s) {
  uint64_t phoff = U64(b, 0x20);
  uint16_t phentsize = U16(b, 0x36), phnum = U16(b, 0x38);
  if (phentsize < 56 || !InFile(size, phoff, uint64_t{phnum} * phentsize)) return -1;
  for (uint16_t i = 0; i < phnum; ++i) {
    uint64_t p = phoff + uint64_t{i} * phentsize;
    if (U32(b, p) != kPtLoad || (U32(b, p + 4) & (kPfW | kPfX)) != 0) continue;
    uint64_t off = U64(b, p + 8), vaddr = U64(b, p + 16), filesz = U64(b, p + 32);
    if (!InFile(size, off, filesz) || filesz < n || va < vaddr || va - vaddr > filesz - n) continue;
    *s = {vaddr, off, filesz};
    return i;
  }
  return -1;
}

// Reads the word at unit vaddr va inside segment s (the caller bounded it).
uint64_t SegWord(const uint8_t* b, const Seg& s, uint64_t va) { return U64(b, s.off + (va - s.vaddr)); }

// The extent check for a table of `bytes` from va, inside segment s, by checked arithmetic.
bool InSeg(const Seg& s, uint64_t va, uint64_t bytes) {
  return va >= s.vaddr && bytes <= s.filesz && va - s.vaddr <= s.filesz - bytes;
}

// 16 + 8 * (k * n + w) without overflow.
bool TableBytes(uint64_t k, uint64_t n, uint64_t w, uint64_t* out) {
  uint64_t x;
  return !__builtin_mul_overflow(k, n, &x) && !__builtin_add_overflow(x, w, &x) &&
         !__builtin_mul_overflow(x, uint64_t{8}, &x) && !__builtin_add_overflow(x, uint64_t{16}, out);
}

}  // namespace

const char* DomUnitWhyText(uint32_t why) {
  switch (why) {
    case kDomUnitNoShdrs: return "DOMAINS: no section headers (e_shnum 0; stripped or extended numbering)";
    case kDomUnitShnum: return "DOMAINS: e_shnum >= 0xff00";
    case kDomUnitShentsize: return "DOMAINS: e_shentsize is not 64";
    case kDomUnitShstrndx: return "DOMAINS: e_shstrndx is 0 or not below e_shnum";
    case kDomUnitShdrsOut: return "DOMAINS: the section header table is out of the file";
    case kDomUnitShstrtab: return "DOMAINS: .shstrtab is not a string table inside the file";
    case kDomUnitName: return "DOMAINS: a section name is past .shstrtab or unterminated in it";
    case kDomUnitDupDom: return "DOMAINS: two .scc_dom sections";
    case kDomUnitDomAlloc: return "DOMAINS: .scc_dom is an ALLOC section";
    case kDomUnitDomShape: return "DOMAINS: .scc_dom is not 24 bytes of PROGBITS";
    case kDomUnitDomOut: return "DOMAINS: .scc_dom is out of the file";
    case kDomUnitDomMagic: return "DOMAINS: .scc_dom: bad magic or version";
    case kDomUnitNotRo: return "DOMAINS: scc_dom_desc is not inside a read-only, non-executable segment";
    case kDomUnitDescMagic: return "DOMAINS: scc_dom_desc: bad magic or version";
    case kDomUnitTableOut: return "DOMAINS: a dom table is not inside the descriptor's read-only segment";
    case kDomUnitNoMaps: return "DOMAINS: scc_gc_desc names no scc_stackmap or scc_gc_maps in read-only data";
    case kDomUnitSmCount: return "DOMAINS: scc_dom_pairs_sm's count differs from scc_stackmap's";
    case kDomUnitGcCount: return "DOMAINS: scc_dom_pairs_gc's count differs from scc_gc_maps's";
    case kDomUnitSmKeys: return "DOMAINS: scc_dom_pairs_sm's keys differ from scc_stackmap's";
    case kDomUnitGcKeys: return "DOMAINS: scc_dom_pairs_gc's keys or kinds differ from scc_gc_maps's";
    case kDomUnitPairs: return "DOMAINS: a dom table's pair words are odd or an entry's pairs leave them";
    case kDomUnitKabiNoDom:
      return "DOMAINS: a routine table of more than 24 slots (the domain slots) in a unit without .scc_dom";
    case kDomUnitFlagNoDom:
      return "DOMAINS: GC maps with the domain flag (version 3, F bit 0) in a unit without .scc_dom";
    default: return "DOMAINS: refused";
  }
}

uint32_t DomUnitShdrs(const uint8_t* b, uint64_t size, uint64_t* dom_off) {
  *dom_off = 0;
  uint64_t shoff = U64(b, 0x28);
  uint16_t shentsize = U16(b, 0x3a), shnum = U16(b, 0x3c), shstrndx = U16(b, 0x3e);
  if (shnum == 0) return kDomUnitNoShdrs;
  if (shnum >= 0xff00) return kDomUnitShnum;
  if (shentsize != 64) return kDomUnitShentsize;
  if (shstrndx == 0 || shstrndx >= shnum) return kDomUnitShstrndx;
  if (!InFile(size, shoff, uint64_t{shnum} * 64)) return kDomUnitShdrsOut;
  auto sh = [&](uint16_t i) { return shoff + uint64_t{i} * 64; };
  uint64_t so = U64(b, sh(shstrndx) + 24), ss = U64(b, sh(shstrndx) + 32);
  if (U32(b, sh(shstrndx) + 4) != kShtStrtab || !InFile(size, so, ss)) return kDomUnitShstrtab;
  uint64_t found = 0;
  bool have = false;
  for (uint16_t i = 0; i < shnum; ++i) {
    uint64_t nm = U32(b, sh(i));
    if (nm >= ss) return kDomUnitName;
    // The name's NUL within .shstrtab: a bounded scan (not unit_check's b.index).
    uint64_t e = nm;
    while (e < ss && b[so + e] != 0) ++e;
    if (e == ss) return kDomUnitName;
    bool is_dom = e - nm == sizeof(kDomName) - 1;
    for (uint64_t k = 0; is_dom && k < sizeof(kDomName) - 1; ++k) is_dom = b[so + nm + k] == kDomName[k];
    if (!is_dom) continue;
    if (have) return kDomUnitDupDom;
    have = true;
    found = i;
  }
  if (!have) return kDomUnitOk;  // a non-dom unit
  uint64_t h = sh(static_cast<uint16_t>(found));
  if ((U64(b, h + 8) & kShfAlloc) != 0) return kDomUnitDomAlloc;
  if (U32(b, h + 4) != kShtProgbits || U64(b, h + 32) != 24) return kDomUnitDomShape;
  uint64_t o = U64(b, h + 24);
  if (!InFile(size, o, 24)) return kDomUnitDomOut;
  if (U64(b, o) != kMagicU || U64(b, o + 8) != 1) return kDomUnitDomMagic;
  *dom_off = o;
  return kDomUnitOk;
}

uint32_t DomUnitDesc(const uint8_t* b, uint64_t size, uint64_t gcd, uint64_t dom_off,
                     DomUnitTables* out) {
  *out = {0, 0, 0};
  if (dom_off == 0) return kDomUnitOk;
  // scc_gc_desc (LoadRawUnit checked it is 80 bytes in an R-only segment): words 4 and 7.
  Seg g;
  if (RoSegOf(b, size, gcd, 80, &g) < 0) return kDomUnitNoMaps;
  uint64_t maps, stk;
  // A zero rel would name the descriptor's own word, never a table: refused.
  int64_t rs = static_cast<int64_t>(SegWord(b, g, gcd + 56));
  int64_t rm = static_cast<int64_t>(SegWord(b, g, gcd + 32));
  if (rs == 0 || rm == 0 || !AddRel(gcd + 56, rs, &stk) || !AddRel(gcd + 32, rm, &maps)) {
    return kDomUnitNoMaps;
  }
  Seg ms, ks;
  if (RoSegOf(b, size, stk, 8, &ks) < 0 || RoSegOf(b, size, maps, 24, &ms) < 0) return kDomUnitNoMaps;
  // The maps' layout by its version (gctab_x64.h): version 3 has a 4-word header and 8-word
  // entries; the load pass (SccGcLoadMaps) has refused any version but 2 and 3.
  const bool v3 = SegWord(b, ms, maps) == 3;
  const uint64_t mh = v3 ? 32 : 24, me = v3 ? 64 : 48;
  uint64_t ns = SegWord(b, ks, stk), nm = SegWord(b, ms, maps + 8), x;
  if (__builtin_mul_overflow(ns, uint64_t{32}, &x) || __builtin_add_overflow(x, uint64_t{8}, &x) ||
      !InSeg(ks, stk, x)) {
    return kDomUnitNoMaps;
  }
  if (__builtin_mul_overflow(nm, me, &x) || __builtin_add_overflow(x, mh, &x) ||
      !InSeg(ms, maps, x)) {
    return kDomUnitNoMaps;
  }
  // The descriptor: dd = gc_desc + off, checked; 32 bytes in ONE R-only segment.
  uint64_t dd;
  Seg s;
  if (!AddRel(gcd, static_cast<int64_t>(U64(b, dom_off + 16)), &dd) || dd % 8 != 0 ||
      RoSegOf(b, size, dd, 32, &s) < 0) {
    return kDomUnitNotRo;
  }
  if (SegWord(b, s, dd) != kMagicP || SegWord(b, s, dd + 8) != 1) return kDomUnitDescMagic;
  uint64_t sm, gc;
  if (!AddRel(dd + 16, static_cast<int64_t>(SegWord(b, s, dd + 16)), &sm) ||
      !AddRel(dd + 24, static_cast<int64_t>(SegWord(b, s, dd + 24)), &gc) || sm % 8 != 0 ||
      gc % 8 != 0 || !InSeg(s, sm, 16) || !InSeg(s, gc, 16)) {
    return kDomUnitTableOut;
  }
  // Each table: its count against scc's BEFORE its end is computed.
  struct T {
    uint64_t at, k, n_scc;
    uint32_t count_why, key_why;
  } ts[2] = {{sm, 3, ns, kDomUnitSmCount, kDomUnitSmKeys}, {gc, 4, nm, kDomUnitGcCount, kDomUnitGcKeys}};
  for (const T& t : ts) {
    uint64_t n = SegWord(b, s, t.at), w = SegWord(b, s, t.at + 8), bytes;
    if (n != t.n_scc) return t.count_why;
    if (!TableBytes(t.k, n, w, &bytes) || !InSeg(s, t.at, bytes)) return kDomUnitTableOut;
    if (w % 2 != 0) return kDomUnitPairs;
    for (uint64_t i = 0; i < n; ++i) {
      uint64_t e = t.at + 16 + 8 * t.k * i;  // inside: bytes covers it
      uint64_t key = SegWord(b, s, e);
      bool same = t.k == 3 ? key == SegWord(b, ks, stk + 8 + 32 * i)
                           : key == SegWord(b, ms, maps + mh + me * i) &&
                                 SegWord(b, s, e + 8) == SegWord(b, ms, maps + mh + me * i + 8);
      if (!same) return t.key_why;
      uint64_t np = SegWord(b, s, e + 8 * (t.k - 2)), first = SegWord(b, s, e + 8 * (t.k - 1)), end;
      if (__builtin_add_overflow(first, np, &end) || end > w / 2) return kDomUnitPairs;
    }
  }
  *out = {dd, sm, gc};
  return kDomUnitOk;
}

uint32_t DomUnitKabi(uint64_t slot_count, uint64_t dom_off) {
  return slot_count > 24 && dom_off == 0 ? kDomUnitKabiNoDom : kDomUnitOk;
}

uint32_t DomUnitKabiV(uint64_t slot_count, uint64_t dom_off, uint64_t maps_version, uint64_t flags) {
  if (maps_version == 3 && (flags & 1) == 0) return kDomUnitOk;
  if (maps_version == 3 && dom_off == 0) return kDomUnitFlagNoDom;
  return DomUnitKabi(slot_count, dom_off);
}

uint32_t DomUnitLoad(const uint8_t* b, uint64_t size, uint64_t gcd, uint64_t dom_off, uint64_t base) {
  DomUnitTables t;
  if (uint32_t why = DomUnitDesc(b, size, gcd, dom_off, &t)) return why;
  if (t.desc == 0) return kDomUnitOk;  // non-dom: nothing said (default units' output unchanged)
  gDomUnit = {base + t.desc, base + t.sm, base + t.gc};
  DisplayString("dom unit: scc_dom_desc ");
  DisplayUint64(gDomUnit.desc);
  DisplayString(", pairs sm ");
  DisplayUint64(gDomUnit.sm);
  DisplayString(", gc ");
  DisplayUint64(gDomUnit.gc);
  DisplayString("\n");
  return kDomUnitOk;
}
