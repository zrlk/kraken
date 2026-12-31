/*
 * Kraken EFI stub, x86-64: memory domains: the dom unit's carrier
 * at load (dom_unit_x64.h; the section-header and descriptor checks). TRUSTED SURFACE.
 * Everything here reads the unit FILE b[0 .. size) with checked arithmetic;
 * nothing is mapped or written but gDomUnit.
 */
#include "dom_unit_x64.h"

#include "debug.h"  // DisplayString, DisplayUint64

DomUnitTables gDomUnit = {0};

namespace {

constexpr uint64_t kMagicU = 0x31554d4f44434353ull;  // "SCCDOMU1" (.scc_dom)
constexpr uint64_t kMagicP = 0x32504d4f44434353ull;  // "SCCDOMP2" (scc_dom_desc, 16 bytes)
constexpr uint64_t kMagicP1 = 0x31504d4f44434353ull;  // "SCCDOMP1": the side-table descriptor, refused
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
    case kDomUnitOldDesc:
      return "DOMAINS: scc_dom_desc is SCCDOMP1, the side-table descriptor from before the pair records: recompile the unit";
    case kDomUnitKabiNoDom:
      return "DOMAINS: a routine table of more than 24 slots (the domain slots) in a unit without .scc_dom";
    case kDomUnitFlagNoDom:
      return "DOMAINS: GC maps with the domain flag (version 3, F bit 0) in a unit without .scc_dom";
    case kDomUnitDomNoFlag:
      return "DOMAINS: .scc_dom in a unit whose GC maps are version 2 or have F bit 0 clear";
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
  *out = {0};
  if (dom_off == 0) return kDomUnitOk;
  // The descriptor: dd = gc_desc + off, checked; 16 bytes in ONE R-only segment.
  uint64_t dd;
  Seg s;
  if (!AddRel(gcd, static_cast<int64_t>(U64(b, dom_off + 16)), &dd) || dd % 8 != 0 ||
      RoSegOf(b, size, dd, 16, &s) < 0) {
    return kDomUnitNotRo;
  }
  const uint64_t magic = SegWord(b, s, dd);
  if (magic == kMagicP1) return kDomUnitOldDesc;
  if (magic != kMagicP || SegWord(b, s, dd + 8) != 1) return kDomUnitDescMagic;
  *out = {dd};
  return kDomUnitOk;
}

uint32_t DomUnitKabi(uint64_t slot_count, uint64_t dom_off) {
  return slot_count > 24 && dom_off == 0 ? kDomUnitKabiNoDom : kDomUnitOk;
}

uint32_t DomUnitKabiV(uint64_t slot_count, uint64_t dom_off, uint64_t maps_version, uint64_t flags) {
  const bool flag = maps_version == 3 && (flags & 1) != 0;
  if (flag && dom_off == 0) return kDomUnitFlagNoDom;
  if (!flag && dom_off != 0) return kDomUnitDomNoFlag;
  if (maps_version == 3 && !flag) return kDomUnitOk;
  return DomUnitKabi(slot_count, dom_off);
}

uint32_t DomUnitLoad(const uint8_t* b, uint64_t size, uint64_t gcd, uint64_t dom_off, uint64_t base) {
  DomUnitTables t;
  if (uint32_t why = DomUnitDesc(b, size, gcd, dom_off, &t)) return why;
  if (t.desc == 0) return kDomUnitOk;  // non-dom: nothing said (default units' output unchanged)
  gDomUnit = {base + t.desc};
  DisplayString("dom unit: scc_dom_desc ");
  DisplayUint64(gDomUnit.desc);
  DisplayString(" (its pair records are in the GC maps)\n");
  return kDomUnitOk;
}
