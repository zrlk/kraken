/*
 * Kraken EFI stub, x86-64: memory domains: the dom unit's carrier at
 * load (the section-header and descriptor checks). Built only
 * with KRAKEN_DOMAINS=1; without it both hooks expand to nothing, so the
 * loader's objects do not change.
 *
 * TRUSTED SURFACE: under DOMAINS the raw unit loader
 * (LoadRawUnit, stub_x64.cc) reads the unit's SECTION headers, which it
 * otherwise never reads (they may be stripped). A unit is a dom unit iff it
 * has exactly one section named .scc_dom; scc-dom --host raw emits it,
 * non-alloc and in no segment, as {SCCDOMU1, 1, int64 off}, with
 * scc_dom_desc = scc_gc_desc + off in the read-only data.
 *
 * The section-header check, DomUnitShdrs (on the file, before anything is mapped), refuses:
 *   e_shnum == 0 (this also refuses extended numbering, and refuses a
 *   STRIPPED unit, dom or not: a deliberate DOMAINS-image restriction,
 *   and with the knob off a stripped unit still loads); e_shnum >= 0xff00;
 *   e_shentsize != 64; e_shstrndx == 0 or >= e_shnum (0xffff included);
 *   a section header table outside the file (checked arithmetic); a
 *   .shstrtab that is not SHT_STRTAB or leaves the file; any sh_name at or
 *   past the .shstrtab size, or whose NUL is not inside .shstrtab (a
 *   bounded scan); a second .scc_dom; a .scc_dom that is SHF_ALLOC, not
 *   PROGBITS, not 24 bytes, outside the file, or without SCCDOMU1 version 1.
 *   No symbol table is read.
 * The descriptor check, DomUnitDesc (on the file too: the read-only segments are file-backed,
 * memsz == filesz, so a vaddr maps to one file byte), for a dom unit:
 *   dd = gc_desc + off by __builtin_add_overflow (overflow refused); dd
 *   8-aligned and [dd, dd + 16) inside ONE PT_LOAD whose flags are R only
 *   (filesz >= 16 tested first, then dd - vaddr <= filesz - 16);
 *   SCCDOMP2 version 1. The descriptor is 16 bytes: {SCCDOMP2, 1}. The
 *   pair records are in the GC maps (version 3, F bit 0), which the trusted
 *   gate recomputes; the side tables (scc_dom_pairs_sm/_gc) and their
 *   descriptor words are retired. A descriptor with the old magic SCCDOMP1
 *   (a unit from before the pair records, whose frame pairs only a side
 *   table names) is refused with its own code; any other magic or version
 *   is refused.
 * A unit without .scc_dom is a non-dom unit. The agreement check, DomUnitKabi (after DomUnitShdrs, whose refusal is
 * final, and before CheckUnitKabi): a non-dom unit whose routine table has more than 24 slots (the
 * domain slots, 24 and up) is refused, so only a unit that declares its pair words to the collector
 * can reach a domain routine. A dom unit's .scc_dom is then checked whole by DomUnitDesc (the DESC
 * hook), whose refusal is final too. A found .scc_dom never has file offset 0 (the ELF header is
 * there), so dom_off 0 means none.
 */
#ifndef KRAKEN_EFI_DOM_UNIT_X64_H_
#define KRAKEN_EFI_DOM_UNIT_X64_H_

#include <stdint.h>  // clang's own header

#if KRAKEN_DOMAINS

/* Why a unit is refused (0: not refused); DomUnitWhyText names it. */
enum DomUnitWhy : uint32_t {
  kDomUnitOk = 0,
  kDomUnitNoShdrs,      // e_shnum == 0
  kDomUnitShnum,        // e_shnum >= 0xff00
  kDomUnitShentsize,    // e_shentsize != 64
  kDomUnitShstrndx,     // e_shstrndx 0 or >= e_shnum
  kDomUnitShdrsOut,     // the section header table leaves the file
  kDomUnitShstrtab,     // .shstrtab not SHT_STRTAB, or it leaves the file
  kDomUnitName,         // a section name past .shstrtab, or unterminated in it
  kDomUnitDupDom,       // two sections named .scc_dom
  kDomUnitDomAlloc,     // .scc_dom is SHF_ALLOC
  kDomUnitDomShape,     // .scc_dom not PROGBITS, or not 24 bytes
  kDomUnitDomOut,       // .scc_dom leaves the file
  kDomUnitDomMagic,     // .scc_dom: not SCCDOMU1 version 1
  kDomUnitNotRo,        // scc_dom_desc not inside a read-only, non-executable segment
  kDomUnitDescMagic,    // scc_dom_desc: not SCCDOMP2 version 1 (nor SCCDOMP1)
  kDomUnitOldDesc,      // scc_dom_desc: SCCDOMP1, the side-table descriptor
  kDomUnitKabiNoDom,    // agreement check: a routine table of more than 24 slots in a unit without .scc_dom
  kDomUnitFlagNoDom,    // agreement check: GC maps version 3 with the domain flag in a unit without .scc_dom
  kDomUnitDomNoFlag,    // agreement check: .scc_dom in a unit whose GC maps are version 2 or have F bit 0 clear
  kDomUnitWhyCount
};
const char* DomUnitWhyText(uint32_t why);

/* A unit's scc_dom_desc, as a unit vaddr (DomUnitDesc) or, for the loaded
   unit (gDomUnit), an absolute address; desc == 0: a non-dom unit. */
struct DomUnitTables {
  uint64_t desc;
};
extern DomUnitTables gDomUnit;

/* The section-header check: b[0 .. size) is an ELF64 x86-64 file (LoadRawUnit checked its ident
   and size >= 64). Sets *dom_off to .scc_dom's file offset, or 0. */
uint32_t DomUnitShdrs(const uint8_t* b, uint64_t size, uint64_t* dom_off);
/* The descriptor check: gcd_vaddr is scc_gc_desc's unit vaddr (LoadRawUnit found and checked
   it); dom_off as DomUnitShdrs set it. Fills *out (all 0 for dom_off 0). */
uint32_t DomUnitDesc(const uint8_t* b, uint64_t size, uint64_t gcd_vaddr, uint64_t dom_off,
                     DomUnitTables* out);
/* LoadRawUnit's call: DomUnitDesc, then gDomUnit = *out + base, said. */
uint32_t DomUnitLoad(const uint8_t* b, uint64_t size, uint64_t gcd_vaddr, uint64_t dom_off,
                     uint64_t base);

/* The hooks LoadRawUnit calls. */
#define KRAKEN_DOM_UNIT_SHDRS(b, size)                     \
  uint64_t dom_sd_ = 0;                                    \
  if (uint32_t dom_why_ = DomUnitShdrs(b, size, &dom_sd_)) \
    return RefuseRawUnit(DomUnitWhyText(dom_why_));
/* The agreement check: the domain slots (24 and up) belong to dom units only: a unit that reaches a domain routine
   must declare its pair words to the collector. slot_count > 24 with dom_off 0 is refused (so any
   later, larger slot count inherits the rule). Runs after DomUnitShdrs and before CheckUnitKabi. */
uint32_t DomUnitKabi(uint64_t slot_count, uint64_t dom_off);
/* The agreement check as LoadRawUnit runs it, after the GC maps' load pass (SccGcLoadMaps gives maps_version and
   flags). The two signals of a domain unit must agree: a version-3 unit with F bit 0 set and no
   .scc_dom is refused (kDomUnitFlagNoDom), and so is a unit with .scc_dom whose maps are version
   2 or have F bit 0 clear (kDomUnitDomNoFlag), whatever the slot count. Then a version-3 unit
   with F bit 0 clear passes (its domain slots are absent entries: FillUnitKabiFor); any other
   unit is DomUnitKabi's. */
uint32_t DomUnitKabiV(uint64_t slot_count, uint64_t dom_off, uint64_t maps_version, uint64_t flags);
// p: the routine table's first byte in the file (the slot count is its second word). It only
// records the count: the agreement check runs at KRAKEN_DOM_UNIT_KABIV, after the GC maps' load pass.
#define KRAKEN_DOM_UNIT_KABI(p) uint64_t dom_slots_ = reinterpret_cast<const SccUnitKabi*>(p)->slot_count;
#define KRAKEN_DOM_UNIT_KABIV(mv, f)                                      \
  if (uint32_t dom_why_ = DomUnitKabiV(dom_slots_, dom_sd_, mv, f))       \
    return RefuseRawUnit(DomUnitWhyText(dom_why_));
#define KRAKEN_DOM_UNIT_DESC(b, size, gcd, base)                    \
  if (uint32_t dom_why_ = DomUnitLoad(b, size, gcd, dom_sd_, base)) \
    return RefuseRawUnit(DomUnitWhyText(dom_why_));

#else
#define KRAKEN_DOM_UNIT_SHDRS(b, size)
#define KRAKEN_DOM_UNIT_KABI(p)
#define KRAKEN_DOM_UNIT_KABIV(mv, f)
#define KRAKEN_DOM_UNIT_DESC(b, size, gcd, base)
#endif

#endif  // KRAKEN_EFI_DOM_UNIT_X64_H_
