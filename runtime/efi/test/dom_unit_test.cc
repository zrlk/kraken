/* Host test of the DOMAINS loader carrier (stub/dom_unit_x64.cc; the section-header, descriptor and agreement checks):
   DomUnitShdrs, DomUnitDesc and DomUnitKabiV on real units and on one mutation per refusal. The
   dom units are scc-dom --host raw output (copies in test/dom_unit/), committed with the old
   side-table descriptor (SCCDOMP1), which is now refused: each is checked as committed (refused)
   and with its descriptor's magic set to SCCDOMP2 (the 16-byte descriptor's two words; the old
   one's table words after them are not read), which is accepted;
   the non-dom unit is the default hello1. Build and run: runtime/efi/test/dom_unit_test.sh.
   With -DDOM_UNIT_MUTANT the bounded name scan is dropped (a name is taken as ending at the
   first NUL anywhere, as unit_check's b.index does), and the unterminated-name check must fail. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include <vector>

#include "dom_unit_x64.h"

static int failures = 0;
static void Check(bool ok, const char* what) {
  printf("%s %s\n", ok ? "ok  " : "FAIL", what);
  if (!ok) ++failures;
}

using Buf = std::vector<uint8_t>;
static Buf Read(const char* path) {
  FILE* f = fopen(path, "rb");
  if (!f) { printf("FAIL cannot read %s\n", path); exit(2); }
  Buf b;
  int c;
  while ((c = fgetc(f)) != EOF) b.push_back(static_cast<uint8_t>(c));
  fclose(f);
  return b;
}
template <class T> static T Get(const Buf& b, uint64_t o) { T v; memcpy(&v, b.data() + o, sizeof v); return v; }
template <class T> static void Put(Buf& b, uint64_t o, T v) { memcpy(b.data() + o, &v, sizeof v); }

// scc_gc_desc's vaddr, as LoadRawUnit finds it: the first granule word of the executable segment.
static uint64_t GcDesc(const Buf& b) {
  uint64_t phoff = Get<uint64_t>(b, 0x20);
  uint16_t pe = Get<uint16_t>(b, 0x36), pn = Get<uint16_t>(b, 0x38);
  for (uint16_t i = 0; i < pn; ++i) {
    uint64_t p = phoff + uint64_t{i} * pe;
    if (Get<uint32_t>(b, p) == 1 && (Get<uint32_t>(b, p + 4) & 1)) {
      uint64_t off = Get<uint64_t>(b, p + 8), va = Get<uint64_t>(b, p + 16);
      uint64_t w = va + 0x10000 - 8;
      return w + static_cast<uint64_t>(Get<int64_t>(b, off + (w - va)));
    }
  }
  return 0;
}
// vaddr -> file offset through the PT_LOADs.
static uint64_t Off(const Buf& b, uint64_t va) {
  uint64_t phoff = Get<uint64_t>(b, 0x20);
  uint16_t pe = Get<uint16_t>(b, 0x36), pn = Get<uint16_t>(b, 0x38);
  for (uint16_t i = 0; i < pn; ++i) {
    uint64_t p = phoff + uint64_t{i} * pe;
    uint64_t off = Get<uint64_t>(b, p + 8), v = Get<uint64_t>(b, p + 16), fs = Get<uint64_t>(b, p + 32);
    if (Get<uint32_t>(b, p) == 1 && va >= v && va < v + fs) return off + (va - v);
  }
  printf("FAIL vaddr %llx in no segment\n", (unsigned long long)va);
  exit(2);
}
static uint64_t Sh(const Buf& b, uint16_t i) { return Get<uint64_t>(b, 0x28) + 64ull * i; }
static uint16_t DomIdx(const Buf& b) {
  uint64_t so = Get<uint64_t>(b, Sh(b, Get<uint16_t>(b, 0x3e)) + 24);
  for (uint16_t i = 0; i < Get<uint16_t>(b, 0x3c); ++i)
    if (strcmp(reinterpret_cast<const char*>(b.data() + so + Get<uint32_t>(b, Sh(b, i))), ".scc_dom") == 0) return i;
  return 0;
}

static uint32_t Run(const Buf& b, DomUnitTables* t = nullptr) {
  uint64_t o;
  if (uint32_t w = DomUnitShdrs(b.data(), b.size(), &o)) return w;
  DomUnitTables x;
  uint32_t w = DomUnitDesc(b.data(), b.size(), GcDesc(b), o, &x);
  if (t) *t = x;
  return w;
}
static void Expect(const Buf& b, uint32_t want, const char* what) {
  uint32_t got = Run(b);
  char m[300];
  snprintf(m, sizeof m, "%s -> %s (got %u)", what, want ? DomUnitWhyText(want) : "accepted", got);
  Check(got == want, m);
}

int main(int argc, char** argv) {
  if (argc != 4) { printf("usage: dom_unit_test DOMUNIT1 DOMUNIT2 NONDOM\n"); return 2; }
  for (int u = 1; u <= 2; ++u) {
    const Buf orig = Read(argv[u]);
    printf("-- %s\n", argv[u]);
    Expect(orig, kDomUnitOldDesc, "the dom unit as committed (SCCDOMP1, the side-table descriptor)");
    Buf b = orig;
    {
      const uint64_t d0 = GcDesc(b) + static_cast<uint64_t>(Get<int64_t>(b, Get<uint64_t>(b, Sh(b, DomIdx(b)) + 24) + 16));
      Check(Get<uint64_t>(b, Off(b, d0)) == 0x31504d4f44434353ull, "(set-up: the committed descriptor's magic is SCCDOMP1)");
      Put<uint64_t>(b, Off(b, d0), 0x32504d4f44434353ull);  // SCCDOMP2
    }
    DomUnitTables t;
    Check(Run(b, &t) == kDomUnitOk && t.desc != 0, "the dom unit with SCCDOMP2 is accepted, its descriptor found");
    Check(t.desc == GcDesc(b) + static_cast<uint64_t>(Get<int64_t>(b, Get<uint64_t>(b, Sh(b, DomIdx(b)) + 24) + 16)),
          "scc_dom_desc = scc_gc_desc + .scc_dom's offset");
    uint16_t di = DomIdx(b), sx = Get<uint16_t>(b, 0x3e), sn = Get<uint16_t>(b, 0x3c);
    uint64_t dsh = Sh(b, di), doff = Get<uint64_t>(b, dsh + 24), ssh = Sh(b, sx);
    uint64_t so = Get<uint64_t>(b, ssh + 24), ss = Get<uint64_t>(b, ssh + 32);
    // the section-header check
    { Buf m = b; Put<uint16_t>(m, 0x3c, 0); Expect(m, kDomUnitNoShdrs, "e_shnum 0 (stripped)"); }
    { Buf m = b; Put<uint16_t>(m, 0x3c, 0xff00); Expect(m, kDomUnitShnum, "e_shnum 0xff00"); }
    { Buf m = b; Put<uint16_t>(m, 0x3a, 56); Expect(m, kDomUnitShentsize, "e_shentsize 56"); }
    { Buf m = b; Put<uint16_t>(m, 0x3e, 0); Expect(m, kDomUnitShstrndx, "e_shstrndx 0"); }
    { Buf m = b; Put<uint16_t>(m, 0x3e, sn); Expect(m, kDomUnitShstrndx, "e_shstrndx == e_shnum"); }
    { Buf m = b; Put<uint16_t>(m, 0x3e, 0xffff); Expect(m, kDomUnitShstrndx, "e_shstrndx 0xffff"); }
    { Buf m = b; Put<uint64_t>(m, 0x28, ~0ull - 63); Expect(m, kDomUnitShdrsOut, "e_shoff near 2^64 (wraps unchecked)"); }
    { Buf m = b; Put<uint64_t>(m, 0x28, b.size() - 64ull * sn + 8); Expect(m, kDomUnitShdrsOut, "the table one word past the file"); }
    { Buf m = b; Put<uint32_t>(m, ssh + 4, 1); Expect(m, kDomUnitShstrtab, ".shstrtab not SHT_STRTAB"); }
    { Buf m = b; Put<uint64_t>(m, ssh + 32, ~0ull); Expect(m, kDomUnitShstrtab, ".shstrtab size 2^64-1"); }
    { Buf m = b; Put<uint32_t>(m, Sh(b, 1), static_cast<uint32_t>(ss)); Expect(m, kDomUnitName, "a sh_name == .shstrtab size"); }
    {
      // the name that ends last: cut .shstrtab just before its NUL
      uint64_t last = 0;
      for (uint16_t i = 0; i < sn; ++i) {
        uint64_t nm = Get<uint32_t>(b, Sh(b, i)), e = nm + strlen(reinterpret_cast<const char*>(b.data() + so + nm));
        if (e > last) last = e;
      }
      Buf m = b; Put<uint64_t>(m, ssh + 32, last);
      Expect(m, kDomUnitName, "an unterminated last name (its NUL just past .shstrtab)");
    }
    { Buf m = b; Put<uint32_t>(m, Sh(b, 1), Get<uint32_t>(b, dsh)); Expect(m, kDomUnitDupDom, "two .scc_dom"); }
    { Buf m = b; Put<uint64_t>(m, dsh + 8, 2); Expect(m, kDomUnitDomAlloc, "an ALLOC .scc_dom"); }
    { Buf m = b; Put<uint64_t>(m, dsh + 32, 16); Expect(m, kDomUnitDomShape, ".scc_dom size 16"); }
    { Buf m = b; Put<uint32_t>(m, dsh + 4, 8); Expect(m, kDomUnitDomShape, ".scc_dom NOBITS"); }
    { Buf m = b; Put<uint64_t>(m, dsh + 24, b.size() - 16); Expect(m, kDomUnitDomOut, ".scc_dom 8 bytes past the file"); }
    { Buf m = b; Put<uint64_t>(m, doff, 0); Expect(m, kDomUnitDomMagic, ".scc_dom magic 0"); }
    { Buf m = b; Put<uint64_t>(m, doff + 8, 2); Expect(m, kDomUnitDomMagic, ".scc_dom version 2"); }
    // the descriptor check: the offset (unit_check's negatives)
    const int64_t bad[] = {-67376, int64_t{1} << 40, 0xb38, INT64_MIN};
    for (int64_t v : bad) {
      Buf m = b; Put<int64_t>(m, doff + 16, v);
      char w[80]; snprintf(w, sizeof w, ".scc_dom offset %lld", (long long)v);
      Expect(m, kDomUnitNotRo, w);
    }
    { Buf m = b; Put<int64_t>(m, doff + 16, INT64_MAX); Expect(m, kDomUnitNotRo, ".scc_dom offset INT64_MAX"); }
    { Buf m = b; Put<int64_t>(m, doff + 16, -8); Expect(m, kDomUnitDescMagic, ".scc_dom offset -8"); }
    { Buf m = b; Put<int64_t>(m, doff + 16, Get<int64_t>(b, doff + 16) + 4); Expect(m, kDomUnitNotRo, "scc_dom_desc misaligned"); }
    {
      // the file at an odd address: every field read is a byte copy
      std::vector<uint8_t> raw(b.size() + 1);
      memcpy(raw.data() + 1, b.data(), b.size());
      const uint8_t* ub = raw.data() + 1;
      uint64_t o2;
      DomUnitTables t2;
      bool ok = DomUnitShdrs(ub, b.size(), &o2) == kDomUnitOk &&
                DomUnitDesc(ub, b.size(), GcDesc(b), o2, &t2) == kDomUnitOk && t2.desc == t.desc;
      Check(ok, "the unit read from an odd address: the same descriptor");
    }
    const uint64_t dfo = Off(b, t.desc);
    { Buf m = b; Put<uint64_t>(m, dfo + 8, 2); Expect(m, kDomUnitDescMagic, "scc_dom_desc version 2"); }
    { Buf m = b; Put<uint64_t>(m, dfo + 8, 0); Expect(m, kDomUnitDescMagic, "scc_dom_desc version 0"); }
    { Buf m = b; Put<uint64_t>(m, dfo, 0); Expect(m, kDomUnitDescMagic, "scc_dom_desc magic 0"); }
    { Buf m = b; Put<uint64_t>(m, dfo, 0x33504d4f44434353ull); Expect(m, kDomUnitDescMagic, "scc_dom_desc magic SCCDOMP3"); }
    { Buf m = b; Put<uint64_t>(m, dfo, 0x31504d4f44434353ull); Expect(m, kDomUnitOldDesc, "scc_dom_desc magic SCCDOMP1"); }
    {
      // the descriptor's 16 bytes ending exactly at its segment's end, then one word past it
      uint64_t phoff = Get<uint64_t>(b, 0x20), segend = 0, segoff = 0, segva = 0;
      for (uint16_t i = 0; i < Get<uint16_t>(b, 0x38); ++i) {
        uint64_t p = phoff + 56ull * i, v = Get<uint64_t>(b, p + 16), fs = Get<uint64_t>(b, p + 32);
        if (Get<uint32_t>(b, p) == 1 && t.desc >= v && t.desc < v + fs) { segend = v + fs; segoff = Get<uint64_t>(b, p + 8); segva = v; }
      }
      const uint64_t g = GcDesc(b), at = segend - 16;
      Buf m = b;
      Put<int64_t>(m, doff + 16, static_cast<int64_t>(at - g));
      Put<uint64_t>(m, segoff + (at - segva), 0x32504d4f44434353ull);
      Put<uint64_t>(m, segoff + (at - segva) + 8, 1);
      Expect(m, kDomUnitOk, "a descriptor whose 16 bytes end at its segment's end");
      Put<int64_t>(m, doff + 16, static_cast<int64_t>(at + 8 - g));
      Expect(m, kDomUnitNotRo, "a descriptor 8 bytes past its segment's end");
    }
  }
  Buf h = Read(argv[3]);
  printf("-- %s\n", argv[3]);
  DomUnitTables t;
  Check(Run(h, &t) == kDomUnitOk && t.desc == 0, "the non-dom unit is accepted as non-dom");
  { Buf m = h; Put<uint16_t>(m, 0x3c, 0); Expect(m, kDomUnitNoShdrs, "the non-dom unit stripped (refused under DOMAINS)"); }
  // the agreement check: DomUnitKabi on the dom_off DomUnitShdrs gives each real unit.
  {
    uint64_t dso = 0, dsh = 0;
    Buf s = Read(argv[1]);
    Check(DomUnitShdrs(s.data(), s.size(), &dso) == kDomUnitOk && dso != 0, "(agreement set-up: the dom unit's .scc_dom found)");
    Check(DomUnitShdrs(h.data(), h.size(), &dsh) == kDomUnitOk && dsh == 0, "(agreement set-up: the non-dom unit has none)");
    Check(DomUnitKabi(17, dsh) == kDomUnitOk, "agreement: non-dom unit, 17 slots, accepted");
    Check(DomUnitKabi(24, dsh) == kDomUnitOk, "agreement: non-dom unit, 24 slots, accepted");
    Check(DomUnitKabi(25, dsh) == kDomUnitKabiNoDom, "agreement: non-dom unit, 25 slots, refused");
    Check(DomUnitKabi(39, dsh) == kDomUnitKabiNoDom, "agreement: non-dom unit, 39 slots, refused");
    Check(DomUnitKabi(44, dsh) == kDomUnitKabiNoDom, "agreement: non-dom unit, 44 slots, refused");
    Check(DomUnitKabi(~0ull, dsh) == kDomUnitKabiNoDom, "agreement: non-dom unit, 2^64-1 slots, refused");
    Check(DomUnitKabi(39, dso) == kDomUnitOk, "agreement: dom unit, 39 slots, passes the check (CheckUnitKabi decides the count)");
    Check(DomUnitKabi(24, dso) == kDomUnitOk, "agreement: dom unit, 24 slots, passes the check");
    // the agreement check as loaded (DomUnitKabiV): the domain flag (maps version 3, F bit 0) and .scc_dom must agree.
    Check(DomUnitKabiV(39, dso, 3, 1) == kDomUnitOk, "agreement: .scc_dom and F bit 0, accepted");
    Check(DomUnitKabiV(17, dsh, 3, 0) == kDomUnitOk, "agreement: no .scc_dom and F bit 0 clear, accepted");
    Check(DomUnitKabiV(55, dsh, 3, 0) == kDomUnitOk, "agreement: no .scc_dom, F clear, 55 slots: absent entries, accepted");
    Check(DomUnitKabiV(17, dsh, 3, 1) == kDomUnitFlagNoDom, "agreement: F bit 0 without .scc_dom, refused");
    Check(DomUnitKabiV(39, dso, 3, 0) == kDomUnitDomNoFlag, "agreement: .scc_dom with F bit 0 clear, refused");
    Check(DomUnitKabiV(39, dso, 2, 0) == kDomUnitDomNoFlag, "agreement: .scc_dom with maps version 2, refused");
    Check(DomUnitKabiV(17, dsh, 2, 0) == kDomUnitOk, "agreement: a version-2 unit without .scc_dom, 17 slots, accepted");
  }
  printf("dom_unit_test: %s (%d failing)\n", failures == 0 ? "ok" : "FAILED", failures);
  return failures == 0 ? 0 : 1;
}
