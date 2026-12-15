/* Host test of the DOMAINS K7b loader carrier (stub/dom_unit_x64.cc):
   DomUnitShdrs and DomUnitDesc on real units and on one mutation per refusal. The dom units
   are scc-dom --host raw output from the DOMAINS c4 evidence (dom_s3_c4/raw/, test/dom_unit/);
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
    Buf b = Read(argv[u]);
    printf("-- %s\n", argv[u]);
    DomUnitTables t;
    Check(Run(b, &t) == kDomUnitOk && t.desc != 0, "the dom unit is accepted, its descriptor found");
    Check(t.desc == GcDesc(b) + static_cast<uint64_t>(Get<int64_t>(b, Get<uint64_t>(b, Sh(b, DomIdx(b)) + 24) + 16)),
          "scc_dom_desc = scc_gc_desc + .scc_dom's offset");
    uint16_t di = DomIdx(b), sx = Get<uint16_t>(b, 0x3e), sn = Get<uint16_t>(b, 0x3c);
    uint64_t dsh = Sh(b, di), doff = Get<uint64_t>(b, dsh + 24), ssh = Sh(b, sx);
    uint64_t so = Get<uint64_t>(b, ssh + 24), ss = Get<uint64_t>(b, ssh + 32);
    // 7c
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
    // 7b: the offset (unit_check's negatives)
    const int64_t bad[] = {-67376, int64_t{1} << 40, 0xb38, INT64_MIN};
    for (int64_t v : bad) {
      Buf m = b; Put<int64_t>(m, doff + 16, v);
      char w[80]; snprintf(w, sizeof w, ".scc_dom offset %lld", (long long)v);
      Expect(m, kDomUnitNotRo, w);
    }
    { Buf m = b; Put<int64_t>(m, doff + 16, INT64_MAX); Expect(m, kDomUnitNotRo, ".scc_dom offset INT64_MAX"); }
    { Buf m = b; Put<int64_t>(m, doff + 16, -8); Expect(m, kDomUnitDescMagic, ".scc_dom offset -8"); }
    { Buf m = b; Put<int64_t>(m, doff + 16, Get<int64_t>(b, doff + 16) + 4); Expect(m, kDomUnitNotRo, "scc_dom_desc misaligned"); }
    // scc_gc_desc's table rels (words 4 and 7): 0 names the descriptor itself
    { uint64_t g = Off(b, GcDesc(b)); Buf m = b; Put<int64_t>(m, g + 32, 0); Expect(m, kDomUnitNoMaps, "scc_gc_desc maps rel 0"); }
    { uint64_t g = Off(b, GcDesc(b)); Buf m = b; Put<int64_t>(m, g + 56, 0); Expect(m, kDomUnitNoMaps, "scc_gc_desc stackmap rel 0"); }
    {
      // the file at an odd address: every field read is a byte copy
      std::vector<uint8_t> raw(b.size() + 1);
      memcpy(raw.data() + 1, b.data(), b.size());
      const uint8_t* ub = raw.data() + 1;
      uint64_t o2;
      DomUnitTables t2;
      bool ok = DomUnitShdrs(ub, b.size(), &o2) == kDomUnitOk &&
                DomUnitDesc(ub, b.size(), GcDesc(b), o2, &t2) == kDomUnitOk && t2.desc == t.desc &&
                t2.sm == t.sm && t2.gc == t.gc;
      Check(ok, "the unit read from an odd address: the same tables");
    }
    uint64_t dd = t.desc, dfo = Off(b, dd), smo = Off(b, t.sm), gco = Off(b, t.gc);
    { Buf m = b; Put<uint64_t>(m, dfo + 8, 2); Expect(m, kDomUnitDescMagic, "scc_dom_desc version 2"); }
    {
      // a pair-free dom unit: both tables keep scc's counts and keys, every entry has no pairs, W 0 (accepted;
      // a count of 0 against scc's nonzero count is refused, the count checks below)
      Buf m = b;
      for (uint64_t at : {smo, gco}) {
        uint64_t k = at == smo ? 3 : 4;
        Put<uint64_t>(m, at + 8, 0);
        for (uint64_t i = 0; i < Get<uint64_t>(b, at); ++i) {
          uint64_t e = at + 16 + 8 * k * i;
          Put<uint64_t>(m, e + 8 * (k - 2), 0);
          Put<uint64_t>(m, e + 8 * (k - 1), 0);
        }
      }
      Expect(m, kDomUnitOk, "every entry with no pairs, W 0 (a pair-free dom unit)");
      Buf z = m; Put<uint64_t>(z, smo, 0); Expect(z, Get<uint64_t>(b, smo) ? kDomUnitSmCount : kDomUnitOk, "the pair-free sm table with count 0");
      DomUnitTables tz; uint64_t oz = 0;
      Check(DomUnitShdrs(m.data(), m.size(), &oz) == kDomUnitOk && DomUnitKabi(39, oz) == kDomUnitOk &&
                DomUnitDesc(m.data(), m.size(), GcDesc(m), oz, &tz) == kDomUnitOk,
            "7a: a pair-free dom unit with 39 slots passes 7a and the descriptor check");
    }
    { Buf m = b; Put<int64_t>(m, dfo + 16, INT64_MAX); Expect(m, kDomUnitTableOut, "the sm table word INT64_MAX"); }
    { Buf m = b; Put<int64_t>(m, dfo + 24, -0x20000); Expect(m, kDomUnitTableOut, "the gc table before the segment"); }
    { Buf m = b; Put<uint64_t>(m, smo, Get<uint64_t>(b, smo) + 1); Expect(m, kDomUnitSmCount, "scc_dom_pairs_sm count + 1"); }
    { Buf m = b; Put<uint64_t>(m, gco, Get<uint64_t>(b, gco) - 1); Expect(m, kDomUnitGcCount, "scc_dom_pairs_gc count - 1"); }
    { Buf m = b; Put<uint64_t>(m, gco + 8, uint64_t{1} << 61); Expect(m, kDomUnitTableOut, "gc pair words 2^61 (8 * words overflows)"); }
    {
      // the gc table ending exactly one word past the descriptor's segment
      uint64_t phoff = Get<uint64_t>(b, 0x20), segend = 0;
      for (uint16_t i = 0; i < Get<uint16_t>(b, 0x38); ++i) {
        uint64_t p = phoff + 56ull * i, v = Get<uint64_t>(b, p + 16), fs = Get<uint64_t>(b, p + 32);
        if (Get<uint32_t>(b, p) == 1 && dd >= v && dd < v + fs) segend = v + fs;
      }
      uint64_t n = Get<uint64_t>(b, gco), w = (segend + 8 - t.gc - 16) / 8 - 4 * n;
      Buf m = b; Put<uint64_t>(m, gco + 8, w);
      Check(t.gc + 16 + 8 * (4 * n + w) == segend + 8, "(set-up: the gc table's end is the segment end + 8)");
      Expect(m, kDomUnitTableOut, "the gc table one word past the segment");
      Put<uint64_t>(m, gco + 8, w - 1);
      Check(Run(m) != kDomUnitTableOut, "(control: one word less is inside)");
    }
    if (Get<uint64_t>(b, smo) > 0) { Buf m = b; Put<uint64_t>(m, smo + 16, Get<uint64_t>(b, smo + 16) + 1); Expect(m, kDomUnitSmKeys, "an sm key + 1"); }
    if (Get<uint64_t>(b, gco) > 0) {
      { Buf m = b; Put<uint64_t>(m, gco + 24, Get<uint64_t>(b, gco + 24) ^ 1); Expect(m, kDomUnitGcKeys, "a gc kind word changed"); }
      { Buf m = b; Put<uint64_t>(m, gco + 8, Get<uint64_t>(b, gco + 8) - 1); Expect(m, kDomUnitPairs, "gc pair words odd (one fewer: the table stays inside)"); }
      uint64_t n = Get<uint64_t>(b, gco), e = gco + 16 + 32 * (n - 1);
      { Buf m = b; Put<uint64_t>(m, e + 24, Get<uint64_t>(b, gco + 8)); Expect(m, kDomUnitPairs, "the last gc entry's first past the pairs"); }
      { Buf m = b; Put<uint64_t>(m, e + 24, ~0ull); Expect(m, kDomUnitPairs, "first 2^64-1 (first + n wraps)"); }
    }
  }
  Buf h = Read(argv[3]);
  printf("-- %s\n", argv[3]);
  DomUnitTables t;
  Check(Run(h, &t) == kDomUnitOk && t.desc == 0, "the non-dom unit is accepted as non-dom");
  { Buf m = h; Put<uint16_t>(m, 0x3c, 0); Expect(m, kDomUnitNoShdrs, "the non-dom unit stripped (refused under DOMAINS)"); }
  // 7a: DomUnitKabi on the dom_off DomUnitShdrs gives each real unit.
  {
    uint64_t dso = 0, dsh = 0;
    Buf s = Read(argv[1]);
    Check(DomUnitShdrs(s.data(), s.size(), &dso) == kDomUnitOk && dso != 0, "(7a set-up: the dom unit's .scc_dom found)");
    Check(DomUnitShdrs(h.data(), h.size(), &dsh) == kDomUnitOk && dsh == 0, "(7a set-up: the non-dom unit has none)");
    Check(DomUnitKabi(17, dsh) == kDomUnitOk, "7a: non-dom unit, 17 slots, accepted");
    Check(DomUnitKabi(24, dsh) == kDomUnitOk, "7a: non-dom unit, 24 slots, accepted");
    Check(DomUnitKabi(25, dsh) == kDomUnitKabiNoDom, "7a: non-dom unit, 25 slots, refused");
    Check(DomUnitKabi(39, dsh) == kDomUnitKabiNoDom, "7a: non-dom unit, 39 slots, refused");
    Check(DomUnitKabi(44, dsh) == kDomUnitKabiNoDom, "7a: non-dom unit, 44 slots, refused");
    Check(DomUnitKabi(~0ull, dsh) == kDomUnitKabiNoDom, "7a: non-dom unit, 2^64-1 slots, refused");
    Check(DomUnitKabi(39, dso) == kDomUnitOk, "7a: dom unit, 39 slots, passes 7a (CheckUnitKabi decides the count)");
    Check(DomUnitKabi(24, dso) == kDomUnitOk, "7a: dom unit, 24 slots, passes 7a");
  }
  printf("dom_unit_test: %s (%d failing)\n", failures == 0 ? "ok" : "FAILED", failures);
  return failures == 0 ? 0 : 1;
}
