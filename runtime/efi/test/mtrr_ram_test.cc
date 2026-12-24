// Host test of the RAM MTRR-type core (stub/mtrr_ram_core.h) against the
// bare-metal kit's evaluator (runtime/board/hwval/bm/src/paging.c
// mtrr_type_of, which mtrr_ram_test.sh extracts unchanged into kit_ref.h):
//   1. a recorded board's MTRRs (the kit's facts capture): every System RAM
//      range of its iomem is WB, 0xA0000 UC, 0xC0000 WP, 0x7C000000 UC;
//   2. crafted overlaps: WT+WB is WT, UC+WB is UC, WB+WC is undefined;
//      disabled is UC, no MTRRs is WB; a non-contiguous mask is found;
//   3. random states: TypeOf equals the kit's at every boundary and at random
//      addresses, and RangeOk's first refused piece equals a page-by-page
//      scan with the kit's evaluator.
#include <stdio.h>
#include <string.h>


#include "mtrr_ram_core.h"  // -I runtime/efi/stub (mtrr_ram_test.sh)
#include "kit_ref.h"  // struct mtrr_state, kit_phys_mask_value, mtrr_type_of

namespace {

int fails = 0, checks = 0;
#define EXPECT(ok, ...)        \
  do {                         \
    ++checks;                  \
    if (!(ok)) {               \
      printf("  FAIL ");       \
      printf(__VA_ARGS__);     \
      printf("\n");            \
      ++fails;                 \
    }                          \
  } while (0)
#define X(v) static_cast<unsigned long long>(v)

// splitmix64: a fixed-seed generator, no <random>.
struct Rng {
  uint64_t x;
  uint64_t operator()() {
    uint64_t z = (x += 0x9E3779B97F4A7C15ull);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ull;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBull;
    return z ^ (z >> 31);
  }
};

uint64_t Mask(uint64_t size, uint64_t pm) { return (~(size - 1) & pm) | (1ull << 11); }

struct Pair {
  mtrr_ram::State m;
  struct mtrr_state k;
};

void Init(Pair* p, uint64_t phys_bits, uint64_t def_type, bool fixed) {
  memset(p, 0, sizeof *p);
  p->m.phys_mask = ((1ull << phys_bits) - 1) & ~0xFFFull;
  p->m.present = true;
  p->k.present = 1;
  p->m.def_type = p->k.def_type = def_type;
  p->m.enabled = ((def_type >> 11) & 1) != 0;
  p->k.enabled = p->m.enabled;
  p->m.fixed_enabled = fixed && ((def_type >> 10) & 1) != 0;
  p->k.fixed_enabled = p->m.fixed_enabled;
}

void AddVar(Pair* p, uint64_t base, uint64_t size, int type) {
  uint32_t n = p->m.nvar++;
  p->k.nvar = p->m.nvar;
  p->m.base[n] = p->k.var_base[n] = base | static_cast<uint64_t>(type);
  p->m.mask[n] = p->k.var_mask[n] = Mask(size, p->m.phys_mask);
}

void SetFixed(Pair* p, int i, uint64_t v) { p->m.fixed[i] = p->k.fixed[i] = v; }

int Kit(const Pair& p, uint64_t pa) {
  kit_phys_mask_value = p.m.phys_mask;
  return mtrr_type_of(&p.k, pa);
}

void SameAt(const Pair& p, uint64_t pa, const char* what, int round) {
  int a = mtrr_ram::TypeOf(p.m, pa), b = Kit(p, pa);
  EXPECT(a == b, "%s %d: TypeOf(%llx) %d != kit %d", what, round, X(pa), a, b);
}

void Board1() {
  Pair p;
  Init(&p, 39, 0xc06, true);
  SetFixed(&p, 0, 0x0606060606060606ull);  // 0-0x7FFFF WB
  SetFixed(&p, 1, 0x0606060606060606ull);  // 0x80000-0x9FFFF WB
  SetFixed(&p, 2, 0);                      // 0xA0000-0xBFFFF UC
  for (int i = 3; i < 11; ++i) SetFixed(&p, i, 0x0505050505050505ull);  // 0xC0000- WP
  const uint64_t G = 1ull << 30;
  AddVar(&p, 0x80000000, 2 * G, 0);        // v0
  AddVar(&p, 0x7C000000, 64ull << 20, 0);  // v1
  AddVar(&p, 128 * G, 128 * G, 0);         // v2
  AddVar(&p, 64 * G, 64 * G, 0);           // v3
  AddVar(&p, 32 * G, 32 * G, 0);           // v4
  AddVar(&p, 256 * G, 256 * G, 0);         // v5
  EXPECT(mtrr_ram::FirstNonContiguous(p.m) == p.m.nvar, "board1: contiguous");
  static const uint64_t ram[][2] = {{0x1000, 0x5E000},           {0x5F000, 0xA0000},
                                    {0x100000, 0x4035C000},      {0x4035D000, 0x40393000},
                                    {0x40394000, 0x71AE5000},    {0x75FFF000, 0x76000000},
                                    {0x100000000, 0x47FC00000}};
  for (auto& r : ram) {
    uint64_t at = 0, end = 0;
    int t = 0;
    bool ok = mtrr_ram::RangeOk(p.m, r[0], r[1], &at, &end, &t);
    EXPECT(ok, "board1: RAM %llx-%llx WB (refused at %llx)", X(r[0]), X(r[1]), X(at));
    SameAt(p, r[0], "board1", 0);
    SameAt(p, r[1] - 0x1000, "board1", 0);
  }
  EXPECT(mtrr_ram::TypeOf(p.m, 0xA0000) == 0, "board1: 0xA0000 UC");
  EXPECT(mtrr_ram::TypeOf(p.m, 0xC0000) == 5, "board1: 0xC0000 WP");
  EXPECT(mtrr_ram::TypeOf(p.m, 0x7C000000) == 0, "board1: 0x7C000000 UC");
  EXPECT(mtrr_ram::TypeOf(p.m, 0x7BFFF000) == 6, "board1: 0x7BFFF000 WB");
  uint64_t at, end;
  int t;
  EXPECT(!mtrr_ram::RangeOk(p.m, 0x7B000000, 0x80400000, &at, &end, &t) && at == 0x7C000000 &&
             end == 0x80000000 && t == 0,
         "board1: reserved 0x7B000000-0x803FFFFF refused at 0x7C000000-0x80000000 UC");
  EXPECT(!mtrr_ram::RangeOk(p.m, 0x90000, 0x100000, &at, &end, &t) && at == 0xA0000 &&
             end == 0xA4000 && t == 0,
         "board1: 0x90000-0xFFFFF refused at the first UC fixed piece");
}

void Crafted() {
  Pair p;
  Init(&p, 39, 0xc06, false);
  AddVar(&p, 0x10000000, 0x10000000, 6);
  AddVar(&p, 0x10000000, 0x1000000, 4);
  EXPECT(mtrr_ram::TypeOf(p.m, 0x10000000) == 4, "WT+WB is WT");
  EXPECT(mtrr_ram::TypeOf(p.m, 0x11000000) == 6, "WB alone is WB");
  AddVar(&p, 0x12000000, 0x1000000, 0);
  EXPECT(mtrr_ram::TypeOf(p.m, 0x12000000) == 0, "UC+WB is UC");
  AddVar(&p, 0x14000000, 0x1000000, 1);
  EXPECT(mtrr_ram::TypeOf(p.m, 0x14000000) == -1, "WB+WC is undefined");
  uint64_t at, end;
  int t;
  EXPECT(mtrr_ram::RangeOk(p.m, 0x10000000, 0x12000000, &at, &end, &t), "WT/WB range accepted");
  EXPECT(!mtrr_ram::RangeOk(p.m, 0x10000000, 0x20000000, &at, &end, &t) && at == 0x12000000 &&
             end == 0x13000000 && t == 0,
         "first refused piece is the UC one");
  for (uint64_t a = 0x0F000000; a < 0x21000000; a += 0x800000) SameAt(p, a, "crafted", 0);
  Pair d;
  Init(&d, 39, 0x006, true);  // E=0
  EXPECT(mtrr_ram::TypeOf(d.m, 0x100000) == 0, "disabled is UC");
  EXPECT(!mtrr_ram::RangeOk(d.m, 0x100000, 0x200000, &at, &end, &t) && t == 0, "disabled refused");
  Pair n;
  memset(&n, 0, sizeof n);
  EXPECT(mtrr_ram::TypeOf(n.m, 0x100000) == 6, "no MTRRs is WB");
  Pair c;
  Init(&c, 39, 0xc06, false);
  AddVar(&c, 0x10000000, 0x10000000, 0);
  c.m.mask[0] &= ~(1ull << 30);  // a hole in the mask (its set bits are 28..38)
  c.k.var_mask[0] = c.m.mask[0];
  EXPECT(mtrr_ram::FirstNonContiguous(c.m) == 0, "non-contiguous mask found");
  EXPECT(mtrr_ram::Accepted(6) && mtrr_ram::Accepted(4) && !mtrr_ram::Accepted(5) &&
             !mtrr_ram::Accepted(1) && !mtrr_ram::Accepted(0) && !mtrr_ram::Accepted(2) &&
             !mtrr_ram::Accepted(-1),
         "accepted types are WB and WT only");
}

void Random() {
  Rng rng{20261224};
  static const int kTypes[] = {0, 1, 4, 5, 6, 6, 6, 4, 2};
  for (int round = 0; round < 400; ++round) {
    Pair p;
    uint64_t def = kTypes[rng() % 9] | (1ull << 11) | ((rng() & 1) << 10);
    Init(&p, 36 + rng() % 10, def, true);
    for (int i = 0; i < 11; ++i) {
      uint64_t v = 0;
      for (int b = 0; b < 8; ++b) v |= static_cast<uint64_t>(kTypes[rng() % 9]) << (8 * b);
      SetFixed(&p, i, v);
    }
    int nv = rng() % 9;
    for (int i = 0; i < nv; ++i) {
      uint64_t size = 1ull << (12 + rng() % 13);  // 4 KiB .. 16 MiB
      uint64_t base = (rng() % (32ull << 20)) & ~(size - 1);
      AddVar(&p, base, size, kTypes[rng() % 9]);
      if (rng() % 8 == 0) {  // disabled
        p.m.mask[i] &= ~(1ull << 11);
        p.k.var_mask[i] = p.m.mask[i];
      }
    }
    for (uint32_t n = 0; n < p.m.nvar; ++n) {
      uint64_t s, e;
      if (!mtrr_ram::VarRange(p.m, n, &s, &e)) continue;
      SameAt(p, s, "random", round);
      SameAt(p, e - 0x1000, "random", round);
      SameAt(p, e, "random", round);
    }
    for (int i = 0; i < 64; ++i) SameAt(p, (rng() % (40ull << 20)) & ~0xFFFull, "random", round);
    // RangeOk against a page-by-page scan with the kit's evaluator.
    uint64_t s = (rng() % (34ull << 20)) & ~0xFFFull;
    uint64_t e = s + (((rng() % (6ull << 20)) & ~0xFFFull) + 0x1000);
    uint64_t at = 0, end = 0, want_at = e;
    int t = 0, want_t = 6;
    for (uint64_t a = s; a < e; a += 0x1000) {
      int k = Kit(p, a);
      if (k != 6 && k != 4) {
        want_at = a;
        want_t = k;
        break;
      }
    }
    bool ok = mtrr_ram::RangeOk(p.m, s, e, &at, &end, &t);
    if (want_at == e) {
      EXPECT(ok, "random %d: range %llx-%llx accepted (kit scan)", round, X(s), X(e));
    } else {
      EXPECT(!ok && at == want_at && t == want_t,
             "random %d: range %llx-%llx first refused %llx type %d, kit scan %llx type %d", round,
             X(s), X(e), X(at), t, X(want_at), want_t);
      // Every page of the refused piece has its type.
      for (uint64_t a = at; !ok && a < end; a += 0x1000) {
        if (Kit(p, a) != t) {
          EXPECT(false, "random %d: piece %llx-%llx not one type at %llx", round, X(at), X(end), X(a));
          break;
        }
      }
    }
  }
}

}  // namespace

int main() {
  Board1();
  Crafted();
  Random();
  printf("mtrr_ram_test: %d checks, %d failed: %s\n", checks, fails, fails ? "FAIL" : "all passed");
  return fails ? 1 : 0;
}
