// Kraken EFI stub, x86-64: the debug-trap timing self-test (db_selftest_x64.h;
// the rounds and handlers are in db_selftest.asm).

#include "db_selftest_x64.h"

#include "debug.h"
#include "gctab_x64.h"
#include "smp_ord_x64.h"  // LfenceRdtsc
#include "stub.h"  // halt_forever, memset
#include "x64.h"
#include "x64_mmu.h"  // AllocatePages

#ifndef KRAKEN_DB_SELFTEST_ROUNDS
#define KRAKEN_DB_SELFTEST_ROUNDS 1000000
#endif

extern uint64_t gTicksPerSecond;          // stub_x64.cc
extern InterruptDescriptor64* gLongModeIDT;  // stub_x64.cc

extern "C" {
// db_selftest.asm
extern volatile uint64_t gDbT2, gDbTraps, gDbFailures;
extern volatile uint64_t gDbEoi;
void DbRound0(uint64_t* t);
void DbRound16(uint64_t* t);
void DbRound256(uint64_t* t);
void DbRoundMem256(uint64_t* t, uint8_t* buffer);
void DbRoundArm16(uint64_t* t, volatile uint32_t* lapic);
void DbRoundArm256(uint64_t* t, volatile uint32_t* lapic);
void DbRoundDr7(uint64_t* t);
void DbRoundInt(uint64_t* t);
void DbRoundIpi(uint64_t* t, volatile uint32_t* lapic);
void DbTrapEntry();
void DbIntEntry();
void DbIpiEntry();
void DbArmEntry();
extern volatile uint64_t gDbGpHit;
uint64_t DbSafeRdmsr(uint32_t msr);
void DbGpEntry();
// ranges: n (start, bytes) pairs; every line of each, then MFENCE.
void DbFlushRangesFenced(const uint64_t* ranges, uint64_t n);
// lines: n addresses; the line of each, then MFENCE.
void DbFlushLinesFenced(const uint64_t* lines, uint64_t n);
}
extern uint64_t gTscRateForUnits;  // stub_x64.cc, CheckTsc: 0 if the check refused

namespace {

constexpr uint64_t kRounds = KRAKEN_DB_SELFTEST_ROUNDS;
constexpr uint64_t kWarmup = 1000;
constexpr uint32_t kArmVector = 0x3d, kRtVector = 0x3e;  // db_selftest.asm
constexpr uint32_t kLvtMasked = 1u << 16;  // the LVT timer entry's mask bit (x64.h kLapicLvtTimer)

// One part's distribution: a histogram of one-tick buckets below kBuckets,
// with the count above it, the least, the greatest and the sum, so that the
// least, mean, 99.9th percentile and worst need neither the samples nor a
// sort.
constexpr uint64_t kBuckets = 65536;
struct Hist {
  uint32_t* b;
  uint64_t n, sum, least, worst, over;
  void Clear() {
    memset(b, 0, kBuckets * sizeof(uint32_t));
    n = sum = worst = over = 0;
    least = ~uint64_t{0};
  }
  void Add(uint64_t v) {
    ++n;
    sum += v;
    if (v < least) least = v;
    if (v > worst) worst = v;
    if (v < kBuckets) {
      ++b[v];
    } else {
      ++over;
    }
  }
  // The least v with at least 99.9 % of the samples <= v; ~0 if that lies
  // above the buckets.
  uint64_t P999() const {
    uint64_t want = n - n / 1000, seen = 0;
    for (uint64_t v = 0; v < kBuckets; ++v) {
      seen += b[v];
      if (seen >= want) return v;
    }
    return ~uint64_t{0};
  }
};

constexpr int kParts = 5;
Hist gHist[kParts];

// One screen line, built in a buffer so that its check value can be
// appended: the sum of every run of decimal digits in the line after the
// prefix, mod 9973 (m0_parse.py recomputes it from the typed line). Lines
// stay within 100 columns so that nothing wraps on the screen.
constexpr uint64_t kCheckMod = 9973;
constexpr const char* kPrefix = "dbt: ";
char gLine[192];
int gLen = 0;
uint64_t gCheckSum = 0;  // the sum of the check values printed so far

void Put(const char* t) {
  while (*t && gLen < static_cast<int>(sizeof gLine) - 1) gLine[gLen++] = *t++;
  gLine[gLen] = 0;
}

void PutDec(uint64_t v) {
  char st[21];
  char* p = &st[20];
  *p = 0;
  do {
    *--p = static_cast<char>('0' + v % 10);
    v /= 10;
  } while (v != 0);
  Put(p);
}

// Ends the line: appends " ck=N", shows it and adds N to gCheckSum.
void Emit() {
  uint64_t sum = 0, run = 0;
  bool in = false;
  for (int i = 0; i < gLen; ++i) {
    char c = gLine[i];
    if (c >= '0' && c <= '9') {
      run = run * 10 + static_cast<uint64_t>(c - '0');
      in = true;
    } else if (in) {
      sum += run;
      run = 0;
      in = false;
    }
  }
  if (in) sum += run;
  uint64_t ck = sum % kCheckMod;
  Put(" ck=");
  PutDec(ck);
  Put("\n");
  DisplayString(kPrefix);
  DisplayString(gLine);
  gCheckSum += ck;
  gLen = 0;
  gLine[0] = 0;
}

uint64_t Ns(uint64_t ticks) {
  return gTicksPerSecond == 0 ? 0 : ticks * 1000000000ull / gTicksPerSecond;
}

// A tick value of a histogram: ">65535" beyond the buckets.
void PutP999(const Hist& h) {
  uint64_t p = h.P999();
  if (p == ~uint64_t{0}) {
    Put(">");
    PutDec(kBuckets - 1);
  } else {
    PutDec(p);
  }
}

// " tot least mean p999 worst" of the total.
void PutTotal(const Hist& h) {
  Put(" tot ");
  PutDec(h.least);
  Put(" ");
  PutDec(h.n == 0 ? 0 : h.sum / h.n);
  Put(" ");
  PutP999(h);
  Put(" ");
  PutDec(h.worst);
}

// " ns p999 worst" of the total, in ns.
void PutTotalNs(const Hist& h) {
  uint64_t p = h.P999();
  Put(" ns ");
  if (p == ~uint64_t{0}) {
    Put(">");
    PutDec(Ns(kBuckets - 1));
  } else {
    PutDec(Ns(p));
  }
  Put(" ");
  PutDec(Ns(h.worst));
}

// " name least p999" of a part.
void PutPart(const char* name, const Hist& h) {
  Put(" ");
  Put(name);
  Put(" ");
  PutDec(h.least);
  Put(" ");
  PutP999(h);
}

void SetGate(uint32_t vector, void (*handler)()) {
  uint64_t h = reinterpret_cast<uint64_t>(handler);
  InterruptDescriptor64& d = gLongModeIDT[vector];
  d.offset_1 = h & 0xffff;
  d.offset_2 = (h >> 16) & 0xffff;
  d.offset_3 = static_cast<uint32_t>(h >> 32);
}

uint64_t ReadDr7() {
  uint64_t v;
  __asm__ volatile("mov %%dr7, %0" : "=r"(v));
  return v;
}

// LFENCE, then the TSC (smp_ord_x64.asm).
uint64_t FencedTsc() { return LfenceRdtsc(); }

uint64_t gFailures = 0;

void Fail(const char* what) {
  Put(what);
  Put(": FAILED");
  Emit();
  ++gFailures;
}

// The SMI counter (MSR_SMI_COUNT, 34H, bits 31:0; SDM Vol. 4 chapter 2,
// model-specific): read on an Intel family 6 CPU with #GP caught
// (DbSafeRdmsr), so that a CPU or an emulator without it cannot halt the
// test; gSmi is false when it is absent or faulted.
bool gSmi = false;

bool SmiRead(uint32_t* v) {
  if (!gSmi) return false;
  InterruptDescriptor64 saved = gLongModeIDT[13];
  SetGate(13, &DbGpEntry);
  uint64_t x = DbSafeRdmsr(0x34);
  gLongModeIDT[13] = saved;
  if (gDbGpHit != 0) {
    gSmi = false;
    return false;
  }
  *v = static_cast<uint32_t>(x);
  return true;
}

// The unit's GC tables, for the rows with a cache-cold lookup: their lines
// are flushed before each lookup.
SccGcUnit gUnit;
bool gHaveUnit = false;
uint64_t gLookupPc = 0;

void FlushTables() {
  const uint64_t ranges[6] = {
      reinterpret_cast<uint64_t>(gUnit.desc), sizeof(SccGcDesc),
      reinterpret_cast<uint64_t>(gUnit.maps),
      sizeof(SccGcMaps) + gUnit.maps->n_entries * sizeof(SccGcMapEntry) +
          gUnit.maps->n_roots * sizeof(uint64_t),
      reinterpret_cast<uint64_t>(gUnit.succs),
      sizeof(SccGcSuccs) + gUnit.succs->n_entries * sizeof(SccGcSuccsEntry) +
          gUnit.succs->n_next * sizeof(uint64_t)};
  DbFlushRangesFenced(ranges, 3);
}

enum class Shape {
  kTrap,  // T0 arm T1 run+entry T2 ret T3
  kArm,   // T0 IPI+arm (in the handler) T1 run+entry T2 ret T3
  kCold,  // a cold lookup, then kTrap
  kDr7,   // T0 the write T1
  kRt,    // T0 entry T2 ret T3
};

// The cold rows' step before the trap round: flush, then one timed lookup
// (its ticks, the "lk" part); kNoPre for the other rows.
struct NoPre {
  uint64_t operator()(bool* ok) const {
    (void)ok;
    return 0;
  }
};
constexpr NoPre kNoPre{};

template <typename P, typename F>
void RowP(const char* label, Shape shape, uint64_t traps, P pre, F round);

template <typename F>
void Row(const char* label, Shape shape, uint64_t traps, F round);

// Runs `round` kWarmup + kRounds times (the first kWarmup not counted),
// prints one line and checks the #DBs taken: `traps` per round.
// `pre` runs before each round; its result is the "lk" part.
template <typename P, typename F>
void RowP(const char* label, Shape shape, uint64_t traps, P pre, F round) {
  for (auto& h : gHist) h.Clear();
  uint64_t traps0 = gDbTraps, fails0 = gDbFailures;
  uint32_t smi0 = 0;
  bool smi_ok0 = SmiRead(&smi0);
  bool checks_ok = true;  // DR7 back to nothing enabled, every lookup answered
  for (uint64_t i = 0; i < kWarmup + kRounds; ++i) {
    uint64_t t[4] = {};
    uint64_t look = 0;
    look = pre(&checks_ok);
    round(t);
    if ((ReadDr7() & 0xff) != 0) checks_ok = false;
    if (i < kWarmup) continue;
    uint64_t t2 = gDbT2;
    switch (shape) {
      case Shape::kTrap:
      case Shape::kArm:
      case Shape::kCold:
        gHist[0].Add(t[3] - t[0] + look);
        gHist[1].Add(t[1] - t[0]);
        gHist[2].Add(t2 - t[1]);
        gHist[3].Add(t[3] - t2);
        gHist[4].Add(look);
        break;
      case Shape::kDr7:
        gHist[0].Add(t[1] - t[0]);
        break;
      case Shape::kRt:
        gHist[0].Add(t[3] - t[0]);
        gHist[2].Add(t2 - t[0]);
        gHist[3].Add(t[3] - t2);
        break;
    }
  }
  bool ok = gDbTraps - traps0 == traps * (kWarmup + kRounds) && gDbFailures == fails0 && checks_ok;
  uint32_t smi1 = 0;
  bool smi_ok = smi_ok0 && SmiRead(&smi1);
  Put(label);
  PutTotal(gHist[0]);
  Put(" smi=");
  if (smi_ok) {
    PutDec(static_cast<uint32_t>(smi1 - smi0));
  } else {
    Put("?");
  }
  if (!ok) Put(" FAILED");
  Emit();
  // The second line: the total in ns and the parts.
  Put(" ");
  PutTotalNs(gHist[0]);
  switch (shape) {
    case Shape::kTrap:
      PutPart("arm", gHist[1]);
      PutPart("run", gHist[2]);
      PutPart("ret", gHist[3]);
      break;
    case Shape::kArm:
      PutPart("ipi+arm", gHist[1]);
      PutPart("run", gHist[2]);
      PutPart("ret", gHist[3]);
      break;
    case Shape::kCold:
      PutPart("lk", gHist[4]);
      PutPart("arm", gHist[1]);
      PutPart("run", gHist[2]);
      PutPart("ret", gHist[3]);
      break;
    case Shape::kDr7:
      break;
    case Shape::kRt:
      PutPart("entry", gHist[2]);
      PutPart("ret", gHist[3]);
      break;
  }
  Emit();
  if (!ok) ++gFailures;
}

// One timed lookup at pc (the "lk" part); a refusal fails the row.
uint64_t TimedLookup(uint64_t pc, bool* ok) {
  uint64_t out[2];
  uint64_t a = FencedTsc();
  int r = SccNextSafePoints(pc, out, 2);
  uint64_t lk = FencedTsc() - a;
  if (r < 0) *ok = false;
  return lk;
}

// The cold rows of v2: every line of the tables flushed, then the lookup at
// the fixed pc. The path through both binary searches is the same in every
// round, so the branch predictor learns it and the probes' loads overlap.
template <typename F>
void Row(const char* label, Shape shape, uint64_t traps, F round) {
  if (shape == Shape::kCold) {
    RowP(label, shape, traps, [](bool* ok) {
      FlushTables();
      return TimedLookup(gLookupPc, ok);
    }, round);
  } else {
    RowP(label, shape, traps, kNoPre, round);
  }
}

// A xorshift64 sequence (fixed seed: the same rounds on every boot).
uint64_t gRand = 0x9e3779b97f4a7c15ull;
uint64_t Rand() {
  gRand ^= gRand << 13;
  gRand ^= gRand >> 7;
  gRand ^= gRand << 17;
  return gRand;
}

// A pc one byte into a block chosen at random: a different search path in
// most rounds, as the threads a drive meets would give.
uint64_t RandomPc() {
  const SccGcSuccs* s = gUnit.succs;
  return gUnit.text_start + s->entries[Rand() % s->n_entries].blk + 1;
}

// The lines one lookup at pc reads from the tables, found by doing its two
// binary searches again here (gctab_x64.cc: Lookup, Choose, EntryOk, Drive):
// the descriptor, both headers, every probed entry, the chosen map entries
// with their words, the block's successor entry and words.
// More lines than kMaxLines fail the row (gLinesOverflow).
constexpr int kMaxLines = 64;
uint64_t gLines[kMaxLines];
int gNLines = 0;
bool gLinesOverflow = false;

void AddLine(const void* p, uint64_t bytes) {
  uint64_t a = reinterpret_cast<uint64_t>(p) & ~uint64_t{63};
  uint64_t end = reinterpret_cast<uint64_t>(p) + bytes;
  for (; a < end; a += 64) {
    bool seen = false;
    for (int i = 0; i < gNLines; ++i) seen = seen || gLines[i] == a;
    if (seen) continue;
    if (gNLines == kMaxLines) {
      gLinesOverflow = true;
      return;
    }
    gLines[gNLines++] = a;
  }
}

void CollectLines(uint64_t pc) {
  gNLines = 0;
  gLinesOverflow = false;
  AddLine(gUnit.desc, sizeof(SccGcDesc));
  const SccGcMaps* m = gUnit.maps;
  AddLine(m, sizeof(SccGcMaps));
  uint64_t off = pc - gUnit.text_start;
  uint64_t a = 0, b = m->n_entries;
  while (a < b) {
    uint64_t mid = a + (b - a) / 2;
    AddLine(&m->entries[mid], sizeof(SccGcMapEntry));
    if (m->entries[mid].pt < off) a = mid + 1; else b = mid;
  }
  const uint64_t* roots = reinterpret_cast<const uint64_t*>(&m->entries[m->n_entries]);
  for (uint64_t i = a; i < m->n_entries && i < a + 2 && m->entries[i].pt == off; ++i) {
    const SccGcMapEntry& x = m->entries[i];
    AddLine(&x, sizeof x);
    AddLine(roots + x.first_root, 8 * (x.n_roots + 2 * x.n_derived + x.n_saves));
  }
  const SccGcSuccs* s = gUnit.succs;
  AddLine(s, sizeof(SccGcSuccs));
  a = 0;
  b = s->n_entries;
  while (a < b) {
    uint64_t mid = a + (b - a) / 2;
    AddLine(&s->entries[mid], sizeof(SccGcSuccsEntry));
    if (s->entries[mid].blk <= off) a = mid + 1; else b = mid;
  }
  if (a > 0) {
    const SccGcSuccsEntry& x = s->entries[a - 1];
    const uint64_t* next = reinterpret_cast<const uint64_t*>(&s->entries[s->n_entries]);
    AddLine(next + x.first_next, 8 * x.n_next);
  }
}

void FlushLines() { DbFlushLinesFenced(gLines, static_cast<uint64_t>(gNLines)); }

// Spins for `ticks` counter ticks.
void Spin(uint64_t ticks) {
  uint64_t t0 = FencedTsc();
  while (FencedTsc() - t0 < ticks) __asm__ volatile("pause");
}

// The DRAM control rows' buffer: each probe is a random line of a random
// page in it.
constexpr uint64_t kProbePages = 512;  // 2 MiB
uint8_t* gProbe = nullptr;

uint8_t* ProbeLine() {
  uint64_t page = Rand() % kProbePages, line = Rand() % 64;
  return gProbe + page * 4096 + line * 64;
}

// "dram 1": one line flushed, then one load of it timed (T0, T1).
void DramOne(uint64_t* t) {
  volatile uint64_t* p = reinterpret_cast<volatile uint64_t*>(ProbeLine());
  const uint64_t a = reinterpret_cast<uint64_t>(p);
  DbFlushLinesFenced(&a, 1);
  t[0] = FencedTsc();
  (void)*p;
  t[1] = FencedTsc();
  t[3] = t[1];
}

// "dram chase20": 20 lines at random places, each holding the next one's
// address, flushed, then the chain followed: 20 misses in series, the cost
// of a lookup whose path the branch predictor cannot guess.
constexpr int kChase = 20;
void DramChase(uint64_t* t) {
  uint64_t* line[kChase];
  for (int i = 0; i < kChase; ++i) line[i] = reinterpret_cast<uint64_t*>(ProbeLine());
  for (int i = 0; i < kChase; ++i) {
    *line[i] = i + 1 < kChase ? reinterpret_cast<uint64_t>(line[i + 1]) : 0;
  }
  uint64_t a[kChase];
  for (int i = 0; i < kChase; ++i) a[i] = reinterpret_cast<uint64_t>(line[i]);
  DbFlushLinesFenced(a, kChase);
  t[0] = FencedTsc();
  uint64_t q = reinterpret_cast<uint64_t>(line[0]);
  while (q != 0) q = *reinterpret_cast<volatile uint64_t*>(q);
  t[1] = FencedTsc();
  t[3] = t[1];
}

void HeaderLines() {
  uint32_t a, b, c, d;
  __cpuid(0, a, b, c, d);
  bool intel = b == 0x756e6547 && d == 0x49656e69 && c == 0x6c65746e;  // "GenuineIntel"
  __cpuid(1, a, b, c, d);
  bool hypervisor = (c >> 31) & 1;
  uint32_t family = ((a >> 8) & 0xf) + ((a >> 20) & 0xff);
  uint32_t model = ((a >> 4) & 0xf) | ((a >> 12) & 0xf0);
  char brand[49] = {};
  __cpuid(0x80000000, a, b, c, d);
  if (a >= 0x80000004) {
    for (uint32_t k = 0; k < 3; ++k) {
      __cpuid(0x80000002 + k, a, b, c, d);
      uint32_t w[4] = {a, b, c, d};
      for (int j = 0; j < 16; ++j) brand[16 * k + j] = static_cast<char>(w[j / 4] >> (8 * (j % 4)));
    }
  }
  char* s = brand;
  while (*s == ' ') ++s;
  if (s[0] != 0 && s + 40 < brand + 48) s[40] = 0;  // keep the line within 100 columns
  gSmi = intel && family == 6;
  uint32_t probe;
  SmiRead(&probe);  // clears gSmi if the counter is absent
  Put("cpu ");
  Put(*s ? s : "(no brand string)");
  Put(", family ");
  PutDec(family);
  Put(" model ");
  PutDec(model);
  Put(gSmi ? ", smi counter yes" : ", smi counter no");
  Emit();
  Put("tsc ");
  PutDec(gTicksPerSecond);
  Put(" Hz (ns use it); boot tsc check ");
  Put(gTscRateForUnits != 0 ? "accepted" : "REFUSED");
  Put(" (rate ");
  PutDec(gTscRateForUnits);
  Put(")");
  Emit();
  Put("rounds ");
  PutDec(kRounds);
  Put(" + ");
  PutDec(kWarmup);
  Put(" warm-up; interrupts off, lapic timer masked; all numbers decimal");
  Emit();
  Put("row: label tot least mean p999 worst (ticks) smi; next: ns p999 worst, parts least p999");
  Emit();
  if (hypervisor) {
    Put("under a hypervisor: the times are not measurements");
    Emit();
  }
}

}  // namespace

void DbSelfTest(volatile uint32_t* lapic) {
  __asm__ volatile("cli" ::: "memory");
  // Its self-IPIs and EOIs are stores to the xAPIC page (db_selftest.asm).
  if (gX2apic) PANIC("db selftest: xAPIC only");
  uint32_t lvt = ApicRead(lapic, kLapicLvtTimer);
  ApicWrite(lapic, kLapicLvtTimer, lvt | kLvtMasked);
  gDbEoi = reinterpret_cast<uint64_t>(&lapic[kLapicEndOfInterrupt]);
  uint32_t* buckets = reinterpret_cast<uint32_t*>(
      AllocatePages(kParts * kBuckets * sizeof(uint32_t) / 4096));
  for (int k = 0; k < kParts; ++k) gHist[k].b = buckets + k * kBuckets;
  uint8_t* buffer = reinterpret_cast<uint8_t*>(AllocatePages(1));
  SetGate(1, &DbTrapEntry);
  SetGate(kArmVector, &DbArmEntry);
  __asm__ volatile("mov %0, %%dr7" ::"r"(uint64_t{0x400}));
  DisplayClear(1);
  HeaderLines();

  // The cold rows need the loaded unit's tables. LoadRawUnit refuses a unit
  // that is not scc --host raw output in granule form (its reason is on the
  // screen before DisplayClear wiped it), and then no unit is loaded.
  int find = SccGcFindUnit(gRawUnitCode.code_lo, &gUnit);
  // The cold rows index the maps at version 2's layout (CacheTouch: 24-byte header, 48-byte
  // entries), so a version-3 unit (gctab_x64.h) has none.
  gHaveUnit = find == 0 && gUnit.succs->n_entries > 0 && gUnit.maps->version == 2;
  if (gHaveUnit) {
    // A pc one byte into the middle block: the lookup's binary search and
    // block successors, as a drive does.
    gLookupPc = gUnit.text_start + gUnit.succs->entries[gUnit.succs->n_entries / 2].blk + 1;
  }

  Row("trap N=0", Shape::kTrap, 1, [](uint64_t* t) { DbRound0(t); });
  Row("trap N=16", Shape::kTrap, 1, [](uint64_t* t) { DbRound16(t); });
  Row("trap N=256", Shape::kTrap, 1, [](uint64_t* t) { DbRound256(t); });
  Row("trap mem256", Shape::kTrap, 1, [buffer](uint64_t* t) { DbRoundMem256(t, buffer); });
  if (gHaveUnit) {
    Row("cold N=0", Shape::kCold, 1, [](uint64_t* t) { DbRound0(t); });
    Row("cold N=256", Shape::kCold, 1, [](uint64_t* t) { DbRound256(t); });
    // (a) a random pc per round: the path is not predicted.
    // The pc is picked before the flush: picking it reads the tables.
    RowP("cold rnd", Shape::kCold, 1, [](bool* ok) {
      uint64_t pc = RandomPc();
      FlushTables();
      return TimedLookup(pc, ok);
    }, [](uint64_t* t) { DbRound0(t); });
    // (b) only the lookup's own lines flushed, then 50 us for the flushes'
    // aftermath to drain: if the tail of the cold rows goes, it was the
    // flush of the whole tables.
    CollectLines(gLookupPc);
    RowP("cold min", Shape::kCold, 1, [](bool* ok) {
      if (gLinesOverflow) *ok = false;
      FlushLines();
      Spin(gTicksPerSecond / 20000);
      return TimedLookup(gLookupPc, ok);
    }, [](uint64_t* t) { DbRound0(t); });
    // (d) the lookup with its tables in the caches (its result was checked
    // by the cold rows at the same pc).
    RowP("warm lk", Shape::kDr7, 0, kNoPre, [](uint64_t* t) {
      bool ok = true;
      t[0] = FencedTsc();
      TimedLookup(gLookupPc, &ok);
      t[1] = FencedTsc();
      t[3] = t[1];
    });
  } else if (gRawUnitCode.desc == nullptr) {
    // find is kSccGcNotInUnit here.
    Fail("cold rows: no unit loaded (RAW_UNIT must be scc --host raw output)");
  } else {
    Put("cold rows: the unit's tables are refused, find code ");
    if (find < 0) Put("-");
    PutDec(static_cast<uint64_t>(find < 0 ? -find : find));
    if (find == 0) Put(gUnit.maps->version == 2 ? " (no blocks)" : " (maps version 3: the cold rows read version 2 only)");
    Put(": FAILED");
    Emit();
    ++gFailures;
  }
  // (c) the platform's DRAM alone, no tables: one miss, and 20 in series.
  // If "dram 1" shows the cold rows' tail, the tail is the memory's, not
  // the lookup's or the flushes'.
  gProbe = reinterpret_cast<uint8_t*>(AllocatePages(kProbePages));
  Row("dram 1", Shape::kDr7, 0, [](uint64_t* t) { DramOne(t); });
  Row("dram chase20", Shape::kDr7, 0, [](uint64_t* t) { DramChase(t); });
  Row("irq-arm N=16", Shape::kArm, 1, [lapic](uint64_t* t) { DbRoundArm16(t, lapic); });
  Row("irq-arm N=256", Shape::kArm, 1, [lapic](uint64_t* t) { DbRoundArm256(t, lapic); });
  Row("dr7 write", Shape::kDr7, 0, [](uint64_t* t) { DbRoundDr7(t); });
  SetGate(kRtVector, &DbIntEntry);
  Row("int rt", Shape::kRt, 0, [](uint64_t* t) { DbRoundInt(t); });
  SetGate(kRtVector, &DbIpiEntry);
  Row("ipi rt", Shape::kRt, 0, [lapic](uint64_t* t) { DbRoundIpi(t, lapic); });

  uint64_t sum = gCheckSum;
  Put("done, failures ");
  PutDec(gFailures);
  Put(", ck sum ");
  PutDec(sum);
  Emit();
  halt_forever();
}
