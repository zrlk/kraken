// The kernel-side gap and cost recorder (gaprec_x64.h; GAP_REC=1 only).
#include "gaprec_x64.h"

#include "debug.h"
#include "x64.h"

extern uint64_t gTicksPerSecond;  // stub_x64.cc (CalibrateTicks)

extern "C" {
GapDev gGapRec[kGapDevices];
GapDev* gGapRecCur = nullptr;
uint64_t gGapLastUnpark = 0, gGapUnparks = 0;
}

namespace {

constexpr uint64_t kFlagDevmap = 1, kFlagParked = 2;

GapHist gPrint, gWake;
uint64_t gPrints = 0, gParks = 0;
uint64_t gParkEntry = 0;

void Add(GapHist& h, uint64_t v, uint64_t at) {
  ++h.count;
  h.sum += v;
  if (~v > h.not_least) h.not_least = ~v;
  if (v > h.largest) {
    h.largest = v;
    h.largest_at = at;
  }
  ++h.bucket[63 - __builtin_clzll(v | 1)];
}

// The record of the buffer whose cells start at q (its state word's owner
// index; the caller's routine has checked that q is a buffer's cells).
GapDev& Rec(uint64_t q) {
  uint64_t state = *reinterpret_cast<const uint64_t*>(q - 16);
  return gGapRec[(state & 56) >> 3];
}

// The median's bucket b: the values lie in [2^b, 2^(b+1)).
int Median(const GapHist& h) {
  uint64_t seen = 0;
  for (int b = 0; b < 64; ++b) {
    seen += h.bucket[b];
    if (2 * seen >= h.count) return b;
  }
  return 63;
}

int Percentile99(const GapHist& h) {
  uint64_t seen = 0;
  for (int b = 0; b < 64; ++b) {
    seen += h.bucket[b];
    if (100 * seen >= 99 * h.count) return b;
  }
  return 63;
}

uint64_t gTableSum = 0;

// One screen row: the tag, then the numbers, then chk = their sum mod 97.
void Row(const char* tag, const uint64_t* v, int n) {
  uint64_t sum = 0;
  DisplayString("gap ");
  DisplayString(tag);
  for (int i = 0; i < n; ++i) {
    DisplayString(" ");
    DisplayUint64(v[i]);
    sum += v[i];
  }
  gTableSum += sum;
  DisplayString(" chk ");
  DisplayUint64(sum % 97);
  DisplayString("\n");
}

// count, least, median bucket, p99 bucket, largest, largest's take_back
// number, mean.
void HistRow(const char* tag, const GapHist& h) {
  if (h.count == 0) {
    uint64_t z[1] = {0};
    Row(tag, z, 1);
    return;
  }
  uint64_t v[7] = {h.count, ~h.not_least, uint64_t(Median(h)), uint64_t(Percentile99(h)),
                   h.largest, h.largest_at, h.sum / h.count};
  Row(tag, v, 7);
}

void Buckets(const char* tag, const GapHist& h) {
  if (h.count == 0) return;
  DisplayString("gapb ");
  DisplayString(tag);
  for (int b = 0; b < 64; ++b) {
    if (h.bucket[b] == 0) continue;
    DisplayString(" ");
    DisplayUint64(b);
    DisplayString(":");
    DisplayUint64(h.bucket[b]);
  }
  DisplayString("\n");
}

}  // namespace

void GapRecTakeBack(uint64_t q) {
  GapDev& r = Rec(q);
  gGapRecCur = &r;
  uint64_t now = rdtsc();
  uint64_t last = r.last;
  r.last = now;
  r.open = now;
  r.inside = 0;
  r.flags = 0;
  ++r.takes;
  if (last != 0) Add(r.h1, now - last, r.takes);
}

void GapRecDevmapO(uint64_t q) {
  GapDev& r = Rec(q);
  uint64_t now = rdtsc();
  ++r.devmaps;
  if (r.open == 0 || (r.flags & kFlagDevmap) != 0) return;
  r.flags |= kFlagDevmap;
  Add(r.h2c, now - r.open - r.inside, r.takes);
}

void GapRecLend(uint64_t q) {
  GapDev& r = Rec(q);
  uint64_t now = rdtsc();
  ++r.lend_full;
  if (r.open == 0) return;
  if ((r.flags & kFlagParked) != 0) {
    ++r.parked;
  } else {
    Add(r.h2, now - r.open - r.inside, r.takes);
  }
  r.open = 0;
}

uint64_t GapRecNow() { return rdtsc(); }

void GapRecPrint(uint64_t t0) {
  uint64_t d = rdtsc() - t0;
  ++gPrints;
  Add(gPrint, d, gPrints);
  if (gGapRecCur != nullptr && gGapRecCur->open != 0) gGapRecCur->inside += d;
}

void GapRecParkEntry() {
  ++gParks;
  gParkEntry = rdtsc();
  if (gGapRecCur != nullptr && gGapRecCur->open != 0) gGapRecCur->flags |= kFlagParked;
}

void GapRecWake() {
  uint64_t now = rdtsc();
  uint64_t u = __atomic_load_n(&gGapLastUnpark, __ATOMIC_RELAXED);
  if (u > gParkEntry) Add(gWake, now - u, gParks);
}

// The C path of an unpark (slot 4's entry has its own text); two stores, no
// TCB, no kernel stack.
void GapRecUnpark() {
  ++gGapUnparks;
  __atomic_store_n(&gGapLastUnpark, rdtsc(), __ATOMIC_RELAXED);
}

void GapRecReport() {
  gTableSum = 0;
  // The recorder's own clock cost: the least of 64 back-to-back rdtsc pairs.
  uint64_t cal = ~uint64_t{0};
  for (int i = 0; i < 64; ++i) {
    uint64_t a = rdtsc();
    uint64_t b = rdtsc();
    if (b - a < cal) cal = b - a;
  }
  uint64_t head[5] = {gTicksPerSecond, cal, gPrints, gParks, gGapUnparks};
  Row("hdr", head, 5);
  for (int i = 0; i < kGapDevices; ++i) {
    const GapDev& r = gGapRec[i];
    if (r.takes == 0 && r.devmaps == 0 && r.lend_leaf == 0 && r.lend_full == 0) continue;
    uint64_t c[6] = {uint64_t(i), r.takes, r.devmaps, r.lend_leaf, r.lend_full, r.parked};
    Row("dev", c, 6);
    HistRow("h1", r.h1);
    HistRow("h2c", r.h2c);
    HistRow("h2", r.h2);
  }
  HistRow("h3", gPrint);
  HistRow("h4", gWake);
  DisplayString("gap table ");
  DisplayUint64(gTableSum % 9973);
  DisplayString("\n");
  for (int i = 0; i < kGapDevices; ++i) {
    const GapDev& r = gGapRec[i];
    if (r.takes == 0) continue;
    Buckets("h1", r.h1);
    Buckets("h2c", r.h2c);
    Buckets("h2", r.h2);
  }
  Buckets("h3", gPrint);
  Buckets("h4", gWake);
}
