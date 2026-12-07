// The cycle probes' report (tsc_x64.h).
#include "tsc_x64.h"

#include "debug.h"

extern uint64_t gTicksPerSecond;  // stub_x64.cc (CalibrateTicks)

namespace {

constexpr uint64_t kMagic = 0x3143535443524b4bULL;  // "KRKNTSC1"
constexpr uint64_t kRecordWords = 5 + 64;

uint64_t gLo = 0, gHi = 0;

struct Record {
  uint64_t start, count, sum, least, largest;
  uint64_t bucket[64];
};
static_assert(sizeof(Record) == 8 * kRecordWords, "record layout");

// The bucket holding the median of r's differences.
int MedianBucket(const Record& r) {
  uint64_t seen = 0;
  for (int b = 0; b < 64; ++b) {
    seen += r.bucket[b];
    if (2 * seen >= r.count) return b;
  }
  return 63;
}

void Show(const char* what, const Record& r) {
  DisplayString("tsc ");
  DisplayString(what);
  DisplayString(": count ");
  DisplayUint64(r.count);
  if (r.count == 0) {
    DisplayString("\n");
    return;
  }
  DisplayString(", least ");
  DisplayUint64(r.least);
  DisplayString(", mean ");
  DisplayUint64(r.sum / r.count);
  DisplayString(", largest ");
  DisplayUint64(r.largest);
  int m = MedianBucket(r);
  DisplayString(", median in [");
  DisplayUint64(uint64_t{1} << m);
  DisplayString(", ");
  DisplayUint64(m == 63 ? ~uint64_t{0} : (uint64_t{1} << (m + 1)));
  DisplayString(")\n");
  DisplayString("tsc ");
  DisplayString(what);
  DisplayString(" buckets:");
  for (int b = 0; b < 64; ++b) {
    if (r.bucket[b] == 0) continue;
    DisplayString(" ");
    DisplayUint64(b);
    DisplayString(":");
    DisplayUint64(r.bucket[b]);
  }
  DisplayString("\n");
}

}  // namespace

void TscNoteUnit(const uint8_t* b, uint64_t base) {
  auto u16 = [&](uint64_t o) { return *reinterpret_cast<const uint16_t*>(b + o); };
  auto u32 = [&](uint64_t o) { return *reinterpret_cast<const uint32_t*>(b + o); };
  auto u64 = [&](uint64_t o) { return *reinterpret_cast<const uint64_t*>(b + o); };
  uint64_t phoff = u64(0x20);
  uint16_t phentsize = u16(0x36), phnum = u16(0x38);
  // The first writable PT_LOAD (LoadRawUnit checked the headers), past its
  // routine table (4 KiB).
  for (uint16_t i = 0; i < phnum; ++i) {
    uint64_t h = phoff + uint64_t{i} * phentsize;
    if (u32(h) == 1 && (u32(h + 4) & 2) != 0) {
      gLo = base + u64(h + 16) + 4096;
      gHi = base + u64(h + 16) + u64(h + 40);
      return;
    }
  }
}

void TscReport() {
  if (gHi <= gLo) return;
  const uint64_t* w = nullptr;
  for (uint64_t a = gLo; a + 16 + 2 * sizeof(Record) + 32 <= gHi; a += 8) {
    if (*reinterpret_cast<const uint64_t*>(a) == kMagic &&
        reinterpret_cast<const uint64_t*>(a)[1] == 1) {
      w = reinterpret_cast<const uint64_t*>(a);
      break;
    }
  }
  if (w == nullptr) {
    DisplayString("tsc: no scc_tsc_data in the unit\n");
    return;
  }
  const Record& fn = *reinterpret_cast<const Record*>(w + 2);
  const Record& cal = *reinterpret_cast<const Record*>(w + 2 + kRecordWords);
  char name[33];
  const char* n = reinterpret_cast<const char*>(w + 2 + 2 * kRecordWords);
  for (int i = 0; i < 32; ++i) name[i] = n[i];
  name[32] = 0;
  DisplayString("tsc: calls of ");
  DisplayString(name);
  DisplayString(", cycles at ");
  DisplayUint64(gTicksPerSecond);
  DisplayString(" per second\n");
  Show("fn", fn);
  Show("cal", cal);
  if (fn.count != 0 && cal.count != 0) {
    DisplayString("tsc fn less cal: least ");
    DisplayUint64(fn.least > cal.least ? fn.least - cal.least : 0);
    DisplayString(", mean ");
    uint64_t fm = fn.sum / fn.count, cm = cal.sum / cal.count;
    DisplayUint64(fm > cm ? fm - cm : 0);
    DisplayString("\n");
  }
}
