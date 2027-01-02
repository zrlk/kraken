/*
 * Kraken EFI stub, x86-64: the marker's tracing (marktrace_x64.h; built only
 * in the marker's image, KRAKEN_MARKER).
 */
#include "marktrace_x64.h"

#include "debug.h"        // PANIC
#include "heap_x64.h"     // HeapSBase, HeapMappedBytes
#include "mark_x64.h"     // KRAKEN_MARK_HEAL_FIELD, MarkYoung
#include "marker_x64.h"   // MarkBit, MarkCharge, MarkTest
#include "markq_x64.h"    // MarkStat, MarkStatAdd, MarkStatSum, MarkDequePush, MarkqFlagsLeft
#include "ord_x64.h"      // OrdLoad64, Xadd64, Cas64, IrqSaveCli
#include "windows_x64.h"  // kColourMask
#include "x64.h"          // kMaxCpus, ThisCpuIndex
#if defined(KRAKEN_LOS) && KRAKEN_LOS && defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK
#include "los_geom_x64.h"  // LosHolds, LosSlotOfAddr, LosFirstOfSlot
#endif
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
#include "marker_dom_x64.h"  // MarkDomTraceWord, MarkDomCharge: pairs classified before they are followed
#endif

extern "C" uint32_t gCpuCount;  // stub_x64.cc: counted before WakeupAPs, then fixed

namespace {

constexpr unsigned kHeaderNShift = 8, kHeaderMShift = 22, kHeaderLenShift = 36;
constexpr uint64_t kHeaderField14 = (uint64_t{1} << 14) - 1;
constexpr uint64_t kHeaderField28 = (uint64_t{1} << 28) - 1;
constexpr uint64_t kHeaderTag = 7, kHeaderFloor = uint64_t{1} << kHeaderNShift;
constexpr uint64_t kNicheTop = 256;  // below: 0 or a niche, never a reference

bool IsHeader(uint64_t w) { return (w & kHeaderTag) == kHeaderTag && w >= kHeaderFloor; }

// Statistics: per CPU (MarkStatAdd, markq_x64.h), summed on read. MARKQ_STATS_CHECK=1 keeps the old shared
// words beside them (Xadd64), and the unit-end report compares each sum with its word (MarkStatsCheck).
#if defined(KRAKEN_MARKQ_STATS_CHECK) && KRAKEN_MARKQ_STATS_CHECK
uint64_t gSkipped, gNotHeap, gRefAlign, gRefHeader, gRefExtent, gRefMark;
uint64_t gQueued, gOld, gScanned, gTraceWords;
uint64_t gLateMarked;  // marked after the term: not pushed (nobody drains), counted
uint64_t gYoung, gYoungBytes;  // kTraceYoung: young objects not marked, and their bytes
#define MQ_STAT(s, g, n) (MarkStatAdd(s, n), Xadd64(&(g), n))
#else
#define MQ_STAT(s, g, n) MarkStatAdd(s, n)
#endif
// b's scan queued (markq_x64.h), its record with it; false when this CPU's close had committed: not queued,
// counted late. The caller counts the push (kMsQueued) before it.
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
bool Push(uint64_t b, uint64_t rec) {
#else
bool Push(uint64_t b) {
#endif
  MarkTask t{};
  t.w0 = b | kMarkTaskObject;
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  t.rec = rec;
#endif
  if (MarkDequePush(t) != kMarkPushLate) return true;
  MQ_STAT(kMsLateMarked, gLateMarked, 1);
  return false;
}

// The step of an object's slices: whole elements of its m trace words, about kMarkSliceWords of them and at least
// one element. A domain-pointer pair lies within one element's trace words (the layout's element stride), so no
// cut falls inside a pair. MARKQ_NEG=slice_fixed_512 (a test build) cuts every kMarkSliceWords words instead, so
// the slice drill's array (m = 6) has a pair cut in two, which the drill must count.
uint64_t SliceStep(uint64_t m) {
#if defined(KRAKEN_MARKQ_NEG_slice_fixed_512) && KRAKEN_MARKQ_NEG_slice_fixed_512
  (void)m;
  return kMarkSliceWords;
#else
  return m == 0 ? kMarkSliceWords : m * (m < kMarkSliceWords ? kMarkSliceWords / m : 1);
#endif
}

// Trace words [j0, j1) of b, whose trace words number `trace`. A pair's name is classified against the whole object
// (MarkDomTraceWord reads its target at j + 1 even past j1). Returns the pairs whose name is in the range and whose
// target is not: 0 unless a cut fell inside a pair. Such a pair's target word is also read again at the next range's
// j0 as an ordinary edge, charged to the object's record instead of the pair's domain.
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
uint64_t ScanRange(uint64_t b, uint64_t rec, uint64_t j0, uint64_t j1, uint64_t trace) {  // rec: as Scan's
#else
uint64_t ScanRange(uint64_t b, uint64_t j0, uint64_t j1, uint64_t trace) {
#endif
  uint64_t split = 0;
  MQ_STAT(kMsTraceWords, gTraceWords, j1 - j0);
  MarkStatMax(kMsMaxTaskWords, j1 - j0);
  for (uint64_t j = j0; j < j1; ++j) {
    uint64_t* const p = reinterpret_cast<uint64_t*>(b - 16 - 8 * j);
    const uint64_t v = OrdLoad64(p);
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
    if (const uint64_t k = MarkDomTraceWord(b, j, trace, v); k != 0) {  // a pair's name (and its target)
      if (j + k > j1) ++split;
      j += k - 1;
      continue;
    }
    [[maybe_unused]] const TraceResult r = MarkObjectUnder(v, rec);
#else
    (void)trace;
    [[maybe_unused]] const TraceResult r = MarkObject(v);
#endif
    KRAKEN_MARK_HEAL_FIELD(p, v, r)  // (a): the field to the generation's colour (marker_heal_x64.cc)
  }
  return split;
}

// Trace words [j, T) of b from one task: the range [j, min(j + L, T)), L = SliceStep(m), after the slice {b, j + L}
// is pushed when j + L < T, so another worker may take the rest while this one scans. If this CPU's close has
// committed, the rest is scanned here, range by range, as the push would have left it to no one; a push into the
// backstop leaves b grey, and its repair scans b whole.
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
void ScanFrom(uint64_t b, uint64_t rec, uint64_t j, uint64_t trace, uint64_t step) {  // rec: b's record
#else
void ScanFrom(uint64_t b, uint64_t j, uint64_t trace, uint64_t step) {
#endif
  for (;;) {
    const uint64_t j1 = trace - j > step ? j + step : trace;
    bool here = false;  // the rest is this task's
    if (j1 < trace) {
      MarkTask t{};
      t.w0 = b | kMarkTaskSlice;
      t.w1 = j1;
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
      t.rec = rec;
#endif
      const MarkPush r = MarkDequePush(t);
      if (r == kMarkPushed) MarkStatAdd(kMsSlices, 1);
      here = r == kMarkPushLate;
    }
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
    [[maybe_unused]] const uint64_t split = ScanRange(b, rec, j, j1, trace);
#else
    [[maybe_unused]] const uint64_t split = ScanRange(b, j, j1, trace);
#endif
    KRAKEN_MARKQ_SLICE_RANGE(b, j, j1, trace, split)
    if (!here) return;
    j = j1;
  }
}

// b's trace words: their number T and the slice step L, from its header (checked by MarkObject when b was marked).
void TraceOf(uint64_t b, uint64_t* trace, uint64_t* step) {
  const uint64_t h = OrdLoad64(reinterpret_cast<const uint64_t*>(b - 8));
  const uint64_t m = (h >> kHeaderMShift) & kHeaderField14, len = (h >> kHeaderLenShift) & kHeaderField28;
  *trace = len * m;
  *step = SliceStep(m);
}

// b is marked and its header checked (MarkObject); its scan from trace word 0, counted once as the object's.
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
void Scan(uint64_t b, uint64_t rec) {  // rec: b's record, its ordinary edges' charge record
#else
void Scan(uint64_t b) {
#endif
  uint64_t trace = 0, step = 0;
  TraceOf(b, &trace, &step);
#if defined(KRAKEN_MARKQ_NEG_stats_skip_scanned) && KRAKEN_MARKQ_NEG_stats_skip_scanned
  Xadd64(&gScanned, 1);  // MARKQ_NEG=stats_skip_scanned: the per-CPU word skipped (MarkStatsCheck must PANIC)
#else
  MQ_STAT(kMsScanned, gScanned, 1);
#endif
  if (trace == 0) return;
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  ScanFrom(b, rec, 0, trace, step);
#else
  ScanFrom(b, 0, trace, step);
#endif
}

}  // namespace

namespace {
// MarkObject's tests before the bit: kTraceQueued here means "an object's
// base b with [*lo, *hi)"; any other result is final (counted, unless kCounted
// is false: MarkPeekQuiet's callers must move no counter the reclaim gate reads).
template <bool kCounted = true>
TraceResult Check(uint64_t v, uint64_t* bp, uint64_t* lo, uint64_t* hi) {
  const uint64_t b = (v >> 47) == 0 ? v & ~kColourMask : v;
  if (b < kNicheTop) {
    if (kCounted) MQ_STAT(kMsSkipped, gSkipped, 1);
    return kTraceSkip;
  }
#if defined(KRAKEN_LOS) && KRAKEN_LOS && defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK
  if (LosHolds(b)) {  // a large object: its exact base only (a Live slot whose recorded header is b - 8)
    const uint64_t hl = b % 8 == 0 ? HeapLosHeaderOf(b - 8) : 0;
    if (hl != b - 8) {  // an interior word, a dead slot, or no slot: refused as an S word with no header is
      if (kCounted) MQ_STAT(kMsRefHeader, gRefHeader, 1);
      return kTraceRefused;
    }
    const uint64_t h = OrdLoad64(reinterpret_cast<const uint64_t*>(b - 8));
    const uint64_t n = (h >> kHeaderNShift) & kHeaderField14, m = (h >> kHeaderMShift) & kHeaderField14;
    const uint64_t len = (h >> kHeaderLenShift) & kHeaderField28;
    unsigned j = 0;
    uint64_t first = 0;
    LosSlotOfAddr(b - 8, &j, &first);
    const uint64_t below = 8 + 8 * len * m, above = 8 * len * n;  // < 2^46 each: no wrap
    if (!IsHeader(h) || below > b - first || above > first + (uint64_t{1} << (21 + j)) - b) {
      if (kCounted) MQ_STAT(kMsRefExtent, gRefExtent, 1);
      return kTraceRefused;
    }
    *bp = b, *lo = b - below, *hi = b + above;
    return kTraceQueued;
  }
#endif
  const uint64_t s = HeapSBase(), bytes = HeapMappedBytes();
  if (b < s || b - s > bytes) { KRAKEN_MARK_HANDLE_CHECK(v)  // b == S's end: an object with no scalar words may end there
    if (kCounted) MQ_STAT(kMsNotHeap, gNotHeap, 1);
    return kTraceNotHeap;
  }
  if (b % 8 != 0 || b < s + 8) {
    if (kCounted) MQ_STAT(kMsRefAlign, gRefAlign, 1);
    return kTraceRefused;
  }
  const uint64_t h = OrdLoad64(reinterpret_cast<const uint64_t*>(b - 8));
  if (!IsHeader(h)) {
    if (kCounted) MQ_STAT(kMsRefHeader, gRefHeader, 1);
    return kTraceRefused;
  }
  const uint64_t n = (h >> kHeaderNShift) & kHeaderField14, m = (h >> kHeaderMShift) & kHeaderField14;
  const uint64_t len = (h >> kHeaderLenShift) & kHeaderField28;
  const uint64_t below = 8 + 8 * len * m, above = 8 * len * n;  // < 2^46 each: no wrap
  if (below > b - s || above > s + bytes - b) {
    if (kCounted) MQ_STAT(kMsRefExtent, gRefExtent, 1);
    return kTraceRefused;
  }
  *bp = b, *lo = b - below, *hi = b + above;
  return kTraceQueued;
}
}  // namespace

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
namespace {
// b (spanning [lo, hi)) queued under rec and its size charged to rec, both or neither: the charge only
// when the push precedes the term, and with interrupts masked from the push to the charge, so this
// CPU runs the publication's flush (MarkDomPublish's round, after the term) only after the charge.
bool PushCharged(uint64_t b, uint64_t lo, uint64_t hi, uint64_t rec) {
  const uint64_t fl = IrqSaveCli();
  const bool ok = Push(b, rec);
  if (ok) MarkDomCharge(rec, (hi - lo + 15) & ~uint64_t{15});  // 16-rounded: the bytes SccRtAlloc placed and charged
  IrqRestore(fl);
  return ok;
}
}  // namespace
#endif

namespace {
// MarkObject(Under)'s body; kYoungTest false for MarkBirth's grey push only. MARKER_NEG=young_marked (20, a
// test image) drops the young test everywhere: today's marking of young objects, the Y0 tooth.
template <bool kYoungTest>
TraceResult MarkOne(uint64_t v, [[maybe_unused]] uint64_t rec) {
  uint64_t b = 0, lo = 0, hi = 0;
  if (const TraceResult r = Check(v, &b, &lo, &hi); r != kTraceQueued) { KRAKEN_MARK_HANDLE_EDGE(v, r) return r; }
#if !(defined(KRAKEN_MARKER_NEG) && KRAKEN_MARKER_NEG == 20)  // MARKER_NEG=young_marked: no young test
  if (kYoungTest && MarkYoung(b - 8)) {  // before the bit: a young object is live by its TAMS (marktrace_x64.h)
    MQ_STAT(kMsYoung, gYoung, 1);
    MQ_STAT(kMsYoungBytes, gYoungBytes, (hi - lo + 15) & ~uint64_t{15});
    return kTraceYoung;
  }
#endif
  switch (MarkBit(b - 8, lo, hi)) {
    case kMarkNew:
      // Order required: the count before the push, so a term test that reads
      // the count between the two sees it moved (the count delta).
      MQ_STAT(kMsQueued, gQueued, 1);
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
      return PushCharged(b, lo, hi, rec) ? kTraceQueued : kTraceLate;
#else
      return Push(b) ? kTraceQueued : kTraceLate;
#endif
    case kMarkOld:
      MQ_STAT(kMsOld, gOld, 1);
      return kTraceOld;
    default:
      MQ_STAT(kMsRefMark, gRefMark, 1);
      return kTraceRefused;
  }
}
}  // namespace

TraceResult MarkObject(uint64_t v) { return MarkOne<true>(v, 0); }
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
TraceResult MarkObjectUnder(uint64_t v, uint64_t rec) { return MarkOne<true>(v, rec); }
#endif

TraceResult MarkObjectBirth(uint64_t v, uint64_t rec) { return MarkOne<false>(v, rec); }

TraceResult MarkPeek(uint64_t v) {
  uint64_t b = 0, lo = 0, hi = 0;
  if (const TraceResult r = Check(v, &b, &lo, &hi); r != kTraceQueued) return r;
  return MarkTest(b - 8) ? kTraceOld : kTraceUnmarked;
}

TraceResult MarkPeekQuiet(uint64_t v) {
  uint64_t b = 0, lo = 0, hi = 0;
  if (const TraceResult r = Check<false>(v, &b, &lo, &hi); r != kTraceQueued) return r;
  return MarkTest(b - 8) ? kTraceOld : kTraceUnmarked;
}

bool MarkEnqueueMarked(uint64_t b) {
  MQ_STAT(kMsQueued, gQueued, 1);  // the same order as MarkObject's
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  return Push(b, 0);
#else
  return Push(b);
#endif
}
#if defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK  // the heal's mark mode only
bool MarkAdoptHealed(uint64_t a) {
  uint64_t b = 0, lo = 0, hi = 0;
  if (Check(a, &b, &lo, &hi) != kTraceQueued) return false;
  if (MarkCharge(b - 8, lo, hi) != kMarkOld) return false;  // the heal's bit: the charge, once
  MarkEnqueueMarked(b);  // a closed queue counts it late (the post-term push check PANICs first)
  return true;
}
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
bool MarkAdoptHealedUnder(uint64_t a, uint64_t rec) {
  uint64_t b = 0, lo = 0, hi = 0;
  if (Check(a, &b, &lo, &hi) != kTraceQueued) return false;
  if (MarkCharge(b - 8, lo, hi) != kMarkOld) return false;  // the heal's bit: the charge, once
  MQ_STAT(kMsQueued, gQueued, 1);  // MarkEnqueueMarked's order
  PushCharged(b, lo, hi, rec);  // a closed queue counts it late, uncharged (the post-term push check PANICs first)
  return true;
}
#endif
#endif
// A task's scan (a worker's, or the flipper's working beside them): an object from its first trace word, or a
// slice {b, j} of one from word j (markq_x64.h, slices).
void MarkScanTask(const MarkTask& t) {
  const uint64_t kind = t.w0 & kMarkTaskKindMask, b = t.w0 & ~kMarkTaskKindMask;
  if (kind == kMarkTaskObject) {
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
    Scan(b, t.rec);
#else
    Scan(b);
#endif
    return;
  }
  if (kind != kMarkTaskSlice) PANIC("marker: a task of an unknown kind");
  uint64_t trace = 0, step = 0;
  TraceOf(b, &trace, &step);
  if (t.w1 == 0 || t.w1 >= trace) PANIC("marker: a slice task outside its object's trace words");
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  ScanFrom(b, t.rec, t.w1, trace, step);
#else
  ScanFrom(b, t.w1, trace, step);
#endif
}

TraceCounts TraceCountsOf() {
  return TraceCounts{MarkStatSum(kMsSkipped),    MarkStatSum(kMsNotHeap), MarkStatSum(kMsRefAlign),
                     MarkStatSum(kMsRefHeader),  MarkStatSum(kMsRefExtent), MarkStatSum(kMsRefMark),
                     MarkStatSum(kMsQueued),     MarkStatSum(kMsOld),     MarkStatSum(kMsScanned),
                     MarkStatSum(kMsTraceWords), MarkStatSum(kMsLateMarked), MarkqFlagsLeft(), MarkStatSum(kMsYoung),
                     MarkStatSum(kMsYoungBytes)};
}

// One line per CPU, written only by that CPU (MarkAddLocal64, markq_x64.h); read by sums, one load per word.
struct alignas(64) MarkCpuStats {
  uint64_t w[kMsCount];
};
MarkCpuStats gMs[kMaxCpus];

void MarkStatAdd(MarkStat s, uint64_t n) { MarkAddLocal64(&gMs[ThisCpuIndex()].w[s], n); }

uint64_t MarkStatOn(uint32_t c, MarkStat s) { return OrdLoad64(&gMs[c].w[s]); }

uint64_t MarkStatSum(MarkStat s) {
  uint64_t t = 0;
  for (uint32_t c = 0; c < gCpuCount; ++c) t += OrdLoad64(&gMs[c].w[s]);
  return t;
}

void MarkStatMax(MarkStat s, uint64_t v) {
  uint64_t* const p = &gMs[ThisCpuIndex()].w[s];
  for (uint64_t m = OrdLoad64(p); m < v;) {
    const uint64_t was = Cas64(p, m, v);
    if (was == m) break;
    m = was;
  }
}

uint64_t MarkStatMaxOf(MarkStat s) {
  uint64_t t = 0;
  for (uint32_t c = 0; c < gCpuCount; ++c) {
    const uint64_t v = OrdLoad64(&gMs[c].w[s]);
    if (v > t) t = v;
  }
  return t;
}

#if defined(KRAKEN_MARKQ_STATS_CHECK) && KRAKEN_MARKQ_STATS_CHECK
// MARKQ_STATS_CHECK=1: at the unit's end (nothing marks, heals or runs), every per-CPU sum equals its shared word.
uint64_t MarkStatsCheck() {
  struct Pair {
    MarkStat s;
    const uint64_t* g;
    const char* name;
  };
  const Pair ps[] = {{kMsSkipped, &gSkipped, "skipped"},       {kMsNotHeap, &gNotHeap, "not_heap"},
                     {kMsRefAlign, &gRefAlign, "ref_align"},    {kMsRefHeader, &gRefHeader, "ref_header"},
                     {kMsRefExtent, &gRefExtent, "ref_extent"}, {kMsRefMark, &gRefMark, "ref_mark"},
                     {kMsQueued, &gQueued, "queued"},           {kMsOld, &gOld, "old"},
                     {kMsScanned, &gScanned, "scanned"},        {kMsTraceWords, &gTraceWords, "trace_words"},
                     {kMsLateMarked, &gLateMarked, "late_marked"}, {kMsYoung, &gYoung, "young"},
                     {kMsYoungBytes, &gYoungBytes, "young_bytes"}};
  uint64_t k = 0;
  for (const Pair& p : ps) {
    if (MarkStatSum(p.s) != OrdLoad64(p.g)) {
      DisplayString("markq: stats differ: ");
      DisplayString(p.name);
      DisplayString("\n");
      PANIC("markq: stats differ");
    }
    ++k;
  }
  return k;
}
#endif
