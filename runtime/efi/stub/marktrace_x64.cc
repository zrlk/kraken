/*
 * Kraken EFI stub, x86-64: the marker's tracing (marktrace_x64.h; built only
 * in the marker's test image, GC_MARKER_TEST=2).
 */
#include "marktrace_x64.h"

#include "debug.h"        // PANIC
#include "heap_x64.h"     // HeapSBase, HeapMappedBytes
#include "mark_x64.h"     // KRAKEN_MARK_HEAL_FIELD, MarkYoung
#include "marker_x64.h"   // MarkBit, MarkCharge, MarkTest
#include "ord_x64.h"      // SpinAcquireIrq32, SpinReleaseIrq32, OrdLoad64, OrdStore32, Xadd64, CasTry32, IrqSaveCli
#include "windows_x64.h"  // kColourMask
#if defined(KRAKEN_LOS) && KRAKEN_LOS && defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK
#include "los_geom_x64.h"  // LosHolds, LosSlotOfAddr, LosFirstOfSlot
#endif
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
#include "marker_dom_x64.h"  // MarkDomTraceWord, MarkDomCharge: pairs classified before they are followed
#endif

// LOS_NEG=rescan_skips_l and LOS_NEG=l_push_lost both lose the first push of an L object, as on a full queue;
// rescan_skips_l also leaves L out of Rescan, l_push_lost keeps Rescan whole (the repair, shown on that loss).
#if defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK && \
    ((defined(KRAKEN_LOS_NEG_rescan_skips_l) && KRAKEN_LOS_NEG_rescan_skips_l) || \
     (defined(KRAKEN_LOS_NEG_l_push_lost) && KRAKEN_LOS_NEG_l_push_lost))
#define KRAKEN_LOS_LOSE_L_PUSH 1
uint64_t PhaseGenLoad();  // phase_x64.cc: gPhaseGen (GC_MARKER_TEST=2, PHASE_HS: GC_RECLAIM's image, which these need)
#if defined(KRAKEN_LOS_NEG_rescan_skips_l) && KRAKEN_LOS_NEG_rescan_skips_l
constexpr const char* kLostPushLine = "los: neg rescan_skips_l: lost push at ";
#else
constexpr const char* kLostPushLine = "los: neg l_push_lost: lost push at ";
#endif
#endif

namespace {

constexpr unsigned kHeaderNShift = 8, kHeaderMShift = 22, kHeaderLenShift = 36;
constexpr uint64_t kHeaderField14 = (uint64_t{1} << 14) - 1;
constexpr uint64_t kHeaderField28 = (uint64_t{1} << 28) - 1;
constexpr uint64_t kHeaderTag = 7, kHeaderFloor = uint64_t{1} << kHeaderNShift;
constexpr uint64_t kNicheTop = 256;  // below: 0 or a niche, never a reference

bool IsHeader(uint64_t w) { return (w & kHeaderTag) == kHeaderTag && w >= kHeaderFloor; }

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
// An entry {b, rec}: rec is the record (a name word, 0 for none) b was charged to; its scan charges
// its ordinary trace words' objects to rec too (marker_dom_x64.h).
struct QueueEntry {
  uint64_t b, rec;
};
QueueEntry gQueue[kMarkQueueEntries];
#else
uint64_t gQueue[kMarkQueueEntries];
#endif
uint64_t gQueueTop = 0;    // entries in gQueue, under gQueueLock
bool gOverflow = false;    // under gQueueLock
bool gClosed = false;      // under gQueueLock: the cycle's mark terminated (MarkTryTerminate); MarkQueueOpen clears it
uint32_t gQueueLock = 0;
uint32_t gDrainOwner = 0;  // 0 free, 1 a drainer runs (CasTry32)

// Counters (Xadd64).
uint64_t gSkipped, gNotHeap, gRefAlign, gRefHeader, gRefExtent, gRefMark;
uint64_t gQueued, gOld, gOverflows, gRescans, gScanned, gTraceWords;
uint64_t gLateMarked;  // marked after the term: not pushed (nobody drains), counted
uint64_t gYoung, gYoungBytes;  // kTraceYoung: young objects not marked, and their bytes
// A lost push's repair: an empty Pop that clears gOverflow owes one Rescan (gRescanOwed), the Rescan pays it,
// and the term adds what is still owed, and an overflow still set, to gOverflowUnrepaired (the reclaim gate's
// word 4). Only the drainer's thread moves gRescanOwed: Pop and Rescan are MarkDrain's, and MarkDrain is
// DrainAll's, on the flipper before its MarkTryTerminate.
uint64_t gRescanOwed, gOverflowUnrepaired;

// False when the cycle is closed: the term is tested under the same lock as
// MarkTryTerminate decides it, so a push either precedes the term (the queue
// is non-empty there, or Pushes() moved: another round) or sees it.
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
bool Push(uint64_t b, uint64_t rec) {
#else
bool Push(uint64_t b) {
#endif
  const uint64_t fl = SpinAcquireIrq32(&gQueueLock);
  if (gClosed) {
    SpinReleaseIrq32(&gQueueLock, fl);
    Xadd64(&gLateMarked, 1);
    return false;
  }
#if defined(KRAKEN_LOS_LOSE_L_PUSH)
  static uint64_t lost_l = 0;  // the first push of an L object is lost, as on a full queue
  const bool lose = LosHolds(b) && lost_l == 0;
  if (lose) lost_l = 1;  // under gQueueLock
#else
  const bool lose = false;
#endif
  if (gQueueTop == kMarkQueueEntries || lose) {
    gOverflow = true;
    Xadd64(&gOverflows, 1);
  } else {
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
    gQueue[gQueueTop++] = QueueEntry{b, rec};
#else
    gQueue[gQueueTop++] = b;
#endif
  }
  SpinReleaseIrq32(&gQueueLock, fl);
#if defined(KRAKEN_LOS_LOSE_L_PUSH)
  if (lose) {  // the loss named (after the lock), so a row tells "lost" from "never lost" and sees its generation
    DisplayString(kLostPushLine);
    DisplayUint64(b);
    DisplayString(" gen ");
    DisplayUint64(PhaseGenLoad());
    DisplayString("\n");
  }
#endif
  return true;
}

// 0: empty; then *overflow := whether a push was lost, and the flag is cleared
// (the caller rescans). Same lock as Push.
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
uint64_t Pop(bool* overflow, uint64_t* rec) {
  const uint64_t fl = SpinAcquireIrq32(&gQueueLock);
  const QueueEntry e = gQueueTop != 0 ? gQueue[--gQueueTop] : QueueEntry{0, 0};
  const uint64_t b = e.b;
  *rec = e.rec;
#else
uint64_t Pop(bool* overflow) {
  const uint64_t fl = SpinAcquireIrq32(&gQueueLock);
  const uint64_t b = gQueueTop != 0 ? gQueue[--gQueueTop] : 0;
#endif
  *overflow = gOverflow;
  if (b == 0 && gOverflow) {
    Xadd64(&gRescanOwed, 1);
    gOverflow = false;  // the caller rescans now
  }
  SpinReleaseIrq32(&gQueueLock, fl);
  return b;
}

// b is marked and its header checked (MarkObject); reads its trace words.
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
void Scan(uint64_t b, uint64_t rec) {  // rec: b's record, its ordinary edges' charge record
#else
void Scan(uint64_t b) {
#endif
  const uint64_t h = OrdLoad64(reinterpret_cast<const uint64_t*>(b - 8));
  const uint64_t m = (h >> kHeaderMShift) & kHeaderField14, len = (h >> kHeaderLenShift) & kHeaderField28;
  const uint64_t trace = len * m;
  Xadd64(&gScanned, 1);
  Xadd64(&gTraceWords, trace);
  for (uint64_t j = 0; j < trace; ++j) {
    uint64_t* const p = reinterpret_cast<uint64_t*>(b - 16 - 8 * j);
    const uint64_t v = OrdLoad64(p);
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
    if (const uint64_t k = MarkDomTraceWord(b, j, trace, v); k != 0) {  // a pair's name (and its target)
      j += k - 1;
      continue;
    }
    [[maybe_unused]] const TraceResult r = MarkObjectUnder(v, rec);
#else
    [[maybe_unused]] const TraceResult r = MarkObject(v);
#endif
    KRAKEN_MARK_HEAL_FIELD(p, v, r)  // (a): the field to the generation's colour (marker_heal_x64.cc)
  }
}

// Every marked object scanned again (after a lost push): MarkTest over S, then (LOS=1) every marked L
// slot's object, its header the slot's recorded one (HeapLosHeaderOf).
void Rescan() {
  Xadd64(&gRescans, 1);
  const uint64_t s = HeapSBase(), bytes = HeapMappedBytes();
  for (uint64_t hdr = s; hdr < s + bytes; hdr += 8) {
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
    if (MarkTest(hdr)) Scan(hdr + 8, 0);  // its record is unknown: what it marks is charged to none
#else
    if (MarkTest(hdr)) Scan(hdr + 8);
#endif
  }
#if defined(KRAKEN_LOS) && KRAKEN_LOS && defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK && \
    !(defined(KRAKEN_LOS_NEG_rescan_skips_l) && KRAKEN_LOS_NEG_rescan_skips_l)  // LOS_NEG=rescan_skips_l: S only
  for (uint64_t l = 0; l < kLosSlots; ++l) {
    unsigned j = 0;
    const uint64_t first = LosFirstOfSlot(l, &j);
    const uint64_t hdr = HeapLosHeaderOf(first);
    if (hdr == 0 || !MarkTest(hdr)) continue;
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
    Scan(hdr + 8, 0);
#else
    Scan(hdr + 8);
#endif
  }
#endif
  if (OrdLoad64(&gRescanOwed) != 0) Xadd64(&gRescanOwed, ~uint64_t{0});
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
    if (kCounted) Xadd64(&gSkipped, 1);
    return kTraceSkip;
  }
#if defined(KRAKEN_LOS) && KRAKEN_LOS && defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK
  if (LosHolds(b)) {  // a large object: its exact base only (a Live slot whose recorded header is b - 8)
    const uint64_t hl = b % 8 == 0 ? HeapLosHeaderOf(b - 8) : 0;
    if (hl != b - 8) {  // an interior word, a dead slot, or no slot: refused as an S word with no header is
      if (kCounted) Xadd64(&gRefHeader, 1);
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
      if (kCounted) Xadd64(&gRefExtent, 1);
      return kTraceRefused;
    }
    *bp = b, *lo = b - below, *hi = b + above;
    return kTraceQueued;
  }
#endif
  const uint64_t s = HeapSBase(), bytes = HeapMappedBytes();
  if (b < s || b - s > bytes) { KRAKEN_MARK_HANDLE_CHECK(v)  // b == S's end: an object with no scalar words may end there
    if (kCounted) Xadd64(&gNotHeap, 1);
    return kTraceNotHeap;
  }
  if (b % 8 != 0 || b < s + 8) {
    if (kCounted) Xadd64(&gRefAlign, 1);
    return kTraceRefused;
  }
  const uint64_t h = OrdLoad64(reinterpret_cast<const uint64_t*>(b - 8));
  if (!IsHeader(h)) {
    if (kCounted) Xadd64(&gRefHeader, 1);
    return kTraceRefused;
  }
  const uint64_t n = (h >> kHeaderNShift) & kHeaderField14, m = (h >> kHeaderMShift) & kHeaderField14;
  const uint64_t len = (h >> kHeaderLenShift) & kHeaderField28;
  const uint64_t below = 8 + 8 * len * m, above = 8 * len * n;  // < 2^46 each: no wrap
  if (below > b - s || above > s + bytes - b) {
    if (kCounted) Xadd64(&gRefExtent, 1);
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
    Xadd64(&gYoung, 1);
    Xadd64(&gYoungBytes, (hi - lo + 15) & ~uint64_t{15});
    return kTraceYoung;
  }
#endif
  switch (MarkBit(b - 8, lo, hi)) {
    case kMarkNew:
      // Order required: the count before Push's lock, so a
      // MarkTryTerminate between the two already sees Pushes() moved.
      Xadd64(&gQueued, 1);
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
      return PushCharged(b, lo, hi, rec) ? kTraceQueued : kTraceLate;
#else
      return Push(b) ? kTraceQueued : kTraceLate;
#endif
    case kMarkOld:
      Xadd64(&gOld, 1);
      return kTraceOld;
    default:
      Xadd64(&gRefMark, 1);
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
  Xadd64(&gQueued, 1);  // the same order as MarkObject's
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
  Xadd64(&gQueued, 1);  // MarkEnqueueMarked's order
  PushCharged(b, lo, hi, rec);  // a closed queue counts it late, uncharged (the post-term push check PANICs first)
  return true;
}
#endif
#endif
bool MarkTryTerminate(uint64_t s, uint64_t heal_pushes, bool frontiers_open) {
  const uint64_t fl = SpinAcquireIrq32(&gQueueLock);
  const bool done = !frontiers_open && gQueueTop == 0 && !gOverflow && OrdLoad64(&gQueued) + heal_pushes == s;
  if (done) {  // the lost pushes this term closes over unrepaired (0 unless a Rescan was skipped)
    Xadd64(&gOverflowUnrepaired, OrdLoad64(&gRescanOwed) + (gOverflow ? 1 : 0));
    OrdStore64(&gRescanOwed, 0);
  }
#if defined(KRAKEN_MARKER_NEG) && KRAKEN_MARKER_NEG == 8  // MARKER_NEG=term_flag_late: closed after the unlock
  SpinReleaseIrq32(&gQueueLock, fl);
  if (done) {
    for (int i = 0; i < 1000; ++i) __asm__ volatile("pause");  // widens the window a push may use
    gClosed = true;
  }
#else
  if (done) gClosed = true;  // before the unlock
  SpinReleaseIrq32(&gQueueLock, fl);
#endif
  return done;
}

void MarkQueueOpen() {
  const uint64_t fl = SpinAcquireIrq32(&gQueueLock);
  const bool clean = gQueueTop == 0 && !gOverflow;
  gClosed = false;
  SpinReleaseIrq32(&gQueueLock, fl);
  if (!clean) PANIC("marker: the queue is not empty at MarkFlip (a push after the term was kept)");
}

bool MarkDrain() {
  if (CasTry32(&gDrainOwner, 1) != 0) return false;  // another drainer (CasTry32 returns the old word)
  for (;;) {
    bool overflow = false;
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
    uint64_t rec = 0;
    const uint64_t b = Pop(&overflow, &rec);
    if (b != 0) {
      Scan(b, rec);
      continue;
    }
#else
    const uint64_t b = Pop(&overflow);
    if (b != 0) {
      Scan(b);
      continue;
    }
#endif
    if (!overflow) break;
    Rescan();
  }
  OrdStore32(&gDrainOwner, 0);  // x86 TSO: the scans' stores are visible first
  return true;
}

TraceCounts TraceCountsOf() {
  return TraceCounts{OrdLoad64(&gSkipped),   OrdLoad64(&gNotHeap),   OrdLoad64(&gRefAlign), OrdLoad64(&gRefHeader),
                     OrdLoad64(&gRefExtent), OrdLoad64(&gRefMark),   OrdLoad64(&gQueued),   OrdLoad64(&gOld),
                     OrdLoad64(&gOverflows), OrdLoad64(&gRescans),   OrdLoad64(&gScanned),  OrdLoad64(&gTraceWords),
                     OrdLoad64(&gLateMarked), OrdLoad64(&gOverflowUnrepaired), OrdLoad64(&gYoung),
                     OrdLoad64(&gYoungBytes)};
}
