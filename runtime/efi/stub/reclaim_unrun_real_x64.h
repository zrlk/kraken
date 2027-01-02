// GC_DRIVER_TEST=unrun_real, unrun_hold and yield_hold (test builds; build.sh): reclaim_x64.cc's held-child test
// and holds, included on an existing line inside its anonymous namespace after UnrunWords, with each hook written on
// an existing line, so that no line number (which PANIC prints) moves in an image built without them. Without the
// knobs every hook is plain.
#ifndef KRAKEN_EFI_RECLAIM_UNRUN_REAL_X64_H_
#define KRAKEN_EFI_RECLAIM_UNRUN_REAL_X64_H_

#if defined(KRAKEN_GC_DRIVER_TEST) && KRAKEN_GC_DRIVER_TEST == 5
}  // namespace
extern SccTcb* gUnrunHeld;          // thread_x64.cc: the held never-run child
void UnrunHeldRelease(SccTcb* t);  // thread_x64.cc: queues it on its home CPU
void MarkEndBody(uint64_t gen);    // reclaim_x64.cc: ReclaimMarkEnd's body under the knob
namespace {

// The mark end's path (under gLock: 1 three lists pending, 2 no snapshot, 3 a gate word moved, 4 refused for a
// never-run child, 5 listed).
uint64_t gRealPath;
#define KRAKEN_RECLAIM_PATH(p) gRealPath = (p);

// GC_DRIVER_TEST=unrun_real (a test build; reclaim_x64.h): the unit's first spawned child is held off every queue
// (thread_x64.cc). At each mark end while it is held, before UnrunWords and until a cycle reaches the never-run
// child's test with a word, its r9 (an argument register; the published word is kept and put back) is set to
// the base of the first unmarked old object in the lowest dead candidate group on no pending list, so the word
// is counted by the walk over its slot. The first such cycle is the decided one; the child is released at the
// end of the mark end two generations later, after that generation's release, and no list holding the
// object's group may be released while it is held.
// Written at the mark end after the term, on this flipper: every root walk round of this generation has ended
// and the next generation's begins after its snapshot, and the child is on no queue, so nothing reads r9 here.
uint64_t gRealDecided, gRealDecidedPath, gRealWrote, gRealWords, gRealR9, gRealObj, gRealGroup, gRealListed,
    gRealReleasedAt, gRealSkips;
uint64_t gRealSkip[8][2];  // skipped held mark ends: generation, path (6: no eligible group)

bool RealInList(const DeadList& l, uint64_t g) {
  for (uint64_t i = 0; i < l.n; ++i) {
    if (g >= l.first[i] && g < l.first[i] + l.len[i]) return true;
  }
  return false;
}

// Between this choice and the mark end's decision a group can leave a pending list but never join one: only
// ReclaimMarkEnd adds (after the decision); snapshot, release and collection only arm, clear or drop.
uint64_t RealChoose(uint64_t* grp) {
  if (gCand == nullptr) return 0;
  const uint64_t n = Groups(), s = HeapSBase();
  const uint64_t fl = SpinAcquireIrq32(&gLock);
  uint64_t v = 0;
  for (uint64_t g = 0; g < n && v == 0; ++g) {
    if (((gCand[g / 64] >> (g % 64)) & 1) == 0 || StateOf(g) != kRegAllocated || MarkLiveBytes(g) != 0) continue;
    bool pending = false;
    for (const DeadList& l : gL) pending = pending || (l.gen != 0 && RealInList(l, g));
    if (pending) continue;
    for (uint64_t a = s + g * kBlockBytes + 8; a < s + (g + 1) * kBlockBytes; a += 8) {
      if (!UnrunOld(a)) continue;
      v = a;
      *grp = g;
      break;
    }
  }
  SpinReleaseIrq32(&gLock, fl);
  return v;
}

SccTcb* RealHeld() { return reinterpret_cast<SccTcb*>(OrdLoad64(reinterpret_cast<const uint64_t*>(&gUnrunHeld))); }

void RealBefore() {
  gRealWrote = 0;
  SccTcb* t = RealHeld();
  if (t == nullptr || gRealDecided != 0) return;
  if (gRealWords == 0) gRealR9 = t->gprs.r9;
  uint64_t g = 0;
  const uint64_t v = RealChoose(&g);
  if (v == 0) return;
  t->gprs.r9 = v;
  gRealObj = v;
  gRealGroup = g;
  gRealWrote = 1;
  ++gRealWords;
}

void RealAfter(uint64_t gen) {
  SccTcb* t = RealHeld();
  if (t == nullptr) return;
  const uint64_t fl = SpinAcquireIrq32(&gLock);
  const uint64_t path = gRealPath;
  bool listed = false;
  for (const DeadList& l : gL) listed = listed || (path == 5 && l.gen == gen && RealInList(l, gRealGroup));
  SpinReleaseIrq32(&gLock, fl);
  if (gRealDecided == 0) {
    if (gRealWrote != 0 && path >= 4) {
      gRealDecided = gen;
      gRealDecidedPath = path;
      gRealListed = listed ? 1 : 0;
    } else {
      if (gRealSkips < 8) gRealSkip[gRealSkips][0] = gen, gRealSkip[gRealSkips][1] = gRealWrote != 0 ? path : 6;
      ++gRealSkips;
    }
    return;
  }
  if (gen < gRealDecided + 2) return;
  t->gprs.r9 = gRealR9;
  OrdStore64(reinterpret_cast<uint64_t*>(&gUnrunHeld), 0);
  gRealReleasedAt = gen;
  UnrunHeldRelease(t);
}

// ReclaimRelease, before a list's groups go: none may be the held child's object's.
void RealCheck(const DeadList& l) {
  if (gRealDecided == 0 || RealHeld() == nullptr || !RealInList(l, gRealGroup)) return;
  // The report never prints after the PANIC, so its decided cycle goes first (a tooth shows path 5, listed 1).
  DisplayString("reclaim: unrun-child test words ");
  DisplayUint64(gRealWords);
  DisplayString("; decided at ");
  DisplayUint64(gRealDecided);
  DisplayString(" (path ");
  DisplayUint64(gRealDecidedPath);
  DisplayString(", listed ");
  DisplayUint64(gRealListed);
  DisplayString("), released in list of generation ");
  DisplayUint64(l.gen);
  DisplayString(", object ");
  DisplayUint64(gRealObj);
  DisplayString(" group ");
  DisplayUint64(gRealGroup);
  DisplayString("\n");
  PANIC("reclaim: a never-run child's object released (unrun_real)");
}
#define KRAKEN_RECLAIM_REAL_CHECK(l) RealCheck(l);

// ReclaimReport, on its driver line before that line's newline (the report's line order is fixed): the words
// set, the decided generation and its path (4 refused, 5 listed), whether its list held the object's group,
// the release, the object, and the skipped mark ends.
void RealReport() {
  DisplayString("\nreclaim: unrun-child test words ");
  DisplayUint64(gRealWords);
  DisplayString("; decided at ");
  DisplayUint64(gRealDecided);
  DisplayString(" (path ");
  DisplayUint64(gRealDecidedPath);
  DisplayString(", listed ");
  DisplayUint64(gRealListed);
  DisplayString("), released at ");
  DisplayUint64(gRealReleasedAt);
  DisplayString(", object ");
  DisplayUint64(gRealObj);
  DisplayString(" group ");
  DisplayUint64(gRealGroup);
  DisplayString(", skipped ");
  DisplayUint64(gRealSkips);
  for (uint64_t i = 0; i < gRealSkips && i < 8; ++i) {
    DisplayString(i == 0 ? ":" : ",");
    DisplayString(" ");
    DisplayUint64(gRealSkip[i][0]);
    DisplayString("/");
    DisplayUint64(gRealSkip[i][1]);
  }
}
#define KRAKEN_RECLAIM_REAL_REPORT() RealReport();
}  // namespace

void ReclaimMarkEnd(uint64_t gen) {
  RealBefore();
  MarkEndBody(gen);
  RealAfter(gen);
}
namespace {
#define KRAKEN_RECLAIM_MARK_END_NAME MarkEndBody
#elif defined(KRAKEN_GC_DRIVER_TEST) && KRAKEN_GC_DRIVER_TEST == 6
}  // namespace
extern SccTcb* gUnrunHeld;          // thread_x64.cc: the held never-run child
void UnrunHeldRelease(SccTcb* t);  // thread_x64.cc: queues it on its home CPU
void MarkEndBody(uint64_t gen);    // reclaim_x64.cc: ReclaimMarkEnd's body under the knob
namespace {

// GC_DRIVER_TEST=unrun_hold (a test build; reclaim_x64.h): the unit's first spawned child is held off every queue
// (thread_x64.cc), its words as spawned (nothing here writes them), and released at the end of the mark end two
// generations after the first mark end that found it held: generations held - 1 and held, at least, start and
// end while it is a never-run child. Written on this flipper, after the mark end's body. The driver's released
// lists and the cycles refused for an unrun child are read before each mark end's body until one finds it held
// (HoldBefore), and again at its release, so the report gives what the gate did from the first held mark end, its
// decision included, to the release. Both are read without gLock: an increment racing either read can move them
// by one at that edge.
uint64_t gHoldAt, gHoldReleasedAt, gHoldEnds, gHoldLists0, gHoldLists, gHoldUnrun0, gHoldUnrun;

void HoldBefore() {
  if (gHoldAt != 0) return;
  gHoldLists0 = OrdLoad64(&gDrvLists);
  gHoldUnrun0 = OrdLoad64(&gUnrunRefused);
}

void HoldAfter(uint64_t gen) {
  SccTcb* t = reinterpret_cast<SccTcb*>(OrdLoad64(reinterpret_cast<const uint64_t*>(&gUnrunHeld)));
  if (t == nullptr) return;
  ++gHoldEnds;
  if (gHoldAt == 0) gHoldAt = gen;
  if (gen < gHoldAt + 2) return;
  OrdStore64(reinterpret_cast<uint64_t*>(&gUnrunHeld), 0);
  gHoldReleasedAt = gen;
  gHoldLists = OrdLoad64(&gDrvLists) - gHoldLists0;
  gHoldUnrun = OrdLoad64(&gUnrunRefused) - gHoldUnrun0;
  UnrunHeldRelease(t);
}

// ReclaimReport, on its driver line before that line's newline: the first mark end that found the child held,
// the one that released it (0: still held), the mark ends that found it held, and, from the first (its decision
// included) to the release, the lists the driver released and the cycles refused for an unrun child (both 0 while
// still held).
void HoldReport() {
  DisplayString("\nreclaim: unrun-hold: held at ");
  DisplayUint64(gHoldAt);
  DisplayString(", released at ");
  DisplayUint64(gHoldReleasedAt);
  DisplayString(", mark ends held ");
  DisplayUint64(gHoldEnds);
  DisplayString(", lists while held ");
  DisplayUint64(gHoldLists);
  DisplayString(", unrun refusals while held ");
  DisplayUint64(gHoldUnrun);
}
#define KRAKEN_RECLAIM_REAL_REPORT() HoldReport();
}  // namespace

void ReclaimMarkEnd(uint64_t gen) {
  HoldBefore();
  MarkEndBody(gen);
  HoldAfter(gen);
}
namespace {
#define KRAKEN_RECLAIM_PATH(p)
#define KRAKEN_RECLAIM_REAL_CHECK(l)
#define KRAKEN_RECLAIM_MARK_END_NAME MarkEndBody
#elif defined(KRAKEN_GC_DRIVER_TEST) && KRAKEN_GC_DRIVER_TEST == 7
}  // namespace
extern uint64_t gYieldHeld;                            // thread_x64.cc: the held yielded thread (t, t | 1 or 0)
extern uint64_t gYieldForced, gYieldMissed, gYieldEarly;  // thread_x64.cc: forced, missed, early
extern "C" KRAKEN_SCC_ABI void ThreadUnparkTcb(SccTcb* t);  // thread_x64.cc
void MarkEndBody(uint64_t gen);                        // reclaim_x64.cc: ReclaimMarkEnd's body under the knob
namespace {

// GC_DRIVER_TEST=yield_hold (a test build; thread_x64.h): the first unit thread whose build_exit returns a name is
// held blocked at that routine's return, its results in its TCB, and released at the end of the mark end two
// generations after the first mark end that found it held: unparked, it takes that unpark's permit when it runs
// again (thread_x64.h, KRAKEN_YIELD_HOLD_TAKE), so none is left over; the handoff with an early run is
// thread_unrun_real_x64.h's YieldHoldTake. Written on this flipper, after the mark end's body.
uint64_t gYHoldAt, gYHoldReleasedAt, gYHoldEnds;

void YieldHoldAfter(uint64_t gen) {
  uint64_t held = OrdLoad64(&gYieldHeld);
  if (held == 0 || (held & 1) != 0) return;  // not held, or released and its permit not yet taken
  ++gYHoldEnds;
  if (gYHoldAt == 0) gYHoldAt = gen;
  if (gen < gYHoldAt + 2) return;
  if (Cas64(&gYieldHeld, held, held | 1) != held) return;  // its early run dropped the hold (YieldHoldTake)
  gYHoldReleasedAt = gen;
  ThreadUnparkTcb(reinterpret_cast<SccTcb*>(held));
}

// ReclaimReport, on its driver line before that line's newline: the yields forced, the marks missed and the held
// thread's early runs (each 0 or 1; early: another unpark woke it before its release, and its run dropped the hold,
// so no mark end unparks it again), the first mark end that found the thread held, the one that released it (0:
// still held or dropped), and the mark ends that found it held.
void YieldHoldReport() {
  DisplayString("\nreclaim: yield-hold: forced ");
  DisplayUint64(OrdLoad64(&gYieldForced));
  DisplayString(", missed ");
  DisplayUint64(OrdLoad64(&gYieldMissed));
  DisplayString(", early ");
  DisplayUint64(OrdLoad64(&gYieldEarly));
  DisplayString(", held at ");
  DisplayUint64(gYHoldAt);
  DisplayString(", released at ");
  DisplayUint64(gYHoldReleasedAt);
  DisplayString(", mark ends held ");
  DisplayUint64(gYHoldEnds);
}
#define KRAKEN_RECLAIM_REAL_REPORT() YieldHoldReport();
}  // namespace

void ReclaimMarkEnd(uint64_t gen) {
  MarkEndBody(gen);
  YieldHoldAfter(gen);
}
namespace {
#define KRAKEN_RECLAIM_PATH(p)
#define KRAKEN_RECLAIM_REAL_CHECK(l)
#define KRAKEN_RECLAIM_MARK_END_NAME MarkEndBody
#else
#define KRAKEN_RECLAIM_PATH(p)
#define KRAKEN_RECLAIM_REAL_CHECK(l)
#define KRAKEN_RECLAIM_REAL_REPORT()
#define KRAKEN_RECLAIM_MARK_END_NAME ReclaimMarkEnd
#endif

#endif  // KRAKEN_EFI_RECLAIM_UNRUN_REAL_X64_H_
