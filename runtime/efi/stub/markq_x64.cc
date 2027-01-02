// Kraken EFI stub, x86-64: the marker's deques, workers, backstop and close (markq_x64.h). Untrusted; the
// marker's image only (KRAKEN_MARKER).
//
// Deques. Each CPU c owns a ring of kMarkRing tasks (side-map slot kSmMarkQWork) with two indices on their own
// lines: bottom, written only on c, and top, which only grows and only a CAS moves. Every owner operation runs
// with interrupts masked on c, so the worker of c, the flipper when it runs on c, and masked producers on c
// (roots at MarkCheckpoint, grey births) are totally ordered on c. On x86 TSO (stores are not reordered with
// stores, loads not with loads, a locked instruction is a full fence):
//   - push: the task's words, then bottom + 1 (store then store: no fence);
//   - pop: bottom - 1, MFENCE, then load top (the one store-then-load order TSO does not keep); the last task
//     is taken only by a CAS on top, as a thief takes it;
//   - steal: load top, load bottom, read the task, CAS top to top + 1. The owner rewrites slot top % kMarkRing
//     only after kMarkRing more pushes, i.e. when the ring is full with top unmoved, and a full ring spills
//     (below) by moving top with a CAS, which then fails the thief's CAS: a task read by a thief whose CAS wins
//     is never one the owner rewrote.
// A full ring spills its oldest kSpillTasks into a pool chunk (markq_pool_x64.cc): the copy is trusted only
// after the CAS of top over them wins. A push from thread context may grow the pool (FrameAlloc, unmasked);
// a masked push takes only the chunks the pool already holds. No chunk: the object goes to the backstop.
//
// The backstop: one bit per word of S (the object's header word) and one flag per heap group (kBlockBytes),
// and with LOS one bit per L slot, each set by a LOCK'd OR. A worker claims a flagged group by clearing its
// flag and pushes every object whose bit it takes (XCHG of each word to 0). A bit set after the claim sets
// the flag again, so it is seen.
//
// Termination. kMsTasks counts every task pushed and kMsDone every task finished, per CPU; a group's repair
// counts as a task too, from before its flag is cleared to after its objects are pushed, and a push that ends
// in the backstop or is dropped counts one of each. A task is counted before it is visible and finished
// only after its children are counted, so at every instant Σ done ≤ Σ tasks, with equality iff no task is
// queued or being scanned. Sums are read one load per word: Σ done read before Σ tasks, equal, means that at
// the moment the first read ended no task was outstanding and none was made until the second began. What
// can still make a task then is a producer outside the workers (a root, a birth, the heal's drain), which
// the round's count delta (the marker's queued count and the heal's pushes, read before and after a round)
// and then the seal catch.
//
// The seal. After a passing test, one round runs on every CPU masked: c is clean if its ring is empty and its
// queued count equals the one the test read; a clean CPU marks itself sealed for the generation. If every CPU
// is clean the close commits; otherwise a second round clears every seal and its late count, and the loop
// goes on. A push on a sealed CPU before the commit still pushes (nothing is lost) and counts late on its
// CPU: an aborted seal zeroes it, a committed one with late pushes PANICs. A push after the commit is dropped
// and counted by the caller (kMarkPushLate), as a push after the term always was.

#include "markq_x64.h"

#include "debug.h"            // PANIC, DisplayString, DisplayUint64
#include "heap_x64.h"         // HeapSBase, HeapMappedBytes, kBlockBytes, HeapLosHeaderOf, kLosSlots
#include "markq_pool_x64.h"   // KRAKEN_MARKQ_POOL
#include "ord_x64.h"          // OrdLoad64, OrdStore64, Cas64, Xchg64, Xadd64, OrdFetchOr64, OrdFetchAnd64, OrdMfence
#include "runtime_x64.h"      // SccTcb, gKabi, kSccRtPark
#include "sidemap_x64.h"      // SideMapSlot, kSmMarkQWork
#include "smp_ord_x64.h"      // ThreadUnparkTcb
#include "thread_x64.h"       // CpuRound (KRAKEN_SMP_ROUNDS)
#include "x64.h"              // kMaxCpus, ThisCpuIndex, kRflagsIf
#if defined(KRAKEN_LOS) && KRAKEN_LOS && defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK
#include "los_geom_x64.h"  // LosHolds, LosSlotOfAddr, LosFirstOfSlot
#define KRAKEN_MARKQ_L 1
#else
#define KRAKEN_MARKQ_L 0
#endif
// LOS_NEG=l_backstop and backstop_skips_l (test builds of the collecting image): the first push of an L object goes
// to the backstop as if the pool were dry, and a line names it, so the serial tells a forced push from none and sees
// its generation; l_backstop keeps the repair whole, backstop_skips_l's repair takes L's bits and pushes none of their
// objects. MARKQ_NEG=no_flag_rescan and markq_term_ignores_flag: the first object pushed after the first flip goes to
// the backstop (the forced push); no_flag_rescan's term then PANICs on the flag left set, and markq_term_ignores_flag's
// only counts it (the reclaim gate's word 4), so that cycle is refused.
#if (defined(KRAKEN_LOS_NEG_l_backstop) && KRAKEN_LOS_NEG_l_backstop) || \
    (defined(KRAKEN_LOS_NEG_backstop_skips_l) && KRAKEN_LOS_NEG_backstop_skips_l)
#if !KRAKEN_MARKQ_L
#error "LOS_NEG=l_backstop and backstop_skips_l need the L backstop (LOS=1 with the heal's mark mode)"
#endif
#define KRAKEN_MARKQ_FORCE_L 1
uint64_t PhaseGenLoad();  // phase_x64.cc: gPhaseGen (PHASE_HS: GC_RECLAIM's image, which these need)
#if defined(KRAKEN_LOS_NEG_backstop_skips_l) && KRAKEN_LOS_NEG_backstop_skips_l
#define KRAKEN_MARKQ_SKIP_L 1
constexpr const char* kForcedLLine = "los: neg backstop_skips_l: backstop push at ";
#else
constexpr const char* kForcedLLine = "los: neg l_backstop: backstop push at ";
#endif
#endif
#if defined(KRAKEN_MARKQ_NEG_markq_term_ignores_flag) && KRAKEN_MARKQ_NEG_markq_term_ignores_flag
#define KRAKEN_MARKQ_FORCE_ANY 1
#define KRAKEN_MARKQ_TERM_COUNTS_ONLY 1
#endif
#if defined(KRAKEN_MARKQ_NEG_no_flag_rescan) && KRAKEN_MARKQ_NEG_no_flag_rescan
#define KRAKEN_MARKQ_FORCE_ANY 1  // one push reaches the backstop, so a flag is set and left for the term
#endif

extern "C" uint32_t gCpuCount;  // stub_x64.cc: counted before WakeupAPs, then fixed
SccTcb* KernelSpawnDetached(const void* entry, uint64_t arg);  // thread_x64.cc

static_assert(KRAKEN_MARKQ_POOL, "every marker image has the pool");

namespace {

constexpr uint64_t kRingMask = kMarkRing - 1;
static_assert((kMarkRing & kRingMask) == 0, "the ring is a power of two");
constexpr uint64_t kChunkCap = sizeof(MarkChunk::t) / sizeof(MarkTask);
constexpr uint64_t kSpillTasks = kMarkRing / 2 < kChunkCap ? kMarkRing / 2 : kChunkCap;
constexpr uint64_t kPg = 4096;
constexpr uint64_t PagesOf(uint64_t bytes) { return (bytes + kPg - 1) / kPg; }
constexpr uint64_t kRingPages = PagesOf(kMarkRing * sizeof(MarkTask));
constexpr uint64_t kGroupWords = kBlockBytes / 8 / 64;  // backstop words per heap group
#if KRAKEN_MARKQ_L
constexpr uint64_t kLWords = (kLosSlots + 63) / 64;
#endif

// The term waits for the backstop's flags to clear, unless a test build skips their repair.
#if (defined(KRAKEN_MARKQ_NEG_no_flag_rescan) && KRAKEN_MARKQ_NEG_no_flag_rescan) || defined(KRAKEN_MARKQ_FORCE_ANY)
constexpr bool kRepair = false;
#else
constexpr bool kRepair = true;
#endif

struct alignas(64) Index {
  uint64_t v;
};
Index gTop[kMaxCpus], gBottom[kMaxCpus];

struct alignas(64) CpuLine {
  MarkTask* ring;
  SccTcb* worker;
  uint64_t parked;  // 1 from the worker's last look for work to its wake (Xchg64 on both sides)
  uint64_t closed;  // the generation this CPU sealed in; written on this CPU, masked (the seal's rounds)
  uint64_t late;    // pushes that found this CPU sealed; this CPU, masked
  MarkChunk* spare; // an empty chunk taken ahead with interrupts on (MarkDequeReserve), for a masked spill
};
CpuLine gCpu[kMaxCpus];

uint64_t* gGrey = nullptr;  // one bit per word of S
uint64_t* gFlag = nullptr;  // one bit per heap group
#if KRAKEN_MARKQ_L
uint64_t* gLGrey = nullptr;  // one bit per L slot (its own flag)
#endif
uint64_t gS = 0, gGroups = 0, gFlagWords = 0;
uint64_t gCycle = 0;      // MarkqOpen's generation
uint64_t gCommitted = 0;  // the generation whose close committed
uint64_t gScanOpen = 0;   // nonzero from MarkqScanOpen to MarkqTermEnd: workers may read fields
uint64_t gFlagsLeft = 0;  // flags found set at terms (the reclaim gate's word 4)
#if KRAKEN_SMP_ROUNDS
uint64_t gSealDirty = 0;  // CPUs the seal round found dirty
#endif
uint64_t gSealQueued[kMaxCpus];
#if defined(KRAKEN_MARKQ_FORCE_L) || defined(KRAKEN_MARKQ_FORCE_ANY)
uint64_t gForced = 0;  // 1 once the test build's one push has gone to the backstop (Xchg64: one CPU wins)

// t goes to the backstop in place of its ring: the test build's one forced push (see the top of the file).
bool Forced(const MarkTask& t) {
  if ((t.w0 & kMarkTaskKindMask) != kMarkTaskObject || OrdLoad64(&gForced) != 0) return false;
#if defined(KRAKEN_MARKQ_FORCE_L)
  if (!LosHolds(t.w0)) return false;
#else
  if (OrdLoad64(&gCycle) == 0) return false;
#endif
  return Xchg64(&gForced, 1) == 0;
}
#endif

void Park() { reinterpret_cast<KRAKEN_SCC_ABI void (*)()>(const_cast<void*>(gKabi.routine[kSccRtPark]))(); }

void SetBit(uint64_t* words, uint64_t k, bool* was) {
  const uint64_t bit = uint64_t{1} << (k % 64);
  uint64_t* const w = &words[k / 64];
  *was = (OrdLoad64(w) & bit) != 0 || (OrdFetchOr64(w, bit) & bit) != 0;
}

bool FlagsClear() {
  for (uint64_t i = 0; i < gFlagWords; ++i)
    if (OrdLoad64(&gFlag[i]) != 0) return false;
#if KRAKEN_MARKQ_L
  for (uint64_t i = 0; i < kLWords; ++i)
    if (OrdLoad64(&gLGrey[i]) != 0) return false;
#endif
  return true;
}

uint64_t FlagsSet() {
  uint64_t n = 0;
  for (uint64_t i = 0; i < gFlagWords; ++i) n += static_cast<uint64_t>(__builtin_popcountll(OrdLoad64(&gFlag[i])));
#if KRAKEN_MARKQ_L
  for (uint64_t i = 0; i < kLWords; ++i) n += static_cast<uint64_t>(__builtin_popcountll(OrdLoad64(&gLGrey[i])));
#endif
  return n;
}

void ClearBackstop() {
  for (uint64_t i = 0; i < gGroups * kGroupWords; ++i) OrdStore64(&gGrey[i], 0);
  for (uint64_t i = 0; i < gFlagWords; ++i) OrdStore64(&gFlag[i], 0);
#if KRAKEN_MARKQ_L
  for (uint64_t i = 0; i < kLWords; ++i) OrdStore64(&gLGrey[i], 0);
#endif
}

bool RingEmpty(uint32_t c) {
  return static_cast<int64_t>(OrdLoad64(&gBottom[c].v) - OrdLoad64(&gTop[c].v)) <= 0;
}

// Masked, on c.
bool RingPut(uint32_t c, const MarkTask& t) {
  const uint64_t b = gBottom[c].v;
  if (b - OrdLoad64(&gTop[c].v) >= kMarkRing) return false;
  gCpu[c].ring[b & kRingMask] = t;
  OrdStore64(&gBottom[c].v, b + 1);  // after the task's words
  return true;
}

// An empty chunk: this CPU's spare, else the pool's (growing it only if may_grow: interrupts on); nullptr if none.
MarkChunk* TakeChunk(CpuLine& l, bool may_grow) {
#if defined(KRAKEN_MARKQ_NEG_pool_dry) && KRAKEN_MARKQ_NEG_pool_dry  // the pool gives nothing: every spill backstops
  (void)l, (void)may_grow;
  return nullptr;
#else
  if (MarkChunk* c = reinterpret_cast<MarkChunk*>(Xchg64(reinterpret_cast<uint64_t*>(&l.spare), 0)); c != nullptr) return c;
  return may_grow ? MarkPoolTakeEmpty() : MarkPoolTakeListed();
#endif
}

void Run(const MarkTask& t) {
  MarkScanTask(t);
  MarkStatAdd(kMsDone, 1);
}

// A popped full chunk is this worker's alone; it goes back empty before its last task is finished, so a
// passing termination test never sees a chunk out of the pool.
void RunChunk(MarkChunk* ch) {
  MarkStatAdd(kMsRefills, 1);
  const uint64_t n = ch->n;
  for (uint64_t i = 0; i < n; ++i) {
    const MarkTask t = ch->t[i];
    if (i + 1 == n) MarkPoolPutEmpty(ch);
    Run(t);
  }
  if (n == 0) MarkPoolPutEmpty(ch);
}

// A repaired object's scan queued. Its record is unknown here, so what it marks is charged to none, which makes a
// DOMAINS generation's charges INEXACT (marker_dom_x64.h) whenever the backstop was used.
void PushObject(uint64_t b) {
  MarkTask t{};
  t.w0 = b | kMarkTaskObject;
  // A repair runs only while its task is outstanding, so no close can commit before its pushes.
  if (MarkDequePush(t) == kMarkPushLate) PANIC("marker: a repaired object after the close");
}

void RepairGroup(uint64_t g) {
  for (uint64_t k = g * kGroupWords; k < (g + 1) * kGroupWords; ++k) {
    if (OrdLoad64(&gGrey[k]) == 0) continue;
    for (uint64_t bits = Xchg64(&gGrey[k], 0); bits != 0; bits &= bits - 1) {
      const uint64_t hdr = gS + 8 * (64 * k + static_cast<uint64_t>(__builtin_ctzll(bits)));
      PushObject(hdr + 8);
    }
  }
}

// One flagged group (or one word of L slots) claimed and its objects pushed; false if none is flagged.
bool Repair() {
  if (!kRepair) return false;
  for (uint64_t i = 0; i < gFlagWords; ++i) {
    for (uint64_t w = OrdLoad64(&gFlag[i]); w != 0; w &= w - 1) {
      const uint64_t bit = w & (~w + 1);
      MarkStatAdd(kMsTasks, 1);  // before the flag goes: the group is a task from here
      const bool won = (OrdFetchAnd64(&gFlag[i], ~bit) & bit) != 0;
      if (won) RepairGroup(64 * i + static_cast<uint64_t>(__builtin_ctzll(bit)));
      MarkStatAdd(kMsDone, 1);
      if (won) return true;
    }
  }
#if KRAKEN_MARKQ_L
  for (uint64_t i = 0; i < kLWords; ++i) {
    if (OrdLoad64(&gLGrey[i]) == 0) continue;
    MarkStatAdd(kMsTasks, 1);
    const uint64_t taken = Xchg64(&gLGrey[i], 0);
#if !defined(KRAKEN_MARKQ_SKIP_L)  // LOS_NEG=backstop_skips_l: the bits are taken, their objects never pushed
    for (uint64_t bits = taken; bits != 0; bits &= bits - 1) {
      unsigned j = 0;
      const uint64_t hdr = HeapLosHeaderOf(LosFirstOfSlot(64 * i + static_cast<uint64_t>(__builtin_ctzll(bits)), &j));
      if (hdr != 0) PushObject(hdr + 8);
    }
#endif
    MarkStatAdd(kMsDone, 1);
    if (taken != 0) return true;
  }
#endif
  return false;
}

// One task run (own ring, a full chunk, a steal, a repair); false if none was found or scanning is not open.
bool WorkOnce(uint32_t c, bool force) {
  if (!force && OrdLoad64(&gScanOpen) == 0) return false;
  MarkTask t;
  if (MarkDequePop(&t)) {
    Run(t);
    return true;
  }
  if (MarkChunk* ch = MarkPoolFullPop(); ch != nullptr) {
    RunChunk(ch);
    return true;
  }
  for (uint32_t k = 1; k < gCpuCount; ++k) {
    if (MarkDequeSteal((c + k) % gCpuCount, &t)) {
      Run(t);
      return true;
    }
  }
  return Repair();
}

// No task outstanding and, unless repair is off, no flag set. The flags are read first: a repair counts its
// task before it clears a flag, so a claim that cleared a flag before this read is inside the sums below (Σ done
// read before Σ tasks), and one after it finds the flag still set here. A backstop set by another CPU's push
// after the flag read, whose task count and done both land before the sums, still lets this read true with a
// flag set; MarkqTermEnd catches that case (its "flags left set at the term" PANIC), not this test.
bool Quiet() {
  if (kRepair && !FlagsClear()) return false;
  const uint64_t d = MarkStatSum(kMsDone);
  return d == MarkStatSum(kMsTasks);
}

[[noreturn]] KRAKEN_SCC_ABI void WorkerMain(uint64_t) {
  const uint32_t c = ThisCpuIndex();
  CpuLine& l = gCpu[c];
  for (;;) {
    while (WorkOnce(c, false)) {
    }
    Xchg64(&l.parked, 1);  // a wake from here on unparks (a full fence before the last look)
    if (WorkOnce(c, false)) {
      OrdStore64(&l.parked, 0);
      continue;
    }
    Park();  // a wake after the store left a permit: the park returns at once
    OrdStore64(&l.parked, 0);
  }
}

#if KRAKEN_SMP_ROUNDS
void SealFn(void* arg) {
  const uint64_t gen = *static_cast<const uint64_t*>(arg);
  const uint32_t c = ThisCpuIndex();
#if defined(KRAKEN_MARKQ_NEG_markq_seal_unmasked) && KRAKEN_MARKQ_NEG_markq_seal_unmasked
  // MARKQ_NEG=markq_seal_unmasked: the flipper tested c before the round, outside c's masked window; only the
  // seal is stored here, so a push on c between the test and this store is neither dirty nor late.
  OrdStore64(&gCpu[c].closed, gen);
#else
  if (KRAKEN_MARKQ_SEAL_FORCED(gen, c) || !RingEmpty(c) || MarkStatOn(c, kMsQueued) != gSealQueued[c]) {
    Xadd64(&gSealDirty, 1);
    return;
  }
  OrdStore64(&gCpu[c].closed, gen);
#endif
}

void UnsealFn(void*) {
  const uint32_t c = ThisCpuIndex();
  OrdStore64(&gCpu[c].closed, 0);
#if !(defined(KRAKEN_MARKQ_NEG_markq_abort_keeps_late) && KRAKEN_MARKQ_NEG_markq_abort_keeps_late)
  OrdStore64(&gCpu[c].late, 0);
#endif
}
#endif

}  // namespace

uint64_t MarkqWorkPages(uint64_t s, uint32_t cpus) {
  const uint64_t groups = s / kBlockBytes;
  uint64_t p = uint64_t{cpus} * kRingPages + PagesOf(groups * kGroupWords * 8) + PagesOf((groups + 63) / 64 * 8);
#if KRAKEN_MARKQ_L
  p += PagesOf(kLWords * 8);
#endif
  return p;
}

void MarkqInit() {
  gS = HeapSBase();
  const uint64_t s = HeapMappedBytes();
  gGroups = s / kBlockBytes;
  gFlagWords = (gGroups + 63) / 64;
  uint64_t at = SideMapSlot(kSmMarkQWork, MarkqWorkPages(s, gCpuCount));  // zeroed
  for (uint32_t c = 0; c < gCpuCount; ++c, at += kRingPages * kPg) gCpu[c].ring = reinterpret_cast<MarkTask*>(at);
  gGrey = reinterpret_cast<uint64_t*>(at);
  at += PagesOf(gGroups * kGroupWords * 8) * kPg;
  gFlag = reinterpret_cast<uint64_t*>(at);
#if KRAKEN_MARKQ_L
  at += PagesOf(gFlagWords * 8) * kPg;
  gLGrey = reinterpret_cast<uint64_t*>(at);
#endif
  MarkPoolSetup();
}

MarkPush MarkDequePush(const MarkTask& t) {
  uint64_t fl = IrqSaveCli();
  const uint32_t c = ThisCpuIndex();
  CpuLine& l = gCpu[c];
  MarkStatAdd(kMsTasks, 1);  // before the task is visible
  MarkChunk* spare = nullptr;
  bool tried = false, spilled = false, counted_late = false, forced = false;
  MarkPush r = kMarkPushed;
  for (;;) {
    const uint64_t cycle = OrdLoad64(&gCycle);
    if (cycle != 0 && OrdLoad64(&l.closed) == cycle) {  // this CPU's own word: its seal ran before this point or not at all
      if (OrdLoad64(&gCommitted) == cycle) {
        r = kMarkPushLate;
        break;
      }
      if (!counted_late) MarkAddLocal64(&l.late, 1);
      counted_late = true;
    }
#if defined(KRAKEN_MARKQ_FORCE_L) || defined(KRAKEN_MARKQ_FORCE_ANY)
    if (!forced && Forced(t)) {
      forced = true;
      MarkBackstop(t.w0 & ~kMarkTaskKindMask);
      r = kMarkPushBackstop;
      break;
    }
#endif
    if (!KRAKEN_MARKQ_RING_FULL(t) && RingPut(c, t)) break;
    if (spare == nullptr && !tried) {
      tried = true;
      if ((fl & kRflagsIf) != 0) {  // thread context: the pool may grow, with interrupts on
        IrqRestore(fl);
        spare = TakeChunk(l, true);
        fl = IrqSaveCli();
        continue;  // everything above is read again: a seal may have run meanwhile
      }
      spare = TakeChunk(l, false);
    }
    if (spare == nullptr) {
      MarkBackstop(t.w0 & ~kMarkTaskKindMask);
      r = kMarkPushBackstop;
      break;
    }
    const uint64_t tp = OrdLoad64(&gTop[c].v);
    if (gBottom[c].v - tp < kMarkRing) continue;  // a thief made room
    for (uint64_t i = 0; i < kSpillTasks; ++i) spare->t[i] = l.ring[(tp + i) & kRingMask];
    if (Cas64(&gTop[c].v, tp, tp + kSpillTasks) != tp) continue;  // a thief took one: the copy is void
    spare->n = kSpillTasks;
    MarkPoolFullPush(spare);
    spare = nullptr;
    tried = false;
    spilled = true;
    MarkStatAdd(kMsSpills, 1);
  }
  if (r != kMarkPushed) MarkStatAdd(kMsDone, 1);  // no task was queued after all
  if (spare != nullptr) MarkPoolPutEmpty(spare);
  const bool wake_own = OrdLoad64(&l.parked) != 0;
  IrqRestore(fl);
#if defined(KRAKEN_MARKQ_FORCE_L)
  if (forced) {  // named after this push's own mask is dropped
    DisplayString(kForcedLLine);
    DisplayUint64(t.w0 & ~kMarkTaskKindMask);
    DisplayString(" gen ");
    DisplayUint64(PhaseGenLoad());
    DisplayString("\n");
  }
#else
  (void)forced;
#endif
  if (spilled) {
    MarkWorkersWake();
  } else if (wake_own && Xchg64(&l.parked, 0) == 1) {
    ThreadUnparkTcb(l.worker);
  }
  return r;
}

void MarkDequeReserve() {
  const uint64_t fl = IrqSaveCli();
  CpuLine& l = gCpu[ThisCpuIndex()];
  const uint32_t c = ThisCpuIndex();
  const bool need = l.spare == nullptr && gBottom[c].v - OrdLoad64(&gTop[c].v) + 1 >= kMarkRing;
  IrqRestore(fl);
  if (!need) return;
  MarkChunk* const ch = MarkPoolTakeEmpty();  // interrupts on: the pool may grow
  if (ch == nullptr) return;
  if (Cas64(reinterpret_cast<uint64_t*>(&l.spare), 0, reinterpret_cast<uint64_t>(ch)) != 0) MarkPoolPutEmpty(ch);
}

bool MarkDequePop(MarkTask* out) {
  const uint64_t fl = IrqSaveCli();
  const uint32_t c = ThisCpuIndex();
  const uint64_t b = gBottom[c].v;
  if (static_cast<int64_t>(b - OrdLoad64(&gTop[c].v)) <= 0) {  // top only grows: empty stays empty here
    IrqRestore(fl);
    return false;
  }
  const uint64_t nb = b - 1;
#if defined(KRAKEN_MARKQ_NEG_markq_no_pop_fence) && KRAKEN_MARKQ_NEG_markq_no_pop_fence
  // MARKQ_NEG=markq_no_pop_fence: top is read before the new bottom is stored, the store-load reorder the fence
  // forbids, made in program order (the steal drill's owner-first order must read the task taken twice).
  const uint64_t tp = OrdLoad64(&gTop[c].v);
  KRAKEN_MARKQ_DEQUE_POP_POINT()
  OrdStore64(&gBottom[c].v, nb);
#else
  OrdStore64(&gBottom[c].v, nb);
  OrdMfence();  // the new bottom before top's load: a thief then sees the task gone or CAS-races us for it
  const uint64_t tp = OrdLoad64(&gTop[c].v);
  KRAKEN_MARKQ_DEQUE_POP_POINT()
#endif
  const int64_t d = static_cast<int64_t>(nb - tp);
  bool ok = false;
  if (d < 0) {
    OrdStore64(&gBottom[c].v, tp);
  } else {
    *out = gCpu[c].ring[nb & kRingMask];
    if (d > 0) {
      ok = true;
    } else {  // the last task: a thief may take it too, and one CAS decides
      ok = Cas64(&gTop[c].v, tp, tp + 1) == tp;
      OrdStore64(&gBottom[c].v, tp + 1);
    }
  }
  IrqRestore(fl);
  return ok;
}

bool MarkDequeSteal(uint32_t victim, MarkTask* out) {
  const uint64_t tp = OrdLoad64(&gTop[victim].v);
  const uint64_t b = OrdLoad64(&gBottom[victim].v);  // after top (TSO: loads in order)
  if (static_cast<int64_t>(b - tp) <= 0) return false;
  const MarkTask t = gCpu[victim].ring[tp & kRingMask];
  KRAKEN_MARKQ_DEQUE_STEAL_POINT()
  if (Cas64(&gTop[victim].v, tp, tp + 1) != tp) {
    MarkStatAdd(kMsStealFails, 1);
    return false;
  }
  *out = t;
  MarkStatAdd(kMsSteals, 1);
  return true;
}

void MarkWorkersStart() {
  CpuLine& l = gCpu[ThisCpuIndex()];
  if (l.worker != nullptr) PANIC("marker: a second mark worker on a CPU");
  SccTcb* const t = KernelSpawnDetached(reinterpret_cast<const void*>(&WorkerMain), 0);
  OrdStore64(reinterpret_cast<uint64_t*>(&l.worker), reinterpret_cast<uint64_t>(t));
}

void MarkWorkersWake() {
  for (uint32_t c = 0; c < gCpuCount; ++c) {
    SccTcb* const w = reinterpret_cast<SccTcb*>(OrdLoad64(reinterpret_cast<const uint64_t*>(&gCpu[c].worker)));
    if (w != nullptr && Xchg64(&gCpu[c].parked, 0) == 1) ThreadUnparkTcb(w);
  }
}

void MarkqOpen(uint64_t gen) {
  bool clean = MarkPoolFullEmpty();
  for (uint32_t c = 0; c < gCpuCount; ++c) clean = clean && RingEmpty(c);
  if (!clean) PANIC("marker: a CPU's buffer not empty at the flip");
  if (!FlagsClear()) ClearBackstop();  // left by a term that did not wait for them: their objects may be gone
  OrdStore64(&gCycle, gen);
}

void MarkqScanOpen(uint64_t gen) { OrdStore64(&gScanOpen, gen); }

void MarkqWorkHere() {
  MarkWorkersWake();
  const uint32_t c = ThisCpuIndex();
  for (;;) {
    if (WorkOnce(c, false)) continue;
    if (Quiet()) return;
    __asm__ volatile("pause");
  }
}

void MarkDrainHere() {
  const uint32_t c = ThisCpuIndex();
  for (;;) {
    if (WorkOnce(c, true)) continue;
    if (Quiet()) return;
    __asm__ volatile("pause");
  }
}

bool MarkqTryTerminate(uint64_t gen, uint64_t s, uint64_t heal_pushes, bool frontiers_open) {
  if (frontiers_open || !Quiet() || !MarkPoolFullEmpty()) return false;
  uint64_t q = 0;
  for (uint32_t c = 0; c < gCpuCount; ++c) q += gSealQueued[c] = MarkStatOn(c, kMsQueued);
#if defined(KRAKEN_MARKQ_NEG_markq_term_no_delta) && KRAKEN_MARKQ_NEG_markq_term_no_delta  // no count delta
  (void)q, (void)s, (void)heal_pushes;
#else
  if (q + heal_pushes != s) return false;
#endif
#if KRAKEN_SMP_ROUNDS
  OrdStore64(&gSealDirty, 0);
#if defined(KRAKEN_MARKQ_NEG_markq_seal_unmasked) && KRAKEN_MARKQ_NEG_markq_seal_unmasked
  for (uint32_t c = 0; c < gCpuCount; ++c)  // MARKQ_NEG=markq_seal_unmasked: each CPU tested from here, unmasked
    if (!RingEmpty(c) || MarkStatOn(c, kMsQueued) != gSealQueued[c]) Xadd64(&gSealDirty, 1);
  KRAKEN_MARKQ_CLOSE_BEFORE_SEAL(gen)
  if (OrdLoad64(&gSealDirty) == 0) CpuRound(&SealFn, &gen);
#else
  KRAKEN_MARKQ_CLOSE_BEFORE_SEAL(gen)
  CpuRound(&SealFn, &gen);
#endif
  KRAKEN_MARKQ_CLOSE_ROUND(gen, OrdLoad64(&gSealDirty))
  if (OrdLoad64(&gSealDirty) != 0) {
    KRAKEN_MARKQ_CLOSE_AFTER_SEAL(gen)  // the clean CPUs are sealed until the clearing round
    CpuRound(&UnsealFn, nullptr);
    return false;
  }
#else
  PANIC("marker: the seal without rounds (KRAKEN_SMP_ROUNDS)");
#endif
  OrdStore64(&gCommitted, gen);
  const uint64_t late = MarkLateSum();
  KRAKEN_MARKQ_CLOSE_COMMIT(gen, late)
  if (late != 0) PANIC("marker: late marks at the term");
  return true;
}

void MarkqTermEnd(uint64_t gen) {
  const uint64_t left = FlagsSet();
  Xadd64(&gFlagsLeft, left);
  OrdStore64(&gScanOpen, 0);
#if !defined(KRAKEN_MARKQ_TERM_COUNTS_ONLY)  // markq_term_ignores_flag: counted only (the reclaim refuses the cycle)
  if (left != 0) PANIC("marker: flags left set at the term");
#endif
  for (uint32_t c = 0; c < gCpuCount; ++c) {
    if (MarkChunk* ch = reinterpret_cast<MarkChunk*>(Xchg64(reinterpret_cast<uint64_t*>(&gCpu[c].spare), 0)); ch != nullptr)
      MarkPoolPutEmpty(ch);
  }
  MarkPoolCycleEnd(gen);
}

uint64_t MarkqFlagsLeft() { return OrdLoad64(&gFlagsLeft); }

void MarkBackstop(uint64_t b) {
  bool was = false;
#if KRAKEN_MARKQ_L
  if (LosHolds(b)) {
    unsigned j = 0;
    uint64_t first = 0;
    SetBit(gLGrey, LosSlotOfAddr(b - 8, &j, &first), &was);
    MarkStatAdd(kMsBackstopObjs, 1);
    return;
  }
#endif
  const uint64_t k = (b - 8 - gS) / 8;
  SetBit(gGrey, k, &was);
  SetBit(gFlag, k / (64 * kGroupWords), &was);  // after the object's bit: a claim that missed it is flagged again
  if (!was) MarkStatAdd(kMsBackstopGroups, 1);
  MarkStatAdd(kMsBackstopObjs, 1);
}

bool MarkBackstopClear() { return FlagsClear(); }

#if defined(KRAKEN_MARKQ_SELFTEST) && KRAKEN_MARKQ_SELFTEST == 2
void MarkqStealTestReset() {
  const uint32_t c = ThisCpuIndex();
  OrdStore64(&gBottom[c].v, OrdLoad64(&gTop[c].v));
}
#endif

#if defined(KRAKEN_MARKQ_SELFTEST) && (KRAKEN_MARKQ_SELFTEST == 3 || KRAKEN_MARKQ_SELFTEST == 4)
bool MarkqSealedHere(uint64_t gen) { return OrdLoad64(&gCpu[ThisCpuIndex()].closed) == gen; }
#endif

uint64_t MarkLateSum() {
  uint64_t n = 0;
  for (uint32_t c = 0; c < gCpuCount; ++c) n += OrdLoad64(&gCpu[c].late);
  return n;
}
