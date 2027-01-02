/*
 * Kraken EFI stub, x86-64: the zeroers (zero_x64.h).
 *
 * Per CPU X, one line (gZl[X]), written on X only, always with interrupts
 * masked: by X's refills (the trigger), by X's threads (their queue and
 * their resume), by Z_X (its picks and finishes) and by X's reaps. Z_X's
 * loop: a block request first (one group, zeroed and finished, then its
 * waiter woken); else one group of the run in service, or of the next run
 * (a reaped waiter's run first), then the run finished and its waiter woken
 * (or the run given back); else, with LOS=1, one of L's dirty frames zeroed
 * and pushed ready (HeapLosZeroOne), L's waiters woken after the last of a
 * pass; else one group ahead while X's share is below kZeroAheadGroups and
 * a dirty group may exist; else it clears due[X], tests once more for work,
 * and parks.
 *
 * Cost per refill (HeapCpuNewBlock, HeapCpuRun; masked, X's lines only):
 * one copy of X's heap counts at entry and at exit, the current thread's
 * request word read (written only after a short refill, a pending run or a
 * served wait), X's share loaded and compared; below kZeroLowGroups, X's
 * due word and the dirty epoch's line (written once per release) loaded,
 * and at most once per kZeroAheadGroups - kZeroLowGroups groups taken one
 * exchange on due[X] and a local unpark (no IPI). No locked operation on a
 * shared line. Per Place: one load of the thread's held word. Per refill
 * that returns a pending run: one region load per group of the run (its
 * held groups counted in service); per finish of a pending run, the same.
 * Z_X's take of a dirty group is masked (its scan, as a refill's take).
 */
#include "zero_x64.h"

#include "debug.h"         // PANIC, DisplayString, DisplayUint64
#include "heap_x64.h"      // HeapZeroTake, HeapZeroStep, HeapZeroFinish, HeapRunZeroStep, HeapRunFinish, HeapCountsOf
#include "ord_x64.h"       // OrdLoad64, OrdStore64, Xchg64, IrqSaveCli, IrqRestore
#include "runtime_x64.h"   // SccTcb, gKabi, kSccRtPark, HeapCpuNewBlock, HeapCpuRun, HeapReclaimGroup
#include "stack_x64.h"     // SccThreadStack, ThreadStackOf
#include "thread_x64.h"    // KRAKEN_SMP_LOCKS_HELD
#include "x64.h"           // Cpu, rdtsc, readrflags, kRflagsIf, ThisCpuIndex, TimerEntry
#if defined(KRAKEN_GC_RECLAIM) && KRAKEN_GC_RECLAIM
#include "gc_driver_x64.h"  // GcDriverTcb
uint64_t ReclaimReleasedGen();  // reclaim_x64.cc: the last released list's generation, 0 before the first release
#endif

extern uint64_t gTicksPerSecond;                                // stub_x64.cc
extern "C" uint32_t gCpuCount;                                  // stub_x64.cc: the CPUs started
extern Cpu gCpus[kMaxCpus];                                     // stub_x64.cc
SccTcb* KernelSpawnDetached(const void* entry, uint64_t arg);   // thread_x64.cc
extern "C" KRAKEN_SCC_ABI void ThreadUnparkTcb(SccTcb* t);      // smp_ord_x64.asm
void ZeroTimerLink(TimerEntry* e, uint64_t deadline, bool rearm);  // thread_x64.cc
#if defined(KRAKEN_LOS) && KRAKEN_LOS && !(defined(KRAKEN_LOS_NEG_no_zeroer) && KRAKEN_LOS_NEG_no_zeroer)
// LOS=1: the zeroers also zero L's dirty frames (HeapLosZeroOne); LOS_NEG=no_zeroer compiles the step out with
// L's thread's spawn, so nobody zeroes them (its row's tooth).
#define KRAKEN_ZERO_L 1
void WaitWakeLos();  // thread_x64.cc: every large-object waiter woken, after a pass's pushes
#if defined(KRAKEN_LOS_PARK_TEST) && KRAKEN_LOS_PARK_TEST
constexpr uint64_t kLosParkDelayMs = 50;  // LOS_PARK_TEST: before each pass, so dirty frames pile up
#endif
#else
#define KRAKEN_ZERO_L 0
#endif

namespace {
// L: (slice + the deferred preemption's retry, thread_x64.cc kSliceUs and
// kRetryUs) x 24 GB/s (24000 bytes per us), in groups; T = 2L.
constexpr uint64_t kZeroLowBytes = (KRAKEN_SLICE_US + 20) * 24000;
constexpr uint64_t kZeroLowGroups = kZeroLowBytes / kBlockBytes;
constexpr uint64_t kZeroAheadGroups = 2 * kZeroLowGroups;
static_assert(kZeroLowGroups >= 1, "a low-water mark of one group at least");
// The stalled-wait watchdog: a fire every kWatchUs while a wait is
// outstanding; kWatchFires in a row with no wait ended is a PANIC.
constexpr uint64_t kWatchUs = 100000;
constexpr uint64_t kWatchFires = 20;

// ZERO_NEG (build.sh), each breaking one step for its row to catch:
// no_low_water (1: no trigger, no zeroing ahead), zeroer_drop (2: the
// zeroer's first group never finished), no_handoff_wake (4: a served waiter
// never woken), kernel_wait_skip (8: a kernel-code direct caller's short
// refill is not waited for), resume_permit_lost (32: a zero wait keeps only
// the permit held at its block, so an unpark during the wait is lost; here
// and in thread_x64.cc ZeroResume), write_past_cur (64, with ZERO_CHECK: each refill
// leaves a nonzero word at its block's last word, past cur, for the tail check
// to catch). 16 (masked_fill) is heap_selftest's.
#if defined(KRAKEN_ZERO_NEG)
constexpr uint64_t kZeroNeg = KRAKEN_ZERO_NEG;
#else
constexpr uint64_t kZeroNeg = 0;
#endif
constexpr bool kNoLowWater = (kZeroNeg & 1) != 0;
constexpr bool kZeroerDrop = (kZeroNeg & 2) != 0;
constexpr bool kNoHandoffWake = (kZeroNeg & 4) != 0;
constexpr bool kKernelWaitSkip = (kZeroNeg & 8) != 0;
constexpr bool kResumePermitLost = (kZeroNeg & 32) != 0;
constexpr bool kWritePastCur = (kZeroNeg & 64) != 0;
// ZERO_CHECK=1 (build.sh): every new block's group and every new run checked zero, word by word, and at every
// refill the current block's tail past cur.
constexpr bool kZeroCheck = kZeroCheckBuild;
static_assert(kZeroCheck || !kWritePastCur, "ZERO_NEG=write_past_cur only with ZERO_CHECK=1");

// ZERO_XDOM_TEST (zero_xdom_selftest_x64.cc): each zero wait and rewait, by the waiter's home domain (masked).
#if defined(KRAKEN_ZERO_XDOM_TEST) && KRAKEN_ZERO_XDOM_TEST
}  // namespace
void ZeroXdomNote(const SccTcb* t, bool rewait);
namespace {
#define KRAKEN_ZERO_XDOM_COUNT(t, rewait) ZeroXdomNote(t, rewait);
#else
#define KRAKEN_ZERO_XDOM_COUNT(t, rewait)
#endif

struct ZeroN {
  uint64_t kicks, waits, run_waits, kernel_waits, kernel_ended, served, runs_served, rewaits;
  uint64_t masked_refusals, max_wait, depth, max_depth, ended, reaped, orphans_given;
  uint64_t orphans_listed, orphans_max;  // reaped waiters' runs put on X's list, and the longest the list has been
  uint64_t l_pushes, l_wakes;            // LOS=1: L's frames this zeroer pushed ready, and its passes' waiter wakes
  uint64_t l_kicks;                      // LOS=1: zeroers this CPU raised for L's frames (ZeroKickL; any CPU's)
  uint64_t checked_blocks, checked_runs;  // ZERO_CHECK
  uint64_t warm_waits, warm_run_waits;    // waits and run waits queued after the first collection's release
  uint64_t tails, tail_bytes;             // ZERO_CHECK: block tails past cur checked at refills, and their bytes
};

struct alignas(64) ZeroLine {
  SccTcb* z;           // the zeroer, once spawned
  uint64_t due;        // a kick is pending (Xchg64); the zeroer clears it before it parks
  uint64_t dry;        // the dirty epoch read before the zeroer's last scan that found no dirty group
  ZeroReq* head;       // the FIFO
  ZeroReq* tail;
  ZeroReq* cur;        // the block request in service (null: none, or its waiter was reaped)
  ZeroReq* run;        // the run request in service (null: none, an orphan, or its waiter was reaped)
  uint64_t run_on, run_base, run_groups, run_j;
  uint64_t run_zeroing;  // C12: the run in service's groups stepped while held kRegZeroing (its finish's count)
  // Reaped waiters' pending runs, none yet stepped (the orphans): a list with no fixed size (D:413), linked
  // through each run's own first kRegZeroing group, which X holds and nothing has written (OrphanPush). The head
  // is here; each entry's link words are {the next entry's base, its groups, its link's address}.
  uint64_t orphan_base, orphan_groups, orphan_link, orphans;
  uint64_t l_pushed;     // LOS=1: this zeroer pushed an L frame ready since its last waiter wake
  uint64_t dropped_one;  // zeroer_drop: the group left held
  // Groups held kRegZeroing with a holder on X: Z_X's group between its take and its finish, and the held groups
  // of X's pending runs between the refill that made each pending and its finish (the census's in-service count).
  uint64_t zeroing;
  // ZERO_CHECK (its recount at the report): Z_X's group between its take and its finish (index + 1, 0: none), and
  // X's runs held pending and not queued (between the refill that made each pending and its queue, finish or
  // reap), linked through ZeroReq::next, which no FIFO uses then.
  uint64_t taken;
  ZeroReq* unqueued;
  uint64_t waiting;      // requests queued and not yet seen served by their waiters
  uint64_t watch_ended, watch_stalls;
  TimerEntry watch;
  ZeroN n;
};
ZeroLine gZl[kMaxCpus];

#if defined(KRAKEN_ZERO_ORPHAN_TEST) && KRAKEN_ZERO_ORPHAN_TEST
// ZERO_ORPHAN_TEST (zero_orphan_selftest_x64.cc, ZeroHold): 1 while every zeroer parks at its loop's top.
uint64_t gZeroHold = 0;
#endif

SccTcb* CurrentThread() { return reinterpret_cast<SccTcb*>(readgsqword(offsetof(Cpu, current))); }
ZeroReq& ReqOf(SccTcb* t) { return ThreadStackOf(t)->zero; }
uint64_t GroupsOf(uint64_t bytes) { return (bytes + kBlockBytes - 1) / kBlockBytes; }

// ZERO_CHECK: [base, base + bytes) all zero, or a PANIC naming the first nonzero word (tail: a block's tail past
// cur, its own PANIC; else a new block's group or run).
void CheckZero(uint64_t base, uint64_t bytes, const char* what, bool tail = false) {
  const uint64_t* const w = reinterpret_cast<const uint64_t*>(base);
  for (uint64_t i = 0; i < bytes / 8; ++i) {
    if (w[i] != 0) {
      DisplayString("zero check: ");
      DisplayString(what);
      DisplayString(" has a nonzero word at ");
      DisplayUint64(base + 8 * i);
      DisplayString("\n");
      if (tail) PANIC("zero check: a block's tail past cur is not zero");
      PANIC("zero check: a new block's group or run is not zero");
    }
  }
}

// ZERO_CHECK: a run this thread now holds, finished (interrupts masked).
void CheckRun(uint64_t base, uint64_t groups) {
  if (!kZeroCheck) return;
  CheckZero(base, groups * kBlockBytes, "a new run");
  ++gZl[ThisCpuIndex()].n.checked_runs;
}

void Park() { reinterpret_cast<KRAKEN_SCC_ABI void (*)()>(const_cast<void*>(gKabi.routine[kSccRtPark]))(); }

// Masked, on X.
void Kick(ZeroLine& z) {
  if (z.z != nullptr && Xchg64(&z.due, 1) == 0) {
    ++z.n.kicks;
    ThreadUnparkTcb(z.z);
  }
}

void WatchFire(TimerEntry* e) {
  ZeroLine& z = gZl[e->arg];
  if (z.waiting == 0) {
    z.watch_stalls = 0;
    return;  // unlinked until the next wait
  }
  if (z.n.ended == z.watch_ended) {
    if (++z.watch_stalls >= kWatchFires) PANIC("zero: a zero wait stalled for 2 s (no wait ended)");
  } else {
    z.watch_stalls = 0;
  }
  z.watch_ended = z.n.ended;
  ZeroTimerLink(e, rdtsc() + kWatchUs * gTicksPerSecond / 1000000, false);
}

// Masked, on X: r off the FIFO.
void Unlink(ZeroLine& z, ZeroReq* r) {
  ZeroReq* prev = nullptr;
  for (ZeroReq* q = z.head; q != r; prev = q, q = q->next) {
    if (q == nullptr) PANIC("zero: a queued request is not on its CPU's FIFO");
  }
  (prev == nullptr ? z.head : prev->next) = r->next;
  if (z.tail == r) z.tail = prev;
  r->next = nullptr;
  --z.n.depth;
}

// Masked, on X: r's service is over; its waiter is woken.
void Served(ZeroLine& z, ZeroReq* r) {
  Unlink(z, r);
  r->queued = 0;
  r->done = 1;
  ++z.n.served;
  const uint64_t w = rdtsc() - r->t0;
  if (w > z.n.max_wait) z.n.max_wait = w;
  if (!kNoHandoffWake) ThreadUnparkTcb(r->t);
}

// Masked, on X: groups held kRegZeroing in the run of `groups` groups at base.
uint64_t ZeroingIn(uint64_t base, uint64_t groups) {
  uint64_t n = 0;
  for (uint64_t j = 0; j < groups; ++j) n += HeapRegionState(base + j * kBlockBytes) == kRegZeroing;
  return n;
}

// ZERO_CHECK, masked, on X: r, whose held run is pending and not queued, off X's unqueued list (a walk of it).
void UnqueuedOff(ZeroLine& z, ZeroReq* r) {
  ZeroReq** at = &z.unqueued;
  while (*at != r) {
    if (*at == nullptr) PANIC("zero check: a pending run not on its CPU's unqueued list");
    at = &(*at)->next;
  }
  *at = r->next;
  r->next = nullptr;
}

// ZERO_CHECK, after the stop round: X's groups held kRegZeroing, recounted from the heap over every holder X's
// line reaches (Z_X's group, the run in service, the FIFO's runs, the orphans, the unqueued pending runs).
uint64_t Recount(const ZeroLine& z) {
  uint64_t n = z.taken != 0 ? ZeroingIn(HeapSBase() + (z.taken - 1) * kBlockBytes, 1) : 0;
  if (z.run_on != 0) n += ZeroingIn(z.run_base, z.run_groups);
  for (const ZeroReq* q = z.head; q != nullptr; q = q->next) {
    if (q->base != 0 && !(z.run_on != 0 && q == z.run)) n += ZeroingIn(q->base, q->groups);
  }
  uint64_t base = z.orphan_base, groups = z.orphan_groups, link = z.orphan_link;
  while (base != 0) {
    n += ZeroingIn(base, groups);
    const uint64_t* const w = reinterpret_cast<const uint64_t*>(link);
    base = w[0];
    groups = w[1];
    link = w[2];
  }
  for (const ZeroReq* q = z.unqueued; q != nullptr; q = q->next) n += ZeroingIn(q->held, q->groups);
  return n;
}

// Masked, on X: a reaped waiter's pending run (base, groups), never stepped, put at the head of X's orphan list.
// Its link words go in its first group held kRegZeroing: a pending run holds at least one (HeapAllocRun returns
// it done otherwise), X holds it and no other CPU writes it, and no step has zeroed it (StepRun steps only the
// run in service, and an orphan was never in service). StepRun reads them back before its first step. Cost: one
// region load per group up to that one (the loads a finish makes) and 3 stores; no fixed size.
void OrphanPush(ZeroLine& z, uint64_t base, uint64_t groups) {
  uint64_t j = 0;
  while (j < groups && HeapRegionState(base + j * kBlockBytes) != kRegZeroing) ++j;
  if (j == groups) PANIC("zero: a reaped waiter's pending run holds no group for zeroing");
  uint64_t* const w = reinterpret_cast<uint64_t*>(base + j * kBlockBytes);
  w[0] = z.orphan_base;
  w[1] = z.orphan_groups;
  w[2] = z.orphan_link;
  z.orphan_base = base;
  z.orphan_groups = groups;
  z.orphan_link = reinterpret_cast<uint64_t>(w);
  if (++z.orphans > z.n.orphans_max) z.n.orphans_max = z.orphans;
  ++z.n.orphans_listed;
  Kick(z);
}

// Masked, on X: the head orphan into service (z.run_base, z.run_groups); its link words read before any step.
void OrphanPop(ZeroLine& z) {
  const uint64_t* const w = reinterpret_cast<const uint64_t*>(z.orphan_link);
  z.run_base = z.orphan_base;
  z.run_groups = z.orphan_groups;
  z.orphan_base = w[0];
  z.orphan_groups = w[1];
  z.orphan_link = w[2];
  --z.orphans;
}

// Masked, on X: a dirty group for Z_X, taken and counted in service in one masked step, so that a stop between
// the two cannot leave it held and uncounted. Its scan is masked, as a refill's take is.
uint64_t TakeOne(ZeroLine& z, uint32_t cpu) {
  const uint64_t fl = IrqSaveCli();
  const uint64_t g = HeapZeroTake(cpu);
  z.zeroing += g != 0;
  if (kZeroCheck) z.taken = g;
  IrqRestore(fl);
  return g;
}

// Masked, on X: the held group g finished (to X's reserve or free-zeroed).
void Finish(ZeroLine& z, uint32_t cpu, uint64_t g) {
  --z.zeroing;  // zeroer_drop's group too: it stays held with no holder, and the census counts it held
  if (kZeroCheck) z.taken = 0;
  if (kZeroerDrop && z.dropped_one == 0) {
    z.dropped_one = g;
    return;
  }
  HeapZeroFinish(cpu, g);
}

// A block request: one dirty group zeroed and finished, then its waiter woken.
bool ServeBlock(ZeroLine& z, uint32_t cpu) {
  uint64_t fl = IrqSaveCli();
  ZeroReq* r = z.head;
  while (r != nullptr && r->base != 0) r = r->next;
  z.cur = r;
  IrqRestore(fl);
  if (r == nullptr) return false;
  const uint64_t e = HeapDirtyEpoch();
  const uint64_t g = TakeOne(z, cpu);
  if (g != 0) HeapZeroStep(g);
  fl = IrqSaveCli();
  if (g != 0) {
    Finish(z, cpu, g);
  } else {
    OrdStore64(&z.dry, e);  // none dirty: the retry takes a zero group, or is refused
  }
  if (z.cur != nullptr) Served(z, z.cur);
  z.cur = nullptr;
  IrqRestore(fl);
  return true;
}

// One group of the run in service, or its finish; a new run (orphans first) if none.
bool StepRun(ZeroLine& z, uint32_t cpu) {
  uint64_t fl = IrqSaveCli();
  if (z.run_on == 0) {
    ZeroReq* r = nullptr;
    if (z.orphan_base != 0) {
      OrphanPop(z);
    } else {
      r = z.head;
      while (r != nullptr && r->base == 0) r = r->next;
      if (r == nullptr) {
        IrqRestore(fl);
        return false;
      }
      z.run_base = r->base;
      z.run_groups = r->groups;
    }
    z.run = r;
    z.run_j = 0;
    z.run_zeroing = 0;
    z.run_on = 1;
  }
  const uint64_t base = z.run_base, j = z.run_j;
  if (j < z.run_groups) {
    IrqRestore(fl);
    const bool stepped = HeapRunZeroStep(base, j);  // true exactly for a group held kRegZeroing (X holds it)
    fl = IrqSaveCli();
    ++z.run_j;
    z.run_zeroing += stepped;
    IrqRestore(fl);
    return true;
  }
  // C12: the groups held kRegZeroing are the ones stepped, counted as they were (X holds them, so none changed
  // state since): one subtract, no walk of the run.
  z.zeroing -= z.run_zeroing;
  HeapRunFinish(cpu, base);
  if (z.run != nullptr) {
    ++z.n.runs_served;
    Served(z, z.run);
  } else {
    HeapReclaimGroup(base);  // a reaped waiter's run: given back
    ++z.n.orphans_given;
  }
  z.run = nullptr;
  z.run_on = 0;
  IrqRestore(fl);
  return true;
}

// LOS=1: one of L's dirty frames zeroed and pushed ready (HeapLosZeroOne: 2 rounds of gLosFrameLock, 2 MiB of
// stores with interrupts on), counted on X's line; when none is left and this zeroer pushed since its last wake,
// L's waiters woken once (WaitWakeLos: each push's lock released first, so a waiter's epoch test sees it or it
// is listed). A block request waits behind at most one frame: ServeBlock comes first in every turn.
bool StepLos(ZeroLine& z) {
#if KRAKEN_ZERO_L
#if defined(KRAKEN_LOS_PARK_TEST) && KRAKEN_LOS_PARK_TEST
  if (z.l_pushed == 0 && HeapLosReadyCounts().dirty != 0) {
    for (const uint64_t t0 = rdtsc(); rdtsc() - t0 < gTicksPerSecond / 1000 * kLosParkDelayMs;) cpu_relax();
  }
#endif
  if (HeapLosZeroOne()) {
    const uint64_t fl = IrqSaveCli();
    ++z.n.l_pushes;
    z.l_pushed = 1;
    IrqRestore(fl);
    return true;
  }
  if (z.l_pushed == 0) return false;
  z.l_pushed = 0;
  ++z.n.l_wakes;
  WaitWakeLos();  // LOS_PARK_TEST: its own lost-wake watchdog at its end
  return true;
#else
  (void)z;
  return false;
#endif
}

// One group ahead, while X's share is below T and a dirty group may exist.
bool Ahead(ZeroLine& z, uint32_t cpu) {
  if (kNoLowWater || HeapZeroStock(cpu) >= static_cast<int64_t>(kZeroAheadGroups)) return false;
  const uint64_t e = HeapDirtyEpoch();
  if (OrdLoad64(&z.dry) == e) return false;
  const uint64_t g = TakeOne(z, cpu);
  if (g == 0) {
    OrdStore64(&z.dry, e);  // a release after e has moved the epoch past it: the next refill below L kicks
    return false;
  }
  HeapZeroStep(g);
  const uint64_t fl = IrqSaveCli();
  Finish(z, cpu, g);
  IrqRestore(fl);
  return true;
}

// After due[X] is cleared: any work a kick before the clear would have asked for.
bool Pending(ZeroLine& z, uint32_t cpu) {
  const uint64_t fl = IrqSaveCli();
  const bool queued = z.head != nullptr || z.orphan_base != 0 || z.run_on != 0 || z.l_pushed != 0;
  IrqRestore(fl);
#if KRAKEN_ZERO_L
  if (!queued && HeapLosReadyCounts().dirty != 0) return true;
#endif
  return queued || (!kNoLowWater && HeapZeroStock(cpu) <= static_cast<int64_t>(kZeroLowGroups) &&
                    OrdLoad64(&z.dry) != HeapDirtyEpoch());
}

[[noreturn]] KRAKEN_SCC_ABI void ZeroMain(uint64_t) {
  const uint32_t cpu = ThisCpuIndex();
  ZeroLine& z = gZl[cpu];
  for (;;) {
#if defined(KRAKEN_ZERO_ORPHAN_TEST) && KRAKEN_ZERO_ORPHAN_TEST
    if (OrdLoad64(&gZeroHold) != 0) {  // held: each kick's permit ends one park, and the loop parks again
      OrdStore64(&z.due, 0);
      Park();
      continue;
    }
#endif
    if (ServeBlock(z, cpu) || StepRun(z, cpu) || StepLos(z) || Ahead(z, cpu)) continue;
    OrdStore64(&z.due, 0);
    if (Pending(z, cpu)) continue;
    Park();  // a kick after the clear left a permit: the park returns at once
  }
}

// Masked: t's short refill, read and cleared.
bool TakeShort(SccTcb* t) {
  ZeroReq& r = ReqOf(t);
  if (r.shorted == 0) return false;
  r.shorted = 0;
  return true;
}

// A kernel-code direct caller's wait, interrupts on: queued, then parked until served.
void WaitHere(SccTcb* self) {
  if (self->kernel_code == 0) PANIC("zero: a direct refill's wait on a unit thread");
#if defined(KRAKEN_COLLECTING) && KRAKEN_COLLECTING  // D:3216: no kernel-code wait where the collector judges
  PANIC("heap: kernel code waited on the heap in a collecting image (a direct refill's wait)");
#endif
  ZeroWaitCheck(self);
  uint64_t fl = IrqSaveCli();
  ZeroQueue(self);
  IrqRestore(fl);
  for (;;) {
    fl = IrqSaveCli();
    const bool seen = ZeroSeen(self);
    IrqRestore(fl);
    if (seen) break;
    Park();  // the service's unpark before this park left a permit
  }
  // These parks may have taken an unpark meant for the caller's own parks (a peer's, during the wait; it may
  // have fallen on the same permit as the service's, so it cannot be told apart): one given back always, so
  // none is lost. Cost: per kernel-code zero wait, one local unpark (no IPI) and at most one spurious return
  // of the caller's next park, as park allows.
  if (!kResumePermitLost) ThreadUnparkTcb(self);
}
}  // namespace

void ZeroersStartHere() {
  ZeroLine& z = gZl[ThisCpuIndex()];
  if (z.z != nullptr) PANIC("zero: a second zeroer on a CPU");
  SccTcb* const t = KernelSpawnDetached(reinterpret_cast<const void*>(&ZeroMain), 0);
  OrdStore64(reinterpret_cast<uint64_t*>(&z.z), reinterpret_cast<uint64_t>(t));
}

ZeroMark ZeroRefillEnter() {
  if (SccTcb* const t = CurrentThread(); t != nullptr) {
    const ZeroReq& r = ReqOf(t);
    if (r.shorted != 0) PANIC("zero: a zero-short refill not waited");
    if (r.held != 0) PANIC("zero: a refill while the thread holds a run");
  }
  const uint32_t cpu = ThisCpuIndex();
  if (kZeroCheck) {  // the block's tail past cur: nothing writes there before a bump takes it (interrupts masked)
    const uint64_t start = readgsqword(offsetof(Cpu, block_start)), end = readgsqword(offsetof(Cpu, block_end));
    const uint64_t cur = OrdLoad64(&reinterpret_cast<AllocBlock*>(readgsqword(offsetof(Cpu, alloc_block)))->cur);
    if (start != 0 && cur >= start && cur <= end) {  // else HeapBlockOk's case, which the refill refuses
      CheckZero(cur, end - cur, "a block's tail past cur", true);
      ++gZl[cpu].n.tails;
      gZl[cpu].n.tail_bytes += end - cur;
    }
  }
  const HeapCounts n = HeapCountsOf(cpu);
  return {n.zero_short, n.run_pending, n.takes};
}

void ZeroRefillExit(ZeroMark m, uint64_t run, uint64_t need) {
  const uint32_t cpu = ThisCpuIndex();
  ZeroLine& z = gZl[cpu];
  const HeapCounts n = HeapCountsOf(cpu);
  SccTcb* const t = CurrentThread();
  if (n.zero_short != m.zs || n.run_pending != m.rp) {
    if (t == nullptr) PANIC("zero: a refill to wait for on no thread");
    ZeroReq& r = ReqOf(t);
    if (n.zero_short != m.zs) {
      if (r.done != 0) {  // short again after a served wait: another CPU took the group
        ++z.n.rewaits;
        KRAKEN_ZERO_XDOM_COUNT(t, true)
      }
      r.shorted = 1;
    } else {
      r.held = run;
      r.groups = GroupsOf(need);
      // The refill's one walk of the run (masked, O(run); bounded by kRunMaxGroups once runs are capped): its groups held
      // kRegZeroing, kept for its finish here (ZeroRunFinishedHere); StepRun's finish counts its own steps.
      r.zgroups = ZeroingIn(run, r.groups);
      z.zeroing += r.zgroups;
      if (kZeroCheck) {
        r.next = z.unqueued;
        z.unqueued = &r;
      }
    }
    r.done = 0;
  } else {
    if (t != nullptr && ReqOf(t).done != 0) ReqOf(t).done = 0;
    if (kZeroCheck && n.takes != m.takes) {  // a new block's group, before its first bump
      CheckZero(readgsqword(offsetof(Cpu, block_start)), kBlockBytes, "a new block's group");
      ++z.n.checked_blocks;
    }
    if (kZeroCheck && run != 0) CheckRun(run, GroupsOf(need));
  }
  // ZERO_NEG=write_past_cur: a nonzero word at the block's last word, past cur. This CPU's own block, written
  // masked on the refill path, so no other CPU bumps into it; ZERO_CHECK images are not timing rows.
  if (kWritePastCur) {
    const uint64_t end = readgsqword(offsetof(Cpu, block_end));
    const uint64_t cur = OrdLoad64(&reinterpret_cast<AllocBlock*>(readgsqword(offsetof(Cpu, alloc_block)))->cur);
    if (end != 0 && cur <= end - 8) *reinterpret_cast<volatile uint64_t*>(end - 8) = 0x5a5a5a5a5a5a5a5aull;
  }
  if (!kNoLowWater && HeapZeroStock(cpu) <= static_cast<int64_t>(kZeroLowGroups) && OrdLoad64(&z.due) == 0 &&
      OrdLoad64(&z.dry) != HeapDirtyEpoch()) {
    Kick(z);
  }
}

bool ZeroNewBlock(uint64_t need) {
  for (;;) {
    const uint64_t fl = IrqSaveCli();
    const bool ok = HeapCpuNewBlock(need);
    SccTcb* const self = CurrentThread();
    const bool shorted = !ok && self != nullptr && TakeShort(self);
    const bool masked = (fl & kRflagsIf) == 0;
    if (shorted && masked) ++gZl[ThisCpuIndex()].n.masked_refusals;
    IrqRestore(fl);
    if (!shorted || masked || kKernelWaitSkip) return ok;
    WaitHere(self);
  }
}

uint64_t ZeroRun(uint64_t need) {
  for (;;) {
    uint64_t fl = IrqSaveCli();
    const uint64_t run = HeapCpuRun(need);
    SccTcb* const self = CurrentThread();
    const bool pending = run != 0 && self != nullptr && ReqOf(self).held == run;
    const bool shorted = run == 0 && self != nullptr && TakeShort(self);
    const bool masked = (fl & kRflagsIf) == 0;
    if (pending && masked) PANIC("zero: a pending run with interrupts masked throughout");
    if (shorted && masked) ++gZl[ThisCpuIndex()].n.masked_refusals;
    IrqRestore(fl);
    if (pending) {
      WaitHere(self);
      fl = IrqSaveCli();
      ZeroReq& r = ReqOf(self);
      CheckRun(run, r.groups);
      r.held = r.base = r.done = 0;
      IrqRestore(fl);
      return run;
    }
    if (!shorted || masked || kKernelWaitSkip) return run;
    WaitHere(self);
  }
}

uint64_t ZeroPlaceHeld(uint64_t need) {
  SccTcb* const t = CurrentThread();
  if (t == nullptr) return 0;
  ZeroReq& r = ReqOf(t);
  if (r.held == 0) return 0;
  if (r.queued != 0 || r.done == 0) return 5;
  if (GroupsOf(need) != r.groups) PANIC("zero: a held run placed for another size");
  const uint64_t base = r.held;
  CheckRun(base, r.groups);
  r.held = r.base = r.done = 0;
  return base;
}

uint64_t ZeroPlaceRun(uint64_t run) {
  SccTcb* const t = CurrentThread();
  return t != nullptr && ReqOf(t).held == run ? 5 : run;
}

bool ZeroPlaceShort() {
  SccTcb* const t = CurrentThread();
  return t != nullptr && TakeShort(t);
}

void ZeroRunFinishedHere(uint64_t run) {
  SccTcb* const t = CurrentThread();
  if (t == nullptr || ReqOf(t).held != run || ReqOf(t).queued != 0) PANIC("zero: a run finished by its row that the thread does not hold");
  ZeroReq& r = ReqOf(t);
  gZl[ThisCpuIndex()].zeroing -= r.zgroups;  // C12: the count its refill kept, no walk
  if (kZeroCheck) UnqueuedOff(gZl[ThisCpuIndex()], &r);
  r.held = r.base = r.done = r.zgroups = 0;
}

void ZeroWaitCheck(const SccTcb* self) {
  const uint32_t cpu = ThisCpuIndex();
  if ((readrflags() & kRflagsIf) == 0) PANIC("zero: a zero wait with interrupts off");
  if (KRAKEN_SMP_LOCKS_HELD(gCpus[cpu])) PANIC("zero: a zero wait holding an SMP lock");
  const SccTcb* const z = reinterpret_cast<const SccTcb*>(OrdLoad64(reinterpret_cast<const uint64_t*>(&gZl[cpu].z)));
  if (z == nullptr) PANIC("zero: a zero wait before the zeroer runs");
  if (self == z) PANIC("zeroer: an allocation on a zeroer");
#if defined(KRAKEN_GC_RECLAIM) && KRAKEN_GC_RECLAIM
  if (self == GcDriverTcb()) PANIC("driver: a zero wait on the driver thread (it never allocates)");
#endif
}

void ZeroQueue(SccTcb* self) {
  ZeroReq& r = ReqOf(self);
  if (r.queued != 0) return;  // resumed before its service: it blocks again, still queued
  const uint32_t cpu = ThisCpuIndex();
  ZeroLine& z = gZl[cpu];
  if (kZeroCheck && r.held != 0) UnqueuedOff(z, &r);
  r.base = r.held;
  r.next = nullptr;
  r.t = self;
  r.t0 = rdtsc();
  r.done = 0;
  r.queued = 1;
  if (r.waiting == 0) {
    r.waiting = 1;
    if (z.waiting++ == 0 && z.watch.queued == 0) {
      z.watch.fire = &WatchFire;
      z.watch.arg = cpu;
      z.watch_ended = z.n.ended;
      z.watch_stalls = 0;
      ZeroTimerLink(&z.watch, r.t0 + kWatchUs * gTicksPerSecond / 1000000, true);
    }
  }
  (z.tail == nullptr ? z.head : z.tail->next) = &r;
  z.tail = &r;
  if (++z.n.depth > z.n.max_depth) z.n.max_depth = z.n.depth;
  ++(r.base == 0 ? z.n.waits : z.n.run_waits);
#if defined(KRAKEN_GC_RECLAIM) && KRAKEN_GC_RECLAIM
  // After warm-up (a collection completes when its groups are released): a call that loads the last released
  // generation (written once per release), a compare and an add.
  if (ReclaimReleasedGen() != 0) ++(r.base == 0 ? z.n.warm_waits : z.n.warm_run_waits);
#endif
  if (self->kernel_code != 0) ++z.n.kernel_waits;
  KRAKEN_ZERO_XDOM_COUNT(self, false)
  Kick(z);
}

bool ZeroSeen(SccTcb* t) {
  ZeroReq& r = ReqOf(t);
  if (r.queued != 0) return false;
  if (r.waiting != 0) {
    ZeroLine& z = gZl[ThisCpuIndex()];
    r.waiting = 0;
    --z.waiting;
    ++z.n.ended;
    if (t->kernel_code != 0) ++z.n.kernel_ended;
  }
  return true;
}

void ZeroResumed(SccTcb* t) {
  ZeroReq& r = ReqOf(t);
  r.armed = 0;
  if (r.queued != 0 && r.base == 0) {  // a block request not yet served: off the FIFO
    ZeroLine& z = gZl[ThisCpuIndex()];
    Unlink(z, &r);
    if (z.cur == &r) z.cur = nullptr;
    r.queued = 0;
  }
  ZeroSeen(t);
}

void ZeroDrop(SccTcb* t) {
  ZeroReq& r = ReqOf(t);
  ZeroLine& z = gZl[ThisCpuIndex()];
  const bool any = r.queued != 0 || r.held != 0 || r.waiting != 0;
  if (r.queued == 0 && r.held != 0 && r.done == 0) {
    // A pending run its thread had not yet queued for (reaped between its place and its wait): the zeroer
    // finishes it and gives it back.
    if (kZeroCheck) UnqueuedOff(z, &r);
    OrphanPush(z, r.held, r.groups);
  } else if (r.queued != 0) {
    Unlink(z, &r);
    if (z.cur == &r) {
      z.cur = nullptr;  // the zeroer finishes its group and wakes nobody
    } else if (z.run == &r) {
      z.run = nullptr;  // the zeroer finishes the run and gives it back
    } else if (r.base != 0) {
      OrphanPush(z, r.base, r.groups);  // queued, never in service: none of its groups stepped
    }
    r.queued = 0;
  } else if (r.held != 0) {
    HeapReclaimGroup(r.held);  // finished, not yet placed: given back
    ++z.n.orphans_given;
  }
  if (r.waiting != 0) {
    r.waiting = 0;
    --z.waiting;
    ++z.n.ended;
  }
  if (any) ++z.n.reaped;
  r.held = r.base = r.done = r.shorted = r.armed = r.zgroups = 0;
}

uint64_t ZeroLowGroups() { return kZeroLowGroups; }

#if defined(KRAKEN_ZERO_ORPHAN_TEST) && KRAKEN_ZERO_ORPHAN_TEST
void ZeroHold(bool on) {
  OrdStore64(&gZeroHold, on ? 1 : 0);
  if (on) return;
  for (uint32_t c = 0; c < gCpuCount; ++c) {
    SccTcb* const t = reinterpret_cast<SccTcb*>(OrdLoad64(reinterpret_cast<const uint64_t*>(&gZl[c].z)));
    if (t != nullptr && Xchg64(&gZl[c].due, 1) == 0) ThreadUnparkTcb(t);
  }
}

uint64_t ZeroOrphansGiven(uint32_t cpu) {
  return OrdLoad64(&gZl[cpu].n.orphans_given);  // one counter, written on cpu (masked) at each orphan's finish
}
#endif

#if KRAKEN_ZERO_L
// L's frames the zeroers pushed ready, summed over the CPUs' lines (each written on its own CPU, masked).
uint64_t ZeroLPushes() {
  uint64_t n = 0;
  for (uint32_t c = 0; c < gCpuCount; ++c) n += OrdLoad64(&gZl[c].n.l_pushes);
  return n;
}

// L's kick (los_zero_x64.cc, after a push on the dirty stack): min(dirty, N) zeroers raised, round-robin from this
// CPU, one unpark each (remote ones are IPIs; Kick's due word dedups a zeroer already raised).
void ZeroKickL() {
  const uint64_t dirty = HeapLosReadyCounts().dirty;
  const uint32_t n = gCpuCount, me = ThisCpuIndex();
  uint64_t raised = 0;
  for (uint64_t i = 0; i < dirty && i < n; ++i) {
    ZeroLine& z = gZl[(me + i) % n];  // another CPU's line: only its due word (Xchg64) is written here
    SccTcb* const t = reinterpret_cast<SccTcb*>(OrdLoad64(reinterpret_cast<const uint64_t*>(&z.z)));
    if (t != nullptr && Xchg64(&z.due, 1) == 0) {
      ThreadUnparkTcb(t);
      ++raised;
    }
  }
  const uint64_t fl = IrqSaveCli();
  gZl[me].n.l_kicks += raised;  // this CPU's own line, masked
  IrqRestore(fl);
}
#endif

void ZeroReport() {
  ZeroN s = {};
  uint64_t ahead = 0, zscans = 0, ztakes = 0, scans = 0, takes = 0, tmin = ~uint64_t{0}, tmax = 0;
  int64_t shares = 0;
  uint64_t service = 0, quantum = 0, quantum_cpu = 0;
  bool homed = true;
  for (uint32_t c = 0; c < gCpuCount; ++c) {
    const ZeroN& n = gZl[c].n;
    s.kicks += n.kicks; s.waits += n.waits; s.run_waits += n.run_waits; s.kernel_waits += n.kernel_waits;
    s.kernel_ended += n.kernel_ended; s.served += n.served; s.runs_served += n.runs_served; s.rewaits += n.rewaits;
    s.masked_refusals += n.masked_refusals; s.reaped += n.reaped; s.orphans_given += n.orphans_given;
    s.orphans_listed += n.orphans_listed; s.l_pushes += n.l_pushes; s.l_wakes += n.l_wakes; s.l_kicks += n.l_kicks;
    if (n.orphans_max > s.orphans_max) s.orphans_max = n.orphans_max;
    s.checked_blocks += n.checked_blocks; s.checked_runs += n.checked_runs;
    if (kZeroCheck) { s.tails += n.tails; s.tail_bytes += n.tail_bytes; }
    s.warm_waits += n.warm_waits; s.warm_run_waits += n.warm_run_waits;
    if (n.max_wait > s.max_wait) s.max_wait = n.max_wait;
    if (n.max_depth > s.max_depth) s.max_depth = n.max_depth;
    const ZeroCounts zc = HeapZeroCountsOf(c);
    ahead += zc.ahead; zscans += zc.scanned; ztakes += zc.takes;
    const HeapCounts hc = HeapCountsOf(c);
    scans += hc.scanned; takes += hc.takes;
    if (hc.takes < tmin) tmin = hc.takes;
    if (hc.takes > tmax) tmax = hc.takes;
    shares += HeapZeroStock(c);
    service += gZl[c].zeroing;
    const SccTcb* const z = gZl[c].z;
    homed = homed && z != nullptr && z->cpu_home == c;
    if (gCpus[c].rq.max_quantum > quantum) {
      quantum = gCpus[c].rq.max_quantum;
      quantum_cpu = c;
    }
  }
  uint64_t pool = 0, held = 0;
  for (uint64_t a = HeapSBase(), e = HeapSBase() + HeapMappedBytes(); a < e; a += kBlockBytes) {
    const HeapRegion st = HeapRegionState(a);
    pool += st == kRegFreeZeroed;
    held += st == kRegZeroing;
  }
  DisplayString("zero: zeroers ");
  DisplayUint64(gCpuCount);
  DisplayString(" homed 0..");
  DisplayUint64(gCpuCount - 1);
  DisplayString(homed ? ": ok\n" : ": FAILED\n");
  DisplayString("zero: ahead ");
  DisplayUint64(ahead);
  DisplayString(", on demand ");
  DisplayUint64(s.served - s.rewaits);
  DisplayString(", waits ");
  DisplayUint64(s.waits);
  DisplayString(" (run waits ");
  DisplayUint64(s.run_waits);
  DisplayString("), max wait ");
  DisplayUint64(s.max_wait);
  DisplayString(" ticks, rewaits ");
  DisplayUint64(s.rewaits);
  DisplayString(", take scans per refill ");
  DisplayUint64(takes != 0 ? 100 * scans / takes : 0);
  DisplayString(" (x100), zeroer scans per group ");
  DisplayUint64(ztakes != 0 ? zscans / ztakes : 0);
  DisplayString(", kicks ");
  DisplayUint64(s.kicks);
  DisplayString(", in service ");
  DisplayUint64(service);
  DisplayString(", held ");
  DisplayUint64(held >= service ? held - service : held);
  if (held < service) DisplayString(" (FAILED: fewer held than in service)");
  DisplayString(", pool ");
  DisplayUint64(pool);
  DisplayString(" = shares ");
  DisplayUint64(static_cast<uint64_t>(shares));
  DisplayString(static_cast<int64_t>(pool) == shares ? "\n" : " (FAILED)\n");
  DisplayString("zero: kernel-code waits ");
  DisplayUint64(s.kernel_waits);
  DisplayString(", handed ");
  DisplayUint64(s.kernel_ended);
  DisplayString(", masked refusals ");
  DisplayUint64(s.masked_refusals);
  DisplayString("\nzero: run waits ");
  DisplayUint64(s.run_waits);
  DisplayString(", FIFO max depth ");
  DisplayUint64(s.max_depth);
  DisplayString(", runs finished ");
  DisplayUint64(s.runs_served);
  DisplayString("\nzero: groups taken per CPU min ");
  DisplayUint64(gCpuCount != 0 ? tmin : 0);
  DisplayString(", max ");
  DisplayUint64(tmax);
  DisplayString("; waiters reaped ");
  DisplayUint64(s.reaped);
  DisplayString(", their runs given back ");
  DisplayUint64(s.orphans_given);
  DisplayString(" (listed ");
  DisplayUint64(s.orphans_listed);
  DisplayString(", longest list ");
  DisplayUint64(s.orphans_max);
  DisplayString(")\n");
#if KRAKEN_ZERO_L
  uint64_t lmin = ~uint64_t{0}, lcpus = 0;
  for (uint32_t c = 0; c < gCpuCount; ++c) {
    if (gZl[c].n.l_pushes < lmin) lmin = gZl[c].n.l_pushes;
    lcpus += gZl[c].n.l_pushes != 0;
  }
  DisplayString("zero: L frames pushed ");
  DisplayUint64(s.l_pushes);
  DisplayString(" by ");
  DisplayUint64(lcpus);
  DisplayString(" CPUs (min ");
  DisplayUint64(gCpuCount != 0 ? lmin : 0);
  DisplayString("), L waiter wakes ");
  DisplayUint64(s.l_wakes);
  DisplayString(", L raises ");
  DisplayUint64(s.l_kicks);
  DisplayString("\n");
#endif
  // The longest charge of a running thread while others were queued, over every CPU's run queue
  // (RqQueue::max_quantum): a wait's bound holds only while it stays within a few slices.
  const uint64_t ticks_per_us = gTicksPerSecond / 1000000;
  DisplayString("zero: longest quantum ");
  if (ticks_per_us != 0) {
    DisplayUint64(quantum / ticks_per_us);
  } else {
    DisplayString("unknown");  // a TSC rate under 1 MHz: T alone
  }
  DisplayString(" us (");
  DisplayUint64(quantum);
  DisplayString(" ticks, CPU ");
  DisplayUint64(quantum_cpu);
  DisplayString("), slice ");
  DisplayUint64(KRAKEN_SLICE_US);
  DisplayString(" us\n");
#if defined(KRAKEN_GC_RECLAIM) && KRAKEN_GC_RECLAIM
  DisplayString("zero: after the first collection's release: waits ");
  DisplayUint64(s.warm_waits);
  DisplayString(" (run waits ");
  DisplayUint64(s.warm_run_waits);
  DisplayString("), last released generation ");
  DisplayUint64(ReclaimReleasedGen());
  DisplayString("\n");
#else
  DisplayString("zero: after the first collection's release: no collector in this image\n");
#endif
  if (kZeroCheck) {
    // C12's count against a recount from the heap, per CPU (Recount: after the stop round, nothing moves).
    uint64_t recount = 0, bad = 0, bad_cpu = 0, bad_zeroing = 0, bad_recount = 0;
    for (uint32_t c = 0; c < gCpuCount; ++c) {
      const uint64_t r = Recount(gZl[c]);
      recount += r;
      if (r != gZl[c].zeroing && bad++ == 0) {
        bad_cpu = c;
        bad_zeroing = gZl[c].zeroing;
        bad_recount = r;
      }
    }
    DisplayString("zero check: in service ");
    DisplayUint64(service);
    DisplayString(" = recount ");
    DisplayUint64(recount);
    if (bad != 0) {
      DisplayString(" (FAILED on ");
      DisplayUint64(bad);
      DisplayString(" CPUs, first CPU ");
      DisplayUint64(bad_cpu);
      DisplayString(": in service ");
      DisplayUint64(bad_zeroing);
      DisplayString(", recount ");
      DisplayUint64(bad_recount);
      DisplayString(")");
    }
    DisplayString("\n");
    DisplayString("zero check: new blocks' groups ");
    DisplayUint64(s.checked_blocks);
    DisplayString(", new runs ");
    DisplayUint64(s.checked_runs);
    DisplayString(", block tails ");
    DisplayUint64(s.tails);
    DisplayString(" (");
    DisplayUint64(s.tail_bytes);
    DisplayString(" bytes), every word zero\n");
  }
}
