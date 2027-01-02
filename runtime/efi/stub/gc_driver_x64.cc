/*
 * Kraken EFI stub, x86-64: the collection driver (gc_driver_x64.h). Not trusted. GC_RECLAIM=1 only.
 *
 * One kernel thread on the boot CPU, not counted live, is the only flipper: it runs a cycle (PhaseFlip)
 * when a raise asks for one, and a held cycle after it while a waiter is listed (each cycle ends by waking
 * the settled ones, so a listed waiter is an unsettled one, and its generation g settles by cycle g + 2:
 * g's own list is armed at g + 2's snapshot and released or refused there) or, at most kDrvHeldListMax in
 * a row, while a dead list is built and not yet armed. Otherwise it parks. It never waits on a generation
 * and never allocates (WaitRefused PANICs for it).
 *
 * - The rule: request a cycle when the budget's room F = M - C is at most
 *   Theta = s * rate * T_rel + rate * Delta, rate the gross allocation rate (trailing, or a peak that
 *   halves after kPaceHalfLife terms below it), T_rel the last released list's request-to-release time.
 *   Until both exist (one term, one release), F <= (X - 1) * L, L the last term's live bytes (C before
 *   the first term). The pace raise also needs Q_min of gross allocation since the cycle's start
 *   (gDrvRaiseGross), so cycles are spaced. The driver publishes both thresholds; HeapBudgetTake tests
 *   them on its success path, with the sum it already has (GcPaceCheck).
 * - Gross allocation G = the committed sum + every credited byte (gBudgetCredited): a credit lowers the
 *   first and raises the second by the same bytes.
 * - No lost wake: a raise exchanges the request word to 1, then loads the driver's TCB; the driver
 *   publishes its TCB by an exchange before its first take, and takes the request by an exchange before
 *   it parks. A wake that lands while it runs sets its park permit.
 * - Counted together: a raise's count and its edge, and a cycle's start (started, taken or held, the
 *   take), each in one masked section, so a unit-end stop never splits them: cycles == taken + held and
 *   taken + coalesced + pending == raises at every report.
 * - The end (GcDriverEnd): with interrupts on, the end stores its TCB, sets the stop and waits, blocked,
 *   for the acknowledgement, which the driver gives after its cycle (and any release in it) has returned.
 *   With interrupts off (the last thread's exit, a domain end at a pick) it sets the stop and goes on:
 *   such an end cannot block, and the report says so ("no ack (end masked)").
 */
#include "gc_driver_x64.h"

#include "debug.h"         // PANIC, DisplayString, DisplayUint64, WaitRefused, WaitWakeSettled
#include "heap_budget_x64.h"  // HeapBudgetSum
#include "ord_x64.h"       // OrdLoad64, OrdStore64, Xadd64, Xchg64, IrqSaveCli, IrqRestore
#include "phase_x64.h"     // PhaseFlip
#include "runtime_x64.h"   // SccTcb, gKabi, kSccRtPark
#include "x64.h"           // rdtsc, readrflags, kRflagsIf, ThisCpuIndex

#if defined(KRAKEN_GC_RECLAIM) && KRAKEN_GC_RECLAIM

extern uint64_t gTicksPerSecond;  // stub_x64.cc
extern Cpu gCpus[kMaxCpus];                                    // stub_x64.cc
SccTcb* KernelSpawnDetached(const void* entry, uint64_t arg);  // thread_x64.cc
extern "C" KRAKEN_SCC_ABI void ThreadUnparkTcb(SccTcb* t);     // smp_ord_x64.asm
uint64_t WaitListedNow();                                      // thread_x64.cc: threads on the wait list
uint64_t ReclaimUnarmedLists();                                // reclaim_x64.cc
uint64_t ReclaimReleasedGen();                                 // reclaim_x64.cc: the last released list's generation
uint64_t ReclaimReleasedAt();                                  // reclaim_x64.cc: and when its release returned
uint64_t MarkLiveTotal();                                      // marker_x64.cc: live bytes at the last term
uint64_t PhaseGenLoad();                                       // phase_x64.cc
void PhaseFlipsDone(uint64_t n);                               // phase_x64.cc: the report's flips

#ifndef KRAKEN_GC_PACE_S
#define KRAKEN_GC_PACE_S 32  // s in 1/16ths: 2
#endif
#ifndef KRAKEN_GC_PACE_DELTA_US
#define KRAKEN_GC_PACE_DELTA_US 1000
#endif
#ifndef KRAKEN_GC_PACE_QMIN_DIV
#define KRAKEN_GC_PACE_QMIN_DIV 64
#endif
#ifndef KRAKEN_GC_PACE_HALF_LIFE
#define KRAKEN_GC_PACE_HALF_LIFE 8
#endif
#ifndef KRAKEN_GC_PACE_X
#define KRAKEN_GC_PACE_X 3
#endif
#ifndef KRAKEN_GC_PACE_CEIL
#define KRAKEN_GC_PACE_CEIL 0
#endif

uint64_t gBudgetCredited;

namespace {

constexpr uint64_t kDrvBudget = uint64_t{KRAKEN_HEAP_MB} << 20;  // M
constexpr uint64_t kDrvFloor = 4096;                              // the budget's least allowance
constexpr uint64_t kDrvHeldListMax = 2;  // with no waiter: a list made at g arms at g + 2's snapshot
constexpr uint64_t kPaceS16 = KRAKEN_GC_PACE_S, kPaceDeltaUs = KRAKEN_GC_PACE_DELTA_US;
constexpr uint64_t kPaceQmin = kDrvBudget / KRAKEN_GC_PACE_QMIN_DIV, kPaceHalfLife = KRAKEN_GC_PACE_HALF_LIFE;
constexpr uint64_t kPaceX = KRAKEN_GC_PACE_X, kPaceCeil = KRAKEN_GC_PACE_CEIL;
constexpr uint64_t kWarnRun = 8;  // terms in a row with the floor binding before the warning
static_assert(kPaceX >= 2 && kPaceX <= 16 && kPaceS16 >= 1 && kPaceS16 <= 256, "build.sh's ranges");
#if defined(KRAKEN_GC_DRIVER_TEST) && KRAKEN_GC_DRIVER_TEST == 1  // GC_DRIVER_TEST=end_masked (a test build)
constexpr bool kEndMaskedTest = true;
#else
constexpr bool kEndMaskedTest = false;
#endif

// The thresholds HeapBudgetTake reads (read-mostly: one store per term or cycle).
uint64_t gDrvRaiseSum = (kDrvBudget + kPaceX - 1) / kPaceX;  // the cold start before any term: C >= M / X
uint64_t gDrvRaiseGross = 0;                                  // no spacing before the first cycle
// The request and the counts.
uint64_t gDrvReq;  // 1: a cycle is requested (a raise's edge stores it, the driver takes it)
uint64_t gDrvRaises[kGcRaiseKinds], gDrvCoalesced, gDrvWakesRemote;
uint64_t gDrvStarted, gDrvTaken, gDrvHeld;
uint64_t gDrvTcbWord;  // the driver's TCB, published by its own exchange
// The end.
uint64_t gDrvStop, gDrvAck, gDrvEndTcb, gDrvEndMasked, gDrvDropped;
// The estimates, the driver's alone; the report reads them (plain loads).
uint64_t gDrvRate, gDrvRelease, gDrvLive, gDrvRoomMin = kDrvBudget, gDrvWarned;

uint64_t MulSat(uint64_t a, uint64_t b) { return b != 0 && a > ~uint64_t{0} / b ? ~uint64_t{0} : a * b; }
uint64_t RoomTo(uint64_t t) { return t >= kDrvBudget - kDrvFloor ? 0 : kDrvBudget - (t < kDrvFloor ? kDrvFloor : t); }
uint64_t Gross() { return HeapBudgetSum() + OrdLoad64(&gBudgetCredited); }

struct Est {
  uint64_t t_prev, g_prev, peak, since, trel, last_rel_gen, streak;
  bool have_rate, have_trel, have_live;
  uint64_t t_req[8];  // a taken cycle's request time, by its generation (mod 8); 0 for a held cycle
};

// After a term (PhaseFlip returned): the estimates, then the net threshold, stored in one masked section.
void Term(Est& e) {
  const uint64_t tpms = gTicksPerSecond / 1000 != 0 ? gTicksPerSecond / 1000 : 1;
  const uint64_t t = rdtsc(), g = Gross(), c = HeapBudgetSum();
  const uint64_t dq = (t - e.t_prev) * 1024 / tpms;  // the period in 1/1024 ms
  const uint64_t dg = g > e.g_prev ? g - e.g_prev : 0;
  const uint64_t trailing = MulSat(dg, 1024) / (dq != 0 ? dq : 1);  // bytes per ms
  if (trailing >= e.peak) {
    e.peak = trailing;
    e.since = 0;
  } else if (++e.since >= kPaceHalfLife) {
    e.peak /= 2;
    e.since = 0;
  }
  e.t_prev = t;
  e.g_prev = g;
  e.have_rate = true;
  const uint64_t rate = trailing > e.peak ? trailing : e.peak;
  const uint64_t rg = ReclaimReleasedGen(), ra = ReclaimReleasedAt();
  if (rg != 0 && rg != e.last_rel_gen) {
    e.last_rel_gen = rg;
    const uint64_t tr = e.t_req[rg & 7];
    if (tr != 0 && ra > tr) {
      e.trel = ra - tr;
      e.have_trel = true;
    }
  }
  const uint64_t live = MarkLiveTotal();
  e.have_live = true;
  uint64_t raise;
  if (e.have_rate && e.have_trel) {
    const uint64_t tq = MulSat(e.trel, 1024) / tpms;  // T_rel in 1/1024 ms
    uint64_t theta = MulSat(MulSat(rate, tq), kPaceS16) / (16 * 1024) + MulSat(rate, kPaceDeltaUs) / 1000;
    if (theta > kDrvBudget) theta = kDrvBudget;
    raise = RoomTo(theta);
  } else {
    raise = RoomTo(MulSat(kPaceX - 1, live));
  }
  if (kPaceCeil != 0 && MulSat(kPaceCeil, live) < raise) raise = MulSat(kPaceCeil, live);
  e.streak = c >= raise ? e.streak + 1 : 0;  // the net threshold already met: the floor spaces the cycles
  const uint64_t room = kDrvBudget > c ? kDrvBudget - c : 0;
  const uint64_t fl = IrqSaveCli();
  OrdStore64(&gDrvRate, rate);
  OrdStore64(&gDrvRelease, e.have_trel ? e.trel / tpms : 0);
  OrdStore64(&gDrvLive, live);
  if (room < gDrvRoomMin) OrdStore64(&gDrvRoomMin, room);
  if (e.streak >= kWarnRun) OrdStore64(&gDrvWarned, 1);
  OrdStore64(&gDrvRaiseSum, raise);
  IrqRestore(fl);
}

// Parks through park's slot entry, as a unit's call does. A block resumes at the routine's return from
// the TCB's register block (ThreadResumeAtCall), and only a slot entry stores rsp and the callee-saved
// registers there (KRAKEN_KABI_ENTRY_CALL); a direct call to SccRtPark would resume on stale ones.
void DriverPark() {
  reinterpret_cast<KRAKEN_SCC_ABI void (*)()>(const_cast<void*>(gKabi.routine[kSccRtPark]))();
}

// The acknowledgement: after a cycle (and its release) returned, or idle. The waiters still listed are
// dropped (counted); then the end's thread, if it is waiting, is woken. The driver parks for good.
[[noreturn]] void Ack() {
  const uint64_t fl = IrqSaveCli();
  OrdStore64(&gDrvDropped, WaitListedNow());
  OrdStore64(&gDrvAck, 1);
  IrqRestore(fl);
  SccTcb* const end = reinterpret_cast<SccTcb*>(OrdLoad64(&gDrvEndTcb));  // 0 at a masked end: no wake
  if (end != nullptr) ThreadUnparkTcb(end);
  for (;;) DriverPark();
}

[[noreturn]] KRAKEN_SCC_ABI void GcDriverMain(uint64_t) {
  SccTcb* const self = gCpus[ThisCpuIndex()].current;
  Xchg64(&gDrvTcbWord, reinterpret_cast<uint64_t>(self));
#if defined(KRAKEN_GC_DRIVER_NEG) && KRAKEN_GC_DRIVER_NEG == 2  // GC_DRIVER_NEG=refuse: a refusal on the driver
  WaitRefused(false, false, 0, 0, 0);
#endif
  Est e{};
  e.t_prev = rdtsc();
  e.g_prev = Gross();
  uint64_t held_left = 0;
  for (;;) {
    if (OrdLoad64(&gDrvStop) != 0) Ack();
    bool taken = false, cycle = false;
    const uint64_t fl = IrqSaveCli();
    if (Xchg64(&gDrvReq, 0) != 0) {
      OrdStore64(&gDrvStarted, gDrvStarted + 1);
      OrdStore64(&gDrvTaken, gDrvTaken + 1);
      taken = cycle = true;
      held_left = kDrvHeldListMax;
    } else if (WaitListedNow() != 0 || (held_left != 0 && ReclaimUnarmedLists() != 0)) {
      OrdStore64(&gDrvStarted, gDrvStarted + 1);
      OrdStore64(&gDrvHeld, gDrvHeld + 1);
      cycle = true;
      if (held_left != 0) --held_left;
    }
#if KRAKEN_DOM_WAIT && !(defined(KRAKEN_DOM_WAIT_NEG) && KRAKEN_DOM_WAIT_NEG == 11)
    // A domain's waiter: only a publication ends its wait (DOM_WAIT_NEG=run_term_off: not run).
    else if (DomWaitersNow() != 0) {
      OrdStore64(&gDrvStarted, gDrvStarted + 1);
      OrdStore64(&gDrvHeld, gDrvHeld + 1);
      cycle = true;
      DomWaitHeldCycle();
    }
#endif
    IrqRestore(fl);
    if (!cycle) {
      held_left = 0;
      DriverPark();  // a raise's edge or the stop wakes it; then the request is taken again
      continue;
    }
    const uint64_t gen = PhaseGenLoad() + 1;  // the cycle's generation: the driver is the only flipper
    e.t_req[gen & 7] = taken ? rdtsc() : 0;
    OrdStore64(&gDrvRaiseGross, Gross() + kPaceQmin);
    PhaseFlip();
    PhaseFlipsDone(OrdLoad64(&gDrvStarted));
    Term(e);
    WaitWakeSettled();  // the mark end's own call woke them already; cheap
  }
}

}  // namespace

void GcRaise(GcRaiseKind kind) {
  const uint64_t fl = IrqSaveCli();
  Xadd64(&gDrvRaises[kind], 1);
  if (Xchg64(&gDrvReq, 1) != 0) {
    Xadd64(&gDrvCoalesced, 1);
  } else if (SccTcb* const d = reinterpret_cast<SccTcb*>(OrdLoad64(&gDrvTcbWord))) {
    if (OrdLoad32(&d->cpu_home) != ThisCpuIndex()) Xadd64(&gDrvWakesRemote, 1);
    ThreadUnparkTcb(d);
  }
  IrqRestore(fl);
}

void GcPaceCheck(uint64_t sum_after) {
  if (sum_after >= OrdLoad64(&gDrvRaiseSum) && sum_after + OrdLoad64(&gBudgetCredited) >= OrdLoad64(&gDrvRaiseGross)) {
    GcRaise(kGcRaisePace);
  }
}

void GcDriverStart() { KernelSpawnDetached(reinterpret_cast<const void*>(&GcDriverMain), 0); }

void GcDriverEnd(uint64_t status) {
  const bool on = !kEndMaskedTest && (readrflags() & kRflagsIf) != 0;  // read once: the path is the flag's
  if (!on) {
    if (OrdLoad64(&gDrvStop) == 0) {
      OrdStore64(&gDrvEndMasked, 1);
      Xchg64(&gDrvStop, 1);
    }
    return;
  }
  if (OrdLoad64(&gDrvAck) != 0) return;  // re-entered after the acknowledgement: the end goes on
  SccTcb* const self = gCpus[ThisCpuIndex()].current;
  if (OrdLoad64(&gDrvStop) == 0) {
    OrdStore64(&gDrvEndTcb, reinterpret_cast<uint64_t>(self));  // before the stop: the driver reads it after
    Xchg64(&gDrvStop, 1);
    if (SccTcb* const d = reinterpret_cast<SccTcb*>(OrdLoad64(&gDrvTcbWord))) ThreadUnparkTcb(d);
  }
  GcEndBlock(self, status);
}

void GcDriverLine() {
  const uint64_t masked = OrdLoad64(&gDrvEndMasked), acked = OrdLoad64(&gDrvAck);
  DisplayString(masked != 0 ? "driver: no ack (end masked)\n" : acked != 0 ? "driver: ack\n" : "driver: no ack (abort path)\n");
  const uint64_t v[] = {OrdLoad64(&gDrvRaises[kGcRaisePace]), OrdLoad64(&gDrvRaises[kGcRaiseHeap]),
                        OrdLoad64(&gDrvRaises[kGcRaiseDomain]), OrdLoad64(&gDrvRaises[kGcRaiseFrame]),
                        OrdLoad64(&gDrvCoalesced), OrdLoad64(&gDrvReq), OrdLoad64(&gDrvTaken), OrdLoad64(&gDrvHeld),
                        OrdLoad64(&gDrvStarted), OrdLoad64(&gDrvWakesRemote), OrdLoad64(&gDrvRate),
                        OrdLoad64(&gDrvRelease), OrdLoad64(&gDrvLive), OrdLoad64(&gDrvRoomMin), OrdLoad64(&gDrvDropped)};
  const char* const name[] = {"driver: raises pace ", ", heap ", ", domain ", ", frame ", "; coalesced ", ", pending ",
                              ", taken ", ", held ", ", cycles ", ", wakes remote ", "; rate ", " B/ms, release ",
                              " ms, live ", ", room min ", ", waiters dropped "};
  static_assert(sizeof(v) / sizeof(v[0]) == sizeof(name) / sizeof(name[0]), "a name per value");
  for (uint32_t i = 0; i < sizeof(v) / sizeof(v[0]); ++i) {
    DisplayString(name[i]);
    DisplayUint64(v[i]);
  }
  DisplayString("\n");
  if (OrdLoad64(&gDrvWarned) != 0) DisplayString("driver: warning: live near the budget (cycles spaced by the floor)\n");
}

uint64_t GcDriverCycles() { return OrdLoad64(&gDrvStarted); }
const SccTcb* GcDriverTcb() { return reinterpret_cast<const SccTcb*>(OrdLoad64(&gDrvTcbWord)); }
bool GcDriverAcked() { return OrdLoad64(&gDrvAck) != 0; }

#endif  // KRAKEN_GC_RECLAIM
