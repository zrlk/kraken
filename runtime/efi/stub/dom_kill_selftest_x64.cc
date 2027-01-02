/*
 * Kraken EFI stub, x86-64: the DOMAINS K5 self-test (build.sh DOMAINS=1
 * DOM_SELFTEST=3; qemu_smoke.py --dom-test 3), in place of the raw unit's
 * main thread, after the boot self-test (K1-K3) has run. Kill (
 * domain_x64.h "K5"), checked on threads that are spinning (preempted mid-
 * instruction), parked inside scc_rt_park (in a routine), yielding at a
 * routine's return, spawning, and in a nested domain, beside a survivor in
 * a sibling domain; then the spawn guard (alloc_tcb and thread_init in a
 * dying domain), a self-kill and a killer inside the subtree, and two CPUs
 * killing D and its descendant C at once (k1; needs an AP:
 * qemu --smp 2 or more). One line per check, "domains: K5: <check>: ok" or
 * ": FAILED", then "domains: K5 self-test ok" or "... FAILED (n)", and the
 * exit status (the failures). K5_NEG=no_reap_pick (KRAKEN_K5_NEG=1) must
 * end in the dispatch assert's PANIC; K5_NEG=no_recheck (2) must FAIL the
 * after-DEAD check, with victim dispatches counted. K5_HANDOFF=on
 * (KRAKEN_K5_HANDOFF=1): step 3 hands the parked victim to its home by
 * DomHandOffVictim in place of the unparks, and one more check reads the
 * hand-off and the reap at the wake site; no_handoff (2) must FAIL it and
 * the LK check; reap_off_home (3) must end in Reap's PANIC (a reap off the
 * thread's home). K7B=on (KRAKEN_K7B=1, build.sh; dom_k7b_x64.h): step 3 runs
 * one K7B cycle instead, which finds the victims by the TCB walk and hands
 * them off, and five more checks follow (the walk, live roots, the slot
 * count, nested cycles refused, and after the deferred free a reaped
 * thread's TCB charge word); its negative controls (K7B=skip_t2 ...
 * nested) each FAIL their check, handoff_live ends in the hand-off's PANIC.
 */
#include "dom_kill_selftest_x64.h"

#include "debug.h"
#include "domain_x64.h"
#if defined(KRAKEN_K7B) && KRAKEN_K7B
#include "dom_alloc_x64.h"  // kDomStackWord
#include "dom_k7b_x64.h"
#include "stack_x64.h"      // ThreadStackOf
#endif
#include "runtime_x64.h"
#include "thread_x64.h"
#include "windows_x64.h"  // kColourMask, kSlotStride
#include "x64.h"

extern uint64_t gTicksPerSecond;            // stub_x64.cc
extern volatile uint64_t gAwakeCpus;        // stub_x64.cc
extern "C" uint64_t gSlotWindowBounds[2];   // runtime_x64.cc

namespace {
constexpr unsigned kHeaderNShift = 8;
constexpr uint64_t kHeader = 3 | (kSccTcbFieldBytes / 8 + 1) << kHeaderNShift;
using ParkFn = KRAKEN_SCC_ABI void (*)();
using UnparkFn = KRAKEN_SCC_ABI void (*)(uint64_t);
using ReserveFn = KRAKEN_SCC_ABI uint64_t (*)();
using AllocTcbFn = KRAKEN_SCC_ABI uint64_t (*)(uint64_t, uint64_t);
using InitFn = KRAKEN_SCC_ABI uint64_t (*)(uint64_t);
using SpawnFn = KRAKEN_SCC_ABI int64_t (*)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
using ExitThreadFn = KRAKEN_SCC_ABI void (*)();
using ExitFn = KRAKEN_SCC_ABI void (*)(uint64_t);
const void* Routine(uint64_t n) { return gKabi.routine[n]; }
ParkFn Park() { return reinterpret_cast<ParkFn>(const_cast<void*>(Routine(kSccRtPark))); }
UnparkFn Unpark() { return reinterpret_cast<UnparkFn>(const_cast<void*>(Routine(kSccRtUnpark))); }
AllocTcbFn AllocTcb() { return reinterpret_cast<AllocTcbFn>(const_cast<void*>(Routine(kSccRtAllocTcb))); }
InitFn Init() { return reinterpret_cast<InitFn>(const_cast<void*>(Routine(kSccRtThreadInit))); }

uint32_t gFailed = 0;
void Check(const char* what, bool ok) {
  DisplayString("domains: K5: ");
  DisplayString(what);
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
  if (!ok) ++gFailed;
}
void Info(const char* what, uint64_t a, uint64_t b) {
  DisplayString("domains: K5 info: ");
  DisplayString(what);
  DisplayString(" ");
  DisplayUint64(a);
  DisplayString(" ");
  DisplayUint64(b);
  DisplayString("\n");
}
uint64_t Ms(uint64_t ms) { return gTicksPerSecond / 1000 * ms; }
void BusyMs(uint64_t ms) {  // main spins; preemption runs the others
  uint64_t end = rdtsc() + Ms(ms);
  while (rdtsc() < end) __asm__ volatile("pause");
}
SccTcb* Self() {
  SccTcb* t;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(t));
  return t;
}
uint64_t Load(const uint64_t* p) { return OrdLoad64(p); }
void Bump(uint64_t* p) { OrdStore64(p, OrdLoad64(p) + 1); }

// Threads and their progress counters.
constexpr uint32_t kN = 16;
uint64_t gProg[kN];
SccTcb* gTcb[kN];
uint64_t gStop = 0;
DomRecord* gRoot = nullptr;
constexpr uint32_t kChildren = 24;
SccTcb* gChild[kChildren];
uint64_t gChildN = 0, gChildProg = 0;

// Slots below the mark that are published TCBs (a nonzero state): a slot a CPU's cache holds reads 0.
uint64_t PublishedSlots() {
  const uint64_t hi = OrdLoad64(&gSlotWindowBounds[1]);
  uint64_t n = 0;
  for (uint64_t s = gSlotWindowBounds[0]; s < hi; s += kSlotStride) {
    n += OrdLoad64(reinterpret_cast<const uint64_t*>(&reinterpret_cast<const SccTcb*>(s + kTcbPrefix)->state)) != 0;
  }
  return n;
}
#if defined(KRAKEN_K7B) && KRAKEN_K7B
DomK7bResult gK7b, gK7bNested, gK7b2, gK7b3;
bool gK7bNestRan = true, gK7bBeginRan = true;
uint64_t WalkSlots() { return (OrdLoad64(&gSlotWindowBounds[1]) - gSlotWindowBounds[0]) / kSlotStride; }
// Inside the cycle (its owner word held): a second cycle and a second DomGcBegin must be refused.
void K7bNest() {
  static bool once = false;
  if (once) return;
  once = true;
  gK7bNestRan = DomGcThreadsCycle(&gK7bNested);
  static uint64_t b[1], m[1];
  static DomGcHeap h = {0, 0, b, m, nullptr};
  gK7bBeginRan = DomGcTryBegin(&h, false);
  if (gK7bBeginRan) (void)DomGcEnd();
}
// K7B=reaped, handoff_killed: between the cycle's end and the hand-off, the parker is woken, so
// its home reaps it at the wake site before the walk hands it off.
[[maybe_unused]] void K7bReapFirst() {
  Unpark()(reinterpret_cast<uint64_t>(gTcb[1]));
  BusyMs(100);
}
bool Listed(const DomK7bResult& r, const DomRecord* d) {
  for (uint64_t i = 0; i < r.n; ++i)
    if (r.list[i] == d) return true;
  return false;
}
#endif

// Starts f(arg) as a thread whose HOME is d (spawn makes the new thread's
// HOME the spawner's, K3, so the spawner wears d's for the spawn: a stand-in
// for K10's spawn h_D). Returns its TCB (nullptr on failure).
SccTcb* SpawnIn(DomRecord* d, KRAKEN_SCC_ABI void (*f)(uint64_t), uint64_t arg) {
  SccTcb* me = Self();
  uint64_t old = OrdLoad64(&me->home);
  if (d != nullptr) OrdStore64(&me->home, DomNameOf(d));
  reinterpret_cast<ReserveFn>(const_cast<void*>(Routine(kSccRtThreadReserve)))();
  uint64_t tcb = AllocTcb()(kHeader, 1);
  uint64_t top = Init()(tcb);
  int64_t r = reinterpret_cast<SpawnFn>(const_cast<void*>(Routine(kSccRtSpawn)))(
      tcb, top, reinterpret_cast<uint64_t>(f), arg, 0, 0);
  OrdStore64(&me->home, old);
  return r > 0 ? reinterpret_cast<SccTcb*>(tcb & ~kColourMask) : nullptr;
}

[[noreturn]] void ExitSelf() {
  OrdStore64(&Self()->exited, 1);
  reinterpret_cast<ExitThreadFn>(const_cast<void*>(Routine(kSccRtExitThread)))();
  for (;;) {
  }
}

// Spins with no routine call (preempted mid-instruction); a survivor stops at gStop.
[[noreturn]] KRAKEN_SCC_ABI void Spin(uint64_t i) {
  for (;;) {
    Bump(&gProg[i]);
    if (i == 5 && Load(&gStop) != 0) ExitSelf();
  }
}
// Parks inside scc_rt_park (blocked in a routine); counts each wake.
[[noreturn]] KRAKEN_SCC_ABI void Parker(uint64_t i) {
  for (;;) {
    Park()();
    Bump(&gProg[i]);
  }
}
// Unparks itself and parks: two routine calls, whose returns yield.
[[noreturn]] KRAKEN_SCC_ABI void Yielder(uint64_t i) {
  uint64_t me = reinterpret_cast<uint64_t>(Self());
  for (;;) {
    Unpark()(me);
    Park()();
    Bump(&gProg[i]);
  }
}
[[noreturn]] KRAKEN_SCC_ABI void Child(uint64_t) {
  for (;;) Xadd64(&gChildProg, 1);
}
// Spawns children (HOME = its own, K3) until kChildren, then spins.
[[noreturn]] KRAKEN_SCC_ABI void Spawner(uint64_t i) {
  for (;;) {
    uint64_t n = Load(&gChildN);
    if (n < kChildren) {
      SccTcb* c = SpawnIn(nullptr, &Child, 0);
      gChild[n] = c;
      OrdStore64(&gChildN, n + 1);
    }
    Bump(&gProg[i]);
  }
}

// The spawn guard's threads: the thread stamps its own domain DYING (step 1
// as a killer on another CPU would, while this thread still runs: the SMP
// race the guard is for), then calls alloc_tcb (6) or thread_init (7).
DomRecord* gGuardDom[2];
uint64_t gGuardTcb = 0;
// The guard and kill threads start only once main has spawned them all and
// wears its own HOME again (SpawnIn wears the target's for the spawn, and
// the spawn's return may yield to the new thread).
uint64_t gGo = 0;
void WaitGo() {
  while (Load(&gGo) == 0) __asm__ volatile("pause");
}
[[noreturn]] KRAKEN_SCC_ABI void GuardAlloc(uint64_t i) {
  WaitGo();
  Bump(&gProg[i]);
  DomTestStep1(gGuardDom[0]);
  AllocTcb()(kHeader, 1);  // parks as killed
  Bump(&gProg[i]);         // never
  for (;;) {
  }
}
[[noreturn]] KRAKEN_SCC_ABI void GuardInit(uint64_t i) {
  WaitGo();
  gGuardTcb = AllocTcb()(kHeader, 1);  // while ALIVE
  Bump(&gProg[i]);
  DomTestStep1(gGuardDom[1]);
  Init()(gGuardTcb);  // parks as killed
  Bump(&gProg[i]);    // never
  for (;;) {
  }
}
// Self-kill (8) and a killer inside the subtree it kills (9).
DomRecord* gKillDom[2];
DomResult gKillRes[2] = {kDomRefused, kDomRefused};
[[noreturn]] KRAKEN_SCC_ABI void SelfKiller(uint64_t i) {
  WaitGo();
  Bump(&gProg[i]);
  gKillRes[i - 8] = kDomNoSpace;  // overwritten only if DomKill returned
  DomResult r = DomKill(gKillDom[i - 8], gKillDom[i - 8], Self());
  gKillRes[i - 8] = r;  // never
  Bump(&gProg[i]);
  for (;;) {
  }
}

// k1: the AP's kills, round by round.
uint64_t gApRound = 0, gApDone = 0, gApReady = 0;
DomRecord* gApTarget = nullptr;
uint64_t gHookCalls = 0, gHookBad = 0;
void PreStep3(DomRecord* d) {
  Xadd64(&gHookCalls, 1);
  if (DomTestCountState(d, kDomAlive) != 0) Xadd64(&gHookBad, 1);
}

// A chain of depth levels under p (each level the creator of the next),
// with fan extra children at every 8th level; returns the chain's records
// in out[0..depth).
bool Chain(DomRecord* p, uint32_t depth, uint32_t fan, DomRecord** out) {
  for (uint32_t l = 0; l < depth; ++l) {
    DomRecord* c = nullptr;
    uint64_t budget = uint64_t{depth - l} * 3 * kDomPageBytes;
    if (DomNew(p, true, budget, &c) != kDomOk) return false;
    out[l] = c;
    if (l % 8 == 0)
      for (uint32_t k = 0; k < fan; ++k) {
        DomRecord* x = nullptr;
        if (DomNew(c, false, 0, &x) != kDomOk) return false;
      }
    p = c;
  }
  return true;
}
}  // namespace

void DomKillSelfTestAp() {
  Xadd64(&gApReady, 1);
  uint64_t done = 0;
  for (;;) {
    uint64_t r = OrdLoad64(&gApRound);
    if (r == ~uint64_t{0}) { KRAKEN_KICK_AP() return; }
    if (r == done) {
      __asm__ volatile("pause");
      continue;
    }
    // Only the first AP to see a round takes it.
    if (Cas64(&gApDone, done, ~uint64_t{0} - 1) !=
        done) {
      done = r;
      continue;
    }
    KRAKEN_K6_AP_JOB(DomKill(gApTarget, gApTarget, nullptr));
    OrdStore64(&gApDone, r);
    done = r;
  }
}

KRAKEN_SCC_ABI void DomKillSelfTestMain(SccTcb* me, const SccStartBlock*) {
  gRoot = DomRoot(); KRAKEN_GLIVE_ROW_RUN(me)
  DisplayString("domains: K5 kill test, CPUs ");
  DisplayUint64(gAwakeCpus);
  DisplayString(", root budget ");
  DisplayUint64(gRoot->budget);
  DisplayString(", reserved ");
  DisplayUint64(gRoot->reserved);
  DisplayString("\n");
  DomRecord *t = nullptr, *v = nullptr, *vc = nullptr, *s = nullptr;
  bool mk = DomNew(gRoot, true, uint64_t{64} << 20, &t) == kDomOk && DomNew(t, true, 8 << 20, &v) == kDomOk &&
            DomNew(v, true, 1 << 20, &vc) == kDomOk && DomNew(t, true, 1 << 20, &s) == kDomOk;
  // 1. Victims in V (and VC), a survivor in S.
  if (mk) {
    gTcb[0] = SpawnIn(v, &Spin, 0);
    gTcb[1] = SpawnIn(v, &Parker, 1);
    gTcb[2] = SpawnIn(v, &Yielder, 2);
    gTcb[3] = SpawnIn(v, &Spawner, 3);
    gTcb[4] = SpawnIn(vc, &Spin, 4);
    gTcb[5] = SpawnIn(s, &Spin, 5);
  }
  bool all = mk;
  for (uint32_t i = 0; i < 6; ++i) all = all && gTcb[i] != nullptr;
  uint64_t end = rdtsc() + Ms(3000);
  while (all && rdtsc() < end) {
    if (Load(&gProg[1]) < 3) Unpark()(reinterpret_cast<uint64_t>(gTcb[1]));
    BusyMs(5);
    if (Load(&gProg[0]) && Load(&gProg[1]) >= 3 && Load(&gProg[2]) && Load(&gProg[3]) && Load(&gProg[4]) &&
        Load(&gProg[5]) && Load(&gChildN) == kChildren && Load(&gChildProg))
      break;
  }
  BusyMs(20);  // the parker blocks again (no permit)
  Check("setup: threads spinning, parked, yielding, spawning (24 children), nested (VC) and a survivor (S) all ran",
        all && Load(&gProg[0]) && Load(&gProg[1]) >= 3 && Load(&gProg[2]) && Load(&gProg[3]) && Load(&gProg[4]) &&
            Load(&gProg[5]) && Load(&gChildN) == kChildren && Load(&gChildProg));
  Info("saved/state at kill: spinner", all ? gTcb[0]->saved : 0, all ? gTcb[0]->state : 0);
  Info("saved/state at kill: parker", all ? gTcb[1]->saved : 0, all ? gTcb[1]->state : 0);
  Info("saved/state at kill: yielder", all ? gTcb[2]->saved : 0, all ? gTcb[2]->state : 0);
  Check("at the kill: the spinner preempted mid-instruction, the parker blocked inside scc_rt_park (k4)",
        all && gTcb[0]->saved == kSavedPreempted && gTcb[1]->state == kThreadBlocked &&
            gTcb[1]->saved == kSavedAtCall);
  // 2. Kill V (auth: V, as a holder of h_V).
  DomResult kr = all ? DomKill(v, v, me) : kDomRefused;
  uint64_t c0[6], cc0 = Load(&gChildProg);
  for (uint32_t i = 0; i < 6; ++i) c0[i] = Load(&gProg[i]);
  uint64_t vh = OrdLoad64(&v->hdr), vch = OrdLoad64(&vc->hdr);
  Check("kill V: kDomOk; V and VC DEAD with death epochs; T and S ALIVE; the root refused",
        kr == kDomOk && (vh & 0xFF) == kDomDead && (vch & 0xFF) == kDomDead && (v->epochs & 0xFFFFFFFFu) != 0 &&
            (vc->epochs & 0xFFFFFFFFu) != 0 && (t->hdr & 0xFF) == kDomAlive && (s->hdr & 0xFF) == kDomAlive &&
            DomKill(gRoot, gRoot, me) == kDomRefused);
#if defined(KRAKEN_K5_HANDOFF) && KRAKEN_K5_HANDOFF
  // 3. After DEAD: hand the parker to its home (DomHandOffVictim), give the CPU away 300 ms.
  uint64_t ho0[2];
  DomK5HandOffCounts(ho0);
  if (all) {
    DomHandOffVictim(gTcb[1]);
    BusyMs(300);
  }
#elif defined(KRAKEN_K7B) && KRAKEN_K7B
  // 3. After DEAD (K7B): one K7B cycle finds the victims by the TCB walk (none named by hand)
  //    and hands them to their homes; then give the CPU away 300 ms.
  uint64_t ho0[2];
  DomK5HandOffCounts(ho0);
  const uint64_t wb0 = WalkSlots();
  gDomK7bInCycleHook = &K7bNest;
#if KRAKEN_K7B == 2 || KRAKEN_K7B == 9
  gDomK7bPreHandOffHook = &K7bReapFirst;
#endif
  const bool k7b_ran = all && DomGcThreadsCycle(&gK7b);
  gDomK7bInCycleHook = nullptr;
  gDomK7bPreHandOffHook = nullptr;
  const uint64_t wb1 = WalkSlots();
  if (all) BusyMs(300);
#else
  // 3. After DEAD: unpark the parker, give the CPU away 300 ms.
  for (uint32_t k = 0; all && k < 3; ++k) {
    Unpark()(reinterpret_cast<uint64_t>(gTcb[1]));
    BusyMs(100);
  }
#endif
  uint64_t c1[6], cc1 = Load(&gChildProg);
  for (uint32_t i = 0; i < 6; ++i) c1[i] = Load(&gProg[i]);
  Info("progress after DEAD: survivor", c0[5], c1[5]);
  Info("progress after DEAD: spinner, children", c1[0] - c0[0], cc1 - cc0);
  Check("after DEAD no victim runs (spinning, parked then unparked, yielding, spawning, children, nested); "
        "the survivor runs on",
        c1[0] == c0[0] && c1[1] == c0[1] && c1[2] == c0[2] && c1[3] == c0[3] && c1[4] == c0[4] && cc1 == cc0 &&
            c1[5] > c0[5]);
  bool states = all;
  for (uint32_t i = 0; all && i < 5; ++i) states = states && gTcb[i]->state == kThreadKilled;
  uint32_t ck = 0, cother = 0;
  for (uint32_t i = 0; all && i < kChildren; ++i) {
    if (gChild[i] == nullptr) continue;
    if (gChild[i]->state == kThreadKilled) {
      ++ck;
    } else if (gChild[i]->state == kThreadRunnable || gChild[i]->state == kThreadRunning ||
               gChild[i]->state == kThreadBlocked) {
      ++cother;
    }
  }
  Info("children killed, still live", ck, cother);
  Check("LK: the five victims and every spawned child KILLED by a dispatch or queue site; the survivor not",
        states && ck == kChildren && cother == 0 && gTcb[5]->state != kThreadKilled);
  uint64_t k[6];
  DomK5ThreadCounts(k);  // reaped, deferred, freed, rounds, victim dispatches, parked killed
  Info("reaped, freed", k[0], k[2]);
  Check("trace: no dispatch of a victim after its kill (victim dispatches 0)", k[4] == 0);
#if defined(KRAKEN_K5_HANDOFF) && KRAKEN_K5_HANDOFF
  uint64_t ho1[2];
  DomK5HandOffCounts(ho1);
  Info("hand-offs, wake reaps", ho1[0] - ho0[0], ho1[1] - ho0[1]);
  Check("k5: the blocked victim handed to its home and reaped (one hand-off, a reap at the wake site)",
        all && ho1[0] - ho0[0] == 1 && ho1[1] - ho0[1] >= 1 && gTcb[1]->state == kThreadKilled);
#endif
#if defined(KRAKEN_K7B) && KRAKEN_K7B
  uint64_t ho2[2];
  DomK5HandOffCounts(ho2);
  Info("k7b: walked, victims", gK7b.walked, gK7b.victims);
  Info("k7b: hand-offs, skipped", gK7b.handoffs, gK7b.skipped);
  Info("k7b: victim-only records, errors", gK7b.n, gK7b.errors);
  Info("k7b: wake reaps, live roots", ho2[1] - ho0[1], gK7b.live_roots);
  Info("k7b: slots before, after", wb0, wb1);
  Info("k7b: overflowed victims, V listed", gK7b.overflow, Listed(gK7b, v) ? 1 : 0);
  // V: the parker's domain, held only by it (VC's thread may be reaped and its stack freed already).
  const bool vl = Listed(gK7b, v);
#if KRAKEN_K7B == 2 || KRAKEN_K7B == 9
  Check("k7b: a victim reaped before its hand-off: skipped (reaped) or handed off without effect (handoff_killed)",
        k7b_ran && vl && gK7b.errors == 0 && gTcb[1]->state == kThreadKilled &&
            (KRAKEN_K7B == 2 ? gK7b.skipped >= 1 : gK7b.skipped == 0 && gK7b.handoffs >= 1));
#else
  Check("k7b: the walk found the stranded victim, handed it to its home, reaped (its domain V listed, a reap at the wake site)",
        k7b_ran && vl && gK7b.errors == 0 && gK7b.handoffs >= 1 && ho2[0] - ho0[0] == gK7b.handoffs &&
            ho2[1] - ho0[1] >= 1 && gTcb[1]->state == kThreadKilled);
#endif
  Check("k7b: live threads are roots, not victims (T and S not listed, the survivor not handed off)",
        k7b_ran && !Listed(gK7b, t) && !Listed(gK7b, s) && gK7b.live_roots >= 2 && gTcb[5]->state != kThreadKilled);
  Check("k7b: walked every slot below the mark (before <= walked <= after; no spawner, so equal)",
        k7b_ran && wb0 <= gK7b.walked && gK7b.walked <= wb1 && wb0 == gK7b.walked);
  Check("k7b: a nested cycle and a nested DomGcBegin refused while a cycle runs", k7b_ran && !gK7bNestRan && !gK7bBeginRan);
#endif
  // 4. Deferred stack free: every reaped stack freed after an ack round.
  end = rdtsc() + Ms(1000);
  while (rdtsc() < end) {
    DomK5ThreadCounts(k);
    if (k[2] == k[1]) break;
    BusyMs(5);
  }
  Check("deferred free (Z1): every reaped thread's stack freed at a later dispatch after an ack round",
        k[0] == 5 + kChildren && k[1] == k[0] && k[2] == k[1] && k[3] >= 1);
#if defined(KRAKEN_K7B) && KRAKEN_K7B
  // The reaped parker's stack is freed (above), so no tier-1 word names V any more. Its TCB's
  // tier-2 charge word is made to name V: a cycle reaches V only through it (V listed); with
  // the word back at 0, the next cycle does not reach V.
  SccTcb* pk = gTcb[1];
  bool w2 = all && pk->state == kThreadKilled && ThreadStackOf(pk)->reserve_lo == 0 &&
            OrdLoad64(&pk->kernel_spare2[kDomStackWord]) == 0;
  if (w2) {
    OrdStore64(&pk->kernel_spare2[kDomStackWord], DomNameOf(v));
    w2 = DomGcThreadsCycle(&gK7b2);
    OrdStore64(&pk->kernel_spare2[kDomStackWord], 0);
    w2 = DomGcThreadsCycle(&gK7b3) && w2;
  }
  Info("k7b: word set: TCB charge words, V listed", gK7b2.charge_words, Listed(gK7b2, v) ? 1 : 0);
  Info("k7b: word 0: TCB charge words, V listed", gK7b3.charge_words, Listed(gK7b3, v) ? 1 : 0);
  Check("k7b: a reaped thread's TCB stack-charge word holds its record (listed) until the word is 0 (not reached)",
        w2 && Listed(gK7b2, v) && gK7b2.charge_words >= 1 && gK7b2.handoffs == 0 && !Listed(gK7b3, v) &&
            gK7b2.errors == 0 && gK7b3.errors == 0);
#endif
  OrdStore64(&gStop, 1);
  BusyMs(50);
  // 5. The spawn guard (k3).
  uint64_t mark0 = PublishedSlots();
  bool g = DomNew(t, true, 1 << 20, &gGuardDom[0]) == kDomOk && DomNew(t, true, 1 << 20, &gGuardDom[1]) == kDomOk;
  SccTcb* ga = g ? SpawnIn(gGuardDom[0], &GuardAlloc, 6) : nullptr;
  SccTcb* gi = g ? SpawnIn(gGuardDom[1], &GuardInit, 7) : nullptr;
  OrdStore64(&gGo, 1);
  // The wait ends when both are killed; the ceiling only catches a hang. Under QEMU the TSC keeps host time, so a
  // loaded host stretches the guest's work against it (an idle host takes well under 200 ms).
  const uint64_t g0 = rdtsc();
  end = g0 + Ms(10000);
  while (ga != nullptr && gi != nullptr && rdtsc() < end &&
         (ga->state != kThreadKilled || gi->state != kThreadKilled))
    BusyMs(5);
  Info("k3: ms until both guard threads were killed, ceiling", (rdtsc() - g0) / Ms(1), 10000);
  uint64_t mark2 = PublishedSlots();
  uint64_t kk[6];
  DomK5ThreadCounts(kk);
  auto* gt = reinterpret_cast<SccTcb*>(gGuardTcb & ~kColourMask);
  bool gok = ga != nullptr && gi != nullptr && ga->state == kThreadKilled && gi->state == kThreadKilled &&
             Load(&gProg[6]) == 1 && Load(&gProg[7]) == 1 && gGuardTcb != 0 && gt->state == kThreadAllocated &&
             mark2 - mark0 == 3 && kk[5] == k[5] + 2;
  // Steps 3-4 for the two domains (step 1 is idempotent).
  gok = gok && DomKill(gGuardDom[0], gGuardDom[0], me) == kDomOk && DomKill(gGuardDom[1], gGuardDom[1], me) == kDomOk &&
        (gGuardDom[0]->hdr & 0xFF) == kDomDead && (gGuardDom[1]->hdr & 0xFF) == kDomDead;
  Check("spawn guard (k3): alloc_tcb and thread_init for a dying new-thread domain park the caller as killed; "
        "no slot (alloc) and no stack (init) taken",
        gok);
  // 6. Self-kill, and a killer inside the subtree it kills.
  OrdStore64(&gGo, 0);
  DomRecord* x2c = nullptr;
  bool sk = DomNew(t, true, 1 << 20, &gKillDom[0]) == kDomOk && DomNew(t, true, 1 << 20, &gKillDom[1]) == kDomOk &&
            DomNew(gKillDom[1], true, 64 << 10, &x2c) == kDomOk;
  SccTcb* s1 = sk ? SpawnIn(gKillDom[0], &SelfKiller, 8) : nullptr;
  SccTcb* s2 = sk ? SpawnIn(x2c, &SelfKiller, 9) : nullptr;
  OrdStore64(&gGo, 1);
  end = rdtsc() + Ms(1000);
  while (s1 != nullptr && s2 != nullptr && rdtsc() < end &&
         (s1->state != kThreadKilled || s2->state != kThreadKilled))
    BusyMs(5);
  BusyMs(20);
  Check("self-kill and a killer inside the killed subtree: steps 1-4 done (DEAD), then the caller parks as killed",
        s1 != nullptr && s2 != nullptr && s1->state == kThreadKilled && s2->state == kThreadKilled &&
            Load(&gProg[8]) == 1 && Load(&gProg[9]) == 1 && gKillRes[0] == kDomNoSpace &&
            gKillRes[1] == kDomNoSpace && (gKillDom[0]->hdr & 0xFF) == kDomDead &&
            (gKillDom[1]->hdr & 0xFF) == kDomDead && (x2c->hdr & 0xFF) == kDomDead);
  // 7. k1: D and its descendant C killed at once by this CPU and an AP.
  bool ap = gAwakeCpus >= 2;
  end = rdtsc() + Ms(2000);
  while (ap && Load(&gApReady) == 0 && rdtsc() < end) __asm__ volatile("pause");
  ap = ap && Load(&gApReady) != 0;
  gDomKillPreStep3Hook = &PreStep3;
  constexpr uint32_t kRounds = 16, kDepth = 48, kFan = 6;
  static DomRecord* chain[kDepth];
  bool k1 = ap, alldead = ap;
  uint32_t rounds = 0;
  for (uint32_t r = 1; k1 && r <= kRounds; ++r) {
    DomRecord *p = nullptr, *q = nullptr, *m = nullptr;
    k1 = DomNew(t, true, uint64_t{kDepth} * 3 * kDomPageBytes + (64 << 10), &p) == kDomOk &&
         Chain(p, kDepth, kFan, chain) && DomNew(t, true, 64 << 10, &q) == kDomOk &&
         DomNew(q, true, 0, &m) == kDomOk;
    // A give-link inside P's subtree: M (created by Q) given to a mid-chain record.
    k1 = k1 && DomGive(q, m, chain[kDepth / 2 + 3]) == kDomOk;
    if (!k1) break;
    DomRecord* c = chain[kDepth / 2 - (r % 8)];
    gApTarget = c;
    uint64_t done0 = Load(&gApDone);
    OrdStore64(&gApRound, r);
    for (uint32_t spin = 0; spin < (r % 4) * 50; ++spin) __asm__ volatile("pause");
    DomResult rp = DomKill(p, p, me);
    end = rdtsc() + Ms(2000);
    while (Load(&gApDone) != r && rdtsc() < end) __asm__ volatile("pause");
    k1 = rp == kDomOk && Load(&gApDone) == r && done0 != r;
    alldead = alldead && k1 && DomTestCountState(p, kDomAlive) == 0 && DomTestCountState(p, kDomDying) == 0 &&
              (m->hdr & 0xFF) == kDomDead && (q->hdr & 0xFF) == kDomAlive;
    ++rounds;
  }
  KRAKEN_K6_SMP_TESTS(me, t) OrdStore64(&gApRound, ~uint64_t{0});
  gDomKillPreStep3Hook = nullptr;
  Info("k1 rounds, pre-step-3 hook calls", rounds, Load(&gHookCalls));
  Check("k1: two CPUs kill D and its descendant C at once (16 rounds, chain 48 with fans and a give-link): every "
        "descendant DYING before either step 3; all DEAD after, the given M with them",
        k1 && alldead && rounds == kRounds && Load(&gHookCalls) == 2 * kRounds && Load(&gHookBad) == 0);
  if (!ap) DisplayString("domains: K5 info: no AP (run with --smp 2 or more)\n"); KRAKEN_KICK_TESTS(me, t)
  if (gFailed == 0) {
    DisplayString("domains: K5 self-test ok\n");
  } else {
    DisplayString("domains: K5 self-test FAILED (");
    DisplayUint64(gFailed);
    DisplayString(")\n");
  }
  reinterpret_cast<ExitFn>(const_cast<void*>(Routine(kSccRtExitProcess)))(gFailed);
}

#if defined(KRAKEN_DOMAINS_K6) && KRAKEN_DOMAINS_K6 && defined(KRAKEN_DEVMEM_SELFTEST) && KRAKEN_DEVMEM_SELFTEST
/* ---- K6b c2: the SMP device tests (dom_kill_selftest_x64.h) ----
 * At the file's end, so that no line above moves. Threads run on the BSP
 * only until the SMP step (domain_x64.h), so every test puts the kill (or the
 * observer) on the AP and the thread on the BSP. One line per check,
 * "domains: K6 smp: <check>: ok" or ": FAILED" (counted in gFailed). */
#include "devmem_x64.h"

void (*gK6ApJob)() = nullptr;

namespace {
using LendFn6 = uint64_t(KRAKEN_SCC_ABI*)(uint64_t, uint64_t);
LendFn6 Lend6(uint64_t n) { return reinterpret_cast<LendFn6>(const_cast<void*>(Routine(n))); }

void K6Check(const char* what, bool ok) {
  DisplayString("domains: K6 smp: ");
  DisplayString(what);
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
  if (!ok) ++gFailed;
}
void K6Info(const char* what, uint64_t a, uint64_t b) {
  DisplayString("domains: K6 smp info: ");
  DisplayString(what);
  DisplayString(" ");
  DisplayUint64(a);
  DisplayString(" ");
  DisplayUint64(b);
  DisplayString("\n");
}

uint64_t gK6Dev = 0;
DomRecord *gK6Kill = nullptr, *gK6P = nullptr;
uint64_t gK6Seq = 0, gEvFlag = 0, gEvPark = 0, gEvRet = 0;
uint64_t gPkArm = 0, gPkReady = 0, gPkGo = 0, gPkReturned = 0, gPkTornAtFlag = 0;
uint64_t gProbeApDone = 0, gApDelay = 0;
uint64_t gObsOld = 0, gObsNew = 0, gObsGen = 0, gObsQ = 0, gObsSeenOld = 0, gObsSeenNew = 0, gObsBad = 0,
         gObsStarted = 0, gObsStop = 0;
uint64_t Seq() { return (Xadd64(&gK6Seq, 1) + 1); }
uint64_t NameOf(DomRecord* d) { return DomNameOf(d); }

// Runs job on the AP as the next round; waits for it (ms) when wait != 0.
bool ApRun(void (*job)(), uint64_t wait_ms) {
  uint64_t r = Load(&gApRound) + 1;
  gK6ApJob = job;
  OrdStore64(&gApRound, r);
  if (wait_ms == 0) return true;
  uint64_t end = rdtsc() + Ms(wait_ms);
  while (Load(&gApDone) != r && rdtsc() < end) __asm__ volatile("pause");
  return Load(&gApDone) == r;
}
bool ApWait(uint64_t wait_ms) {
  uint64_t r = Load(&gApRound), end = rdtsc() + Ms(wait_ms);
  while (Load(&gApDone) != r && rdtsc() < end) BusyMs(1);
  return Load(&gApDone) == r;
}

// pk1: the victim (HOME C) holds the BSP with interrupts masked until the
// kill's pre-step-3 hook (TORN done) lets it call ln_try on its device; the
// owner gate's first action parks it ("pk1"). With K6_NEG=no_park the TORN
// unit fault ends the unit instead.
[[noreturn]] KRAKEN_SCC_ABI void PkVictim(uint64_t dev) {
  // First the spawner's arm: until SpawnIn returns the main thread wears C's
  // HOME, and a kill of C then would reap it too (it is preempted here).
  uint64_t arm = rdtsc() + Ms(3000);
  while (Load(&gPkArm) == 0 && rdtsc() < arm) __asm__ volatile("pause");
  __asm__ volatile("cli" ::: "memory");
  OrdStore64(&gPkReady, 1);
  uint64_t end = rdtsc() + Ms(3000);
  while (Load(&gPkGo) == 0 && rdtsc() < end) __asm__ volatile("pause");
  uint64_t r = Lend6(kSccRtLnTry)(dev, 1);
  OrdStore64(&gPkReturned, 1 + r);  // not parked: FAILED below
  __asm__ volatile("sti" ::: "memory");
  ExitSelf();
}
void PkHook(DomRecord* d) {
  if (d != gK6Kill) return;
  OrdStore64(&gPkTornAtFlag, DevMemIsTorn(gK6Dev) ? 1 : 0);
  gEvFlag = Seq();
  OrdStore64(&gPkGo, 1);
}
void PkPark() { gEvPark = Seq(); }
void PkJob() {
  uint64_t end = rdtsc() + Ms(3000);
  while (Load(&gPkReady) == 0 && rdtsc() < end) __asm__ volatile("pause");
  DomKill(gK6Kill, gK6Kill, nullptr);
  gEvRet = Seq();
}

// "P2": the AP kills P (C2's parent).
void KillPJob() { DomKill(gK6P, gK6P, nullptr); }
void KillPDelayedJob() {
  for (uint64_t i = 0; i < Load(&gApDelay); ++i) __asm__ volatile("pause");
  DomKill(gK6P, gK6P, nullptr);
}
// The forced window: from C2's kill's return probe (before its lock), the
// AP kills P to its end.
void ForcedProbe(DomRecord* d) {
  if (d != gK6Kill) return;
  OrdStore64(&gProbeApDone, ApRun(&KillPJob, 2000) ? 1 : 0);
}

// "P3": the publish-last observer on the AP (owner FIRST, then the
// generation and q's state, all acquire: the reverse of the publish order).
void ObserveJob() {
  OrdStore64(&gObsStarted, 1);
  uint64_t end = rdtsc() + Ms(2000);
  while (Load(&gObsStop) == 0 && rdtsc() < end) {
    uint64_t o = DevMemOwner(gK6Dev);
    uint64_t g = DevMemGen(gK6Dev);
    uint64_t st = DevMemLendState(gObsQ);
    if (o == gObsNew) {
      ++gObsSeenNew;
      if (g != ((gObsGen + 1) & 0xFFFF) || st != kLendFree) ++gObsBad;
    } else if (o == gObsOld) {
      ++gObsSeenOld;
    }
  }
}
// After step 1 of the return, a 1 ms pause: with the owner published LAST
// the observer still sees the old owner; with K6_NEG=owner_first it sees
// the new owner beside the old generation and a lent q.
void ObsReturnProbe(int step, uint64_t) {
  if (step != 1) return;
  uint64_t end = rdtsc() + Ms(1);
  while (rdtsc() < end) __asm__ volatile("pause");
}
}  // namespace

void DomK6SmpTests(SccTcb* me, DomRecord* t) {
  uint64_t dev = DevMemK6TestDevice();
  bool ap = Load(&gApReady) != 0;
  if (!ap || dev == 0) {
    K6Check("setup: an AP and a device with a function", false);
    return;
  }
  gK6Dev = dev;
  uint64_t root = NameOf(DomRoot()), tn = NameOf(t);
  void (*saved_hook)(DomRecord*) = gDomKillPreStep3Hook;

  // pk1: park-if-doomed at the TORN gate.
  DomRecord* c = nullptr;
  bool mk = DomNew(t, true, 1 << 20, &c) == kDomOk;
  if (mk) DevMemSetOwner(dev, NameOf(c));
  gK6Kill = c;
  gDomKillPreStep3Hook = &PkHook;
  gDevMemParkProbe = &PkPark;
  ApRun(&PkJob, 0);
  SccTcb* v = mk ? SpawnIn(c, &PkVictim, dev) : nullptr;
  OrdStore64(&gPkArm, 1);  // the main thread's HOME is the root again
  bool done = ApWait(5000);
  gDevMemParkProbe = nullptr;
  gDomKillPreStep3Hook = nullptr;  // k1's PreStep3 counts only k1's kills; restored at the end
  K6Info("pk1 events (flag, park, step 3 returned)", gEvFlag * 0x10000 + gEvPark, gEvRet);
  K6Check("pk1: a victim (HOME C) on the BSP calls ln_try on C's device after the AP's kill tore it down "
          "(TORN, then the flag, then the park, then the kill's step 3 returned): parked as killed at the "
          "owner gate, the device returned to C's nearest ALIVE ancestor",
          mk && v != nullptr && done && Load(&gPkTornAtFlag) == 1 && gEvFlag != 0 && gEvFlag < gEvPark &&
              gEvPark < gEvRet && v->state == kThreadKilled && Load(&gPkReturned) == 0 &&
              (c->hdr & 0xFF) == kDomDead && DevMemOwner(dev) == tn && !DevMemIsTorn(dev));

  // "P2": C2's kill (BSP, HOME root) with P's kill on the AP, forced
  // into C2's teardown-to-return window, then free-running.
  gK6ApJob = nullptr;
  uint32_t forced_ok = 0, free_ok = 0, twice = 0;
  constexpr uint32_t kForced = 8, kFree = 24;
  for (uint32_t r = 0; r < kForced + kFree; ++r) {
    DomRecord *p = nullptr, *c2 = nullptr;
    if (DomNew(t, true, 1 << 20, &p) != kDomOk || DomNew(p, true, 64 << 10, &c2) != kDomOk) break;
    DevMemSetOwner(dev, NameOf(c2));
    uint64_t gen0 = DevMemGen(dev);
    gK6P = p;
    gK6Kill = c2;
    bool forced = r < kForced;
    DomResult rc;
    if (forced) {
      OrdStore64(&gProbeApDone, 0);
      gDevMemKillProbe = &ForcedProbe;
      rc = DomKill(c2, c2, me);
      gDevMemKillProbe = nullptr;
    } else {
      OrdStore64(&gApDelay, (r % 7) * 300);
      ApRun(&KillPDelayedJob, 0);
      for (uint32_t i = 0; i < (r % 5) * 300; ++i) __asm__ volatile("pause");
      rc = DomKill(c2, c2, me);
    }
    bool apdone = forced ? Load(&gProbeApDone) == 1 : ApWait(2000);
    uint64_t dg = (DevMemGen(dev) - gen0) & 0xFFFF;
    bool ok = rc == kDomOk && apdone && (p->hdr & 0xFF) == kDomDead && (c2->hdr & 0xFF) == kDomDead &&
              DevMemOwner(dev) == tn && !DevMemIsTorn(dev) && (forced ? dg == 1 : (dg == 1 || dg == 2));
    if (dg == 2) ++twice;
    if (ok) ++(forced ? forced_ok : free_ok);
  }
  K6Info("P2 rounds ok (forced, free)", forced_ok, free_ok);
  K6Info("P2 free rounds returned twice (published to P, then P's kill tore it down)", twice, 0);
  K6Check("P2 forced: P killed on the AP inside C2's kill, between its teardown and its return: the device "
          "returned once, to the nearest ALIVE ancestor T (M1)",
          forced_ok == kForced);
  K6Check("P2 free: C2's kill (BSP) and P's kill (AP) racing: the device ends OWNED by T, returned once or "
          "(published to P before P's stamp) twice, never TORN, never a dead owner (M1, M2)",
          free_ok == kFree);

  // "P3": the publish-last observer during C2's return (owner T = C2's parent).
  DomRecord* c3 = nullptr;
  bool m3 = DomNew(t, true, 1 << 20, &c3) == kDomOk;
  uint64_t q = 0;
  if (m3) {
    DevMemSetOwner(dev, NameOf(c3));
    OrdStore64(&me->home, NameOf(c3));  // lend as C3
    m3 = Lend6(kSccRtLnTry)(dev, 1) == 1;
    q = m3 ? Lend6(KRAKEN_BY_LEND_MODE(dev, kSccRtLnNew, kSccRtLnNewV))(dev, 1) : 0;
    m3 = q != 0 && Lend6(kSccRtLend)(dev, q) == q && DevMemLendState(q) == kLendLent;
    OrdStore64(&me->home, root);
  }
  gObsOld = m3 ? NameOf(c3) : 0;
  gObsNew = tn;
  gObsGen = DevMemGen(dev);
  gObsQ = q;
  gObsSeenOld = gObsSeenNew = gObsBad = gObsStarted = gObsStop = 0;
  bool obs = m3 && ApRun(&ObserveJob, 0);
  uint64_t end = rdtsc() + Ms(1000);
  while (obs && Load(&gObsStarted) == 0 && rdtsc() < end) __asm__ volatile("pause");
  gDevMemReturnProbe = &ObsReturnProbe;
  DomResult r3 = m3 ? DomKill(c3, c3, me) : kDomRefused;
  gDevMemReturnProbe = nullptr;
  end = rdtsc() + Ms(5);
  while (rdtsc() < end) __asm__ volatile("pause");
  OrdStore64(&gObsStop, 1);
  bool od = obs && ApWait(3000);
  K6Info("P3 observations (old owner, new owner)", gObsSeenOld, gObsSeenNew);
  K6Check("P3: an AP observing owner, then generation and q's state, during C3's kill's return: whenever it "
          "sees the new owner the generation is bumped and q reclaimed (the owner published LAST)",
          m3 && od && r3 == kDomOk && gObsSeenOld > 0 && gObsSeenNew > 0 && gObsBad == 0 &&
              DevMemOwner(dev) == tn);
  K6Info("P3 violations", gObsBad, 0);

  gK6ApJob = nullptr;
  DevMemSetOwner(dev, root);
  gDomKillPreStep3Hook = saved_hook;
}
#endif

/* ---- The remote kill's kick (thread_x64.cc KillKicks) ----
 * At the file's end, so that no line above moves. Each case puts its
 * threads on one AP (a test thread there spawns them, then parks), kills
 * from this CPU and checks that the AP switched away from its victims,
 * reaped them and went idle with every save area back:
 * kr1 a lone victim spinning (the kick's forced preemption, point a);
 * kr2 a lone victim that spends most of its time in a counted section and
 *     then calls a routine (the forced yield at the routine's return,
 *     point b);
 * kr3 16 victims queued on one AP, each as in kr2 (the dead-pick cap: the
 *     switched-from thread left on the queue for the idle loop's picks;
 *     kr3-det leaves it by construction with a one-shot zero cap);
 * kr4 a victim beside a survivor: once the victim is gone the survivor,
 *     alone on its AP, is not preempted again (the point re-tests the
 *     kick before it forces a switch).
 * One line per check, "domains: K5 kick: <check>: ok" or ": FAILED". */
#include "smp_ord_x64.h"  // PreemptHoldEnter, PreemptHoldExit

extern "C" uint32_t gCpuCount;    // stub_x64.cc: the CPUs started
extern Cpu gCpus[kMaxCpus];       // stub_x64.cc
extern uint64_t gSpawnLocalTest;  // thread_x64.cc: spawns stay on their CPU

namespace {
constexpr uint32_t kKickN = 16;
// The cases' round caps, and the kick parent they carve from. A killed
// domain's carve stays in its parent's reserved word (a zombie) until K8
// returns it (domain_x64.h, DomRecordReclaim), so every round's case domain
// is used up for good: the parent is sized for every case at its cap.
constexpr uint32_t kKr2Rounds = 4, kKr3Rounds = 4, kKr4Rounds = 6;  // kr3-det is one more round
constexpr uint64_t kKickCarve = 4 << 20, kKickSurvCarve = 1 << 20;
// Each case domain and survivor is also a record the parent creates, and the
// parent pays one slab page (kDomPageBytes) into its reserved word for every
// kDomSlots records (AllocAdmitted; pages are not returned before K7). The
// parent's brake sum is printed after the cases (no thread is charged to it).
constexpr uint64_t kKickRecords = 1 + kKr2Rounds + kKr3Rounds + 1 + 2 * kKr4Rounds;
constexpr uint64_t kKickPages = (kKickRecords + kDomSlots - 1) / kDomSlots;
constexpr uint64_t kKickParentBytes = (1 + kKr2Rounds + kKr3Rounds + 1 + kKr4Rounds) * kKickCarve +
                                      kKr4Rounds * kKickSurvCarve + kKickPages * kDomPageBytes;
static_assert(kKickRecords == 22 && kKickPages == 2 && kKickParentBytes == (uint64_t{70} << 20) + 2 * 4096,
              "the kick parent: (1 + 4 + 4 + 1 + 6) x 4 MiB + 6 x 1 MiB + 2 slab pages (22 records, 21 a page)");
static_assert(kKr2Rounds == 4 && kKr3Rounds == 4 && kKr4Rounds == 6,
              "the kr2/kr3/kr4 check texts (and qemu_smoke.py's) say at most 4/4/6 rounds");
DomRecord* gKParent = nullptr;  // the cases' parent (DomKickTests), a child of the root
uint64_t gKProg[kKickN + 1], gKStop = 0, gKJobDone = 0;
SccTcb* gKTcb[kKickN + 1];
SccTcb* gKJob = nullptr;
DomRecord *gKDom = nullptr, *gKSurv = nullptr;
uint32_t gKCount = 0;  // the victims the case's test thread spawns
uint64_t gKFn = 0;     // their code: 0 a spin, 1 a counted section, then a routine

void KCheck(const char* what, bool ok) {
  DisplayString("domains: K5 kick: ");
  DisplayString(what);
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
  if (!ok) ++gFailed;
}
void KInfo(const char* what, uint64_t a, uint64_t b) {
  DisplayString("domains: K5 kick info: ");
  DisplayString(what);
  DisplayString(" ");
  DisplayUint64(a);
  DisplayString(" ");
  DisplayUint64(b);
  DisplayString("\n");
}

[[noreturn]] KRAKEN_SCC_ABI void KSpin(uint64_t i) {
  for (;;) {
    Bump(&gKProg[i]);
    if (Load(&gKStop) != 0) ExitSelf();
  }
}
// Most of each turn inside a counted section, where an interrupt's end
// cannot preempt (it re-arms the retry timer; the kick has set the
// reschedule flag), then park with a permit of its own, which returns at
// once, and its return yields if the flag is set (unpark's entry does not).
[[noreturn]] KRAKEN_SCC_ABI void KSectionYield(uint64_t i) {
  const uint64_t me = reinterpret_cast<uint64_t>(Self());
  for (;;) {
    PreemptHoldEnter();
    Unpark()(me);
    for (int k = 0; k < 4000; ++k) __asm__ volatile("pause");
    PreemptHoldExit();
    Park()();
    Bump(&gKProg[i]);
    if (Load(&gKStop) != 0) ExitSelf();
  }
}

// The case's job, on its AP's test thread (interrupts masked): spawns there.
uint64_t gKAp[kMaxCpus];  // each AP's test thread (an SccTcb*)
uint64_t gKAsk[kMaxCpus];
void KJob() {
  gKJob = Self();
  OrdStore64(&gSpawnLocalTest, 1);
  for (uint32_t i = 0; i < gKCount; ++i) gKTcb[i] = SpawnIn(gKDom, gKFn != 0 ? &KSectionYield : &KSpin, i);
  if (gKSurv != nullptr) gKTcb[kKickN] = SpawnIn(gKSurv, &KSpin, kKickN);
  OrdStore64(&gSpawnLocalTest, 0);
  OrdStore64(&gKJobDone, 1);
}

uint64_t Preempts(uint32_t cpu) { return Load(&gCpus[cpu].preempt_slice) + Load(&gCpus[cpu].preempt_wake); }
uint64_t SaveHeld(uint32_t cpu) { return Load(&gCpus[cpu].save_held); }
bool CpuIdle(uint32_t cpu) { return OrdLoad32(&gCpus[cpu].idle) == 1; }

// Spawns the case's threads on cpu and waits until each ran and the test
// thread parked.
bool KSetup(DomRecord* t, uint32_t cpu, uint32_t n, uint64_t fn, bool survivor) {
  for (uint32_t i = 0; i <= kKickN; ++i) {
    gKProg[i] = 0;
    gKTcb[i] = nullptr;
  }
  OrdStore64(&gKStop, 0);
  OrdStore64(&gKJobDone, 0);
  gKJob = nullptr;
  gKDom = gKSurv = nullptr;
  (void)t;
  uint64_t asked = kKickCarve;
  DomResult dn = DomNew(gKParent, true, asked, &gKDom);
  if (dn == kDomOk && survivor) {
    asked = kKickSurvCarve;
    dn = DomNew(gKParent, true, asked, &gKSurv);
  }
  if (dn != kDomOk) {
    KInfo("setup: the kick parent refused a case domain: code, CPU", dn, cpu);
    KInfo("setup: the refused request's bytes, the kick parent's budget - reserved", asked,
          Load(&gKParent->budget) - Load(&gKParent->reserved));
    KCheck("setup: room in the kick parent for the case's domains (a killed domain's carve stays reserved until K8)",
           false);
    return false;
  }
  gKCount = n;
  gKFn = fn;
  uint64_t end = rdtsc() + Ms(2000);
  while (Load(&gKAp[cpu]) == 0 && rdtsc() < end) BusyMs(1);
  SccTcb* ap = reinterpret_cast<SccTcb*>(Load(&gKAp[cpu]));
  if (ap == nullptr) {
    KInfo("setup: no test thread on CPU", cpu, 0);
    KCheck("setup: a test thread on the case's CPU", false);
    return false;
  }
  OrdStore64(&gKAsk[cpu], 1);
  Unpark()(reinterpret_cast<uint64_t>(ap));
  end = rdtsc() + Ms(5000);
  for (;;) {
    bool ok = Load(&gKJobDone) != 0 && gKJob != nullptr && gKJob->state == kThreadBlocked;
    for (uint32_t i = 0; ok && i < n; ++i) ok = gKTcb[i] != nullptr && Load(&gKProg[i]) != 0;
    if (ok && survivor) ok = gKTcb[kKickN] != nullptr && Load(&gKProg[kKickN]) != 0;
    if (ok) return true;
    if (rdtsc() > end) {
      KInfo("setup timed out: job done, job state", Load(&gKJobDone), gKJob != nullptr ? gKJob->state : 99);
      KInfo("setup timed out: first thread, its progress", reinterpret_cast<uint64_t>(gKTcb[0]), Load(&gKProg[0]));
      KCheck("setup: the case's threads ran and its test thread parked within 5 s", false);
      return false;
    }
    BusyMs(2);
  }
}
bool AllKilled(uint32_t n) {
  for (uint32_t i = 0; i < n; ++i)
    if (gKTcb[i] == nullptr || gKTcb[i]->state != kThreadKilled) return false;
  return true;
}
// After the kill: every victim KILLED and cpu idle (or ms), then whether
// their counts stay frozen 50 ms.
bool KSettle(uint32_t cpu, uint32_t n, bool idle) {
  uint64_t end = rdtsc() + Ms(1000);
  while (rdtsc() < end && !(AllKilled(n) && (!idle || CpuIdle(cpu)))) BusyMs(2);
  uint64_t p0[kKickN];
  for (uint32_t i = 0; i < n; ++i) p0[i] = Load(&gKProg[i]);
  BusyMs(50);
  bool frozen = true;
  for (uint32_t i = 0; i < n; ++i) frozen = frozen && Load(&gKProg[i]) == p0[i];
  return AllKilled(n) && frozen && (!idle || CpuIdle(cpu));
}
}  // namespace

void DomKickAp() {
  const uint32_t me = ThisCpuIndex();
  OrdStore64(&gKAp[me], reinterpret_cast<uint64_t>(Self()));
  for (;;) {
    Park()();
    if (Xchg64(&gKAsk[me], 0) != 0) KJob();
  }
}

void DomKickTests(SccTcb* me, DomRecord* t) {
  if (gCpuCount < 4) {
    KCheck("setup: 4 CPUs", false);
    return;
  }
  {
    KInfo("kick parent: root budget, reserved before", Load(&gRoot->budget), Load(&gRoot->reserved));
    const uint64_t want = kKickParentBytes;
    DomResult pr = DomNew(gRoot, true, want, &gKParent);
    KInfo("kick parent bytes requested ((1 + 4 + 4 + 1 + 6) x 4 MiB + 6 survivors x 1 MiB + 2 slab pages), code", want, pr);
    KInfo("kick parent: root budget, reserved after", Load(&gRoot->budget), Load(&gRoot->reserved));
    if (pr != kDomOk) {
      KCheck("setup: the kick parent under the root", false);
      return;
    }
  }
  uint64_t k[6];
  // kr1: a lone victim spinning on CPU 1.
  uint64_t h1 = SaveHeld(1);
  bool s1 = KSetup(t, 1, 1, 0, false);
  uint64_t p1 = Preempts(1), i1 = KickIdleCount(0);
  DomResult r1 = s1 ? DomKill(gKDom, gKDom, me) : kDomRefused;
  bool e1 = s1 && KSettle(1, 1, true);
  KInfo("kr1 CPU 1 preemptions, idle entries (reaped)", Preempts(1) - p1, KickIdleCount(0) - i1);
  KCheck("kr1 a lone victim spinning on an AP, killed from CPU 0: the kill returns, the victim KILLED and "
         "stopped, the AP idle with its save areas back, after a forced preemption and the idle entry",
         s1 && r1 == kDomOk && e1 && SaveHeld(1) == h1 && Preempts(1) - p1 >= 1 && KickIdleCount(0) - i1 == 1);
  // kr2: a lone victim in counted sections and routine calls on CPU 2. The
  // few instructions between its section and its park are preemptible, so
  // a kick (or its retry timer) can land there: the case repeats (at most 4
  // rounds) until a round's switch away was the yield at the routine's return.
  uint64_t h2 = SaveHeld(2);
  bool ok2 = true, yield2 = false;
  uint32_t rounds2 = 0;
  uint64_t dp2 = 0, dy2 = 0;
  for (; ok2 && !yield2 && rounds2 < kKr2Rounds; ++rounds2) {
    bool s2 = KSetup(t, 2, 1, 1, false);
    DomK5ThreadCounts(k);
    uint64_t p2 = Preempts(2), y2 = ThreadYields(), i2 = KickIdleCount(0), pk2 = k[5];
    DomResult r2 = s2 ? DomKill(gKDom, gKDom, me) : kDomRefused;
    ok2 = s2 && r2 == kDomOk && KSettle(2, 1, true) && SaveHeld(2) == h2 && KickIdleCount(0) - i2 == 1;
    DomK5ThreadCounts(k);
    dp2 = Preempts(2) - p2;
    dy2 = ThreadYields() - y2;
    yield2 = ok2 && dp2 == 0 && dy2 >= 1 && k[5] == pk2;
  }
  KInfo("kr2 rounds, last round's CPU 2 preemptions", rounds2, dp2);
  KInfo("kr2 last round's yields (all CPUs)", dy2, 0);
  KCheck("kr2 a lone victim inside a counted section, then a routine, on an AP (at most 4 rounds): the kill "
         "returns, the victim KILLED and stopped, the AP idle with its save areas back, after a forced yield "
         "at the routine's return (no preemption, no park) and the idle entry",
         ok2 && yield2);
  // kr3: 16 victims queued on CPU 3. Whether the switched-from thread is left
  // on the queue depends on where it sits in the queue's pick order at the
  // kick (left iff at least kDeadPerPick doomed threads come before it),
  // which this test does not control: it varies with load and is correlated
  // across rounds within one boot (one gate saw 0 of 6 rounds). The rounds
  // bound does not make a miss negligible; the rounds used and the
  // left/reaped counts are printed so the rate stays visible. The check of
  // record is the round with the one-shot zero cap (gKr3CapOnce, consumed
  // only when it puts a doomed pick back), which leaves it by construction.
  uint64_t h3 = SaveHeld(3), c3 = KickIdleCount(1), i3 = KickIdleCount(0);
  bool ok3 = true;
  uint32_t rounds3 = 0;
  for (; ok3 && rounds3 < kKr3Rounds && KickIdleCount(1) == c3; ++rounds3) {
    bool s3 = KSetup(t, 3, kKickN, 1, false);
    DomResult r3 = s3 ? DomKill(gKDom, gKDom, me) : kDomRefused;
    ok3 = s3 && r3 == kDomOk && KSettle(3, kKickN, true) && SaveHeld(3) == h3;
  }
  KInfo("kr3 rounds, idle entries with the switched-from thread left on the queue", rounds3, KickIdleCount(1) - c3);
  KInfo("kr3 idle entries with it reaped", KickIdleCount(0) - i3, 0);
  KCheck("kr3 16 victims on one AP, killed from CPU 0 (at most 4 rounds; whether the dead-pick cap left "
         "the switched-from victim on the queue is information): all KILLED and stopped, the AP idle with its "
         "save areas back",
         ok3);
  // kr3-det: one more round, with CPU 3's one-shot zero cap armed. The kill
  // waits (at most 2 s) until CPU 3 has made a DomPickOrSelf pick among its
  // live victims (it returns before the cap branch, so the word stays armed);
  // at the kick every thread there is doomed, so the first pick goes back and
  // the switched-from thread is left on the queue: the idle loop's picks (cap
  // kDeadPerPick) reap all 16.
  bool s3d = KSetup(t, 3, kKickN, 1, false);
  DomK5ThreadCounts(k);
  uint64_t rp3 = k[0], f3 = Kr3CapFired(3), c3d = KickIdleCount(1), p3d = Preempts(3), y3d = ThreadYields();
  if (s3d) Kr3CapArm(3);
  uint64_t q3 = Kr3PickOrSelfCalls(3);  // after the arm: every pick counted below saw the word armed
  uint64_t wend = rdtsc() + Ms(2000);
  while (s3d && Kr3PickOrSelfCalls(3) == q3 && rdtsc() < wend) BusyMs(1);
  uint64_t armed3 = Kr3CapArmed(3), fw3 = Kr3CapFired(3) - f3, sw3 = Preempts(3) - p3d, yw3 = ThreadYields() - y3d;
  uint64_t lp3 = Kr3PickOrSelfCalls(3) - q3;
  DomResult r3d = s3d ? DomKill(gKDom, gKDom, me) : kDomRefused;
  bool ok3d = s3d && r3d == kDomOk && KSettle(3, kKickN, true) && SaveHeld(3) == h3;
  DomK5ThreadCounts(k);
  uint64_t fired3 = Kr3CapFired(3) - f3, left3 = KickIdleCount(1) - c3d, reaped3 = k[0] - rp3;
  KInfo("kr3-det before the kill: zero cap armed, fired", armed3, fw3);
  KInfo("kr3-det before the kill: CPU 3 DomPickOrSelf picks (live), CPU 3 preemptions", lp3, sw3);
  KInfo("kr3-det before the kill: yields (all CPUs)", yw3, 0);
  KInfo("kr3-det zero cap fired, idle entries with the switched-from thread left on the queue", fired3, left3);
  KInfo("kr3-det threads reaped, zero cap armed after", reaped3, Kr3CapArmed(3));
  KCheck("kr3-det 16 victims on one AP with its one-shot zero dead-pick cap armed, killed from CPU 0: the cap "
         "survives a pick among its live victims, fires once at the kick and leaves the switched-from "
         "victim on the queue; the idle loop's picks reap all 16; all KILLED and stopped, the AP idle with its "
         "save areas back, the cap disarmed",
         ok3d && lp3 >= 1 && armed3 == 1 && fw3 == 0 && fired3 == 1 && left3 == 1 && reaped3 == kKickN && Kr3CapArmed(3) == 0);
  // kr4: a victim and a survivor on CPU 1, killed while the victim runs.
  // Whether the victim is still current when the kick arrives is up to the
  // slice: the case repeats (at most 6 rounds) until CPU 1's call vector
  // marked the kick, so that the point's re-test is what clears it.
  bool ok4 = true, marked4 = false, cur = false;
  uint32_t rounds4 = 0;
  uint64_t dp4 = 0, dv4 = 0;
  for (; ok4 && !marked4 && rounds4 < kKr4Rounds; ++rounds4) {
    if (rounds4 != 0) {  // the last round's survivor exits first
      OrdStore64(&gKStop, 1);
      uint64_t e = rdtsc() + Ms(500);
      while (rdtsc() < e && gKTcb[kKickN] != nullptr && gKTcb[kKickN]->state != kThreadExited) BusyMs(2);
    }
    bool s4 = KSetup(t, 1, 1, 0, true);
    uint64_t end = rdtsc() + Ms(1000);
    while (s4 && rdtsc() < end && reinterpret_cast<SccTcb*>(OrdLoad64(reinterpret_cast<uint64_t*>(&gCpus[1].current))) != gKTcb[0])
      __asm__ volatile("pause");
    cur = s4 && reinterpret_cast<SccTcb*>(OrdLoad64(reinterpret_cast<uint64_t*>(&gCpus[1].current))) == gKTcb[0];
    uint64_t m0 = KickMarkedCount(1);
    DomResult r4 = s4 ? DomKill(gKDom, gKDom, me) : kDomRefused;
    ok4 = s4 && r4 == kDomOk && KSettle(1, 1, false);
    marked4 = KickMarkedCount(1) != m0;
    BusyMs(20);
    // The survivor alone on CPU 1 takes no slice interrupts: 20 wake IPIs
    // bring its interrupt end's point a, which must not force a switch.
    uint64_t p4 = Preempts(1), v4 = Load(&gKProg[kKickN]);
    for (uint32_t k = 0; k < 20; ++k) {
      SendIpi(1, 0);
      BusyMs(10);
    }
    dp4 = Preempts(1) - p4;
    dv4 = Load(&gKProg[kKickN]) - v4;
  }
  KInfo("kr4 rounds, last round's kick marked", rounds4, marked4 ? 1 : 0);
  KInfo("kr4 CPU 1 preemptions over 20 wake IPIs after the kill, survivor progress", dp4, dv4);
  KCheck("kr4 a victim beside a survivor on an AP, killed while the victim runs (at most 6 rounds, until "
         "the kick is marked): the victim KILLED and stopped; the survivor, alone on the AP, runs on and is "
         "preempted at most twice over 20 wake IPIs",
         ok4 && cur && marked4 && dv4 > 0 && dp4 <= 2 && gKTcb[kKickN]->state != kThreadKilled);
  KInfo("kick parent after the cases: budget, reserved", Load(&gKParent->budget), Load(&gKParent->reserved));
  KInfo("kick parent after the cases: brake sum (K4)", DomBrakeSum(gKParent), 0);
  OrdStore64(&gKStop, 1);
  BusyMs(20);
}

#if defined(KRAKEN_GLIVE_ROW) && KRAKEN_GLIVE_ROW
/* ---- GLIVE_ROW (build.sh; dom_kill_selftest_x64.h): the unit's end after a kill ----
 * In place of the K5 self-test (DomKillSelfTestMain's first line). The unit's end is
 * the last live thread's exit_thread (thread_x64.cc, ExitThreadIrqOff: gLive's 1 -> 0);
 * these rows ask whether a kill lets the unit end. Main makes D under the root, spawns
 * V in D and K in the root, and leaves by exit_thread; K waits until main has gone and
 * V is ready, then:
 *   a (1): V parked in D (no wake to come); K kills D; K leaves by exit_thread.
 *   b (2): V spins in D, queued behind K (--smp 1); K yields (a fresh slice), kills D and
 *          leaves by exit_thread at once, with no line between (a preemption there would let
 *          the pick reap V before K's exit), so V is reaped after the last unkilled exit.
 *   ctl (3): as a, but no kill: K unparks V, which leaves by exit_thread; then K leaves.
 *   s (4): as a, with PARK_BOUND_US, and main also spawns S, a detached (uncounted) kernel
 *          thread on V's CPU that spins for ever: after K's exit V's reap (the last) is at a
 *          bound expiry in the timer interrupt, with S running and nothing else queued, so the
 *          end waits on the forced switch (thread_x64.h, KRAKEN_DOM_END_FORCED). No trimmer
 *          (stack_x64.cc, StackTrimmerStart): its bounded park's expiry would queue it, and its
 *          next park's pick would end the unit without the force.
 * Rows of the kill's hand-off walk (domain_x64.h; --smp 2):
 *   p (6): V spins in D until the go, then parks in a loop; the go comes from DomKill's pre-step-3
 *          hook (after DYING), then 0..32 us (TSC-taken) before step 3, so V's park races step 3.
 *   q (7): V spins in D for ever (kicked by step 3, reaped at its pick).
 *   o (8): overlapping kills: E is D's child, V parks in E; K kills E while K2 kills D, at once.
 *   w (5): the walk's cost: main spawns GLIVE_W_SLOTS threads that exit at once (batches of 32), then
 *          times DomKillHandOffWalk three times (cold, warm) and one DomKill of an empty domain.
 * Every row wants the unit's end (exit status 0, qemu_smoke --unit-end exit:0). Lines:
 * "domains: glive row <r>: <check>: ok" (or ": FAILED"), and the progress lines below.
 * At the file's end, so that no line above moves. */
namespace {
const char* const kGlRow = KRAKEN_GLIVE_ROW == 1 ? "a" : KRAKEN_GLIVE_ROW == 2 ? "b" : KRAKEN_GLIVE_ROW == 3 ? "ctl" :
                           KRAKEN_GLIVE_ROW == 5 ? "w" : KRAKEN_GLIVE_ROW == 6 ? "p" : KRAKEN_GLIVE_ROW == 7 ? "q" :
                           KRAKEN_GLIVE_ROW == 8 ? "o" : "s";
DomRecord* gGlDom = nullptr;
SccTcb* gGlV = nullptr;
uint64_t gGlMainGone = 0, gGlVProg = 0;
[[maybe_unused]] uint64_t gGlRelease = 0;  // ctl: V leaves at its next wake
[[maybe_unused]] uint64_t gGlSProg = 0;  // s: the detached spinner's progress
[[maybe_unused]] uint64_t gGlGo = 0, gGlVParks = 0, gGlJit = 0;  // p, o: the go; V's parks returned; p's jitter
[[maybe_unused]] DomRecord* gGlE = nullptr;  // o: D's child, V's domain
[[maybe_unused]] uint64_t gGlK2Done = 0;  // o: K2 has killed D
#if KRAKEN_GLIVE_ROW == 6
void GlPreStep3(DomRecord*) {  // DomKill's pre-step-3 hook (DOM_SELFTEST): the go, then the jitter
  OrdStore64(&gGlGo, 1);
  const uint64_t t0 = rdtsc(), j = Ms(1) / 32768 * ((t0 >> 6) & 1023);
  OrdStore64(&gGlJit, j);
  while (rdtsc() - t0 < j) {
  }
}
#endif
void GlLine(const char* what, const char* end) {
  DisplayString("domains: glive row ");
  DisplayString(kGlRow);
  DisplayString(": ");
  DisplayString(what);
  DisplayString(end);
}
[[noreturn]] KRAKEN_SCC_ABI void GlV(uint64_t) {
#if KRAKEN_GLIVE_ROW == 2 || KRAKEN_GLIVE_ROW == 7
  for (;;) Bump(&gGlVProg);  // spins in D with no routine call
#elif KRAKEN_GLIVE_ROW == 6
  while (Load(&gGlGo) == 0) Bump(&gGlVProg);  // spins until the go
  for (;;) {  // then parks at once, again at every return
    Park()();
    Bump(&gGlVParks);
  }
#else
  for (;;) {
    Bump(&gGlVProg);
    Park()();
    if (Load(&gGlRelease) != 0) ExitSelf();
  }
#endif
}
#if KRAKEN_GLIVE_ROW == 4
[[noreturn]] KRAKEN_SCC_ABI void GlS(uint64_t) {
  for (;;) Bump(&gGlSProg);  // never parks, never exits; not counted live
}
#endif
bool GlVReady() {
#if KRAKEN_GLIVE_ROW == 2 || KRAKEN_GLIVE_ROW == 6 || KRAKEN_GLIVE_ROW == 7
  return Load(&gGlVProg) != 0;
#else
  return Load(&gGlVProg) != 0 && gGlV->state == kThreadBlocked
#if KRAKEN_GLIVE_ROW == 4
         && Load(&gGlSProg) != 0
#endif
      ;
#endif
}
[[noreturn]] KRAKEN_SCC_ABI void GlK(uint64_t) {
  uint64_t end = rdtsc() + Ms(5000);
  while ((Load(&gGlMainGone) == 0 || !GlVReady()) && rdtsc() < end) BusyMs(5);
  BusyMs(20);
  const bool ready = Load(&gGlMainGone) != 0 && GlVReady();
#if KRAKEN_GLIVE_ROW == 3
  OrdStore64(&gGlRelease, 1);
  if (ready) Unpark()(reinterpret_cast<uint64_t>(gGlV));
  end = rdtsc() + Ms(2000);
  while (ready && Load(&gGlV->exited) == 0 && rdtsc() < end) BusyMs(5);
  GlLine("V parked in D, main gone; K unparks V, V exits by exit_thread (no kill)",
         ready && Load(&gGlV->exited) != 0 ? ": ok\n" : ": FAILED\n");
#elif KRAKEN_GLIVE_ROW == 2
  GlLine(ready ? "V queued in D, main gone; K kills D and exits by exit_thread at once" : "V not ready: FAILED", "\n");
  // A yield first (unpark self, park: both routine returns yield), so that K kills and exits
  // early in a fresh slice: no preemption, whose pick would reap V, between the two.
  Unpark()(reinterpret_cast<uint64_t>(Self()));
  Park()();
  if (ready && DomKill(gGlDom, gGlDom, Self()) == kDomOk) ExitSelf();
  GlLine("K kills D: FAILED", "\n");
#elif KRAKEN_GLIVE_ROW == 6 || KRAKEN_GLIVE_ROW == 7
  DisplayString("domains: glive row "); DisplayString(kGlRow); DisplayString(": V on CPU ");
  DisplayUint64(OrdLoad32(&gGlV->cpu_home)); DisplayString(", K on CPU "); DisplayUint64(OrdLoad32(&Self()->cpu_home)); DisplayString("\n");
#if KRAKEN_GLIVE_ROW == 6
  gDomKillPreStep3Hook = &GlPreStep3;
#endif
  const DomResult r = ready ? DomKill(gGlDom, gGlDom, Self()) : kDomRefused;
#if KRAKEN_GLIVE_ROW == 6
  gDomKillPreStep3Hook = nullptr;
  DisplayString("domains: glive row p: jitter ticks before step 3 "); DisplayUint64(Load(&gGlJit)); DisplayString("\n");
#endif
  GlLine(KRAKEN_GLIVE_ROW == 6 ? "V spins then parks in D, main gone; K kills D (kDomOk)" : "V spins in D, main gone; K kills D (kDomOk)",
         r == kDomOk ? ": ok\n" : ": FAILED\n");
#elif KRAKEN_GLIVE_ROW == 8
  // o: K kills E (D's child, V's domain) while K2 kills D; either kill may find E already dying
  // (DomKill's result is printed, not judged); the row wants the unit's end with V reaped once
  OrdStore64(&gGlGo, 1);
  const DomResult r = ready ? DomKill(gGlE, gGlE, Self()) : kDomRefused;
  uint64_t end2 = rdtsc() + Ms(2000);
  while (Load(&gGlK2Done) == 0 && rdtsc() < end2) BusyMs(1);
  DisplayString("domains: glive row o: K kills E: result "); DisplayUint64(static_cast<uint64_t>(r));
  DisplayString(", K2 kills D: result "); DisplayUint64(Load(&gGlK2Done) - 1); DisplayString("\n");
  GlLine("V parked in E (D's child), main gone; K kills E, K2 kills D", ready && Load(&gGlK2Done) != 0 ? ": ok\n" : ": FAILED\n");
#else
  const DomResult r = ready ? DomKill(gGlDom, gGlDom, Self()) : kDomRefused;
  GlLine("V parked in D, main gone; K kills D (kDomOk)", r == kDomOk ? ": ok\n" : ": FAILED\n");
#endif
  GlLine("K exits by exit_thread", "\n");
  ExitSelf();
}
#if KRAKEN_GLIVE_ROW == 8
[[noreturn]] KRAKEN_SCC_ABI void GlK2(uint64_t) {  // o: kills D at K's go
  const uint64_t end = rdtsc() + Ms(6000);
  while (Load(&gGlGo) == 0 && rdtsc() < end) __asm__ volatile("pause");
  const DomResult r = DomKill(gGlDom, gGlDom, Self());
  OrdStore64(&gGlK2Done, static_cast<uint64_t>(r) + 1);
  ExitSelf();
}
#endif
#if KRAKEN_GLIVE_ROW == 5
#ifndef KRAKEN_GLIVE_W_SLOTS
#define KRAKEN_GLIVE_W_SLOTS 960
#endif
uint64_t gGlWDone = 0;
[[noreturn]] KRAKEN_SCC_ABI void GlX(uint64_t) {
  Xadd64(&gGlWDone, 1);
  ExitSelf();
}
void GlWLine(const char* what, uint64_t ticks, const uint64_t c0[3], const uint64_t c1[3]) {
  DisplayString("domains: glive row w: ");
  DisplayString(what);
  DisplayString(" ticks ");
  DisplayUint64(ticks);
  DisplayString(" slots read ");
  DisplayUint64(c1[1] - c0[1]);
  DisplayString(" handed off ");
  DisplayUint64(c1[2] - c0[2]);
  DisplayString(" ticks/s ");
  DisplayUint64(gTicksPerSecond);
  DisplayString("\n");
}
#endif
}  // namespace
#if KRAKEN_GLIVE_ROW == 4
SccTcb* KernelSpawnDetached(const void* entry, uint64_t arg);  // thread_x64.cc
#endif

void DomGliveRow(SccTcb*) {
  OrdStore64(&gApRound, ~uint64_t{0});  // the APs' k1 loop ends at once: they park (DomKickAp)
#if KRAKEN_GLIVE_ROW == 5
  for (uint64_t n = 0; n < KRAKEN_GLIVE_W_SLOTS; n += 32) {
    for (uint64_t i = 0; i < 32; ++i)
      if (SpawnIn(nullptr, &GlX, i) == nullptr) { GlLine("spawn FAILED", "\n"); ExitSelf(); }
    while (Load(&gGlWDone) < n + 32) BusyMs(1);
  }
  BusyMs(50);
  uint64_t c0[3], c1[3];
  for (int k = 0; k < 3; ++k) {
    DomKillWalkCounts(c0);
    const uint64_t t0 = rdtsc();
    DomKillHandOffWalk(Self());
    const uint64_t t1 = rdtsc();
    DomKillWalkCounts(c1);
    GlWLine(k == 0 ? "walk cold" : "walk warm", t1 - t0, c0, c1);
  }
  DomRecord* e = nullptr;
  const bool mke = DomNew(gRoot, true, 1 << 20, &e) == kDomOk;
  DomKillWalkCounts(c0);
  const uint64_t t0 = rdtsc();
  const DomResult r = mke ? DomKill(e, e, Self()) : kDomRefused;
  const uint64_t t1 = rdtsc();
  DomKillWalkCounts(c1);
  GlWLine(r == kDomOk ? "kill of an empty domain, end to end" : "kill FAILED", t1 - t0, c0, c1);
  ExitSelf();
#endif
  const bool mk = DomNew(gRoot, true, 8 << 20, &gGlDom) == kDomOk;
#if KRAKEN_GLIVE_ROW == 8
  const bool mke = mk && DomNew(gGlDom, true, 2 << 20, &gGlE) == kDomOk;
  gGlV = mke ? SpawnIn(gGlE, &GlV, 0) : nullptr;
  if (gGlV != nullptr && SpawnIn(nullptr, &GlK2, 0) == nullptr) gGlV = nullptr;
#else
  gGlV = mk ? SpawnIn(gGlDom, &GlV, 0) : nullptr;
#endif
  SccTcb* k = gGlV != nullptr ? SpawnIn(nullptr, &GlK, 0) : nullptr;
#if KRAKEN_GLIVE_ROW == 4
  if (k != nullptr && KernelSpawnDetached(reinterpret_cast<const void*>(&GlS), 0) == nullptr) k = nullptr;
#endif
  GlLine(k != nullptr ? "D made, V and K spawned; main exits by exit_thread" : "setup FAILED", "\n");
  OrdStore64(&gGlMainGone, 1);
  ExitSelf();
}
#endif  // KRAKEN_GLIVE_ROW

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
/* kr3-det's one-shot zero dead-pick cap (thread_x64.h, KRAKEN_KR3_CAP): per
   CPU, armed by the test, consumed where it takes effect (Kr3CapFire). */
namespace {
uint64_t gKr3CapOnce[kMaxCpus], gKr3CapFired[kMaxCpus], gKr3InPos[kMaxCpus], gKr3PosCalls[kMaxCpus];
}  // namespace
void Kr3CapArm(uint32_t cpu) { OrdStore64(&gKr3CapOnce[cpu], 1); }
uint64_t Kr3CapArmed(uint32_t cpu) { return OrdLoad64(&gKr3CapOnce[cpu]); }
uint64_t Kr3CapFired(uint32_t cpu) { return OrdLoad64(&gKr3CapFired[cpu]); }
bool Kr3CapZero(const Cpu& c) { return gKr3InPos[c.index] != 0 && OrdLoad64(&gKr3CapOnce[c.index]) != 0; }
void Kr3CapFire(const Cpu& c) {
  OrdStore64(&gKr3CapOnce[c.index], 0);
  Xadd64(&gKr3CapFired[c.index], 1);
}
uint64_t Kr3PickOrSelfCalls(uint32_t cpu) { return OrdLoad64(&gKr3PosCalls[cpu]); }
void Kr3InPickOrSelf(const Cpu& c, uint64_t on) {
  gKr3InPos[c.index] = on;
  if (on != 0) Xadd64(&gKr3PosCalls[c.index], 1);
}
#endif  // KRAKEN_DOMAINS
