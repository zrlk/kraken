/*
 * Kraken EFI stub, x86-64: the domain kill self-test (build.sh DOMAINS=1
 * DOM_SELFTEST=3; qemu_smoke.py --dom-test 3), in place of the raw unit's
 * main thread, after the boot self-test has run. Kill (
 * domain_x64.h "kill"), checked on threads that are spinning (preempted mid-
 * instruction), parked inside scc_rt_park (in a routine), yielding at a
 * routine's return, spawning, and in a nested domain, beside a survivor in
 * a sibling domain; then the spawn guard (alloc_tcb and thread_init in a
 * dying domain), a self-kill and a killer inside the subtree, and two CPUs
 * killing D and its descendant C at once (needs an AP:
 * qemu --smp 2 or more). One line per check, "domains: K5: <check>: ok" or
 * ": FAILED", then "domains: K5 self-test ok" or "... FAILED (n)", and the
 * exit status (the failures). K5_NEG=no_reap_pick (KRAKEN_K5_NEG=1) must
 * end in the dispatch assert's PANIC; K5_NEG=no_recheck (2) must FAIL the
 * after-DEAD check, with victim dispatches counted.
 */
#include "dom_kill_selftest_x64.h"

#include "debug.h"
#include "domain_x64.h"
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
uint64_t Load(const uint64_t* p) { return __atomic_load_n(p, __ATOMIC_ACQUIRE); }
void Bump(uint64_t* p) { __atomic_store_n(p, __atomic_load_n(p, __ATOMIC_RELAXED) + 1, __ATOMIC_RELEASE); }

// Threads and their progress counters.
constexpr uint32_t kN = 16;
uint64_t gProg[kN];
SccTcb* gTcb[kN];
uint64_t gStop = 0;
DomRecord* gRoot = nullptr;
constexpr uint32_t kChildren = 24;
SccTcb* gChild[kChildren];
uint64_t gChildN = 0, gChildProg = 0;

// Starts f(arg) as a thread whose HOME is d (spawn makes the new thread's
// HOME the spawner's, so the spawner wears d's for the spawn: a stand-in
// for a spawn into a named domain). Returns its TCB (nullptr on failure).
SccTcb* SpawnIn(DomRecord* d, KRAKEN_SCC_ABI void (*f)(uint64_t), uint64_t arg) {
  SccTcb* me = Self();
  uint64_t old = __atomic_load_n(&me->home, __ATOMIC_ACQUIRE);
  if (d != nullptr) __atomic_store_n(&me->home, DomNameOf(d), __ATOMIC_RELEASE);
  reinterpret_cast<ReserveFn>(const_cast<void*>(Routine(kSccRtThreadReserve)))();
  uint64_t tcb = AllocTcb()(kHeader, 1);
  uint64_t top = Init()(tcb);
  int64_t r = reinterpret_cast<SpawnFn>(const_cast<void*>(Routine(kSccRtSpawn)))(
      tcb, top, reinterpret_cast<uint64_t>(f), arg, 0, 0);
  __atomic_store_n(&me->home, old, __ATOMIC_RELEASE);
  return r > 0 ? reinterpret_cast<SccTcb*>(tcb & ~kColourMask) : nullptr;
}

[[noreturn]] void ExitSelf() {
  __atomic_store_n(&Self()->exited, 1, __ATOMIC_RELEASE);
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
  for (;;) __atomic_fetch_add(&gChildProg, 1, __ATOMIC_RELAXED);
}
// Spawns children (HOME = its own) until kChildren, then spins.
[[noreturn]] KRAKEN_SCC_ABI void Spawner(uint64_t i) {
  for (;;) {
    uint64_t n = Load(&gChildN);
    if (n < kChildren) {
      SccTcb* c = SpawnIn(nullptr, &Child, 0);
      gChild[n] = c;
      __atomic_store_n(&gChildN, n + 1, __ATOMIC_RELEASE);
    }
    Bump(&gProg[i]);
  }
}

// The spawn guard's threads: the thread stamps its own domain DYING (step 1
// as a killer on another CPU would, while this thread still runs: the multi-CPU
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

// Concurrent kill: the AP's kills, round by round.
uint64_t gApRound = 0, gApDone = 0, gApReady = 0;
DomRecord* gApTarget = nullptr;
uint64_t gHookCalls = 0, gHookBad = 0;
void PreStep3(DomRecord* d) {
  __atomic_fetch_add(&gHookCalls, 1, __ATOMIC_RELAXED);
  if (DomTestCountState(d, kDomAlive) != 0) __atomic_fetch_add(&gHookBad, 1, __ATOMIC_RELAXED);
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
  __atomic_fetch_add(&gApReady, 1, __ATOMIC_ACQ_REL);
  uint64_t done = 0;
  for (;;) {
    uint64_t r = __atomic_load_n(&gApRound, __ATOMIC_ACQUIRE);
    if (r == ~uint64_t{0}) return;
    if (r == done) {
      __asm__ volatile("pause");
      continue;
    }
    // Only the first AP to see a round takes it.
    if (!__atomic_compare_exchange_n(&gApDone, &done, ~uint64_t{0} - 1, false, __ATOMIC_ACQ_REL,
                                     __ATOMIC_ACQUIRE)) {
      done = r;
      continue;
    }
    DomKill(gApTarget, gApTarget, nullptr);
    __atomic_store_n(&gApDone, r, __ATOMIC_RELEASE);
    done = r;
  }
}

KRAKEN_SCC_ABI void DomKillSelfTestMain(SccTcb* me, const SccStartBlock*) {
  gRoot = DomRoot();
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
  Check("at the kill: the spinner preempted mid-instruction, the parker blocked inside scc_rt_park",
        all && gTcb[0]->saved == kSavedPreempted && gTcb[1]->state == kThreadBlocked &&
            gTcb[1]->saved == kSavedAtCall);
  // 2. Kill V (auth: V, as a holder of h_V).
  DomResult kr = all ? DomKill(v, v, me) : kDomRefused;
  uint64_t c0[6], cc0 = Load(&gChildProg);
  for (uint32_t i = 0; i < 6; ++i) c0[i] = Load(&gProg[i]);
  uint64_t vh = __atomic_load_n(&v->hdr, __ATOMIC_ACQUIRE), vch = __atomic_load_n(&vc->hdr, __ATOMIC_ACQUIRE);
  Check("kill V: kDomOk; V and VC DEAD with death epochs; T and S ALIVE; the root refused",
        kr == kDomOk && (vh & 0xFF) == kDomDead && (vch & 0xFF) == kDomDead && (v->epochs & 0xFFFFFFFFu) != 0 &&
            (vc->epochs & 0xFFFFFFFFu) != 0 && (t->hdr & 0xFF) == kDomAlive && (s->hdr & 0xFF) == kDomAlive &&
            DomKill(gRoot, gRoot, me) == kDomRefused);
  // 3. After DEAD: unpark the parker, give the CPU away 300 ms.
  for (uint32_t k = 0; all && k < 3; ++k) {
    Unpark()(reinterpret_cast<uint64_t>(gTcb[1]));
    BusyMs(100);
  }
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
  // 4. Deferred stack free: every reaped stack freed after an ack round.
  end = rdtsc() + Ms(1000);
  while (rdtsc() < end) {
    DomK5ThreadCounts(k);
    if (k[2] == k[1]) break;
    BusyMs(5);
  }
  Check("deferred free: every reaped thread's stack freed at a later dispatch after an ack round",
        k[0] == 5 + kChildren && k[1] == k[0] && k[2] == k[1] && k[3] >= 1);
  __atomic_store_n(&gStop, 1, __ATOMIC_RELEASE);
  BusyMs(50);
  // 5. The spawn guard.
  uint64_t mark0 = __atomic_load_n(&gSlotWindowBounds[1], __ATOMIC_ACQUIRE);
  bool g = DomNew(t, true, 1 << 20, &gGuardDom[0]) == kDomOk && DomNew(t, true, 1 << 20, &gGuardDom[1]) == kDomOk;
  SccTcb* ga = g ? SpawnIn(gGuardDom[0], &GuardAlloc, 6) : nullptr;
  SccTcb* gi = g ? SpawnIn(gGuardDom[1], &GuardInit, 7) : nullptr;
  __atomic_store_n(&gGo, 1, __ATOMIC_RELEASE);
  end = rdtsc() + Ms(1000);
  while (ga != nullptr && gi != nullptr && rdtsc() < end &&
         (ga->state != kThreadKilled || gi->state != kThreadKilled))
    BusyMs(5);
  uint64_t mark2 = __atomic_load_n(&gSlotWindowBounds[1], __ATOMIC_ACQUIRE);
  uint64_t kk[6];
  DomK5ThreadCounts(kk);
  auto* gt = reinterpret_cast<SccTcb*>(gGuardTcb & ~kColourMask);
  bool gok = ga != nullptr && gi != nullptr && ga->state == kThreadKilled && gi->state == kThreadKilled &&
             Load(&gProg[6]) == 1 && Load(&gProg[7]) == 1 && gGuardTcb != 0 && gt->state == kThreadAllocated &&
             mark2 - mark0 == 3 * kSlotStride && kk[5] == k[5] + 2;
  // Steps 3-4 for the two domains (step 1 is idempotent).
  gok = gok && DomKill(gGuardDom[0], gGuardDom[0], me) == kDomOk && DomKill(gGuardDom[1], gGuardDom[1], me) == kDomOk &&
        (gGuardDom[0]->hdr & 0xFF) == kDomDead && (gGuardDom[1]->hdr & 0xFF) == kDomDead;
  Check("spawn guard: alloc_tcb and thread_init for a dying new-thread domain park the caller as killed; "
        "no slot (alloc) and no stack (init) taken",
        gok);
  // 6. Self-kill, and a killer inside the subtree it kills.
  __atomic_store_n(&gGo, 0, __ATOMIC_RELEASE);
  DomRecord* x2c = nullptr;
  bool sk = DomNew(t, true, 1 << 20, &gKillDom[0]) == kDomOk && DomNew(t, true, 1 << 20, &gKillDom[1]) == kDomOk &&
            DomNew(gKillDom[1], true, 64 << 10, &x2c) == kDomOk;
  SccTcb* s1 = sk ? SpawnIn(gKillDom[0], &SelfKiller, 8) : nullptr;
  SccTcb* s2 = sk ? SpawnIn(x2c, &SelfKiller, 9) : nullptr;
  __atomic_store_n(&gGo, 1, __ATOMIC_RELEASE);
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
  // 7. Concurrent kill: D and its descendant C killed at once by this CPU and an AP.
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
    __atomic_store_n(&gApRound, r, __ATOMIC_RELEASE);
    for (uint32_t spin = 0; spin < (r % 4) * 50; ++spin) __asm__ volatile("pause");
    DomResult rp = DomKill(p, p, me);
    end = rdtsc() + Ms(2000);
    while (Load(&gApDone) != r && rdtsc() < end) __asm__ volatile("pause");
    k1 = rp == kDomOk && Load(&gApDone) == r && done0 != r;
    alldead = alldead && k1 && DomTestCountState(p, kDomAlive) == 0 && DomTestCountState(p, kDomDying) == 0 &&
              (m->hdr & 0xFF) == kDomDead && (q->hdr & 0xFF) == kDomAlive;
    ++rounds;
  }
  __atomic_store_n(&gApRound, ~uint64_t{0}, __ATOMIC_RELEASE);
  gDomKillPreStep3Hook = nullptr;
  Info("k1 rounds, pre-step-3 hook calls", rounds, Load(&gHookCalls));
  Check("concurrent kill: two CPUs kill D and its descendant C at once (16 rounds, chain 48 with fans and a give-link): every "
        "descendant DYING before either step 3; all DEAD after, the given M with them",
        k1 && alldead && rounds == kRounds && Load(&gHookCalls) == 2 * kRounds && Load(&gHookBad) == 0);
  if (!ap) DisplayString("domains: K5 info: no AP (run with --smp 2 or more)\n");
  if (gFailed == 0) {
    DisplayString("domains: K5 self-test ok\n");
  } else {
    DisplayString("domains: K5 self-test FAILED (");
    DisplayUint64(gFailed);
    DisplayString(")\n");
  }
  reinterpret_cast<ExitFn>(const_cast<void*>(Routine(kSccRtExitProcess)))(gFailed);
}
