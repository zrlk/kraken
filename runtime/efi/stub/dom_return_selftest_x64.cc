/*
 * Kraken EFI stub, x86-64: the carve return self-test (build.sh DOM_RETURN_TEST=1, only in the DOMAINS marker
 * image; qemu_smoke.py --dom-ret-test), in place of the raw unit's main thread. The marker drives every cycle and
 * each generation's term runs the carve return (domain_x64.cc, DomReturnCarves); this file begins and ends none.
 * Each arm makes a test parent P and a child C (budget bC), kills C and watches the walks. The hooks
 * (debug.h, KRAKEN_DOM_RET_*) log each walk (its EXACT and start) and each return (the record, the amount and
 * the allocation epoch G after the publication), count every charge or refund that reaches a returned record
 * ("returned charged"), name test charge words for the marker's phase 2 and answer test device names. One
 * line per check, "dom ret test: <row>: ok" or ": FAILED", info lines "dom ret test info: ...", then
 * "dom ret test: done, failures <n>", and the unit exits with 0. A return that leaves zombie + reserved above
 * budget prints "dom ret test: invariant: zombie + reserved <= budget at a return: FAILED" at once (the next
 * walk then PANICs on that record).
 */
#include "debug.h"
#include "dom_alloc_x64.h"
#include "dom_ord_x64.h"
#include "domain_x64.h"
#include "marker_dom_x64.h"
#include "ord_x64.h"
#include "runtime_x64.h"
#include "stack_x64.h"
#include "thread_x64.h"
#include "windows_x64.h"
#include "x64.h"

extern uint64_t gTicksPerSecond;  // stub_x64.cc
SccTcb* KernelSpawnDetached(const void* entry, uint64_t arg);  // thread_x64.cc
[[noreturn]] KRAKEN_SCC_ABI void SccRtExitProcess(uint64_t status);  // runtime_x64.cc
uint64_t StackProbeTier2(SccTcb* t);  // stack_x64.cc: a fresh thread moved onto a charged tier-2 reservation
// dom_alloc_x64.cc's and domain_x64.cc's test entry points.
uint64_t DomRetTestAdmit(DomRecord* r, uint64_t n);
uint64_t DomRetTestClaim(DomRecord* r);
void DomRetTestDecide(DomRecord* r, uint64_t e);
void DomRetTestWord(const DomRecord* r, uint64_t p, uint64_t out[2]);
uint64_t DomRetTestPages(const DomRecord* d);
void DomTestDropAllowance();  // dom_alloc_x64.cc: this CPU's allowance back to its record
bool DomRetTestK2(DomRecord* d, uint64_t out[3]);

namespace {
constexpr unsigned kHeaderNShift = 8;
constexpr uint64_t kTcbHeader = 3 | (kSccTcbFieldBytes / 8 + 1) << kHeaderNShift;
constexpr uint64_t kObjTag = 7;  // a header's low 3 bits, as the marker tests them (marktrace_x64.h)
constexpr uint64_t kO64 = 64;    // a 7-word scalar object's 16-rounded bytes
constexpr uint64_t kCharge = 16 << 10;  // a thread-free test charge
using ReserveFn = KRAKEN_SCC_ABI uint64_t (*)();
using AllocTcbFn = KRAKEN_SCC_ABI uint64_t (*)(uint64_t, uint64_t);
using InitFn = KRAKEN_SCC_ABI uint64_t (*)(uint64_t);
using SpawnFn = KRAKEN_SCC_ABI int64_t (*)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
using ParkFn = KRAKEN_SCC_ABI void (*)();
using UnparkFn = KRAKEN_SCC_ABI void (*)(uint64_t);
using ExitThreadFn = KRAKEN_SCC_ABI void (*)();
template <typename F>
F Routine(uint64_t n) {
  return reinterpret_cast<F>(const_cast<void*>(gKabi.routine[n]));
}

uint32_t gFailed = 0;
void Check(const char* what, bool ok) {
  DisplayString("dom ret test: ");
  DisplayString(what);
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
  if (!ok) ++gFailed;
}
void Info(const char* what, uint64_t a, uint64_t b) {
  DisplayString("dom ret test info: ");
  DisplayString(what);
  DisplayString(" ");
  DisplayUint64(a);
  DisplayString(" ");
  DisplayUint64(b);
  DisplayString("\n");
}
uint64_t Ld(const uint64_t* p) { return OrdLoad64(p); }
uint64_t Ms(uint64_t ms) { return gTicksPerSecond / 1000 * ms; }
void BusyMs(uint64_t ms) {
  const uint64_t end = rdtsc() + Ms(ms);
  while (rdtsc() < end) cpu_relax();
}
SccTcb* Self() {
  SccTcb* t;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(t));
  return t;
}
uint64_t Epoch() {
  uint64_t c[6];
  DomPubCounts(c);
  return c[0];
}
uint64_t Room(const DomRecord* r) {
  const uint64_t b = Ld(&r->budget), s = DomBrakeSum(r), res = Ld(&r->reserved);
  return s <= b && res <= b - s ? b - s - res : 0;
}
uint64_t Zombie(const DomRecord* r) { return Ld(&r->zombie); }

// ---- The hooks' state (written by the flipper's walk and every charging CPU) ----
constexpr uint32_t kLog = 512, kRet = 256, kWalkLog = 1024;
struct Ret {
  uint64_t name, amt, g, walk;
};
Ret gLog[kLog];
uint64_t gLogN = 0;                 // entries published (OrdStore64 after the entry)
uint64_t gRet[kRet], gRetN = 0;     // returned records' names (each once)
uint64_t gCharged = 0;              // charges and refunds that reached a returned record
uint64_t gWalkN = 0, gWalkEnds = 0;  // walks begun (the index of the current one) and ended
uint64_t gWalkExact[kWalkLog], gWalkStart[kWalkLog];
uint64_t gInvBad = 0;               // returns that left zombie + reserved above budget
uint64_t gWord[4] = {};             // the test's charge words (phase 2 names each)
uint64_t gDev[4] = {};              // the test's device names

bool Returned(uint64_t name) {
  for (uint64_t i = 0, n = Ld(&gRetN); i < n; ++i)
    if (Ld(&gRet[i]) == name) return true;
  return false;
}
// The walk index of r's first return at or after walk w0 (0: none), and its amount and G.
uint64_t ReturnOf(const DomRecord* r, uint64_t w0, uint64_t* amt = nullptr, uint64_t* g = nullptr) {
  for (uint64_t i = 0, n = Ld(&gLogN); i < n; ++i) {
    if (gLog[i].name == DomNameOf(r) && gLog[i].walk >= w0) {
      if (amt != nullptr) *amt = gLog[i].amt;
      if (g != nullptr) *g = gLog[i].g;
      return gLog[i].walk;
    }
  }
  return 0;
}
// Waits until k more walks have ended (60 s bound); false on the bound.
bool WaitWalks(uint64_t k) {
  const uint64_t want = Ld(&gWalkEnds) + k, end = rdtsc() + Ms(60000);
  while (Ld(&gWalkEnds) < want) {
    if (rdtsc() > end) return false;
    BusyMs(1);
  }
  return true;
}
// Waits until the epoch is at least e (60 s bound); false on the bound.
bool WaitEpoch(uint64_t e) {
  const uint64_t end = rdtsc() + Ms(60000);
  while (Epoch() < e) {
    if (rdtsc() > end) return false;
    BusyMs(1);
  }
  return true;
}
// The index of the first walk of a generation that started after start s (waited for, 60 s bound); 0 on the bound.
uint64_t WaitGenAfter(uint64_t s) {
  const uint64_t end = rdtsc() + Ms(60000);
  for (uint64_t i = 1;; ) {
    const uint64_t e = Ld(&gWalkEnds);
    for (i = e > kWalkLog ? e - kWalkLog + 1 : 1; i <= e; ++i)
      if (gWalkStart[i % kWalkLog] > s) return i;
    if (rdtsc() > end) return 0;
    BusyMs(1);
  }
}
// Waits until r is returned (at most k walks); its walk index, 0 if not.
uint64_t WaitReturn(const DomRecord* r, uint64_t w0, uint64_t k) {
  for (uint64_t i = 0; i < k; ++i) {
    if (uint64_t w = ReturnOf(r, w0)) return w;
    if (!WaitWalks(1)) return 0;
  }
  return ReturnOf(r, w0);
}
void SetSlot(uint64_t* a, uint64_t name) {
  for (uint32_t i = 0; i < 4; ++i)
    if (Ld(&a[i]) == 0) {
      OrdStore64(&a[i], name);
      return;
    }
  PANIC("dom ret test: no free test slot");
}
void ClearSlot(uint64_t* a, uint64_t name) {
  for (uint32_t i = 0; i < 4; ++i)
    if (Ld(&a[i]) == name) OrdStore64(&a[i], 0);
}
// A thread-free test charge on r, named by a test charge word (so r stays reached), and its end.
bool ChargeOn(DomRecord* r) {
  SetSlot(gWord, DomNameOf(r));
  return DomRecordCharge(DomNameOf(r), kCharge) == kDomAdmitOk;
}
void ChargeOff(DomRecord* r) {
  DomRecordRefund(DomNameOf(r), kCharge);
  ClearSlot(gWord, DomNameOf(r));
}
}  // namespace

void DomRetTestTouch(uint64_t name) {
  if (name == 0 || Ld(&gRetN) == 0) return;
  if (Returned(name & kDomRecordAddrMask)) Xadd64(&gCharged, 1);
}
void DomRetTestWalk(bool exact) {
  const uint64_t w = Ld(&gWalkN) + 1;
  gWalkExact[w % kWalkLog] = exact ? 1 : 0;
  gWalkStart[w % kWalkLog] = MarkDomStart();
  OrdStore64(&gWalkN, w);
}
void DomRetTestWalkEnd() { OrdStore64(&gWalkEnds, Ld(&gWalkN)); }
void DomRetTestReturned(const DomRecord* r, uint64_t amt, uint64_t g) {
  const uint64_t n = Ld(&gLogN);
  if (n < kLog) {
    gLog[n] = Ret{DomNameOf(r), amt, g, Ld(&gWalkN)};
    OrdStore64(&gLogN, n + 1);
  }
  if (!Returned(DomNameOf(r))) {
    const uint64_t k = Ld(&gRetN);
    if (k >= kRet) PANIC("dom ret test: the returned table is full");
    OrdStore64(&gRet[k], DomNameOf(r));
    OrdStore64(&gRetN, k + 1);
  }
  const uint64_t b = Ld(&r->budget), z = Ld(&r->zombie), res = Ld(&r->reserved);
  if (res > b || z > b - res) {
    Xadd64(&gInvBad, 1);
    DisplayString("dom ret test: invariant: zombie + reserved <= budget at a return: FAILED\n");
  }
}
void DomRetTestWords(void (*f)(uint64_t name)) {
  for (uint64_t& w : gWord)
    if (const uint64_t v = Ld(&w)) f(v);
}
bool DomRetTestDevice(uint64_t name) {
  for (uint64_t& d : gDev)
    if (Ld(&d) == name) return true;
  return false;
}
uint64_t DomRetTestCharged() { return Ld(&gCharged); }

namespace {
// ---- The threaded arm's helpers (as dom_pub_selftest_x64.cc's) ----
[[noreturn]] void ExitSelf() {
  OrdStore64(&Self()->exited, 1);
  Routine<ExitThreadFn>(kSccRtExitThread)();
  for (;;) {
  }
}
[[noreturn]] void ParkForever() {
  for (;;) Routine<ParkFn>(kSccRtPark)();
}
[[noreturn]] KRAKEN_SCC_ABI void ThreadExit(uint64_t) { ExitSelf(); }
// The partner of the wait for the deferred stack free: each of its parks and the main thread's is a
// switch, so a CPU running either dispatches again.
SccTcb* gMain = nullptr;
uint64_t gPartnerStop = 0;
[[noreturn]] KRAKEN_SCC_ABI void Partner(uint64_t) {
  for (;;) {
    Routine<ParkFn>(kSccRtPark)();
    if (Ld(&gPartnerStop) != 0) ParkForever();
    Routine<UnparkFn>(kSccRtUnpark)(reinterpret_cast<uint64_t>(gMain));
  }
}
void SwitchWait(SccTcb* partner) {
  BusyMs(2);
  Routine<UnparkFn>(kSccRtUnpark)(reinterpret_cast<uint64_t>(partner));
  Routine<ParkFn>(kSccRtPark)();
}
// A thread with HOME = home, its slot, first stack and tier-2 reservation charged there.
SccTcb* SpawnCharged(DomRecord* home, KRAKEN_SCC_ABI void (*f)(uint64_t)) {
  SccTcb* me = Self();
  const uint64_t old = Ld(&me->home);
  OrdStore64(&me->home, DomNameOf(home));
  Routine<ReserveFn>(kSccRtThreadReserve)();
  const uint64_t tcb = Routine<AllocTcbFn>(kSccRtAllocTcb)(kTcbHeader, 1);
  SccTcb* t = reinterpret_cast<SccTcb*>(tcb & ~kColourMask);
  Routine<InitFn>(kSccRtThreadInit)(tcb);
  const uint64_t top = StackProbeTier2(t);
  const int64_t r = top != 0 ? Routine<SpawnFn>(kSccRtSpawn)(tcb, top, reinterpret_cast<uint64_t>(f), 0, 0, 0) : 0;
  OrdStore64(&me->home, old);
  return r > 0 ? t : nullptr;
}
// This thread's ACTING := d (nullptr: back to HOME), its allowance given back, so the next refill charges d.
void Wear(DomRecord* d) {
  OrdStore64(&Self()->acting, d != nullptr ? DomNameOf(d) : 0);
  DomTestDropAllowance();
}
// Garbage under the current record r: bytes worth of 64-byte objects kept nowhere, each made and dropped with
// interrupts masked, so this kernel-code thread holds no unit object across an interrupt-enabled point (and, in a
// collecting image, refills only masked: runtime_x64.cc, Place).
bool Garbage(const DomRecord* r, uint64_t bytes) {
  for (uint64_t b = 0; b < bytes; b += kO64) {
    if (Room(r) < kO64 + kDomAllowanceFloor) return false;
    const uint64_t fl = IrqSaveCli();
    const bool made = SccRtAlloc(kObjTag | uint64_t{7} << kHeaderNShift, 1, 8) != 0;
    IrqRestore(fl);
    if (!made) return false;
  }
  return true;
}

SccTcb* gMe = nullptr;
DomRecord* gRoot = nullptr;
// A test parent of budget b under the root, and a child of it of budget bc; false if either was refused.
bool Make(uint64_t b, uint64_t bc, DomRecord** p, DomRecord** c) {
  return DomNew(gRoot, true, b, p) == kDomOk && DomNew(*p, true, bc, c) == kDomOk;
}
bool Kill(DomRecord* c) { return DomKill(c, c, gMe) == kDomOk; }

// ---- The arms ----
// loop: 64 rounds of a child made, killed and returned.
void ArmLoop() {
  DomRecord* p = nullptr;
  bool ok = DomNew(gRoot, true, 1 << 20, &p) == kDomOk;
  const uint64_t before = ok ? Room(p) : 0, pages0 = ok ? DomRetTestPages(p) : 0, n0 = Ld(&gLogN);
  bool k2 = true;
  uint32_t rounds = 0;
  for (; ok && rounds < 64; ++rounds) {
    DomRecord* c = nullptr;
    const uint64_t w0 = Ld(&gWalkN) + 1;
    ok = DomNew(p, true, 64 << 10, &c) == kDomOk && Kill(c) && WaitReturn(c, w0, 8) != 0;
    uint64_t k[3];
    if (ok && (!DomRetTestK2(p, k) || Zombie(c) != (64 << 10))) {
      if (k2) Info("loop: reserved, carve sum", k[0], k[1]);
      k2 = false;
    }
  }
  const uint64_t after = ok ? Room(p) : 0, dpages = ok ? DomRetTestPages(p) - pages0 : 0;
  Info("loop: Room(P) before, after", before, after);
  Info("loop: rounds, pages made", rounds, dpages);
  Info("loop: returns logged", Ld(&gLogN) - n0, 0);
  Check("loop: 64 children returned, Room(P) back but for P's new pages, both invariants after every return",
        ok && rounds == 64 && after == before - kDomPageBytes * dpages && Ld(&gLogN) - n0 >= 64 && k2);
}

// charge: a thread-free test charge on C until its refund.
void ArmCharge() {
  DomRecord *p = nullptr, *c = nullptr;
  bool ok = Make(512 << 10, 64 << 10, &p, &c) && ChargeOn(c) && Kill(c);
  const uint64_t w0 = Ld(&gWalkN) + 1;
  ok = ok && WaitWalks(4);
  const bool none = ReturnOf(c, w0) == 0 && Zombie(c) == 0;
  ChargeOff(c);
  const uint64_t s0 = MarkDomStart(), wa = ok ? WaitGenAfter(s0) : 0, w = ReturnOf(c, w0);
  Info("charge: the return's walk, the first generation's after the refund", w, wa);
  Check("charge: no return while charged, the return by the first generation after the refund",
        ok && none && wa != 0 && w != 0 && w <= wa && Zombie(c) == (64 << 10));
}

// threaded: C's only thread exits and is reaped (its stacks freed); C keeps its slot's charge.
void ArmThreaded() {
  DomRecord *p = nullptr, *c = nullptr;
  bool ok = Make(512 << 10, 256 << 10, &p, &c);
  SccTcb* t = ok ? SpawnCharged(c, &ThreadExit) : nullptr;
  ok = ok && t != nullptr;
  gMain = gMe;
  SccTcb* partner = ok ? KernelSpawnDetached(reinterpret_cast<const void*>(&Partner), 0) : nullptr;
  ok = ok && partner != nullptr;
  const uint64_t end = rdtsc() + Ms(30000);
  while (ok && Ld(&c->held) != DomSlotChargeBytes() && rdtsc() < end) SwitchWait(partner);
  if (partner != nullptr) {
    OrdStore64(&gPartnerStop, 1);
    Routine<UnparkFn>(kSccRtUnpark)(reinterpret_cast<uint64_t>(partner));
  }
  ok = ok && Ld(&c->held) == DomSlotChargeBytes() && WaitWalks(2) && Kill(c);
  const uint64_t r0 = Room(p), w0 = Ld(&gWalkN) + 1;
  bool stays = true;
  for (uint32_t i = 0; ok && i < 8; ++i) {
    ok = WaitWalks(1);
    if (ReturnOf(c, w0) != 0 || Zombie(c) != 0 || Ld(&c->held) != DomSlotChargeBytes() || Room(p) != r0) stays = false;
  }
  Info("threaded: held(C), slot charge", Ld(&c->held), DomSlotChargeBytes());
  Info("threaded: Room(P) after the kill, now", r0, Room(p));
  Check("threaded: no return in 8 generations, held(C) the slot's charge, Room(P) as after the kill", ok && stays);
}

// open: C admits heap bytes in epoch E_p and is killed in it; returned exactly where E_p + 2 <= G first holds.
void ArmOpen() {
  bool done = false;
  for (uint32_t tries = 0; !done && tries < 3; ++tries) {
    DomRecord *p = nullptr, *c = nullptr;
    if (!Make(512 << 10, 256 << 10, &p, &c)) break;
    Wear(c);
    const uint64_t ep = Epoch();
    const bool made = Garbage(c, 8 << 10);
    Wear(nullptr);
    if (!made || Epoch() != ep || !Kill(c) || Epoch() != ep) {
      Info("open: the epoch moved, try", tries, 0);
      continue;
    }
    done = true;
    uint64_t g = 0;
    const uint64_t w = WaitReturn(c, 1, 8);
    ReturnOf(c, 1, nullptr, &g);
    Info("open: E_p + 2, G of the return", ep + 2, g);
    Check("open: C returned in exactly the first generation with E_p + 2 <= G", w != 0 && g == ep + 2);
  }
  if (!done) Check("open: C returned in exactly the first generation with E_p + 2 <= G", false);
}

// late: an admission to the dead C through the admission writer, then C otherwise returnable at once.
void ArmLate() {
  bool done = false;
  for (uint32_t tries = 0; !done && tries < 3; ++tries) {
    DomRecord *p = nullptr, *c = nullptr;
    if (!Make(512 << 10, 64 << 10, &p, &c)) break;
    SetSlot(gDev, DomNameOf(c));
    if (!Kill(c) || !WaitWalks(2)) break;
    const uint64_t e = DomRetTestAdmit(c, 16);
    uint64_t word[2];
    DomRetTestWord(c, e, word);
    ClearSlot(gDev, DomNameOf(c));
    if (Epoch() != e) {
      Info("late: the epoch moved, try", tries, 0);
      continue;
    }
    done = true;
    uint64_t g = 0;
    const uint64_t w = WaitReturn(c, 1, 8);
    ReturnOf(c, 1, nullptr, &g);
    Info("late: the half written, alloc", word[0], word[1]);
    Info("late: E + 2, G of the return", e + 2, g);
    Check("late: C returned in exactly the first generation with E + 2 <= G", w != 0 && g == e + 2);
  }
  if (!done) Check("late: C returned in exactly the first generation with E + 2 <= G", false);
}

// inflight: a half claimed and left undecided over a nonzero word: no return until decided.
void ArmInflight() {
  bool done = false;
  for (uint32_t tries = 0; !done && tries < 3; ++tries) {
    DomRecord *p = nullptr, *c = nullptr;
    if (!Make(512 << 10, 64 << 10, &p, &c)) break;
    SetSlot(gDev, DomNameOf(c));
    if (!Kill(c) || !WaitWalks(2)) break;
    const uint64_t e0 = DomRetTestAdmit(c, 16);
    if (!WaitEpoch(e0 + 2)) break;
    const uint64_t e = DomRetTestClaim(c);
    if (e != e0 + 2) {
      DomRetTestDecide(c, e);
      ClearSlot(gDev, DomNameOf(c));
      Info("inflight: the epoch moved past E0 + 2, try", tries, e);
      continue;
    }
    done = true;
    uint64_t word[2];
    DomRetTestWord(c, e, word);
    ClearSlot(gDev, DomNameOf(c));
    const uint64_t w0 = Ld(&gWalkN) + 1;
    const bool waited = WaitWalks(3);
    const bool none = ReturnOf(c, w0) == 0 && Zombie(c) == 0;
    DomRetTestDecide(c, e);
    uint64_t word2[2];
    DomRetTestWord(c, e, word2);
    const uint64_t s0 = MarkDomStart(), wa = WaitGenAfter(s0), w = ReturnOf(c, w0);
    Info("inflight: the half claimed, alloc", word[0], word[1]);
    Info("inflight: the half decided, alloc", word2[0], word2[1]);
    Info("inflight: the return's walk, the first generation's after the decision", w, wa);
    Check("inflight: no return while the claim is undecided, the return by the first generation after the decision",
          waited && none && word[1] != 0 && wa != 0 && w != 0 && w <= wa);
  }
  if (!done) Check("inflight: no return while the claim is undecided, the return by the first generation after the decision",
                   false);
}

// device: a test device name on C until its release.
void ArmDevice() {
  DomRecord *p = nullptr, *c = nullptr;
  bool ok = Make(512 << 10, 64 << 10, &p, &c);
  if (ok) SetSlot(gDev, DomNameOf(c));
  ok = ok && Kill(c);
  const uint64_t w0 = Ld(&gWalkN) + 1;
  ok = ok && WaitWalks(4);
  const bool none = ReturnOf(c, w0) == 0 && Zombie(c) == 0;
  if (c != nullptr) ClearSlot(gDev, DomNameOf(c));
  const uint64_t s0 = MarkDomStart(), wa = ok ? WaitGenAfter(s0) : 0, w = ok ? ReturnOf(c, w0) : 0;
  Info("device: the return's walk, the first generation's after the release", w, wa);
  Check("device: no return while a device names C, the return by the first generation after the release",
        ok && none && wa != 0 && w != 0 && w <= wa && Zombie(c) == (64 << 10));
}

// inexact: C otherwise returnable as an INEXACT generation is forced (an uncharged charge).
void ArmInexact() {
  bool done = false;
  for (uint32_t tries = 0; !done && tries < 3; ++tries) {
    DomRecord *p = nullptr, *c = nullptr;
    if (!Make(512 << 10, 64 << 10, &p, &c)) break;
    SetSlot(gDev, DomNameOf(c));
    if (!Kill(c) || !WaitWalks(2)) break;
    const uint64_t w1 = Ld(&gWalkN) + 1;
    MarkDomCharge(0, 16);
    ClearSlot(gDev, DomNameOf(c));
    const uint64_t w = WaitReturn(c, w1, 6);
    uint64_t inexact_before = 0;
    bool returned_inexact = false;
    for (uint64_t i = w1; w != 0 && i <= w; ++i) {
      Info("inexact: walk EXACT, C returned in it", gWalkExact[i % kWalkLog], i == w ? 1 : 0);
      if (gWalkExact[i % kWalkLog] == 0) {
        if (i == w) returned_inexact = true;
        else ++inexact_before;
      }
    }
    if (w != 0 && inexact_before == 0 && !returned_inexact) {
      Info("inexact: no INEXACT walk before the return, try", tries, w - w1 + 1);
      continue;
    }
    done = true;
    Info("inexact: INEXACT walks before the return, walks to it", inexact_before, w != 0 ? w - w1 + 1 : 0);
    Check("inexact: nothing returned in an INEXACT generation, C returned in the first EXACT one after",
          w != 0 && !returned_inexact && inexact_before >= 1 && gWalkExact[w % kWalkLog] == 1);
  }
  if (!done) Check("inexact: nothing returned in an INEXACT generation, C returned in the first EXACT one after", false);
}

// nested: G (child of C, a slot on C's page) holds a test charge; C is killed (G with it).
void ArmNested() {
  DomRecord *p = nullptr, *c = nullptr, *g = nullptr;
  constexpr uint64_t bC = 256 << 10, bG = 64 << 10;
  bool ok = DomNew(gRoot, true, 1 << 20, &p) == kDomOk;
  const uint64_t before = ok ? Room(p) : 0, pages0 = ok ? DomRetTestPages(p) : 0;
  ok = ok && DomNew(p, true, bC, &c) == kDomOk && DomNew(c, true, bG, &g) == kDomOk && ChargeOn(g) && Kill(c);
  const uint64_t w0 = Ld(&gWalkN) + 1;
  bool none = true;
  for (uint32_t i = 0; ok && i < 6; ++i) {
    ok = WaitWalks(1);
    const bool cause = Ld(&c->cepoch) == MarkDomStart() + 1;
    if (ReturnOf(c, w0) != 0 || ReturnOf(g, w0) != 0 || Zombie(c) != 0 || Zombie(g) != 0) none = false;
    Info("nested: cepoch(C) is the tag, zombie(C)", cause ? 1 : 0, Zombie(c));
  }
  Check("nested held: neither G nor C returned while G is charged", ok && none);
  if (g != nullptr) ChargeOff(g);
  const uint64_t s0 = MarkDomStart(), pc = c != nullptr ? DomRetTestPages(c) : 0;
  const uint64_t wa = ok ? WaitGenAfter(s0) : 0;  // the first generation after the refund; the second is wa + 1
  for (uint32_t i = 0; ok && wa != 0 && i < 3; ++i) {  // the generation of wa, then at most two more walks to wa + 1
    Info("nested: Room(P), zombie(C)", Room(p), Zombie(c));
    Info("nested: pages(C), pages made by P", DomRetTestPages(c), DomRetTestPages(p) - pages0);
    if (Ld(&gWalkEnds) >= wa + 1 || !WaitWalks(1)) break;
  }
  const uint64_t w1 = w0, wc = ReturnOf(c, w1), wg = ReturnOf(g, w1);
  const uint64_t dp = ok ? DomRetTestPages(p) - pages0 : 0;
  Info("nested: zombie(G), zombie(C)", Zombie(g), Zombie(c));
  Info("nested: pages(C), pages made by P", pc, dp);
  Info("nested: Room(P) before, now", before, ok ? Room(p) : 0);
  Info("nested: G's, C's first return walk", wg, wc);
  Info("nested: the first generation's walk after the refund, walks ended", wa, Ld(&gWalkEnds));
  Check("nested after: by the second generation after the refund, zombie(G) = bG, zombie(C) = bC - 4 KiB x pages(C), "
        "Room(P) as declared",
        ok && wa != 0 && Ld(&gWalkEnds) >= wa + 1 && Zombie(g) == bG && Zombie(c) == bC - kDomPageBytes * pc &&
            wg != 0 && wc != 0 && wg <= wa + 1 && Room(p) == before - kDomPageBytes * pc - kDomPageBytes * dp);
}
}  // namespace

KRAKEN_SCC_ABI void DomReturnSelfTestMain(SccTcb* me, const SccStartBlock*) {
  gMe = me;
  gRoot = DomRecordOfName(Ld(&me->home));
  const bool made = gRoot != nullptr && WaitWalks(2);
  Check("setup: the root and the marker's walks", made);
  if (made) {
    ArmLoop();
    ArmCharge();
    ArmThreaded();
    ArmOpen();
    ArmLate();
    ArmInflight();
    ArmDevice();
    ArmInexact();
    ArmNested();
    WaitWalks(2);
    Check("invariant: zombie + reserved <= budget at every return", Ld(&gInvBad) == 0);
    Info("charged: returned charged, records returned", Ld(&gCharged), Ld(&gRetN));
    Info("log: returns logged, the log's size (a full log makes later rows FAIL)", Ld(&gLogN), kLog);
    Check("charged: no charge or refund reached a returned record", Ld(&gCharged) == 0);
  }
  DisplayString("dom ret test: done, failures ");
  DisplayUint64(gFailed);
  DisplayString("\n");
  SccRtExitProcess(0);
}
