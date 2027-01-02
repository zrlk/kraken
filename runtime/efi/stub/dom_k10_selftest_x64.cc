/*
 * Kraken EFI stub, x86-64: the DOMAINS K10a self-test (build.sh DOMAINS=1
 * DOM_SELFTEST=5; qemu_smoke.py --dom-test 5), in place of the raw unit's
 * main thread, after the boot self-test (K1-K3). The handle routines
 * (dom_k10_x64.h; t6 = build is K10b):
 * t1 placement, t2 the one decoder's refusals, t3 give's two handles and
 * its authority, t4/t4b grow's parent authority (HOME, never ACTING), t5
 * spawn h_D (HOME = D; a kill of D stops it, the non-member spawner
 * survives) and p3, t5b a kill of D landing between spawn's ALIVE test
 * and alloc_tcb's guard, t7 a kill from inside the subtree, and
 * isDead/mine.
 * Helper threads whose HOME is a chosen domain are made with K5's stand-in
 * (the spawner wears the domain's HOME for a plain spawn), so that only t5
 * depends on DomKSpawn. One line per check, "domains: K10: <check>: ok" or
 * ": FAILED", then "domains: K10 self-test ok" or "... FAILED (n)", and the
 * exit status (the failures). With a root budget too small for T (64 MiB),
 * only "domains: K10 self-test SKIP (root budget N < M)" and status 0x100.
 * Negative controls: DOM_NEG=handle_no_bit3
 * (KRAKEN_DOM_NEG=1: the decoder accepts name words; t2's name-word check
 * and t3 must FAIL), DOM_NEG=spawn_home_self (2: spawn h_D gives the
 * spawner's HOME; t5 must FAIL), DOM_NEG=guard_no_target (3: the spawn
 * guard ignores the target clause and parks a live spawner; t5b must
 * FAIL). K10b-2a: t7a-t7c, refused refills inside a build
 * (the refill goes to D or to HOME); DOM_NEG=build_brake_home (7: a dying D's
 * refill is not moved to HOME; t7b must FAIL).
 */
#include <stddef.h>  // clang's own header: offsetof

#include "debug.h"
#include "dom_alloc_x64.h"  // DomAllocCharge, kDomLargeBytes
#include "dom_k10_x64.h"
#include "domain_x64.h"
#include "heap_x64.h"  // kRunThreshold
#include "ord_x64.h"  // IrqSaveCli, IrqRestore
#include "runtime_x64.h"
#include "stack_x64.h"  // kDomBuildMax
#include "thread_x64.h"
#include "windows_x64.h"  // kColourMask
#include "x64.h"
#include "x64_mmu.h"  // AllocatePages
#include "zero_x64.h"  // ZeroNewBlock, ZeroRun: the refills with the zero wait

extern uint64_t gTicksPerSecond;           // stub_x64.cc
extern "C" uint64_t gSlotWindowBounds[2];  // runtime_x64.cc
void DomTestDropAllowance();               // dom_alloc_x64.cc: this CPU's allowance back to its record

namespace {
constexpr unsigned kHeaderNShift = 8;
constexpr uint64_t kHeader = 3 | (kSccTcbFieldBytes / 8 + 1) << kHeaderNShift;
using ReserveFn = KRAKEN_SCC_ABI uint64_t (*)();
using AllocTcbFn = KRAKEN_SCC_ABI uint64_t (*)(uint64_t, uint64_t);
using InitFn = KRAKEN_SCC_ABI uint64_t (*)(uint64_t);
using SpawnFn = KRAKEN_SCC_ABI int64_t (*)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
using ExitThreadFn = KRAKEN_SCC_ABI void (*)();
using ExitFn = KRAKEN_SCC_ABI void (*)(uint64_t);
template <typename F>
F Routine(uint64_t n) {
  return reinterpret_cast<F>(const_cast<void*>(gKabi.routine[n]));
}

uint32_t gFailed = 0;
void Check(const char* what, bool ok) {
  DisplayString("domains: K10: ");
  DisplayString(what);
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
  if (!ok) ++gFailed;
}
void Info(const char* what, uint64_t a, uint64_t b) {
  DisplayString("domains: K10 info: ");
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
void Set(uint64_t* p, uint64_t v) { OrdStore64(p, v); }
void Bump(uint64_t* p) { Xadd64(p, 1); }
uint8_t St(const DomRecord* r) { return OrdLoad64(&r->hdr) & 0xFF; }
uint64_t H(const DomRecord* r) { return DomHandleOf(r); }
uint64_t CreatorOf(const DomRecord* r) {
  return reinterpret_cast<const DomSlabPage*>(DomNameOf(r) & ~(kDomPageBytes - 1))->creator;
}
bool IsElse(DomKRes r, DomResult why) { return r.ok == 0 && r.word == why; }
DomRecord* Kid(DomRecord* p, bool strict, uint64_t budget) {
  DomRecord* c = nullptr;
  return DomNew(p, strict, budget, &c) == kDomOk ? c : nullptr;
}

// K5's stand-in for spawn h_D (dom_kill_selftest_x64.cc SpawnIn): a plain
// spawn while the spawner wears d's HOME (K3: the child inherits it).
SccTcb* SpawnIn(DomRecord* d, KRAKEN_SCC_ABI void (*f)(uint64_t), uint64_t arg) {
  SccTcb* me = Self();
  uint64_t old = Load(&me->home);
  Set(&me->home, DomNameOf(d));
  Routine<ReserveFn>(kSccRtThreadReserve)();
  uint64_t tcb = Routine<AllocTcbFn>(kSccRtAllocTcb)(kHeader, 1);
  uint64_t top = Routine<InitFn>(kSccRtThreadInit)(tcb);
  int64_t r = Routine<SpawnFn>(kSccRtSpawn)(tcb, top, reinterpret_cast<uint64_t>(f), arg, 0, 0);
  Set(&me->home, old);
  return r > 0 ? reinterpret_cast<SccTcb*>(tcb & ~kColourMask) : nullptr;
}
[[noreturn]] void ExitSelf() {
  Set(&Self()->exited, 1);
  Routine<ExitThreadFn>(kSccRtExitThread)();
  for (;;) {
  }
}
[[noreturn]] KRAKEN_SCC_ABI void Noop(uint64_t) { ExitSelf(); }

// A helper: runs fn on a thread whose HOME is the domain it was spawned in.
struct Agent {
  void (*fn)(SccTcb* self);
  uint64_t done;
};
[[noreturn]] KRAKEN_SCC_ABI void AgentMain(uint64_t a) {
  auto* ag = reinterpret_cast<Agent*>(a);
  ag->fn(Self());
  Set(&ag->done, 1);
  ExitSelf();
}
bool RunIn(DomRecord* d, Agent* ag) {
  if (d == nullptr || SpawnIn(d, &AgentMain, reinterpret_cast<uint64_t>(ag)) == nullptr) return false;
  uint64_t end = rdtsc() + Ms(2000);
  while (Load(&ag->done) == 0 && rdtsc() < end) BusyMs(2);
  return Load(&ag->done) != 0;
}

DomRecord *gRoot, *gT, *gP, *gX, *gC;
// t1
DomKRes g1New, g1Here, g1Strict0;
SccTcb* g1Self;
void T1(SccTcb* self) {
  g1Self = self;
  g1New = DomKNew(self, H(gP), 1, 64 << 10);
  g1Here = DomKNewHere(self, 0, 0);
  g1Strict0 = DomKNew(self, H(gP), 1, 0);
}
// t3b
DomRecord *gQ4, *gM4, *gB4;
DomKRes g3bHome, g3bAuth;
void T3b(SccTcb* self) {
  g3bHome = DomKGive(self, H(gM4), H(gB4), 0);
  g3bAuth = DomKGive(self, H(gM4), H(gB4), H(gQ4));
}
// t4 / t4b
DomKRes g4[3], g4p, g4b, g4bHere;
DomKPair g4bMine;
DomRecord* g4bActing;
void T4(SccTcb* self) {
  g4[0] = DomKGrow(self, H(gC), 4096, 0);      // HOME X: no authority
  g4[1] = DomKGrow(self, H(gC), 4096, H(gC));  // h_D alone
  g4[2] = DomKGrow(self, H(gC), 4096, H(gP));  // h_P: the parent's authority
}
void T4p(SccTcb* self) { g4p = DomKGrow(self, H(gC), 4096, 0); }  // HOME P
void T4b(SccTcb* self) {
  Set(&self->acting, DomNameOf(gP));  // inside build h_P (the K10b stand-in)
  g4bActing = DomActingOf(self);
  g4b = DomKGrow(self, H(gC), 4096, 0);  // HOME X, ACTING P
  g4bMine = DomKMine(self, 0x5150);
  g4bHere = DomKNewHere(self, 0, 0);  // the bare form follows ACTING
  Set(&self->acting, 0);
}
// t5
DomRecord* gD;
DomKRes g5Spawn;
uint64_t gConfProg = 0, gDProg = 0, gStop5 = 0;
[[noreturn]] KRAKEN_SCC_ABI void DSpin(uint64_t) {
  for (;;) {
    Bump(&gDProg);
    if (Load(&gStop5) != 0) ExitSelf();
  }
}
[[noreturn]] KRAKEN_SCC_ABI void Conferrer(uint64_t) {
  g5Spawn = DomKSpawn(Self(), H(gD), reinterpret_cast<uint64_t>(&DSpin), 0, 0, 0);
  for (;;) {
    Bump(&gConfProg);
    if (Load(&gStop5) != 0) ExitSelf();
  }
}
DomKRes gIsDeadDying, gIsDeadNameDying;
uint64_t gHookCalls = 0;
void PreStep3(DomRecord* d) {
  if (d != gD) return;
  Bump(&gHookCalls);
  gIsDeadDying = DomKIsDead(Self(), H(gD));
  gIsDeadNameDying = DomKIsDeadName(Self(), DomNameOf(gD));
}
// t5b: gD5 dies between DomKSpawn's ALIVE test and alloc_tcb's guard.
DomRecord* gD5;
DomKRes g5bSpawn = {9, 9};
uint64_t g5bHook = 0, g5bReached = 0, g5bIdx[2], g5bMark[2], g5bAlloc[2];
// Slots below the mark that are published TCBs (a nonzero state; a slot a CPU's cache holds reads 0), and
// those of them still kThreadAllocated (never run).
uint64_t PublishedSlots(uint64_t* allocated) {
  const uint64_t hi = Load(&gSlotWindowBounds[1]);
  uint64_t n = 0, a = 0;
  for (uint64_t s = gSlotWindowBounds[0]; s < hi; s += kSlotStride) {
    const uint64_t st = Load(reinterpret_cast<const uint64_t*>(&reinterpret_cast<const SccTcb*>(s + kTcbPrefix)->state));
    n += st != 0;
    a += st == kThreadAllocated;
  }
  *allocated = a;
  return n;
}
void Mid5b(DomRecord* d) {
  gDomK10SpawnMidHook = nullptr;  // once
  Bump(&g5bHook);
  DomKill(d, d, Self());  // a holder of its handle elsewhere (the spawner's HOME X is outside it)
}
[[noreturn]] KRAKEN_SCC_ABI void Spawner5b(uint64_t) {
  Bump(&g5bReached);
  // The refused spawn's cost: thread_reserve's count (its return, the next
  // index, read before and after: +1 is this probe's own second call, so
  // the refused spawn took none) and the published slots (one more, and one
  // more never run: slots are never reused, for any thread).
  g5bIdx[0] = Routine<ReserveFn>(kSccRtThreadReserve)();
  g5bMark[0] = PublishedSlots(&g5bAlloc[0]);
  gDomK10SpawnMidHook = &Mid5b;
  g5bSpawn = DomKSpawn(Self(), H(gD5), reinterpret_cast<uint64_t>(&Noop), 0, 0, 0);
  g5bMark[1] = PublishedSlots(&g5bAlloc[1]);
  g5bIdx[1] = Routine<ReserveFn>(kSccRtThreadReserve)();
  Bump(&g5bReached);  // only if the guard did not park this thread
  ExitSelf();
}
// t7
DomRecord *gE, *gE2;
uint64_t g7Prog = 0, g7Go = 0;
DomKRes g7Res = {7, 7};
[[noreturn]] KRAKEN_SCC_ABI void InsideKiller(uint64_t) {
  // Only once main wears its own HOME again (SpawnIn wears E2's for the
  // spawn, and the spawn may yield to this thread: a kill then would make
  // main a victim; as K5's WaitGo).
  while (Load(&g7Go) == 0) __asm__ volatile("pause");
  Bump(&g7Prog);
  g7Res = DomKKill(Self(), H(gE));  // never returns: the caller is in E's subtree
  Bump(&g7Prog);
  for (;;) {
  }
}

// ---- K10b-1: build (t6) ----
using AllocFn = KRAKEN_SCC_ABI uint64_t (*)(uint64_t, uint64_t, uint64_t);
uint64_t Alloc0(const DomRecord* r) { return Load(&r->alloc[0]) + Load(&r->alloc[1]) + Load(&r->held); }
uint32_t Depth(SccTcb* t) { return DomBuildDepth(t); }
// A plain spawn (no stand-in: the spawner's own HOME and chain decide).
SccTcb* PlainSpawn(KRAKEN_SCC_ABI void (*f)(uint64_t), uint64_t arg) {
  Routine<ReserveFn>(kSccRtThreadReserve)();
  uint64_t tcb = Routine<AllocTcbFn>(kSccRtAllocTcb)(kHeader, 1);
  uint64_t top = Routine<InitFn>(kSccRtThreadInit)(tcb);
  int64_t r = Routine<SpawnFn>(kSccRtSpawn)(tcb, top, reinterpret_cast<uint64_t>(f), arg, 0, 0);
  return r > 0 ? reinterpret_cast<SccTcb*>(tcb & ~kColourMask) : nullptr;
}
DomRecord *gB6, *gE6, *gD6;
// t6b: a spawn inside build h_B makes a B thread; K4 charges its slot to B.
SccTcb* g6bKid = nullptr;
DomKRes g6bEnter;
DomKPair g6bExit;
uint64_t g6bActingIn = 0, g6bSlotRec = 0;
void T6b(SccTcb* self) {
  g6bEnter = DomKBuildEnter(self, H(gB6), 0);
  g6bActingIn = Load(&self->acting);
  g6bKid = PlainSpawn(&Noop, 0);
  if (g6bKid != nullptr) g6bSlotRec = Load(&g6bKid->kernel_spare2[5]);
  g6bExit = DomKBuildExit(self, H(gB6), 0x6b0);
}
// t6c/t6d/t6e: nested builds, `new` and mine inside f.
DomKRes g6cE, g6cD;
DomKPair g6cXd, g6cXe, g6eMine;
uint64_t g6cActIn = 0, g6cActMid = 0, g6cActOut = 0, g6dDelta = 0;
uint32_t g6cDepthIn = 0;
void T6c(SccTcb* self) {
  g6cE = DomKBuildEnter(self, H(gE6), 0);
  g6cD = DomKBuildEnter(self, H(gD6), 0);
  g6cActIn = Load(&self->acting);
  g6cDepthIn = Depth(self);
  DomTestDropAllowance();  // the caller's allowance back, so the objects below refill from D
  uint64_t a0 = Alloc0(gD6);
  for (uint32_t i = 0; i < 10; ++i) {  // each made and dropped masked: this kernel-code thread holds none of them
    const uint64_t fl = IrqSaveCli();
    Routine<AllocFn>(kSccRtAlloc)(1 | 7 << kHeaderNShift, 1, 4);
    IrqRestore(fl);
  }
  g6eMine = DomKMine(self, 0x6e);
  DomTestDropAllowance();  // D's allowance back, so alloc(D) rises by the objects only
  g6cXd = DomKBuildExit(self, H(gD6), 0x6c1);
  g6dDelta = Alloc0(gD6) - a0;
  g6cActMid = Load(&self->acting);
  g6cXe = DomKBuildExit(self, H(gE6), 0x6c2);
  g6cActOut = Load(&self->acting);
}
// t6f: D killed while an allocation-free f runs (the caller is outside D).
DomRecord* gF6;
DomKRes g6fEnter;
DomKPair g6fExit = {9, 9};
void T6f(SccTcb* self) {
  g6fEnter = DomKBuildEnter(self, H(gF6), 0);
  DomKill(gF6, gF6, self);  // a holder of h_F6 elsewhere: kill returns
  g6fExit = DomKBuildExit(self, H(gF6), 0x6f);
}
// t6g: the builder's HOME killed during f.
DomRecord *gG6h, *gG6d;
uint64_t g6gIn = 0;
[[noreturn]] KRAKEN_SCC_ABI void Builder6g(uint64_t) {
  DomKBuildEnter(Self(), H(gG6d), 0);
  Set(&g6gIn, 1);
  for (;;) __asm__ volatile("pause");
}
// t6h: exit at depth 0, exit with h not the chain top, a forged frame word.
DomKPair g6h0 = {9, 9}, g6hX = {9, 9};
uint64_t g6hAct0 = 9, g6hActX = 9;
uint32_t g6hDepthX = 9;
void T6h(SccTcb* self) {
  g6h0 = DomKBuildExit(self, H(gD6), 0x60);
  g6hAct0 = Load(&self->acting);
  DomKBuildEnter(self, H(gE6), 0);
  DomKBuildEnter(self, H(gD6), 0);
  // scc's frame copy names E (forged): exit(E) while the chain top is D.
  g6hX = DomKBuildExit(self, H(gE6), 0x61);
  g6hActX = Load(&self->acting);
  g6hDepthX = Depth(self);
}
// t6i: thread exit inside f at depth 2.
uint64_t g6iDone = 0;
SccTcb* g6iSelf = nullptr;
[[noreturn]] KRAKEN_SCC_ABI void Builder6i(uint64_t) {
  g6iSelf = Self();
  DomKBuildEnter(Self(), H(gE6), 0);
  DomKBuildEnter(Self(), H(gD6), 0);
  Set(&g6iDone, 1);
  ExitSelf();
}
// t6k: f kills D, then a plain spawn: the builder is not parked.
DomRecord* gK6;
uint64_t g6kRan = 0, g6kReached = 0;
SccTcb* g6kKid = nullptr;
DomKPair g6kExit = {9, 9};
[[noreturn]] KRAKEN_SCC_ABI void Kid6k(uint64_t) {
  Bump(&g6kRan);
  ExitSelf();
}
void T6k(SccTcb* self) {
  DomKBuildEnter(self, H(gK6), 0);
  DomKill(gK6, gK6, self);
  g6kKid = PlainSpawn(&Kid6k, 0);  // the guard: new home K6 (dying/dead) is not HOME; the spawner is not doomed
  Bump(&g6kReached);
  g6kExit = DomKBuildExit(self, H(gK6), 0x6a);
}
// t6l: the depth cap.
DomKRes g6l17 = {9, 9};
uint32_t g6lDepth16 = 0, g6lDepthEnd = 9;
uint64_t g6lActEnd = 9;
bool g6lAll = true;
void T6l(SccTcb* self) {
  for (uint32_t i = 0; i < kDomBuildMax; ++i) g6lAll = g6lAll && DomKBuildEnter(self, H(gD6), 0).ok == 1;
  g6lDepth16 = Depth(self);
  g6l17 = DomKBuildEnter(self, H(gD6), 0);
  for (uint32_t i = 0; i < kDomBuildMax; ++i) g6lAll = g6lAll && DomKBuildExit(self, H(gD6), 1).name != 0;
  g6lDepthEnd = Depth(self);
  g6lActEnd = Load(&self->acting);
}
// t6m: n != 0 refused before any side effect; exit with p = 0 (E8).
DomKRes g6mN1 = {9, 9}, g6mN63 = {9, 9}, g6mN0 = {9, 9};
uint32_t g6mDepthAfterN = 9;
uint64_t g6mActAfterN = 9;
DomKPair g6mP0 = {9, 9};
void T6m(SccTcb* self) {
  g6mN1 = DomKBuildEnter(self, H(gD6), 1);
  g6mN63 = DomKBuildEnter(self, H(gD6), uint64_t{1} << 63);
  g6mDepthAfterN = Depth(self);
  g6mActAfterN = Load(&self->acting);
  g6mN0 = DomKBuildEnter(self, H(gD6), 0);
  g6mP0 = DomKBuildExit(self, H(gD6), 0);
}
// t6n: NO-BUILD on the thread itself, inherited by its child, never cleared.
DomKRes g6nSet = {9, 9}, g6nEnter = {9, 9}, g6nInBuild = {9, 9}, g6nKidEnter = {9, 9};
uint64_t g6nKidDone = 0;
[[noreturn]] KRAKEN_SCC_ABI void Kid6n(uint64_t) {
  g6nKidEnter = DomKBuildEnter(Self(), H(gD6), 0);
  Set(&g6nKidDone, 1);
  ExitSelf();
}
void T6n(SccTcb* self) {
  DomKBuildEnter(self, H(gD6), 0);
  g6nInBuild = DomKNoBuild(self);  // refused inside an open build
  DomKBuildExit(self, H(gD6), 1);
  g6nSet = DomKNoBuild(self);
  g6nEnter = DomKBuildEnter(self, H(gD6), 0);
  PlainSpawn(&Kid6n, 0);
  uint64_t end = rdtsc() + Ms(1000);
  while (Load(&g6nKidDone) == 0 && rdtsc() < end) BusyMs(2);
}

// ---- K10b-2a: refused refills inside a build (t7) ----
/* SccRtAlloc's charge and bump for an object of `words` scalar words (as
   dom_alloc_selftest_x64.cc's TestAlloc): no heap abort on a refusal, so
   a kernel-code thread sees the brake. False: refused. */
bool TestAlloc(uint64_t words, uint64_t k = 1) {
  uint64_t h = 1 | words << kHeaderNShift;
  uint64_t bytes = (8 * (1 + k * words) + 15) & ~uint64_t{15};
  uint64_t f;
  __asm__ volatile("pushfq; popq %0; cli" : "=r"(f)::"memory");
  AllocBlock* blk = reinterpret_cast<AllocBlock*>(readgsqword(offsetof(Cpu, alloc_block)));
  bool room = bytes <= AllocLimHeap(blk) - blk->cur || ZeroNewBlock(bytes);  // as SccRtAlloc's refill
  bool ok = room && DomAllocCharge(h, k, bytes / 16);
  if (ok) blk->cur += bytes;
  if (f & 0x200) __asm__ volatile("sti" ::: "memory");
  return ok;
}
constexpr uint64_t kLarge7 = (8 * (1 + kDomLargeBytes / 8) + 15) & ~uint64_t{15};  // 65552 B
// t7a (d): an ALIVE D's brake inside build h_D is counted; HOME pays nothing.
DomRecord *gD7a, *gD7b, *gH7b, *gY7c;
DomKRes g7aEnter, g7bEnter;
DomKPair g7aExit = {9, 9}, g7bExit = {9, 9};
uint64_t g7aN = 0, g7aHome[2], g7aBr[2], g7aHb[2];
void T7a(SccTcb* self) {
  g7aEnter = DomKBuildEnter(self, H(gD7a), 0);
  DomTestDropAllowance();  // HOME's allowance back, so every object below refills from D
  g7aHome[0] = Alloc0(gX);
  g7aBr[0] = DomK10BuildCounter(4);
  g7aHb[0] = DomK10BuildCounter(5);
  while (g7aN < 64 && TestAlloc(511)) ++g7aN;  // 4 KiB each; stops at the first refusal
  g7aBr[1] = DomK10BuildCounter(4);
  g7aHb[1] = DomK10BuildCounter(5);
  g7aHome[1] = Alloc0(gX);
  g7aExit = DomKBuildExit(self, H(gD7a), 0x7a);
}
// t7b (b): D killed inside build h_D; the next refill is HOME's, through HOME's budget.
uint64_t g7bD[2], g7bH[2], g7bBr[2], g7bHb[2];
bool g7bOk = false;
void T7b(SccTcb* self) {
  g7bEnter = DomKBuildEnter(self, H(gD7b), 0);
  DomTestDropAllowance();  // HOME's allowance back: the refill's Drop then gives back nothing
  DomKill(gD7b, gD7b, self);  // a holder of h_D7b elsewhere: kill returns
  g7bD[0] = Alloc0(gD7b);
  g7bH[0] = Alloc0(gH7b);
  g7bBr[0] = DomK10BuildCounter(4);
  g7bHb[0] = DomK10BuildCounter(5);
  g7bOk = TestAlloc(kDomLargeBytes / 8);  // 64 KiB and up: always a refill, exactly the object
  g7bD[1] = Alloc0(gD7b);
  g7bH[1] = Alloc0(gH7b);
  g7bBr[1] = DomK10BuildCounter(4);
  g7bHb[1] = DomK10BuildCounter(5);
  g7bExit = DomKBuildExit(self, H(gD7b), 0x7b);
}
// t7c: a brake outside any build is not a build brake.
uint64_t g7cN = 0, g7cBr[2], g7cHb[2];
void T7c(SccTcb* self) {
  g7cBr[0] = DomK10BuildCounter(4);
  g7cHb[0] = DomK10BuildCounter(5);
  while (g7cN < 512 && TestAlloc(511)) ++g7cN;
  g7cBr[1] = DomK10BuildCounter(4);
  g7cHb[1] = DomK10BuildCounter(5);
  (void)self;
}
}  // namespace


// ---- the domain kabi slots 26-36 through gKabi (t8; S4b-3 paired event) ----
using PairNew = KRAKEN_SCC_ABI SccRtPair (*)(uint64_t, uint64_t, uint64_t);
using Pair2 = KRAKEN_SCC_ABI SccRtPair (*)(uint64_t, uint64_t);
using Pair1 = KRAKEN_SCC_ABI SccRtPair (*)(uint64_t);
using W1 = KRAKEN_SCC_ABI uint64_t (*)(uint64_t);
using W2 = KRAKEN_SCC_ABI uint64_t (*)(uint64_t, uint64_t);
using W5 = KRAKEN_SCC_ABI uint64_t (*)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
DomRecord *gQ8, *gM8, *gB8;
SccRtPair g8New, g8NewName, g8Here, g8Mine, g8MineIn, g8Exit;
uint64_t g8IsLive, g8IsPLive, g8IsPNull, g8GrowX, g8GrowOk, g8B8Budget0, g8GiveName, g8Give, g8Enter, g8EnterN,
    g8ActOut, g8Spawn, g8SpawnDead, g8Kill, g8IsDeadAfter;
uint64_t g8Kid[8], g8KidDone = 0;
[[noreturn]] KRAKEN_SCC_ABI void Kid8(uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t a4,
                                      uint64_t a5) {
  SccTcb* t = Self();
  g8Kid[0] = a0;
  g8Kid[1] = a1;
  g8Kid[2] = a2;
  g8Kid[3] = a3 | a4 | a5;  // the words past three: 0 (no stack words of the spawner)
  g8Kid[4] = Load(&t->home);
  g8Kid[5] = Load(&t->acting);
  Set(&g8KidDone, 1);
  ExitSelf();
}
void T8(SccTcb* self) {
  g8New = Routine<PairNew>(kSccRtDomNew)(H(gP), 1, 64 << 10);
  g8NewName = Routine<PairNew>(kSccRtDomNew)(DomNameOf(gP), 0, 0);
  g8Here = Routine<Pair2>(kSccRtDomNewHere)(0, 0);
  g8Mine = Routine<Pair1>(kSccRtDomMine)(0x8e);
  DomRecord* n = g8New.a == 1 ? DomRecordOfHandle(g8New.b) : nullptr;
  DomRecord* here = g8Here.a == 1 ? DomRecordOfHandle(g8Here.b) : nullptr;
  if (n == nullptr || here == nullptr) return;
  g8IsLive = Routine<W1>(kSccRtDomIsdead)(g8New.b);
  g8IsPLive = Routine<W2>(kSccRtDomIsdeadp)(DomNameOf(n), 0x77);
  g8IsPNull = Routine<W2>(kSccRtDomIsdeadp)(0, 0);
  g8GrowX = Routine<W2>(kSccRtDomGrow)(H(gC), 4096);  // HOME X: not C's parent's ancestor
  g8B8Budget0 = Load(&gB8->budget);
  g8GrowOk = Routine<W2>(kSccRtDomGrow)(H(gB8), 4096);  // HOME X: gB8's parent
  g8GiveName = Routine<W2>(kSccRtDomGive)(H(gM8), DomNameOf(gB8));
  g8Give = Routine<W2>(kSccRtDomGive)(H(gM8), H(gB8));
  g8EnterN = Routine<W2>(kSccRtDomBuildEnter)(g8Here.b, 1);
  g8Enter = Routine<W2>(kSccRtDomBuildEnter)(g8Here.b, 0);
  g8MineIn = Routine<Pair1>(kSccRtDomMine)(0x8f);
  g8Exit = Routine<Pair2>(kSccRtDomBuildExit)(g8Here.b, 0x99);
  g8ActOut = Load(&self->acting);
  g8Spawn = Routine<W5>(kSccRtDomSpawn)(g8New.b, reinterpret_cast<uint64_t>(&Kid8), 0x11, 0x22, 0x33);
  uint64_t end = rdtsc() + Ms(2000);
  while (Load(&g8KidDone) == 0 && rdtsc() < end) BusyMs(2);
  g8Kill = Routine<W1>(kSccRtDomKill)(g8New.b);
  g8IsDeadAfter = Routine<W1>(kSccRtDomIsdead)(g8New.b);
  g8SpawnDead = Routine<W5>(kSccRtDomSpawn)(g8New.b, reinterpret_cast<uint64_t>(&Kid8), 0, 0, 0);
}
#if defined(KRAKEN_K10_SLOT_FAULT)
// K10_SLOT_FAULT=n (build.sh): after the checks, slot n through gKabi must end
// the unit with a fault frame naming n (qemu_smoke --unit-end fault:n): the
// stubs 24/25/37/38 always; 31 (isdead) and 32 (isdeadp) on a word that
// names no domain.
[[noreturn]] void SlotFault(uint64_t n) {
  DisplayString("domains: K10 slot fault probe: slot ");
  DisplayUint64(n);
  DisplayString("\n");
  if (n == kSccRtDomIsdead) {
    Routine<W1>(n)(DomNameOf(gRoot));  // a name word, not a handle
  } else if (n == kSccRtDomIsdeadp) {
    Routine<W2>(n)(H(gRoot), 0);  // a handle word, not a name
  } else {
    Routine<W5>(n)(0, 0, 0, 0, 0);
  }
  DisplayString("domains: K10 slot fault probe: the slot returned\n");
  Routine<ExitFn>(kSccRtExitProcess)(3);
  for (;;) {
  }
}
#endif

// T, the test's own domain under the root, and the status of a skipped run
// (more than there are checks).
constexpr uint64_t kK10Need = uint64_t{64} << 20;
constexpr uint64_t kK10SkipStatus = 0x100;

KRAKEN_SCC_ABI void DomK10SelfTestMain(SccTcb* me, const SccStartBlock*) {
  gRoot = DomRoot();
  DisplayString("domains: K10 handle-routine test, root budget ");
  DisplayUint64(gRoot->budget);
  DisplayString("\n");
  gT = Kid(gRoot, true, kK10Need);
  if (gT == nullptr && gRoot->budget < kK10Need) {
    // Too little memory for the test to run at all (the firmware's largest
    // block sets the root budget): one SKIP line and a status no count of
    // failures can take, never a row of FAILED checks. A refusal with the
    // budget there is a real failure and goes on to the checks below.
    DisplayString("domains: K10 self-test SKIP (root budget ");
    DisplayUint64(gRoot->budget);
    DisplayString(" < ");
    DisplayUint64(kK10Need);
    DisplayString(")\n");
    Routine<ExitFn>(kSccRtExitProcess)(kK10SkipStatus);
    return;
  }
  gP = gT ? Kid(gT, true, 8 << 20) : nullptr;
  gX = gT ? Kid(gT, true, 4 << 20) : nullptr;
  gC = gP ? Kid(gP, true, 1 << 20) : nullptr;
  bool mk = gC != nullptr && gX != nullptr && DomHomeOf(me) == gRoot;

  // t1: placement.
  Agent a1{&T1, 0};
  bool r1 = mk && RunIn(gX, &a1);
  DomRecord* c1 = r1 && g1New.ok == 1 ? DomRecordOfHandle(g1New.word) : nullptr;
  DomRecord* c1h = r1 && g1Here.ok == 1 ? DomRecordOfHandle(g1Here.word) : nullptr;
  Check("t1 placement: a holder X of h_P makes newDomain h_P: the child's record is in a slab page of P "
        "(creator P, not X), parent P; the bare form makes a child of X (HOME = ACTING); strict with budget 0 "
        "refused (D3)",
        r1 && DomHomeOf(g1Self) == gX && c1 != nullptr && CreatorOf(c1) == DomNameOf(gP) &&
            c1->parent == DomNameOf(gP) && c1h != nullptr && CreatorOf(c1h) == DomNameOf(gX) &&
            c1h->parent == DomNameOf(gX) && IsElse(g1Strict0, kDomRefused));

  // t2: the one decoder. A name word, an interior address (each of its own
  // domain to spare, so a control that lets one through cannot
  // change the next check) and a give-link slot, each passed as a handle to
  // every routine.
  DomRecord* zs[3] = {mk ? Kid(gT, true, 1 << 20) : nullptr, mk ? Kid(gT, true, 1 << 20) : nullptr,
                      mk ? Kid(gT, true, 1 << 20) : nullptr};
  DomRecord *q2 = mk ? Kid(gT, true, 64 << 10) : nullptr, *b2 = mk ? Kid(gT, true, 64 << 10) : nullptr;
  DomRecord* m2 = q2 ? Kid(q2, true, 4096) : nullptr;  // strict: a give across groups
  bool linked = m2 != nullptr && b2 != nullptr && DomGive(gRoot, m2, b2) == kDomOk;
  auto* link = linked ? reinterpret_cast<DomRecord*>(Load(&b2->children)) : nullptr;
  linked = linked && link != nullptr && St(link) == kDomLink;
  uint64_t cb = gC ? Load(&gC->budget) : 0;
  uint64_t words[3] = {zs[0] ? DomNameOf(zs[0]) : 0, zs[1] ? (DomNameOf(zs[1]) + 32) | kDomHandleBit : 0,
                       linked ? DomNameOf(link) | kDomHandleBit : 0};
  bool t2[3];
  for (uint32_t i = 0; i < 3; ++i) {
    uint64_t w = words[i];
    DomRecord* z = zs[i];
    uint64_t zb = z ? Load(&z->budget) : 0;
    bool ok = z != nullptr && linked;
    ok = IsElse(DomKNew(me, w, 0, 0), kDomRefused) && ok;
    ok = IsElse(DomKGrow(me, w, 4096, 0), kDomRefused) && ok;
    ok = IsElse(DomKGrow(me, H(gC), 4096, w), kDomRefused) && ok;  // a refused auth word: no fall-back to HOME
    ok = IsElse(DomKGive(me, w, H(b2), 0), kDomRefused) && ok;
    ok = IsElse(DomKSpawn(me, w, reinterpret_cast<uint64_t>(&Noop), 0, 0, 0), kDomRefused) && ok;
    ok = IsElse(DomKIsDead(me, w), kDomRefused) && ok;
    ok = IsElse(DomKKill(me, w), kDomRefused) && ok;
    t2[i] = ok && St(z) == kDomAlive && Load(&z->budget) == zb && Load(&gC->budget) == cb;
  }
  Check("t2 a name word (bit 3 clear) passed as a handle: refused (else) by newDomain, grow (as D and as auth), "
        "give, spawn, isDead and kill; nothing changes",
        t2[0]);
  Check("t2 an interior address (record + 32, bit 3 set) passed as a handle: refused by every routine", t2[1]);
  Check("t2 a give-link slot passed as a handle: refused by every routine", t2[2]);

  // t3: give decodes BOTH words as handles.
  DomRecord *q3 = mk ? Kid(gT, true, 64 << 10) : nullptr, *b3 = mk ? Kid(gT, true, 64 << 10) : nullptr;
  DomRecord* m3 = q3 ? Kid(q3, true, 4096) : nullptr;
  DomKRes g3name = m3 && b3 ? DomKGive(me, H(m3), DomNameOf(b3), 0) : DomKRes{9, 9};
  bool moved_by_name = m3 && m3->parent == DomNameOf(b3);
  DomKRes g3h = m3 && b3 ? DomKGive(me, H(m3), H(b3), 0) : DomKRes{9, 9};
  Check("t3 give h_M with B as a name word: else, M stays; with h_B: ok, parent(M) = B",
        m3 != nullptr && IsElse(g3name, kDomRefused) && !moved_by_name && g3h.ok == 1 &&
            m3->parent == DomNameOf(b3));
  // t3b: give's authority: HOME, or a passed handle for P.
  gQ4 = mk ? Kid(gT, true, 64 << 10) : nullptr;
  gB4 = mk ? Kid(gT, true, 64 << 10) : nullptr;
  gM4 = gQ4 ? Kid(gQ4, true, 4096) : nullptr;
  Agent a3{&T3b, 0};
  bool r3 = gM4 != nullptr && gB4 != nullptr && RunIn(gX, &a3);
  Check("t3b give by a thread of X (HOME not an ancestor of M's parent Q): else; with h_Q passed as auth: ok",
        r3 && IsElse(g3bHome, kDomRefused) && g3bAuth.ok == 1 && gM4->parent == DomNameOf(gB4));

  // t4 / t4b: grow's parent authority, HOME never ACTING (p1).
  uint64_t c0 = mk ? Load(&gC->budget) : 0;
  Agent a4{&T4, 0}, a4p{&T4p, 0}, a4b{&T4b, 0};
  bool r4 = mk && RunIn(gX, &a4);
  bool r4p = mk && RunIn(gP, &a4p);
  Check("t4 grow C by a thread of X: else; with h_C alone as auth: else; with h_P: ok; by a thread of P "
        "(HOME = the parent): ok; C's budget grew by exactly the two oks",
        r4 && r4p && IsElse(g4[0], kDomRefused) && IsElse(g4[1], kDomRefused) && g4[2].ok == 1 &&
            g4p.ok == 1 && Load(&gC->budget) == c0 + 2 * 4096);
  uint64_t c1b = mk ? Load(&gC->budget) : 0;
  bool r4b = mk && RunIn(gX, &a4b);
  DomRecord* c4h = r4b && g4bHere.ok == 1 ? DomRecordOfHandle(g4bHere.word) : nullptr;
  Check("t4b HOME X with ACTING = P (inside build h_P): grow of P's child C is else (authority is HOME); "
        "mine wraps {P, p}; the bare newDomain makes a child of P",
        r4b && g4bActing == gP && IsElse(g4b, kDomRefused) && Load(&gC->budget) == c1b &&
            g4bMine.name == DomNameOf(gP) && g4bMine.target == 0x5150 && c4h != nullptr &&
            c4h->parent == DomNameOf(gP));

  // t5: spawn h_D by a non-member (a thread of X); kill D.
  gD = mk ? Kid(gT, true, 1 << 20) : nullptr;
  DomKRes alive = gD ? DomKIsDead(me, H(gD)) : DomKRes{9, 9};
  SccTcb* conf = gD ? SpawnIn(gX, &Conferrer, 0) : nullptr;
  uint64_t end = rdtsc() + Ms(2000);
  while (conf != nullptr && rdtsc() < end && (Load(&gDProg) == 0 || Load(&gConfProg) == 0)) BusyMs(2);
  auto* dt = g5Spawn.ok == 1 ? reinterpret_cast<SccTcb*>(g5Spawn.word & ~kColourMask) : nullptr;
  bool made = conf != nullptr && dt != nullptr && Load(&gDProg) != 0 && Load(&gConfProg) != 0;
  bool home_d = made && Load(&dt->home) == DomNameOf(gD) && Load(&dt->acting) == 0;
  gDomKillPreStep3Hook = &PreStep3;
  DomKRes kd = made ? DomKKill(me, H(gD)) : DomKRes{9, 9};
  gDomKillPreStep3Hook = nullptr;
  BusyMs(20);
  uint64_t d0 = Load(&gDProg), f0 = Load(&gConfProg);
  BusyMs(200);
  uint64_t d1 = Load(&gDProg), f1 = Load(&gConfProg);
  Info("t5 D thread progress after the kill, conferrer's", d1 - d0, f1 - f0);
  Check("t5 spawn h_D by a thread of X: the new thread's HOME = D, ACTING 0; kill h_D: D DEAD, the thread KILLED "
        "and stopped; the spawner (HOME X, which conferred it) runs on",
        home_d && kd.ok == 1 && St(gD) == kDomDead && dt->state == kThreadKilled && d1 == d0 && f1 > f0 &&
            St(gX) == kDomAlive && conf->state != kThreadKilled);
  DomKRes late = gD ? DomKSpawn(me, H(gD), reinterpret_cast<uint64_t>(&Noop), 0, 0, 0) : DomKRes{9, 9};
  Check("t5 p3 spawn h_D on a DEAD D: else (no thread)", IsElse(late, kDomRDying));
  // t5b: the kill lands after DomKSpawn's ALIVE test, before alloc_tcb.
  gD5 = mk ? Kid(gT, true, 1 << 20) : nullptr;
  SccTcb* s5 = gD5 ? SpawnIn(gX, &Spawner5b, 0) : nullptr;
  end = rdtsc() + Ms(2000);
  while (s5 != nullptr && rdtsc() < end && s5->state != kThreadExited && s5->state != kThreadKilled) BusyMs(2);
  BusyMs(10);
  Info("t5b spawner state, reached", s5 ? s5->state : 99, Load(&g5bReached));
  Info("t5b reserve index before/after (probe calls)", g5bIdx[0], g5bIdx[1]);
  Check("t5b D killed between spawn h_D's ALIVE test and alloc_tcb: the guard does not park the live spawner "
        "(HOME X); spawn takes else; D DEAD; no thread_reserve count taken, one slot (never reused) and no stack",
        s5 != nullptr && Load(&g5bHook) == 1 && s5->state == kThreadExited && Load(&g5bReached) == 2 &&
            IsElse(g5bSpawn, kDomRDying) && St(gD5) == kDomDead && g5bIdx[1] == g5bIdx[0] + 1 &&
            g5bMark[1] - g5bMark[0] == 1 && g5bAlloc[1] - g5bAlloc[0] == 1);
  Check("isDead h / isDead r: 0 while ALIVE and while DYING (L7), 1 at DEAD; the name form refuses a handle "
        "word",
        alive.ok == 1 && alive.word == 0 && Load(&gHookCalls) == 1 && gIsDeadDying.ok == 1 &&
            gIsDeadDying.word == 0 && gIsDeadNameDying.ok == 1 && gIsDeadNameDying.word == 0 && gD != nullptr &&
            DomKIsDead(me, H(gD)).word == 1 && DomKIsDeadName(me, DomNameOf(gD)).word == 1 &&
            IsElse(DomKIsDeadName(me, H(gD)), kDomRefused));
  DomKPair mine = DomKMine(me, 0x77);
  Check("mine p outside a build: {HOME, p}", mine.name == DomNameOf(gRoot) && mine.target == 0x77);
  Set(&gStop5, 1);
  BusyMs(20);
  Info("t5 end: conferrer state, D thread state", conf ? conf->state : 99, dt ? dt->state : 99);

  // t7: kill h from inside the subtree parks the caller.
  gE = mk ? Kid(gT, true, 1 << 20) : nullptr;
  gE2 = gE ? Kid(gE, true, 64 << 10) : nullptr;
  SccTcb* k7 = gE2 ? SpawnIn(gE2, &InsideKiller, 0) : nullptr;
  Set(&g7Go, 1);
  end = rdtsc() + Ms(2000);
  while (k7 != nullptr && rdtsc() < end && k7->state != kThreadKilled) BusyMs(2);
  BusyMs(20);
  Check("t7 kill h_E by a thread of E's child E2: E and E2 DEAD, the caller parked as killed (kill never "
        "returned)",
        k7 != nullptr && k7->state == kThreadKilled && Load(&g7Prog) == 1 && g7Res.ok == 7 && St(gE) == kDomDead &&
            St(gE2) == kDomDead && St(gT) == kDomAlive);

  // ---- K10b-1: build (t6) ----
  gB6 = mk ? Kid(gT, true, 1 << 20) : nullptr;
  gE6 = mk ? Kid(gT, true, 1 << 20) : nullptr;
  gD6 = mk ? Kid(gT, true, 1 << 20) : nullptr;
  bool m6 = gB6 != nullptr && gE6 != nullptr && gD6 != nullptr;
  // t6a: enter into a DEAD D (t5's) changes nothing.
  DomKRes e6a = gD ? DomKBuildEnter(me, H(gD), 0) : DomKRes{9, 9};
  Check("t6a enter into a DEAD domain: else, nothing changes (depth 0, ACTING 0)",
        IsElse(e6a, kDomRDying) && Depth(me) == 0 && Load(&me->acting) == 0);
  Agent a6b{&T6b, 0};
  bool r6b = m6 && RunIn(gX, &a6b);
  BusyMs(20);
  Check("t6b a spawn inside build h_B makes a B thread (HOME = B, ACTING 0); K4 charges its slot to B",
        r6b && g6bEnter.ok == 1 && g6bActingIn == DomNameOf(gB6) && g6bKid != nullptr &&
            Load(&g6bKid->home) == DomNameOf(gB6) && Load(&g6bKid->acting) == 0 &&
            (g6bSlotRec & ~uint64_t{1}) == DomNameOf(gB6) && g6bExit.name == DomNameOf(gB6) &&
            g6bExit.target == 0x6b0);
  Agent a6c{&T6c, 0};
  bool r6c = m6 && RunIn(gX, &a6c);
  Check("t6c nested build h_D inside build h_E: ACTING D, depth 2; exit(D) restores E, exit(E) restores 0",
        r6c && g6cE.ok == 1 && g6cD.ok == 1 && g6cActIn == DomNameOf(gD6) && g6cDepthIn == 2 &&
            g6cXd.name == DomNameOf(gD6) && g6cActMid == DomNameOf(gE6) && g6cXe.name == DomNameOf(gE6) &&
            g6cActOut == 0);
  Check("t6d new inside f is admitted to D: 10 objects of 64 B, alloc(D) + 640 once the allowance is given back",
        r6c && g6dDelta == 640);
  Check("t6e mine inside f gives {D, p}", r6c && g6eMine.name == DomNameOf(gD6) && g6eMine.target == 0x6e);
  gF6 = mk ? Kid(gT, true, 1 << 20) : nullptr;
  Agent a6f{&T6f, 0};
  bool r6f = gF6 && RunIn(gX, &a6f);
  Check("t6f D killed while an allocation-free f runs: f completes, exit gives else {0, 0}, the caller (HOME X) "
        "runs on",
        r6f && g6fEnter.ok == 1 && St(gF6) == kDomDead && g6fExit.name == 0 && g6fExit.target == 0);
  gG6h = mk ? Kid(gT, true, 1 << 20) : nullptr;
  gG6d = mk ? Kid(gT, true, 1 << 20) : nullptr;
  SccTcb* b6g = gG6h && gG6d ? SpawnIn(gG6h, &Builder6g, 0) : nullptr;
  uint64_t end6 = rdtsc() + Ms(2000);
  while (b6g != nullptr && Load(&g6gIn) == 0 && rdtsc() < end6) BusyMs(2);
  DomKRes k6g = b6g ? DomKKill(me, H(gG6h)) : DomKRes{9, 9};
  BusyMs(20);
  Check("t6g the builder's HOME killed during f: the builder is reaped (KILLED), D stays ALIVE",
        b6g != nullptr && k6g.ok == 1 && b6g->state == kThreadKilled && St(gG6h) == kDomDead &&
            St(gG6d) == kDomAlive);
  Agent a6h{&T6h, 0};
  bool r6h = m6 && RunIn(gX, &a6h);
  Check("t6h exit at depth 0, and exit with h not the chain top (a forged frame word naming E): else {0, 0}, "
        "then ACTING 0 and depth 0, never ACTING = E",
        r6h && g6h0.name == 0 && g6h0.target == 0 && g6hAct0 == 0 && g6hX.name == 0 && g6hX.target == 0 &&
            g6hActX == 0 && g6hDepthX == 0);
  uint64_t u0 = DomK10BuildCounter(0);
  SccTcb* b6i = m6 ? SpawnIn(gX, &Builder6i, 0) : nullptr;
  end6 = rdtsc() + Ms(2000);
  while (b6i != nullptr && b6i->state != kThreadExited && rdtsc() < end6) BusyMs(2);
  Check("t6i thread exit inside f at depth 2: the chain and ACTING reset at exit, counted (unbalanced builds +1)",
        b6i != nullptr && Load(&g6iDone) == 1 && b6i->state == kThreadExited && DomK10BuildCounter(0) == u0 + 1 &&
            Depth(b6i) == 0 && Load(&b6i->acting) == 0);
  gK6 = mk ? Kid(gT, true, 1 << 20) : nullptr;
  Agent a6k{&T6k, 0};
  bool r6k = gK6 && RunIn(gX, &a6k);
  BusyMs(20);
  Check("t6k (B2) f kills D, then a plain spawn: the builder is not parked, the new thread (HOME = D) never runs, "
        "exit gives else",
        r6k && Load(&g6kReached) == 1 && g6kKid != nullptr && Load(&g6kKid->home) == DomNameOf(gK6) &&
            Load(&g6kRan) == 0 && g6kExit.name == 0 && St(gK6) == kDomDead);
  Agent a6l{&T6l, 0};
  bool r6l = m6 && RunIn(gX, &a6l);
  Check("t6l builds nest at most kDomBuildMax (16): the 17th enter gives else, the 16 exits restore ACTING 0",
        r6l && g6lAll && g6lDepth16 == kDomBuildMax && IsElse(g6l17, kDomNoSpace) && g6lDepthEnd == 0 &&
            g6lActEnd == 0);
  Agent a6m{&T6m, 0};
  bool r6m = m6 && RunIn(gX, &a6m);
  Check("t6m enter(h, n) with n = 1 and n = 2^63: else before any side effect; enter(h, 0) then works; exit with "
        "p = 0 gives else {0, 0} (E8)",
        r6m && IsElse(g6mN1, kDomRefused) && IsElse(g6mN63, kDomRefused) && g6mDepthAfterN == 0 &&
            g6mActAfterN == 0 && g6mN0.ok == 1 && g6mP0.name == 0 && g6mP0.target == 0);
  uint64_t inh0 = DomK10BuildCounter(2);
  Agent a6n{&T6n, 0};
  bool r6n = m6 && RunIn(gX, &a6n);
  Check("t6n NO-BUILD: refused inside an open build; set on the thread, its builds give else; its child inherits "
        "it and its build gives else",
        r6n && IsElse(g6nInBuild, kDomRefused) && g6nSet.ok == 1 && IsElse(g6nEnter, kDomRefused) &&
            Load(&g6nKidDone) == 1 && IsElse(g6nKidEnter, kDomRefused) && DomK10BuildCounter(2) == inh0 + 1);

  // ---- K10b-2a: refused refills inside a build (t7) ----
  gD7a = mk ? Kid(gT, true, 64 << 10) : nullptr;
  Agent a7a{&T7a, 0};
  bool r7a = gD7a && RunIn(gX, &a7a);
  Info("t7a objects admitted, build brakes", g7aN, g7aBr[1] - g7aBr[0]);
  Check("t7a (d) build h_D, D ALIVE with a 64 KiB budget: 4 KiB objects stop at 16, the refusal is a build brake "
        "(+1, HOME's 0), rc set on D, HOME's alloc unchanged; exit gives {D, p}",
        r7a && g7aEnter.ok == 1 && g7aN == 16 && g7aBr[1] == g7aBr[0] + 1 && g7aHb[1] == g7aHb[0] &&
            Load(&gD7a->rc) != 0 && g7aHome[1] == g7aHome[0] &&
            g7aExit.name == DomNameOf(gD7a) && g7aExit.target == 0x7a);
  gD7b = mk ? Kid(gT, true, 1 << 20) : nullptr;
  gH7b = mk ? Kid(gT, true, 1 << 20) : nullptr;
  Agent a7b{&T7b, 0};
  bool r7b = gD7b && gH7b && RunIn(gH7b, &a7b);
  Info("t7b HOME alloc delta, D alloc delta (signed)", g7bH[1] - g7bH[0], g7bD[1] - g7bD[0]);
  Check("t7b (b) D killed inside build h_D: the next refill (64 KiB + 16) is admitted to HOME (+65552), D gets "
        "nothing, no brake counted; exit gives else {0, 0}",
        r7b && g7bEnter.ok == 1 && St(gD7b) == kDomDead && g7bOk && g7bH[1] - g7bH[0] == kLarge7 &&
            g7bD[1] <= g7bD[0] && g7bBr[1] == g7bBr[0] && g7bHb[1] == g7bHb[0] && g7bExit.name == 0 &&
            g7bExit.target == 0);
  gY7c = mk ? Kid(gT, true, 1 << 20) : nullptr;
  Agent a7c{&T7c, 0};
  bool r7c = gY7c && RunIn(gY7c, &a7c);
  Check("t7c a brake outside any build (HOME's own budget, depth 0) counts no build brake",
        r7c && g7cN > 0 && g7cN < 512 && g7cBr[1] == g7cBr[0] && g7cHb[1] == g7cHb[0]);

  // t8: the domain kabi slots (runtime_x64.h 24-38) as a unit reaches them.
  bool t8a = true;
  // Accepted counts only: a refusal prints "raw unit refused", which qemu_smoke
  // forbids in any passing run (K7b 7a tests the refusals).
  const uint64_t counts8[] = {39, 24, 17};
  for (uint64_t i = 0; i < 3; ++i) {
    auto* table = reinterpret_cast<SccUnitKabi*>(AllocatePages(1));
    table->magic = kSccUnitKabiMagic;
    table->slot_count = counts8[i];
    bool ok = CheckUnitKabi(table);
    if (ok) FillUnitKabi(table);
    for (uint64_t k = 0; ok && k < counts8[i]; ++k) ok = table->routine[k] == gKabi.routine[k];
    t8a = t8a && ok;
  }
  t8a = t8a && gKabi.routine[kSccRtDomNew] == reinterpret_cast<const void*>(&SccKabiEntry26) &&
        KabiRoutine(kSccRtDomNew) == reinterpret_cast<const void*>(&SccRtDomNew) &&
        KabiRoutine(kSccRtCounter) == reinterpret_cast<const void*>(&SccRtCounter) &&
        KabiRoutine(kSccRtDomHealBarrier) == reinterpret_cast<const void*>(&SccRtDomHealBarrier);
  Check("t8a routine tables of 39, 24 and 17 slots are accepted and filled from gKabi; slot 26's entry calls "
        "SccRtDomNew, 24 and 38 their fault stubs",
        t8a);
  // t8n: a unit that is not a domain unit (maps v3, F bit 0 clear): FillUnitKabiFor(table, false) gives 0-23
  // and 38 from gKabi and 24-37 as fault entries (KabiNoDomRoutine), and every word equals KabiNoDomRoutine's.
  bool t8n = true;
  {
    auto* table = reinterpret_cast<SccUnitKabi*>(AllocatePages(1));
    table->magic = kSccUnitKabiMagic;
    table->slot_count = kSccKabiSlotCount;
    FillUnitKabiFor(table, false);
    for (uint64_t k = 0; k < kSccKabiSlotCount; ++k) {
      bool absent = k >= 24 && k < 38;
      t8n = t8n && table->routine[k] == KabiNoDomRoutine(k) && (k >= 39 || absent == (table->routine[k] != gKabi.routine[k]));
    }
  }
  Check("t8n a non-domain unit's table (FillUnitKabiFor, dom false): 0-23 and 38 from gKabi, 24-37 fault entries",
        t8n);
  gQ8 = mk ? Kid(gX, true, 64 << 10) : nullptr;
  gB8 = mk ? Kid(gX, true, 64 << 10) : nullptr;
  gM8 = gQ8 ? Kid(gQ8, true, 4096) : nullptr;
  Agent a8{&T8, 0};
  bool r8 = gM8 != nullptr && gB8 != nullptr && RunIn(gX, &a8);
  DomRecord* n8 = r8 && g8New.a == 1 ? DomRecordOfHandle(g8New.b) : nullptr;
  DomRecord* h8 = r8 && g8Here.a == 1 ? DomRecordOfHandle(g8Here.b) : nullptr;
  Check("t8b slots 26/27/33/31/32: new h_P gives {1, handle} (parent P), a name word {0, refused}; new_here {1, "
        "handle} (parent X); mine {HOME, p}; isdead 0 while ALIVE; isdeadp {name, p} 0, the null dptr 1",
        n8 != nullptr && n8->parent == DomNameOf(gP) && g8NewName.a == 0 && g8NewName.b == kDomRefused &&
            h8 != nullptr && h8->parent == DomNameOf(gX) && g8Mine.a == DomNameOf(gX) && g8Mine.b == 0x8e &&
            g8IsLive == 0 && g8IsPLive == 0 && g8IsPNull == 1);
  Check("t8c slots 29/30 (status 0 ok, 1 else; auth HOME): grow C by HOME X 1, grow B8 0 (+4096); give with B a "
        "name word 1, with h_B 0 (parent M = B8)",
        r8 && g8GrowX == 1 && g8GrowOk == 0 && Load(&gB8->budget) == g8B8Budget0 + 4096 && g8GiveName == 1 &&
            g8Give == 0 && gM8->parent == DomNameOf(gB8));
  Check("t8d slots 35/36: enter(h, 1) 1; enter(h, 0) 0, mine inside {D, p}; exit {D, p}; ACTING 0 after",
        h8 != nullptr && g8EnterN == 1 && g8Enter == 0 && g8MineIn.a == DomNameOf(h8) && g8MineIn.b == 0x8f &&
            g8Exit.a == DomNameOf(h8) && g8Exit.b == 0x99 && g8ActOut == 0);
  Check("t8e slot 34: spawn(h_D, f, w0, w1, w2) 0, the thread gets rdi/rsi/rdx = the words and nothing past them, "
        "HOME = D, ACTING 0; on a DEAD D 1",
        n8 != nullptr && g8Spawn == 0 && Load(&g8KidDone) == 1 && g8Kid[0] == 0x11 && g8Kid[1] == 0x22 &&
            g8Kid[2] == 0x33 && g8Kid[3] == 0 && g8Kid[4] == DomNameOf(n8) && g8Kid[5] == 0 && g8SpawnDead == 1);
  Check("t8f slot 28: kill h_D gives 0, then isdead 1", n8 != nullptr && g8Kill == 0 && g8IsDeadAfter == 1);

  if (gFailed == 0) {
    DisplayString("domains: K10 self-test ok\n");
  } else {
    DisplayString("domains: K10 self-test FAILED (");
    DisplayUint64(gFailed);
    DisplayString(")\n");
  }
#if defined(KRAKEN_K10_SLOT_FAULT)
  if (gFailed == 0) SlotFault(KRAKEN_K10_SLOT_FAULT);
#endif
#if defined(KRAKEN_DOM_NEG) && KRAKEN_DOM_NEG >= 4
  // K10b-1 negatives: at least the named checks fail (qemu_smoke); status 1.
  Routine<ExitFn>(kSccRtExitProcess)(gFailed != 0 ? 1 : 0);
#else
  Routine<ExitFn>(kSccRtExitProcess)(gFailed);
#endif
}
