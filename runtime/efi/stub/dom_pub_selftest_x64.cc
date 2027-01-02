/*
 * Kraken EFI stub, x86-64: the domain publication self-test (build.sh DOM_PUB_SELFTEST=1, only in the DOMAINS
 * marker image; qemu_smoke.py --dom-pub-test), in place of the raw unit's main thread. The marker drives
 * every cycle; this file begins and ends none. Kernel-code threads allocate through SccRtAlloc under a
 * test domain (their ACTING), checking the room first, so no row ends the unit. Live objects are held
 * in a root table that the marker's kernel roots mark under their record (DomPubTestRoots). One line per
 * check, "dom pub test: <row>: ok" or ": FAILED", info lines "dom pub test info: ...", then
 * "dom pub test: done, failures <n>", and the unit exits with 0.
 */
#include "debug.h"
#include "dom_alloc_x64.h"
#include "dom_ord_x64.h"
#include "domain_x64.h"
#include "marker_dom_x64.h"
#include "marktrace_x64.h"
#include "ord_x64.h"
#include "runtime_x64.h"
#include "stack_x64.h"
#include "thread_x64.h"
#include "windows_x64.h"
#include "x64.h"
#if defined(KRAKEN_LINE_REC_TEST) && KRAKEN_LINE_REC_TEST
#include "line_x64.h"          // LineCreate, LineAllowCode, LineSlot::rec, LineRecCounts
#include "marker_roots_x64.h"  // MarkRootCountsOf: line envs, first marks, root charged
#endif
#if defined(KRAKEN_LINE_HEAL_TEST) && KRAKEN_LINE_HEAL_TEST
#include "heal_x64.h"  // HealCountsNow, gLineCpu, the slot bound; heal_mark_x64.h: the push log
#include "irq_x64.h"   // IrqAllocate: the fake slots' vectors
#endif

extern uint64_t gTicksPerSecond;   // stub_x64.cc
extern "C" uint32_t gCpuCount;
SccTcb* KernelSpawnDetached(const void* entry, uint64_t arg);  // thread_x64.cc
[[noreturn]] KRAKEN_SCC_ABI void SccRtExitProcess(uint64_t status);  // runtime_x64.cc
uint64_t StackProbeTier2(SccTcb* t);  // stack_x64.cc: a fresh thread moved onto a charged tier-2 reservation
#if defined(KRAKEN_STACKB_TEST) && KRAKEN_STACKB_TEST
uint64_t DomTestTBrakes();  // dom_alloc_x64.cc: the thread charges refused (t_brakes), summed over the CPUs
#endif
uint64_t DomPubTestSwitches();           // thread_x64.cc: this CPU's dispatch switches
// dom_alloc_x64.cc's test entry points.
void DomPubTestWord(const DomRecord* r, uint64_t p, uint64_t out[2]);
uint64_t DomPubTestAllowance();
void DomTestDropAllowance();
uint64_t DomPubTestTraced(const DomRecord* r);
void DomPubTestUnadmit(DomRecord* r, uint64_t p, uint32_t aep, uint64_t n);
void DomPubTestArmUndo(const DomRecord* r);
void DomPubTestLateArm(const SccTcb* reader, const DomRecord* r, uint64_t epoch);

namespace {
constexpr unsigned kHeaderNShift = 8;
constexpr uint64_t kTcbHeader = 3 | (kSccTcbFieldBytes / 8 + 1) << kHeaderNShift;
constexpr uint64_t kObjTag = 7;  // a header's low 3 bits, as the marker tests them (marktrace_x64.h)
constexpr uint64_t kO = 1040;   // a 128-word scalar object's 16-rounded bytes
constexpr uint64_t kO64 = 64;   // a 7-word one's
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
  DisplayString("dom pub test: ");
  DisplayString(what);
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
  if (!ok) ++gFailed;
}
void Info(const char* what, uint64_t a, uint64_t b) {
  DisplayString("dom pub test info: ");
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
uint64_t LastExact() {
  uint64_t c[6];
  DomPubCounts(c);
  return c[1];
}
uint64_t Count(unsigned i) {
  uint64_t c[6];
  DomPubCounts(c);
  return c[i];
}
// Waits until the epoch is at least e (30 s bound); false on the bound.
bool WaitEpoch(uint64_t e) {
  const uint64_t end = rdtsc() + Ms(30000);
  while (Epoch() < e) {
    if (rdtsc() > end) return false;
    BusyMs(1);
  }
  return true;
}
// Waits until the marker's generation (its bound set's start) moves past s; false on the bound.
bool WaitFlipPast(uint64_t s) {
  const uint64_t end = rdtsc() + Ms(30000);
  while (MarkDomStart() <= s) {
    if (rdtsc() > end) return false;
    BusyMs(1);
  }
  return true;
}
// This thread's ACTING := d (nullptr: back to HOME), its allowance given back, so the next refill charges d.
void Wear(DomRecord* d) {
  OrdStore64(&Self()->acting, d != nullptr ? DomNameOf(d) : 0);
  DomTestDropAllowance();
}
uint64_t Room(const DomRecord* r) {
  const uint64_t b = Ld(&r->budget), s = DomBrakeSum(r), res = Ld(&r->reserved);
  return s <= b && res <= b - s ? b - s - res : 0;
}

// The root table: each entry's object is marked under its record by the marker's kernel roots.
constexpr uint64_t kRoots = 192;
uint64_t gRootObj[kRoots], gRootRec[kRoots];
uint64_t gRootN = 0;  // entries published (OrdStore64 after the entry)

// One object of `words` scalar words under the current record r, through SccRtAlloc, if the room
// holds it with a margin of one allowance floor; 0 otherwise (nothing allocated).
uint64_t Obj(const DomRecord* r, uint64_t words) {
  const uint64_t bytes = (8 * (1 + words) + 15) & ~uint64_t{15};
  if (Room(r) < bytes + kDomAllowanceFloor) return 0;
  return SccRtAlloc(kObjTag | words << kHeaderNShift, 1, 1 + words);
}
// Obj for an object no one keeps: made and dropped in one section with interrupts masked, so this kernel-code
// thread holds no unit object across an interrupt-enabled point (marker_roots_x64.h, C: kernel-code threads).
bool Made(const DomRecord* r, uint64_t words) {
  const uint64_t fl = IrqSaveCli();
  const bool made = Obj(r, words) != 0;
  IrqRestore(fl);
  return made;
}
// Objects the test's kernel root holds from their allocation until a line slot holds them (Hold inside the
// allocation's masked section; Unhold once the bind is done), marked with the root table (DomPubTestRoots).
uint64_t gHoldObj[2], gHoldRec[2], gHoldN = 0;
void Hold(uint64_t o, const DomRecord* r) {  // interrupts masked, with o's allocation
  const uint64_t n = Ld(&gHoldN);
  if (n >= 2) PANIC("dom pub test: more than two objects held for a bind");
  gHoldObj[n] = o;
  gHoldRec[n] = DomNameOf(r);
  OrdStore64(&gHoldN, n + 1);
}
void Unhold() { OrdStore64(&gHoldN, 0); }
bool Keep(const DomRecord* r, uint64_t words) {
  const uint64_t fl = IrqSaveCli();  // the object and its root entry in one masked section (LhObjInto's reason)
  const uint64_t n = Ld(&gRootN);    // this thread is the table's only writer; read inside the section all the same
  const uint64_t o = n < kRoots ? Obj(r, words) : 0;
  if (o != 0) {
    gRootObj[n] = o;
    gRootRec[n] = DomNameOf(r);
    OrdStore64(&gRootN, n + 1);
  }
  IrqRestore(fl);
  return o != 0;
}
// Garbage: bytes worth of 64-byte objects kept nowhere; false if the room ran out first.
bool Garbage(const DomRecord* r, uint64_t bytes) {
  for (uint64_t b = 0; b < bytes; b += kO64) {
    if (!Made(r, 7)) return false;
  }
  return true;
}
// The record's first admission of the epoch, classified: 1 its claim reset the word, 2 kept it,
// 0 unclassified (an admission of this epoch came first, or a switch moved the allowance). The
// thread is the record's only admitter; the admission and the reads are masked. *raced (when given) is
// set iff the 0 is because the epoch ended between the masked section and its re-read (the test below);
// *claimed (when given) iff an admission of this epoch had claimed the word before this one (the
// previous step's garbage ran across the epoch's start), so this one saw no claim at all.
uint32_t ClaimOf(const DomRecord* r, uint64_t* epoch, bool* raced = nullptr, bool* claimed = nullptr) {
  const uint64_t fl = IrqSaveCli();
  const uint64_t e = Epoch(), p = e & 1;
  uint64_t before[2], after[2];
  DomPubTestWord(r, p, before);
  const uint32_t want = static_cast<uint32_t>(e + 1) & 0x7FFFFFFFu;
  const bool fresh = (static_cast<uint32_t>(before[0]) & 0x7FFFFFFFu) != want;
  const uint64_t o = Obj(r, 7);
  DomPubTestWord(r, p, after);
  const uint64_t a = DomPubTestAllowance() + kO64;  // the refill's admission: what is left plus the object
  IrqRestore(fl);
  *epoch = e;
  const bool moved = Epoch() != e;
  if (raced != nullptr) *raced = moved && o != 0 && fresh;
  if (claimed != nullptr) *claimed = !fresh;
  if (o == 0 || !fresh || (static_cast<uint32_t>(after[0]) & 0x7FFFFFFFu) != want || moved) return 0;
  if (after[1] == a) return 1;
  if (after[1] == before[1] + a) return 2;
  return 0;
}

[[noreturn]] void ExitSelf() {
  OrdStore64(&Self()->exited, 1);
  Routine<ExitThreadFn>(kSccRtExitThread)();
  for (;;) {
  }
}
// A detached kernel thread's end (KernelSpawnDetached: not counted live, so it never exits): parked for
// good, which is a dispatch point for its CPU (the deferred stack free's ack round).
[[noreturn]] void ParkForever() {
  for (;;) Routine<ParkFn>(kSccRtPark)();
}

// The reader: DomBrakeSum of gReadRec sampled continuously; the minimum from gReadFrom on.
const DomRecord* volatile gReadRec = nullptr;
uint64_t gReadMin = ~uint64_t{0}, gReadSamples = 0, gReadStop = 0;
SccTcb* gReader = nullptr;
[[noreturn]] KRAKEN_SCC_ABI void Reader(uint64_t) {
  for (;;) {
    if (Ld(&gReadStop) != 0) {
      OrdStore64(&gReadStop, 2);
      ParkForever();
    }
    const DomRecord* r = gReadRec;
    if (r != nullptr) {
      const uint64_t s = DomBrakeSum(r);
      if (s < gReadMin) gReadMin = s;
      ++gReadSamples;
    }
    cpu_relax();
  }
}
void ReadOn(const DomRecord* r) {
  gReadMin = ~uint64_t{0};
  gReadSamples = 0;
  gReadRec = r;
}
void ReadOff() {
  gReadRec = nullptr;
  BusyMs(5);
}

// inexact's diversion: while the epoch is gUnchargeEpoch, every charge to gUnchargeRec goes to no record,
// so the generation that ends that epoch (its publication moves it) is INEXACT, and only that one.
uint64_t gUnchargeRec = 0, gUnchargeEpoch = 0;

// round_b, on CPU n - 1.
uint64_t gRoundBDone = 0, gRoundBJudged = 0, gRoundBEmpty = 0, gRoundBTries = 0;
DomRecord* gRoundBDom = nullptr;
[[noreturn]] KRAKEN_SCC_ABI void Pinned(uint64_t) {
  Wear(gRoundBDom);
  for (uint32_t i = 0; i < 8 && gRoundBJudged == 0; ++i) {
    ++gRoundBTries;
    if (!Made(gRoundBDom, 7)) break;
    const uint64_t sw = DomPubTestSwitches(), e = Epoch();
    if (!WaitEpoch(e + 1)) break;
    const uint64_t left = DomPubTestAllowance();
    if (DomPubTestSwitches() == sw) {
      gRoundBJudged = 1;
      gRoundBEmpty = left == 0 ? 1 : 0;
    }
  }
  Wear(nullptr);
  OrdStore64(&gRoundBDone, 1);
  ParkForever();
}
void PinnedSpawn(const uint64_t[3], uint64_t out[3]) {
  out[0] = reinterpret_cast<uint64_t>(KernelSpawnDetached(reinterpret_cast<const void*>(&Pinned), 0));
}

// held's threads.
[[noreturn]] KRAKEN_SCC_ABI void HeldExit(uint64_t) { ExitSelf(); }
// The partner of the held row's wait: each of its parks and the main thread's is a switch, so a CPU
// running either dispatches again (the deferred stack free waits for every running CPU's dispatch).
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
[[noreturn]] KRAKEN_SCC_ABI void HeldSpin(uint64_t) {
  for (;;) {
    Routine<UnparkFn>(kSccRtUnpark)(reinterpret_cast<uint64_t>(Self()));
    Routine<ParkFn>(kSccRtPark)();
  }
}
// A thread spawned with HOME = slot_home (its slot and first stack are charged there), moved onto a
// tier-2 reservation charged to t2_home, then spawned with HOME = run_home.
SccTcb* SpawnCharged(DomRecord* slot_home, DomRecord* t2_home, DomRecord* run_home, KRAKEN_SCC_ABI void (*f)(uint64_t)) {
  SccTcb* me = Self();
  const uint64_t old = Ld(&me->home);
  OrdStore64(&me->home, DomNameOf(slot_home));
  Routine<ReserveFn>(kSccRtThreadReserve)();
  const uint64_t tcb = Routine<AllocTcbFn>(kSccRtAllocTcb)(kTcbHeader, 1);
  SccTcb* t = reinterpret_cast<SccTcb*>(tcb & ~kColourMask);
  Routine<InitFn>(kSccRtThreadInit)(tcb);
  OrdStore64(&me->home, DomNameOf(t2_home));
  const uint64_t top = StackProbeTier2(t);
  OrdStore64(&me->home, DomNameOf(run_home));  // the new thread's HOME is the spawner's at the spawn
  const int64_t r = top != 0 ? Routine<SpawnFn>(kSccRtSpawn)(tcb, top, reinterpret_cast<uint64_t>(f), 0, 0, 0) : 0;
  OrdStore64(&me->home, old);
  return r > 0 ? t : nullptr;
}

#if defined(KRAKEN_LINE_REC_TEST) && KRAKEN_LINE_REC_TEST
/* LINE_REC_TEST=1 (build.sh): the line slots' record word, after the publication rows. Lines "line rec test: <row>: ok"
   or ": FAILED" and "line rec test info: ...", then "line rec test: done, failures <n>" (a count of their own, so the
   dom pub rows and their done line are as without it). One test line, made here; its handler runs nothing. Each bind
   is made by a detached kernel thread wearing the binder's record as ACTING: kernel-code threads are never walked
   (MarkCheckpoint), so the env, kept nowhere else, is reached only through the slot. */
uint32_t gLrFailed = 0;
void LrCheck(const char* what, bool ok) {
  DisplayString("line rec test: ");
  DisplayString(what);
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
  if (!ok) ++gLrFailed;
}
void LrInfo(const char* what, uint64_t a, uint64_t b) {
  DisplayString("line rec test info: ");
  DisplayString(what);
  DisplayString(" ");
  DisplayUint64(a);
  DisplayString(" ");
  DisplayUint64(b);
  DisplayString("\n");
}
extern "C" KRAKEN_SCC_ABI void LineRecNop(uint64_t, uint64_t) {}
using RebindFn = KRAKEN_SCC_ABI LineClosure (*)(uint64_t, uint64_t, uint64_t, uint64_t);
struct LrBind {
  LineSlot* s;
  uint64_t acting, code, env, cpu, done;
};
LrBind gLrBind;
[[noreturn]] KRAKEN_SCC_ABI void LrBinder(uint64_t) {
  OrdStore64(&Self()->acting, gLrBind.acting);  // the binder's record; this thread allocates nothing
  gLrBind.cpu = ThisCpuIndex();
  Routine<RebindFn>(kSccRtRebind)(reinterpret_cast<uint64_t>(gLrBind.s), gLrBind.s->line, gLrBind.code, gLrBind.env);
  OrdStore64(&gLrBind.done, 1);
  ParkForever();  // a detached kernel thread never exits (and a driver's weight is moot once parked)
}
void LrSpawn(const uint64_t[3], uint64_t out[3]) {
  out[0] = reinterpret_cast<uint64_t>(KernelSpawnDetached(reinterpret_cast<const void*>(&LrBinder), 0));
}
// A bind of (code, env) to s by a new thread whose ACTING is `acting`, spawned on CPU `on` (KernelSpawn queues a
// thread where it is spawned; another CPU's by CpuCall); false on a 5 s bound. *cpu: the CPU the binder ran on.
bool LrBindAs(LineSlot* s, const DomRecord* acting, uint64_t code, uint64_t env, uint64_t* cpu,
              uint32_t on = ThisCpuIndex()) {
  gLrBind.s = s;
  gLrBind.acting = acting != nullptr ? DomNameOf(acting) : 0;
  gLrBind.code = code;
  gLrBind.env = env;
  OrdStore64(&gLrBind.done, 0);
  uint64_t out[3] = {0, 0, 0};
  if (on == ThisCpuIndex()) {
    LrSpawn(out, out);
  } else {
    CpuCall(on, &LrSpawn, 0, 0, 0, out);
  }
  if (out[0] == 0) return false;
  const uint64_t end = rdtsc() + Ms(5000);
  while (Ld(&gLrBind.done) == 0) {
    if (rdtsc() > end) return false;
    BusyMs(1);
  }
  *cpu = gLrBind.cpu;
  return true;
}
struct LrSnap {
  uint64_t epoch, exact, uncharged, closed, envs, first, root, p2roots, p2clears, sweeps;
};
LrSnap LrNow() {
  const MarkRootCounts m = MarkRootCountsOf();
  uint64_t lr[3];
  LineRecCounts(lr);
  return LrSnap{Epoch(), LastExact(), MarkDomUncharged(), MarkDomClosed(), m.line_envs, m.line_env_first,
                m.line_env_root, lr[0], lr[1], lr[2]};
}
// One generation: from just after a publication to just after the next. false on the bound.
bool LrGen(LrSnap* a, LrSnap* b) {
  if (!WaitEpoch(Epoch() + 1)) return false;
  *a = LrNow();
  if (!WaitEpoch(a->epoch + 1)) return false;
  *b = LrNow();
  return true;
}
void LrInfoGen(const char* what, const LrSnap& a, const LrSnap& b) {
  DisplayString("line rec test info: ");
  DisplayString(what);
  DisplayString(": epoch ");
  DisplayUint64(b.epoch);
  DisplayString(b.exact == b.epoch ? " EXACT" : " INEXACT");
  DisplayString(", uncharged +");
  DisplayUint64(b.uncharged - a.uncharged);
  DisplayString(", closed +");
  DisplayUint64(b.closed - a.closed);
  DisplayString(", line envs +");
  DisplayUint64(b.envs - a.envs);
  DisplayString(", first marks +");
  DisplayUint64(b.first - a.first);
  DisplayString(", root charged +");
  DisplayUint64(b.root - a.root);
  DisplayString(", phase 2 roots +");
  DisplayUint64(b.p2roots - a.p2roots);
  DisplayString(", phase 2 clears +");
  DisplayUint64(b.p2clears - a.p2clears);
  DisplayString("\n");
}

void LineRecRows(SccTcb* me, DomRecord* root) {
  DomRecord *dEnv = nullptr, *dP = nullptr, *dC = nullptr, *dG = nullptr, *dQ = nullptr;
  bool made = DomNew(root, true, 1 << 20, &dEnv) == kDomOk && DomNew(root, true, 1 << 20, &dP) == kDomOk &&
              DomNew(dP, true, 512 << 10, &dC) == kDomOk && DomNew(dC, true, 256 << 10, &dG) == kDomOk &&
              DomNew(root, true, 1 << 20, &dQ) == kDomOk;
  LineSlot* s = made ? LineCreate("line rec test", ThisCpuIndex()) : nullptr;
  const uint64_t nop = reinterpret_cast<uint64_t>(&LineRecNop);
  LineAllowCode(nop, nop + 1);
  Wear(dEnv);
  uint64_t env = 0;  // kO bytes, held by the test's kernel root until the slot holds it
  if (s != nullptr) {
    const uint64_t fl = IrqSaveCli();
    env = Obj(dEnv, 128);
    if (env != 0) Hold(env, dEnv);
    IrqRestore(fl);
  }
  Wear(nullptr);
  LrCheck("setup: the domains, the test line and the env", made && s != nullptr && env != 0 && Ld(&s->rec) == 0);
  if (!made || s == nullptr || env == 0) return;
  const uint64_t envw = env & ~kColourMask;  // colour 0: the census takes it in every generation (no kernel-root recolour)

  // base: nothing bound; three generations EXACT, nothing uncharged or closed, no line env walked.
  bool base = true;
  for (uint32_t i = 0; i < 3 && base; ++i) {
    LrSnap a{}, b{};
    base = LrGen(&a, &b) && b.exact == b.epoch && b.uncharged == a.uncharged && b.closed == a.closed &&
           b.envs == a.envs;
    LrInfoGen("base", a, b);
  }
  LrCheck("base: three generations EXACT, uncharged +0, closed +0, line envs +0, with no line bound", base);

  // env: bound by a thread wearing dEnv; for three generations the slot names dEnv, the publication is EXACT, nothing
  // is uncharged or closed, the walk makes the first mark of the env each generation (twice walked), and dEnv's
  // published slot is exactly the env's kO.
  uint64_t cpu = 0;
  // smp: the bind is made on the last CPU, the line's owner is this one (one CPU: VOID).
  const uint32_t far = gCpuCount >= 2 ? gCpuCount - 1 : ThisCpuIndex();
  bool env_ok = LrBindAs(s, dEnv, nop, envw, &cpu, far);
  Unhold();  // the slot holds the env now (or the bind failed and the rows end)
  LrInfo("env: binder CPU, line owner", cpu, Ld(&s->owner));
  LrInfo("env: slot record, dEnv", Ld(&s->rec), DomNameOf(dEnv));
  env_ok = env_ok && Ld(&s->rec) == DomNameOf(dEnv);
  const bool remote = env_ok && cpu != Ld(&s->owner);
  uint32_t env_gens = 0;
  for (uint32_t i = 0; i < 3 && env_ok; ++i) {
    LrSnap a{}, b{};
    env_ok = LrGen(&a, &b);
    LrInfoGen("env", a, b);
    LrInfo("env: dEnv published bytes, kO", DomPubTestTraced(dEnv), kO);
    env_ok = env_ok && b.exact == b.epoch && b.uncharged == a.uncharged && b.envs - a.envs == 2 && b.first - a.first >= 1 &&
             b.closed == a.closed && b.root == a.root && DomPubTestTraced(dEnv) == kO;
    if (env_ok) ++env_gens;
  }
  LrCheck("env: the slot names the binder; three generations EXACT, uncharged +0, closed +0, line envs +2, first "
          "marks >= 1, dEnv published kO", env_ok && env_gens == 3);
  if (gCpuCount >= 2) {
    LrCheck("smp: a remote binder's record reached the owner's slot", remote);
  } else {
    DisplayString("line rec test: smp: VOID, one CPU\n");
  }

  // dead: dEnv killed with the line still bound; the sweep clears the word at the kill; from the first generation whose
  // start is past the kill's epoch, the env is charged to the root, EXACT, nothing uncharged.
  const uint64_t sw0 = LrNow().sweeps;
  bool dead = DomKill(root, dEnv, me) == kDomOk;
  const uint64_t kill_ep = DomCycleStarts();
  LrInfo("dead: slot record after the kill, kill epoch", Ld(&s->rec), kill_ep);
  LrCheck("dead: the kill's sweep clears the slot's record", dead && Ld(&s->rec) == 0 && LrNow().sweeps == sw0 + 1);
  dead = dead && WaitFlipPast(kill_ep);
  for (uint32_t i = 0; i < 2 && dead; ++i) {
    LrSnap a{}, b{};
    dead = LrGen(&a, &b);
    LrInfoGen("dead", a, b);
    dead = dead && b.exact == b.epoch && b.uncharged == a.uncharged && b.root - a.root >= 1 && b.first - a.first >= 1;
  }
  LrCheck("dead: two generations past the kill, EXACT, uncharged +0, the env charged to the root", dead);

  // sweep: bound under dG, a grandchild of dP; dP's kill clears the word (the subtree, not only dP).
  bool sweep = LrBindAs(s, dG, nop, envw, &cpu) && Ld(&s->rec) == DomNameOf(dG);
  sweep = sweep && DomKill(root, dP, me) == kDomOk;
  LrInfo("sweep: slot record after dP's kill, dG", Ld(&s->rec), DomNameOf(dG));
  LrCheck("sweep: a kill clears a record of its subtree", sweep && Ld(&s->rec) == 0);

  // p2: dQ bound, killed (swept), then bound again by a thread still wearing dQ in the kill's cycle; Phase 2 roots dQ
  // while it is not dead_at_start, and the first Phase 2 at which it is clears the word.
  bool p2 = LrBindAs(s, dQ, nop, envw, &cpu) && DomKill(root, dQ, me) == kDomOk && Ld(&s->rec) == 0;
  const uint64_t q_ep = DomCycleStarts();
  p2 = p2 && LrBindAs(s, dQ, nop, envw, &cpu);
  LrSnap a = LrNow();  // from the re-bind: the kill's cycle's own Phase 2 is the first that can root dQ
  const bool p2_premise = p2 && Ld(&s->rec) == DomNameOf(dQ) && DomCycleStarts() == q_ep;
  LrInfo("p2: slot record after the re-bind, dQ", Ld(&s->rec), DomNameOf(dQ));
  LrInfo("p2: kill epoch, cycle starts now", q_ep, DomCycleStarts());
  bool rooted = false, cleared = false;
  for (uint32_t i = 0; i < 6 && p2_premise && !cleared; ++i) {  // one publication at a time
    if (!WaitEpoch(a.epoch + 1)) break;
    const LrSnap b = LrNow();
    LrInfoGen("p2", a, b);
    LrInfo("p2: slot record, generation start", Ld(&s->rec), MarkDomStart());
    if (b.p2roots > a.p2roots && Ld(&s->rec) == DomNameOf(dQ)) rooted = true;
    if (Ld(&s->rec) == 0 && b.p2clears > a.p2clears) cleared = true;
    a = b;
  }
  LrCheck(p2_premise ? "p2: Phase 2 roots the dead record while it is not dead_at_start"
                     : "p2: VOID, the re-bind did not name dQ in the kill's cycle", rooted || !p2_premise);
  LrCheck(p2_premise ? "p2: the first Phase 2 at which it is dead_at_start clears the word"
                     : "p2: VOID, the re-bind did not name dQ in the kill's cycle", cleared || !p2_premise);

  DisplayString("line rec test: done, failures ");
  DisplayUint64(gLrFailed);
  DisplayString("\n");
}
#endif
#if defined(KRAKEN_LINE_HEAL_TEST) && KRAKEN_LINE_HEAL_TEST
/* LINE_HEAL_TEST=1 (build.sh, with LINE_REC_TEST=1): a line handler's heal, in place of the record word's rows.
   Lines "line heal test: <row>: ok", ": FAILED" or ": VOID, <cause>" and "line heal test info: ...", then
   "line heal test: done, failures <n>". One test line, made here, whose handler (LhHandler, kernel test code
   admitted with LineAllowCode) heals through slot 38 as a unit's handler would (kind 0, record 0) and moves the
   healed word between two cells: X, an old scalar object, is held by cell A of object PA or cell B of object PB,
   never both; PA and PB are held by the env E, which only the slot holds (kernel-code threads are never walked).
   So a move from a cell not yet scanned to one already scanned leaves X reachable through the scanned cell only,
   and only the heal's push marks it then. Each row fires the line by an IPI to its owner, one run at a time. */
using LeafFn = KRAKEN_SCC_ABI SccRtPair (*)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
extern "C" KRAKEN_SCC_ABI void LineEntry(uint64_t slot, uint64_t vector);  // entry.asm
uint32_t gLhFailed = 0;
void LhRow(const char* what, bool ok) {
  DisplayString("line heal test: ");
  DisplayString(what);
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
  if (!ok) ++gLhFailed;
}
void LhVoid(const char* what, const char* cause) {
  DisplayString("line heal test: ");
  DisplayString(what);
  DisplayString(": VOID, ");
  DisplayString(cause);
  DisplayString("\n");
}
void LhInfo(const char* what, uint64_t a, uint64_t b) {
  DisplayString("line heal test info: ");
  DisplayString(what);
  DisplayString(" ");
  DisplayUint64(a);
  DisplayString(" ");
  DisplayUint64(b);
  DisplayString("\n");
}
// The handler's words: the two cells, the bad colour it stores, the record names it sorts its pushes by, and its
// counts (each written by the handler alone, with interrupts masked, read by the test thread with OrdLoad64).
uint64_t gLhA, gLhB, gLhBad, gLhRecR, gLhRoot;
uint64_t gLhMoves, gLhEmpty, gLhClosed, gLhPushR, gLhPushRoot, gLhPushOther;
// PA and PB (their payload addresses), S's base, and the hides: moves A -> B made while PB was marked and PA not.
uint64_t gLhPa, gLhPb, gLhSBase, gLhHides;
// o's bit in the set's mark bitmap (its header word, o - 8).
bool LhMarked(const HealMarkSet* set, uint64_t o) {
  const uint64_t i = (o - 8 - gLhSBase) / 8;
  return (HealLoad64(&set->marks[i / 64]) >> (i % 64)) & 1;
}
extern "C" KRAKEN_SCC_ABI void LhHandler(uint64_t, uint64_t) {
  uint64_t* const a = reinterpret_cast<uint64_t*>(gLhA);
  uint64_t* const b = reinterpret_cast<uint64_t*>(gLhB);
  const uint64_t wa = OrdLoad64(a);
  uint64_t* const src = wa != 0 ? a : b;
  uint64_t* const dst = wa != 0 ? b : a;
  const uint64_t w = OrdLoad64(src);
  if (w == 0) {
    OrdStore64(&gLhEmpty, gLhEmpty + 1);
    return;
  }
  const uint64_t phase = HealLoad64(&gGcPhase);
  if ((phase & kPhaseOpen) == 0) {  // no cycle published: the leaf would end the unit
    OrdStore64(&gLhClosed, gLhClosed + 1);
    return;
  }
  const uint64_t c = ThisCpuIndex();
  HealMarkSet* const set = HealMarkSetOfColour(phase & kColourMask);
  const uint64_t n0 = set != nullptr && c < kHealCpus ? HealLoad64(&set->rows[c].logn) : 0;
  const LeafFn leaf = reinterpret_cast<LeafFn>(const_cast<void*>(gKabi.routine[kSccRtDomHealBarrier]));
  const SccRtPair r = leaf(0, (reinterpret_cast<uint64_t>(src) + 16) | gLhBad, 16, w, 0);
  const uint64_t n1 = set != nullptr && c < kHealCpus ? HealLoad64(&set->rows[c].logn) : 0;
  if (n1 > n0 && n1 <= kHealLogEntries) {  // this heal's push (nothing else runs on this CPU: interrupts masked)
    const uint64_t rec = set->logs[c][n1 - 1].rec;
    uint64_t* const k = rec == gLhRecR ? &gLhPushR : rec == gLhRoot ? &gLhPushRoot : &gLhPushOther;
    OrdStore64(k, *k + 1);
  }
  const uint64_t x = r.a & ~kColourMask;
  if (x == 0) return;
  // At most two moves per generation. A -> B only behind PB's mark and ahead of PA's (PA sits at the end of a
  // long chain, so it is marked well after PB): X then lives only in a cell already marked, and in the cell the
  // marker will still scan there is 0, so only the heal's push marks X. B -> A once PA is marked. Else X stays.
  const bool move = set != nullptr && (src == a ? LhMarked(set, gLhPb) && !LhMarked(set, gLhPa) : LhMarked(set, gLhPa));
  if (!move) {
    OrdStore64(src, x | gLhBad);  // held, still the bad colour: the next run heals it again
    return;
  }
  OrdStore64(dst, x | gLhBad);  // the move: dst first, so X is in one cell at every instant
  OrdStore64(src, 0);
  OrdStore64(&gLhMoves, gLhMoves + 1);
  if (src == a) OrdStore64(&gLhHides, gLhHides + 1);
}
struct LhSnap {
  uint64_t rec, root, dead, badslot, dnw, moves, empty, closed, pr, proot, pother, envs, first, wroot;
};
LhSnap LhNow() {
  const HealCounts h = HealCountsNow();
  const MarkRootCounts m = MarkRootCountsOf();
  return LhSnap{h.handler_rec, h.handler_root, h.handler_dead, h.handler_badslot, h.dead_no_write, Ld(&gLhMoves),
                Ld(&gLhEmpty), Ld(&gLhClosed), Ld(&gLhPushR), Ld(&gLhPushRoot), Ld(&gLhPushOther),
                m.line_envs, m.line_env_first, m.line_env_root};
}
void LhInfoDelta(const char* what, const LhSnap& a, const LhSnap& b) {
  DisplayString("line heal test info: ");
  DisplayString(what);
  DisplayString(": handler rec +");
  DisplayUint64(b.rec - a.rec);
  DisplayString(", root +");
  DisplayUint64(b.root - a.root);
  DisplayString(" (dead +");
  DisplayUint64(b.dead - a.dead);
  DisplayString(", bad slot +");
  DisplayUint64(b.badslot - a.badslot);
  DisplayString("), dead_no_write +");
  DisplayUint64(b.dnw - a.dnw);
  DisplayString(", moves +");
  DisplayUint64(b.moves - a.moves);
  DisplayString(", empty +");
  DisplayUint64(b.empty - a.empty);
  DisplayString(", closed +");
  DisplayUint64(b.closed - a.closed);
  DisplayString(", pushes under R +");
  DisplayUint64(b.pr - a.pr);
  DisplayString(" root +");
  DisplayUint64(b.proot - a.proot);
  DisplayString(" other +");
  DisplayUint64(b.pother - a.pother);
  DisplayString(", line envs +");
  DisplayUint64(b.envs - a.envs);
  DisplayString(", first marks +");
  DisplayUint64(b.first - a.first);
  DisplayString(", root charged +");
  DisplayUint64(b.wroot - a.wroot);
  DisplayString("\n");
}
void LhIpiSelf(uint64_t vector) {
  auto lapic = reinterpret_cast<volatile uint32_t*>(readgsqword(offsetof(Cpu, lapic)));
  gApic.ipi(lapic, 0, static_cast<uint32_t>(vector) | (1u << 14) | (1u << 18));  // fixed, self
}
void LhIpiOn(const uint64_t in[3], uint64_t[3]) { LhIpiSelf(in[0]); }
// One run of a line whose record is at s (a made slot or a fake): an IPI to the CPU that takes it, then a wait for
// its runs word to move (false on a 100 ms bound). A fake has no owner: the CPU in whose space its vector was taken
// (fake_cpu) takes it.
constexpr uint32_t kLhOwner = ~0u;  // LhFire's fake_cpu for a made slot: its owner
bool LhFire(LineSlot* s, uint64_t vector, uint32_t fake_cpu = kLhOwner) {
  const uint64_t runs0 = Ld(&s->runs);
  const uint32_t owner = fake_cpu != kLhOwner ? fake_cpu : static_cast<uint32_t>(Ld(&s->owner));
  if (owner == ThisCpuIndex()) {
    LhIpiSelf(vector);
  } else {
    uint64_t out[3] = {0, 0, 0};
    CpuCall(owner, &LhIpiOn, vector, 0, 0, out);
  }
  const uint64_t end = rdtsc() + Ms(100);
  while (Ld(&s->runs) == runs0) {
    if (rdtsc() > end) return false;
    cpu_relax();
  }
  return true;
}
// Fires about every millisecond until `gens` publications have passed (false on a run's bound or the epoch's).
bool LhFireGens(LineSlot* s, uint64_t gens) {
  const uint64_t e = Epoch() + gens;
  const uint64_t end = rdtsc() + Ms(30000) * gens;
  while (Epoch() < e) {
    if (rdtsc() > end || !LhFire(s, s->vector)) return false;
    BusyMs(1);
  }
  return true;
}
// A traced object of n scalar and m trace words (its trace words at b - 16 - 8j), allocated under r (worn).
uint64_t LhObj(DomRecord* r, uint64_t n, uint64_t m) {
  const uint64_t bytes = (8 * (1 + n + m) + 15) & ~uint64_t{15};
  if (Room(r) < bytes + kDomAllowanceFloor) return 0;
  Wear(r);
  const uint64_t o = SccRtAlloc(kObjTag | n << kHeaderNShift | m << 22, 1, 1 + n + m);
  Wear(nullptr);
  return o & ~kColourMask;
}
// LhObj, then its reference (with `bits` or'd in) stored to *cell, in one section with interrupts masked. This
// test's thread is kernel code: never walked (MarkCheckpoint), preemptible anywhere, and no barrier is on its
// stores (marker_roots_x64.h, C: kernel-code threads). An object held only in its registers across a flip can
// be old and unmarked when stored into a cell the marker already scanned: a marked -> unmarked edge (the closure
// check's cause F). Masked, this CPU answers neither round A nor the generation's acknowledgement inside the
// pair, and is not switched to another thread (the flipper's included). The drains run only in MarkFlipDone,
// after every CPU acknowledged the generation (PhaseFlip). So a scan of generation g that comes before the store
// means this CPU acknowledged g before the pair began, and Place colours the object grey (black from `h1c`);
// otherwise every scan of g comes after the store, and the object is reached through the cell.
// LINE_HEAL_CHAIN_NEG=1 (a test build): one chain link is made the unmasked way instead (LhChainNegLink).
uint64_t LhObjInto(DomRecord* r, uint64_t n, uint64_t m, uint64_t cell, uint64_t bits) {
  const uint64_t f = IrqSaveCli();
  const uint64_t o = LhObj(r, n, m);
  if (o != 0) OrdStore64(reinterpret_cast<uint64_t*>(cell), o | bits);
  IrqRestore(f);
  return o;
}
#if defined(KRAKEN_LINE_HEAL_CHAIN_NEG) && KRAKEN_LINE_HEAL_CHAIN_NEG
// The negative control's link: the object made in a masked section (as every kernel-code allocation is), then
// held only in this thread's registers with interrupts enabled across two flips, and stored into its cell by the
// hook below (from a termination round's handler, so after that round's drain scanned the cell's object and
// before the term). The closure check must PANIC (cause F).
constexpr uint64_t kLhChainNegAt = 64;  // the link (chain index) made this way
}  // namespace
uint64_t MarkCycleGen();  // marker_colour_x64.cc (mark_x64.h): gMarkClamp, the cycle's generation from MarkFlip on
uint64_t gLcnArmed, gLcnCell, gLcnSrc, gLcnObj, gLcnGen;  // armed: 1 armed, 2 stored
// From the termination round's handler (marker_colour_x64.cc RoundFn, KRAKEN_LINE_HEAL_CHAIN_NEG_ROUND), on any
// CPU, after that round's drain ran to empty: once the source is marked (so scanned) and the object is not, the
// one store, and nothing pushes the object before the term.
void LhChainNegRound() {
  if (OrdLoad64(&gLcnArmed) != 1) return;
  if (MarkPeek(gLcnSrc) != kTraceOld || MarkPeek(gLcnObj) == kTraceOld) return;
  if (Cas64(&gLcnArmed, 1, 3) != 1) return;
  OrdStore64(reinterpret_cast<uint64_t*>(gLcnCell), gLcnObj);
  OrdStore64(&gLcnGen, MarkCycleGen());
  OrdStore64(&gLcnArmed, 2);
}
namespace {
uint64_t LhChainNegLink(DomRecord* r, uint64_t cell) {
  const uint64_t f = IrqSaveCli();  // the allocation masked, as every kernel-code allocation must be; the hold is not
  const uint64_t g0 = MarkCycleGen();
  const uint64_t o = LhObj(r, 0, 1);
  IrqRestore(f);
  if (o == 0) return 0;
  const uint64_t end = rdtsc() + Ms(10000);
  while (MarkCycleGen() < g0 + 2 && rdtsc() < end) __asm__ volatile("pause");  // o: old, from a closed generation
  if (MarkCycleGen() < g0 + 2) {  // no two flips in the bound: not armed (VOID)
    OrdStore64(reinterpret_cast<uint64_t*>(cell), o);
    DisplayString("line heal chain neg: no two flips, not armed (VOID)\n");
    return o;
  }
  gLcnCell = cell;
  gLcnSrc = cell + 16;  // the cell is word 0 of the previous link (its base - 16)
  gLcnObj = o;
  OrdStore64(&gLcnArmed, 1);
  DisplayString("line heal chain neg: armed, source ");
  DisplayUint64(gLcnSrc);
  DisplayString(", object ");
  DisplayUint64(o);
  DisplayString(", born at generation ");
  DisplayUint64(g0);
  DisplayString(", armed at generation ");
  DisplayUint64(MarkCycleGen());
  DisplayString("\n");
  while (OrdLoad64(&gLcnArmed) != 2 && rdtsc() < end) __asm__ volatile("pause");
  if (Cas64(&gLcnArmed, 1, 0) == 1) {  // not taken by a round: disarmed, stored here (VOID)
    OrdStore64(reinterpret_cast<uint64_t*>(cell), o);
    DisplayString("line heal chain neg: not stored by a round (VOID)\n");
    return o;
  }
  while (OrdLoad64(&gLcnArmed) != 2) __asm__ volatile("pause");  // a round's store in progress (3)
  DisplayString("line heal chain neg: stored in generation ");
  DisplayUint64(OrdLoad64(&gLcnGen));
  DisplayString("\n");
  return o;
}
#endif
// The record word of the test's own line, stored as a rebind stores it: from its owner with interrupts masked.
[[maybe_unused]] void LhSetRecOn(const uint64_t in[3], uint64_t[3]) {
  const uint64_t f = IrqSaveCli();
  OrdStore64(reinterpret_cast<uint64_t*>(in[0]), in[1]);
  IrqRestore(f);
}
[[maybe_unused]] void LhSetRec(LineSlot* s, uint64_t w) {
  uint64_t in[3] = {reinterpret_cast<uint64_t>(&s->rec), w, 0}, out[3] = {0, 0, 0};
  if (Ld(&s->owner) == ThisCpuIndex()) {
    LhSetRecOn(in, out);
  } else {
    CpuCall(static_cast<uint32_t>(Ld(&s->owner)), &LhSetRecOn, in[0], in[1], 0, out);
  }
}
[[maybe_unused]] alignas(128) LineSlot gLhFake;  // bs1: a slot outside the slot array

void LineHealRows(SccTcb* me, DomRecord* root) {
  // boot: LineEntry's per-CPU records are 64-byte lines (entry.asm's align 64 and shl r13, 6).
  LhInfo("boot: gLineCpu, its line offset", reinterpret_cast<uint64_t>(&gLineCpu[0]),
         reinterpret_cast<uint64_t>(&gLineCpu[0]) % 64);
  LhRow("boot: gLineCpu is 64-byte aligned, a 64-byte record per CPU",
        reinterpret_cast<uint64_t>(&gLineCpu[0]) % 64 == 0 && kLineCpuStride == 64);

  DomRecord *dR = nullptr, *dK = nullptr, *dS = nullptr;
  bool made = DomNew(root, true, 4 << 20, &dR) == kDomOk && DomNew(root, true, 1 << 20, &dK) == kDomOk &&
              DomNew(root, true, 1 << 20, &dS) == kDomOk;
  LineSlot* s = made ? LineCreate("line heal test", ThisCpuIndex()) : nullptr;
  const uint64_t h = reinterpret_cast<uint64_t>(&LhHandler);
  LineAllowCode(h, h + 1);
  // E holds PB and the head of a chain of kLhChain one-cell objects whose last holds PA, so the marker reaches PA
  // kLhChain scans after PB; PA's cell holds X, an old scalar object by the first fire. All under dR. E is bound
  // first (the line's env is a kernel root) and each store puts a newer object into an older one, so no store
  // makes an edge from a young object to an unmarked old one.
  constexpr uint64_t kLhChain = 16384;
  uint64_t pb = 0, e = 0;
  if (made) {  // PB into E, and E on the test's kernel root, in PB's and E's masked section, until the line holds E
    const uint64_t f = IrqSaveCli();
    pb = LhObj(dR, 0, 1);
    e = pb != 0 ? LhObj(dR, 0, 2) : 0;
    if (e != 0) {
      OrdStore64(reinterpret_cast<uint64_t*>(e - 24), pb);
      Hold(e, dR);
    }
    IrqRestore(f);
  }
  uint64_t cpu = 0;
  bool bound = s != nullptr && pb != 0 && e != 0;
  bound = bound && LrBindAs(s, dR, h, e, &cpu);  // E: colour 0, taken by the census in every generation
  Unhold();
  uint64_t cell = bound ? e - 16 : 0;
  for (uint64_t k = 0; k < kLhChain && cell != 0; ++k) {
#if defined(KRAKEN_LINE_HEAL_CHAIN_NEG) && KRAKEN_LINE_HEAL_CHAIN_NEG
    const uint64_t c = k == kLhChainNegAt ? LhChainNegLink(dR, cell) : LhObjInto(dR, 0, 1, cell, 0);
#else
    const uint64_t c = LhObjInto(dR, 0, 1, cell, 0);  // each link stored masked with its allocation (LhObjInto)
#endif
    cell = c != 0 ? c - 16 : 0;
  }
  const uint64_t pa = cell != 0 ? LhObjInto(dR, 0, 1, cell, 0) : 0;
  const uint64_t good = PhaseGood();
  uint64_t bad = 0;
  for (uint64_t k = 0; k < 3 && bad == 0; ++k) {
    if ((uint64_t{1} << (kColourShift + k)) != good) bad = uint64_t{1} << (kColourShift + k);
  }
  const uint64_t x = pa != 0 ? LhObjInto(dR, 7, 0, pa - 16, bad) : 0;  // PA's cell := X with the bad colour
  const bool ok_setup = made && bound && x != 0 && pa != 0 && bad != 0;
  LhInfo("setup: X's header, the chain's length", x - 8, kLhChain);
  LhRow("setup: the domains, the test line, X, PA, PB and the env", ok_setup);
  if (!ok_setup) {
    DisplayString("line heal test: done, failures ");
    DisplayUint64(gLhFailed);
    DisplayString("\n");
    return;
  }
  gLhA = pa - 16;  // PA's cell holds X (bad colour) since LhObjInto above
  gLhB = pb - 16;
  gLhPa = pa;
  gLhPb = pb;
  gLhSBase = HeapSBase();
  gLhBad = bad;
  gLhRoot = DomNameOf(DomRoot());
  LhInfo("setup: binder CPU, line owner", cpu, Ld(&s->owner));
  // Two publications, so X, PA, PB and E are old (a young object is never pushed).
  bound = bound && WaitEpoch(Epoch() + 2);

  // D-h1: a live binder's record: the heal charges R, and the walk charges R too (root charged +0).
  gLhRecR = DomNameOf(dR);
  LhSnap a = LhNow();
  bool h1 = bound && LhFireGens(s, 4);
  LhSnap b = LhNow();
  LhInfoDelta("d_h1", a, b);
  h1 = h1 && b.rec - a.rec >= 1 && b.pr - a.pr >= 1 && b.root == a.root && b.badslot == a.badslot &&
       b.first - a.first >= 1 && b.wroot == a.wroot;
  LhRow("d_h1: handler rec >= 1, pushes under R >= 1, handler root +0, bad slot +0, first marks >= 1, root charged +0",
        h1);

#if defined(KRAKEN_LINE_REC_NEG) && KRAKEN_LINE_REC_NEG == 2  // LINE_REC_NEG=no_sweep: D-h2
  // D-h2: dK bound and killed; the kill leaves the word (no sweep), so from the first generation whose start is
  // past the kill's epoch until its Phase 2 clears the word, the heal reads a dead_at_start record.
  gLhRecR = DomNameOf(dK);
  bool h2 = LrBindAs(s, dK, h, e, &cpu) && Ld(&s->rec) == DomNameOf(dK) && DomKill(root, dK, me) == kDomOk;
  const uint64_t kill_ep = DomCycleStarts();
  LhInfo("d_h2: slot record after the kill, kill epoch", Ld(&s->rec), kill_ep);
  h2 = h2 && Ld(&s->rec) == DomNameOf(dK) && WaitFlipPast(kill_ep);
  const uint64_t fire_gen = MarkDomStart();
  a = LhNow();
  uint64_t fires = 0;
  while (h2 && Ld(&s->rec) != 0 && fires < 100000 && LhFire(s, s->vector)) ++fires;
  const uint64_t clear_gen = MarkDomStart();
  LhInfo("d_h2: fire generation, clear generation", fire_gen, clear_gen);
  LhInfo("d_h2: fires before the clear, slot record now", fires, Ld(&s->rec));
  const LhSnap w = LhNow();
  const uint64_t hides0 = Ld(&gLhHides);
  h2 = h2 && LhFireGens(s, 8);  // after the clear: the root's, through the 0 word, 8 generations
  b = LhNow();
  LhInfo("d_h2: hides after the clear, generations", Ld(&gLhHides) - hides0, 8);
  LhInfoDelta("d_h2 window", a, w);
  LhInfoDelta("d_h2", a, b);
  if (w.dead == a.dead) {
    LhVoid("d_h2", "handler dead +0 (Phase 2 cleared the word before a run)");
  } else {
    h2 = h2 && b.root - a.root >= 1 && b.proot - a.proot >= 1 && b.pr == a.pr && b.dnw == a.dnw;
    LhRow("d_h2: handler dead >= 1, handler root >= 1, pushes under the root >= 1, none under R, dead_no_write +0",
          h2);
  }
#elif !(defined(KRAKEN_LINE_REC_NEG) && KRAKEN_LINE_REC_NEG)  // the honest image: D-h3 and the slot teeth
  // D-h3: dS bound and killed; the sweep clears the word at the kill, so the heal is the root's.
  gLhRecR = DomNameOf(dS);
  bool h3 = LrBindAs(s, dS, h, e, &cpu) && Ld(&s->rec) == DomNameOf(dS) && DomKill(root, dS, me) == kDomOk;
  LhInfo("d_h3: slot record after the kill, dS", Ld(&s->rec), DomNameOf(dS));
  h3 = h3 && Ld(&s->rec) == 0;
  a = LhNow();
  h3 = h3 && LhFireGens(s, 2);
  b = LhNow();
  LhInfoDelta("d_h3", a, b);
  LhRow("d_h3: the kill's sweep clears the word; handler root >= 1, handler dead +0, rec +0",
        h3 && b.root - a.root >= 1 && b.dead == a.dead && b.rec == a.rec);

  // Bound again under dR for the record-word teeth.
  gLhRecR = DomNameOf(dR);
  bool rb = LrBindAs(s, dR, h, e, &cpu) && Ld(&s->rec) == DomNameOf(dR);
  // bad_rec: a word that names no record, stored into the test's own slot as a rebind stores it.
  constexpr uint64_t kNoRecord = 0x1230;
  LhSetRec(s, kNoRecord);
  a = LhNow();
  bool br = rb && LhFire(s, s->vector) && LhFire(s, s->vector);
  b = LhNow();
  LhSetRec(s, DomNameOf(dR));
  LhInfoDelta("bad_rec", a, b);
  LhRow("bad_rec: a record word naming no record: handler root >= 1, rec +0, bad slot +0, no fault",
        br && b.root - a.root >= 1 && b.rec == a.rec && b.badslot == a.badslot);
  // rec0: the honest line with its word 0 (the sp-valid, no-record path).
  LhSetRec(s, 0);
  a = LhNow();
  bool r0 = rb && LhFire(s, s->vector) && LhFire(s, s->vector);
  b = LhNow();
  LhSetRec(s, DomNameOf(dR));
  LhInfoDelta("rec0", a, b);
  LhRow("rec0: the word 0: handler root >= 1, rec +0, bad slot +0",
        r0 && b.root - a.root >= 1 && b.rec == a.rec && b.badslot == a.badslot);

  // bs1: a fake slot outside the slot array, registered through LineEntry as LineCreate registers a slot, with a
  // live record; the bound fails on the range.
  gLhFake.closure[0] = h;
  gLhFake.closure[1] = e;
  OrdStore64(&gLhFake.rec, DomNameOf(dR));
  const uint32_t here = ThisCpuIndex();  // the fakes' vectors are taken in this CPU's space and fired there
  const uint32_t v1 = IrqAllocate(here, &LineEntry, reinterpret_cast<uint64_t>(&gLhFake), "line heal fake");
  LhInfo("bs1: fake slot, vector", reinterpret_cast<uint64_t>(&gLhFake), v1);
  a = LhNow();
  bool bs1 = v1 != 0 && LhFire(&gLhFake, v1, here) && LhFire(&gLhFake, v1, here);
  b = LhNow();
  OrdStore64(&gLhFake.closure[0], 0);  // a later run of the vector runs nothing
  LhInfoDelta("bs1", a, b);
  LhRow("bs1: a slot outside the array: handler bad slot >= 1, root >= 1, rec +0, no fault",
        bs1 && b.badslot - a.badslot >= 1 && b.root - a.root >= 1 && b.rec == a.rec);
  // bs2: off the stride, inside the array: the second line of an unmade slot j (j + 1 < n, n the slots sized at boot).
  const uint64_t n = LineSlotCount();
  uint64_t j = n;
  for (uint64_t i = 0; i + 1 < n && j == n; ++i) {
    if (LineSlotAt(i) == nullptr) j = i;
  }
  if (j == n) {
    LhVoid("bs2", "no unmade slot left");
  } else {
    LineSlot* const f2 = reinterpret_cast<LineSlot*>(Ld(&gLineSlotsBase) + kLineSlotBytes * j + 64);
    f2->closure[0] = h;
    f2->closure[1] = e;
    OrdStore64(&f2->rec, DomNameOf(dR));
    const uint32_t v2 = IrqAllocate(here, &LineEntry, reinterpret_cast<uint64_t>(f2), "line heal fake2");
    LhInfo("bs2: unmade slot, vector", j, v2);
    a = LhNow();
    bool bs2 = v2 != 0 && LhFire(f2, v2, here) && LhFire(f2, v2, here);
    b = LhNow();
    OrdStore64(&f2->closure[0], 0);
    LhInfoDelta("bs2", a, b);
    LhRow("bs2: off the stride inside the array: handler bad slot >= 1, root >= 1, rec +0, no fault",
          bs2 && b.badslot - a.badslot >= 1 && b.root - a.root >= 1 && b.rec == a.rec);
  }
#endif
  (void)dK, (void)dS, (void)me;
  DisplayString("line heal test: done, failures ");
  DisplayUint64(gLhFailed);
  DisplayString("\n");
}
#endif

#if defined(KRAKEN_STACKB_TEST) && KRAKEN_STACKB_TEST
/* STACKB_TEST=1 (build.sh; -stackbtest): the tier-2 charge words' rows (stack_x64.h, StackDrainRec), after the
   publication rows, each "stackb test: <row>: <what>: ok|FAILED", info lines "stackb test info: ...", and a done line
   with a count of their own. Threads are moved onto tier-2 by GrowOnKernelStack's take (StackTestTake) under a test
   domain's HOME, spawned, and exit at once; the trimmer is held off while the words are read. STACKB_TEST=2 (SBM;
   -stackbtest2): the move rows instead (StackbMoveRows), the set by the CPU count of the boot; STACKB_TEST=3 (SBS;
   -stackbtest3): the move's stop row alone (StackbStopRow). */
uint64_t gSbFailed = 0;
#if KRAKEN_STACKB_TEST == 1
uint64_t gSbClaimed = 0, gSbLetGo = 0;  // freebusy: the claim the helper lets go of, and when it did
// stop: the drainer, on the last CPU under dK's HOME: a growth charge dK's budget refuses drains dK's 8 MiB entry
// (StackDrainRec, as every stack charge's refusal) while the main thread ends the unit; the stop ends the drain and
// the refusal's abort loses the claim to the stopper and acks (kStopAckLost), as a unit thread's grow would:
// StopPointA refuses the drainer as it does a unit thread in a routine (StackTestUnitLike), so only the drain's
// own stop test can end it.
uint64_t gSbStopHome = 0, gSbStopWhy = ~uint64_t{0};
[[noreturn]] KRAKEN_SCC_ABI void SbDrainer(uint64_t) {
  OrdStore64(&Self()->home, Ld(&gSbStopHome));
  uint64_t rec = 0;
  StackTestUnitLike(Self());
  const uint32_t why = DomGrowCharge(uint64_t{2} << 20, &rec);
  OrdStore64(&gSbStopWhy, why);
  if (why != 0) DomChargeRefused(why, kAbortStack, 0);
  DomRecordRefund(rec, uint64_t{2} << 20);  // not stopped (the row then reads FAILED at the stack line)
  ParkForever();
}
void SbDrainerSpawn(const uint64_t[3], uint64_t out[3]) {
  out[0] = reinterpret_cast<uint64_t>(KernelSpawnDetached(reinterpret_cast<const void*>(&SbDrainer), 0));
}
[[noreturn]] KRAKEN_SCC_ABI void SbLetGo(uint64_t) {
  BusyMs(50);
  OrdStore64(&gSbLetGo, 1);
  StackTestClaim(Ld(&gSbClaimed), false);
  ParkForever();
}
#endif
void SbCheck(const char* what, bool ok) {
  DisplayString("stackb test: ");
  DisplayString(what);
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
  if (!ok) ++gSbFailed;
}
void SbInfo(const char* what, uint64_t a, uint64_t b) {
  DisplayString("stackb test info: ");
  DisplayString(what);
  DisplayString(" ");
  DisplayUint64(a);
  DisplayString(" ");
  DisplayUint64(b);
  DisplayString("\n");
}
uint64_t SbWord(uint64_t res, unsigned k) {
  uint64_t w[2];
  StackTestWord(res, w);
  return w[k];
}
// A thread with its slot and first stack on the root, taken onto tier-2 for c bytes under home's HOME (not
// spawned): its TCB, or nullptr; *res its reservation. gSbTcb keeps each one's id (with its colour) for SbExit.
uint64_t gSbTcb[32];
int64_t gSbSpawnR = 0;
uint64_t gSbExitMs = 0;
uint64_t gSbN = 0;
SccTcb* SbTake(DomRecord* root, DomRecord* home, uint64_t c, uint64_t* res, uint64_t* id = nullptr,
               uint32_t* why = nullptr) {
  SccTcb* me = Self();
  const uint64_t old = Ld(&me->home);
  OrdStore64(&me->home, DomNameOf(root));
  Routine<ReserveFn>(kSccRtThreadReserve)();
  const uint64_t tcb = Routine<AllocTcbFn>(kSccRtAllocTcb)(kTcbHeader, 1);
  SccTcb* t = reinterpret_cast<SccTcb*>(tcb & ~kColourMask);
  Routine<InitFn>(kSccRtThreadInit)(tcb);
  OrdStore64(&me->home, DomNameOf(home));
  const uint64_t top = StackTestTake(t, c, res, why);
  OrdStore64(&me->home, old);
  if (top != 0 && gSbN < 32) gSbTcb[gSbN++] = tcb;
  if (id != nullptr) *id = tcb;
  return top != 0 ? t : nullptr;
}
// A thread of SbTake's (its id) spawned under home's HOME to exit at once: the spawn's result.
[[maybe_unused]] int64_t SbSpawn(uint64_t id, DomRecord* home) {
  SccTcb* me = Self();
  SccTcb* t = reinterpret_cast<SccTcb*>(id & ~kColourMask);
  const uint64_t old = Ld(&me->home);
  OrdStore64(&me->home, DomNameOf(home));
  const int64_t r = Routine<SpawnFn>(kSccRtSpawn)(id, ThreadStackOf(t)->reserve_hi, reinterpret_cast<uint64_t>(&HeldExit), 0, 0, 0);
  OrdStore64(&me->home, old);
  return r;
}
// Once res's word is written by its thread's release and that thread (SbSpawn's id) has cleared its stack word,
// which it does after the give-back's unlock (DomT2Moved), so T + W never counts the range twice. A TCB slot is never
// reused, so the word stays readable (no deadline: the smoke's --wait bounds the boot).
[[maybe_unused]] bool SbJoin(uint64_t res, uint64_t id) {
  SccTcb* t = reinterpret_cast<SccTcb*>(id & ~kColourMask);
  while (SbWord(res, 0) == 0 || Ld(&t->kernel_spare2[kDomStackWord]) != 0) {
    for (int k = 0; k < 64; ++k) cpu_relax();
  }
  return true;
}
// The free ring emptied by the trimmer (its hold let go until no free entry is left; no deadline, the smoke's --wait
// bounds it), then held again, so that a row's takes find no earlier row's entry on top. The precondition line
// `stackb test info: <row>: free ring empty: yes` (the smoke reads the row VOID without it). Always true (it returns
// only once the ring is empty): a link in the rows' && chains.
[[maybe_unused]] bool SbQuiesce(const char* row) {
  StackTestMoveCounts m{};
  StackTestTrimHold(0);
  for (StackTestMoves(&m); m.free != 0; StackTestMoves(&m)) {
    for (int k = 0; k < 1024; ++k) cpu_relax();
  }
  StackTestTrimHold(1);
  DisplayString("stackb test info: ");
  DisplayString(row);
  DisplayString(": free ring empty: yes\n");
  return true;
}
[[maybe_unused]] void SbInfo1(const char* what, uint64_t a) {
  DisplayString("stackb test info: ");
  DisplayString(what);
  DisplayString(" ");
  DisplayUint64(a);
  DisplayString("\n");
}
// t (SbTake's) spawned to exit at once; true once its release wrote res's word (or the bound).
[[maybe_unused]] bool SbExit(SccTcb* t, DomRecord* home, uint64_t res, uint64_t ms = 2000) {
  SccTcb* me = Self();
  const uint64_t old = Ld(&me->home);
  OrdStore64(&me->home, DomNameOf(home));
  uint64_t tcb = 0;
  for (uint64_t i = 0; i < gSbN; ++i) tcb = (gSbTcb[i] & ~kColourMask) == reinterpret_cast<uint64_t>(t) ? gSbTcb[i] : tcb;
  const int64_t r = Routine<SpawnFn>(kSccRtSpawn)(tcb, ThreadStackOf(t)->reserve_hi,
                                                  reinterpret_cast<uint64_t>(&HeldExit), 0, 0, 0);
  OrdStore64(&me->home, old);
  gSbSpawnR = r;
  const uint64_t t0 = rdtsc(), end = t0 + Ms(ms);
  while (r > 0 && SbWord(res, 0) == 0 && rdtsc() < end) BusyMs(1);
  gSbExitMs = (rdtsc() - t0) / Ms(1);
  return r > 0 && SbWord(res, 0) != 0;
}
#if KRAKEN_STACKB_TEST == 1
void StackbRows(DomRecord* root) {
  constexpr uint64_t S = kSccStackBytes;
  DomRecord *dA = nullptr, *dB = nullptr, *dC = nullptr, *dD = nullptr;
  bool made = DomNew(root, true, 4 << 20, &dA) == kDomOk && DomNew(root, true, 4 << 20, &dB) == kDomOk &&
              DomNew(root, true, 3 * S, &dC) == kDomOk && DomNew(root, true, 3 * S, &dD) == kDomOk;
  StackTestTrimHold(1);
  const uint64_t nA = made ? DomNameOf(dA) : 0;
  // release: two dA threads (2S each) exit; each word is {dA, 2S} and dA's held is unchanged by the exits.
  uint64_t r1 = 0, r2 = 0;
  SccTcb* t1 = made ? SbTake(root, dA, 2 * S, &r1) : nullptr;
  SccTcb* t2 = t1 != nullptr ? SbTake(root, dA, 2 * S, &r2) : nullptr;
  const uint64_t hA0 = made ? Ld(&dA->held) : 0;
  bool rel = t2 != nullptr && SbExit(t1, dA, r1) && SbExit(t2, dA, r2);
  SbInfo("release: dA held before, after the exits", hA0, made ? Ld(&dA->held) : 0);
  SbInfo("release: words", SbWord(r1, 0), SbWord(r2, 1));
  rel = rel && Ld(&dA->held) == hA0 && SbWord(r1, 0) == nA && SbWord(r1, 1) == 2 * S && SbWord(r2, 0) == nA && SbWord(r2, 1) == 2 * S;
  SbCheck("release: each exit moved its charge to its reservation's word, the domain's held unchanged", rel);
  // reuse: a dA take of 2S reuses the newest (r2, w = 2S): held +0; a take of 4S reuses r1: held +2S.
  uint64_t r3 = 0, r4 = 0;
  uint64_t h = made ? Ld(&dA->held) : 0;
  SccTcb* t3 = rel ? SbTake(root, dA, 2 * S, &r3) : nullptr;
  const uint64_t d3 = made ? Ld(&dA->held) - h : 0;
  h = made ? Ld(&dA->held) : 0;
  SccTcb* t4 = t3 != nullptr ? SbTake(root, dA, 4 * S, &r4) : nullptr;
  const uint64_t d4 = made ? Ld(&dA->held) - h : 0;
  SbInfo("reuse: c = w: reservation, held delta", r3, d3);
  SbInfo("reuse: c = 2w: reservation, held delta", r4, d4);
  bool reuse = t4 != nullptr && r3 == r2 && r4 == r1 && d3 == 0 && d4 == 2 * S && SbWord(r3, 0) == 0 && SbWord(r4, 0) == 0 &&
               Ld(&t3->kernel_spare2[kDomStackWord]) == nA && Ld(&t4->kernel_spare2[kDomStackWord]) == nA;
  SbCheck("reuse: a take of the same HOME reuses the newest, charging max(0, c - w)", reuse);
  reuse = reuse && SbExit(t3, dA, r3) && SbExit(t4, dA, r4);  // words {dA, 2S} (r3), then {dA, 4S} (r4, newest)
  // foreign_moved: a dB take of 2S moves dA's newest (r4, {dA, 4S}): dA refunded 4S, dB charged max(2S, 4S) = 4S,
  // the word 0 while t5 runs, t5's t2_reused 4S; after t5's exit the word is {dB, 4S}; one move.
  uint64_t r5 = 0;
  h = made ? Ld(&dA->held) : 0;
  const uint64_t hB5 = made ? Ld(&dB->held) : 0;
  StackTestMoveCounts mv0{}, mv1{};
  StackTestMoves(&mv0);
  SccTcb* t5 = reuse ? SbTake(root, dB, 2 * S, &r5) : nullptr;
  StackTestMoves(&mv1);
  const uint64_t dA5 = made ? h - Ld(&dA->held) : 0, dB5 = made ? Ld(&dB->held) - hB5 : 0;
  const bool run5 = t5 != nullptr && SbWord(r5, 0) == 0 && ThreadStackOf(t5)->t2_reused == 4 * S;
  SbInfo("foreign_moved: reservation, dA's newest", r5, r4);
  SbInfo("foreign_moved: dA held down by, dB held up by", dA5, dB5);
  SbInfo("foreign_moved: moves, t2_reused", mv1.moves - mv0.moves, t5 != nullptr ? ThreadStackOf(t5)->t2_reused : 0);
  const bool exit5 = run5 && SbExit(t5, dB, r5);
  SbInfo("foreign_moved: word after the exit", SbWord(r5, 0), SbWord(r5, 1));
  SbCheck("foreign_moved: a foreign free reservation is moved, its record refunded, and the taker charged for what it holds",
          exit5 && r5 == r4 && dA5 == 4 * S && dB5 == 4 * S && mv1.moves - mv0.moves == 1 &&
              SbWord(r5, 0) == DomNameOf(dB) && SbWord(r5, 1) == 4 * S);
  // refused: dC (budget 3S) has an exited 2S entry on top; a dC take of 4S charges 2S more, refused (nothing else
  // of dC's to drain): the reservation goes back with {dC, 2S}, dC's held unchanged. From an empty free ring (here and
  // in the next rows: an earlier row's entry on top would be moved).
  uint64_t r6 = 0, r7 = 0;
  SccTcb* t6 = exit5 && SbQuiesce("refused") ? SbTake(root, dC, 2 * S, &r6) : nullptr;
  const bool e6 = t6 != nullptr && SbExit(t6, dC, r6);
  h = made ? Ld(&dC->held) : 0;
  SccTcb* t7 = e6 ? SbTake(root, dC, 4 * S, &r7) : nullptr;
  SbInfo("refused: dC held before, after", h, made ? Ld(&dC->held) : 0);
  SbCheck("refused: a refused take after a reuse gives the reservation back with its word",
          e6 && t7 == nullptr && SbWord(r6, 0) == DomNameOf(dC) && SbWord(r6, 1) == 2 * S && Ld(&dC->held) == h);
  // commitfail: dE has an exited 2S entry on top; a dE take of 4S reuses it, charges 2S more, and its commit fails
  // at a fresh page: the reservation goes back with {dE, 4S} (the whole charge, the pages it kept inside that span),
  // dE's held unchanged by the give-back.
  DomRecord* dE = nullptr;
  uint64_t r11 = 0, r12 = 0;
  SccTcb* t11 = made && DomNew(root, true, 1 << 20, &dE) == kDomOk && SbQuiesce("commitfail") ? SbTake(root, dE, 2 * S, &r11) : nullptr;
  const bool e11 = t11 != nullptr && SbExit(t11, dE, r11);
  if (e11) StackTestFailAt(r11 + 4096 + kSccStackCapBytes - 3 * S);
  SccTcb* t12 = e11 ? SbTake(root, dE, 4 * S, &r12) : nullptr;
  StackTestFailAt(0);
  SbInfo("commitfail: word, dE held", e11 ? SbWord(r11, 1) : 0, dE != nullptr ? Ld(&dE->held) : 0);
  SbCheck("commitfail: a failed commit after a reuse gives the reservation back with its whole charge",
          e11 && t12 == nullptr && SbWord(r11, 0) == DomNameOf(dE) && SbWord(r11, 1) == 4 * S && Ld(&dE->held) == 4 * S);
  // drain: dD (budget 3S) has an exited 2S entry under a foreign one (dD's thread exits first, then dB's); a dD take
  // of 2S moves the foreign top, its charge is refused (dD's entry and the take: 4S), drains dD's entry (its 2S
  // back) and is admitted on the retry.
  uint64_t r8 = 0, r9 = 0, r10 = 0;
  SccTcb* t8 = made && SbQuiesce("drain") ? SbTake(root, dD, 2 * S, &r8) : nullptr;
  SccTcb* t9 = t8 != nullptr ? SbTake(root, dB, 2 * S, &r9) : nullptr;
  bool drain = t9 != nullptr && SbExit(t8, dD, r8) && SbExit(t9, dB, r9);
  const uint64_t dr0 = StackTestDrains();
  SccTcb* t10 = drain ? SbTake(root, dD, 2 * S, &r10) : nullptr;
  SbInfo("drain: drains, dD held", StackTestDrains() - dr0, made ? Ld(&dD->held) : 0);
  drain = drain && t10 != nullptr && StackTestDrains() == dr0 + 1 && SbWord(r8, 1) == 0 && SbWord(r8, 0) != DomNameOf(dD) &&
          Ld(&dD->held) == 2 * S;
  SbCheck("drain: a refused charge drains its record's own free entries and is admitted on the retry", drain);
  if (t10 != nullptr) SbExit(t10, dD, r10);
  // free: from an empty free ring, dA's two exited entries (2S, 4S) under dB's two (2S each); StackFreeRec(dA)
  // frees dA's (6S) and no other record's.
  uint64_t fa1 = 0, fa2 = 0, fb1 = 0, fb2 = 0;
  SccTcb* ua1 = made && SbQuiesce("free") ? SbTake(root, dA, 2 * S, &fa1) : nullptr;
  SccTcb* ua2 = ua1 != nullptr ? SbTake(root, dA, 4 * S, &fa2) : nullptr;
  SccTcb* ub1 = ua2 != nullptr ? SbTake(root, dB, 2 * S, &fb1) : nullptr;
  SccTcb* ub2 = ub1 != nullptr ? SbTake(root, dB, 2 * S, &fb2) : nullptr;
  const bool fe = ub2 != nullptr && SbExit(ua1, dA, fa1) && SbExit(ua2, dA, fa2) && SbExit(ub1, dB, fb1) && SbExit(ub2, dB, fb2);
  h = made ? Ld(&dA->held) : 0;
  const uint64_t hB = made ? Ld(&dB->held) : 0;
  if (fe) StackFreeRec(nA);
  SbInfo("free: dA held before, after", h, made ? Ld(&dA->held) : 0);
  const bool fr = fe && Ld(&dA->held) == h - 6 * S && !StackResNames(nA) && SbWord(fb1, 0) == DomNameOf(dB) &&
                  SbWord(fb2, 0) == DomNameOf(dB) && Ld(&dB->held) == hB;
  SbCheck("free: a record's free drains its free entries only", fr);
  // trim: the trimmer let go; dB's two entries (fb1, fb2: 2S each) are refunded and their words cleared.
  StackTestTrimHold(0);
  while (fe && (SbWord(fb1, 0) != 0 || SbWord(fb2, 0) != 0)) {
    for (int k = 0; k < 1024; ++k) cpu_relax();
  }
  SbInfo("trim: dB held before, after", hB, made ? Ld(&dB->held) : 0);
  SbCheck("trim: the trim refunds exactly each word's bytes and clears it",
          fe && SbWord(fb1, 0) == 0 && SbWord(fb2, 0) == 0 && Ld(&dB->held) == hB - 4 * S);
  StackTestTrimHold(1);
  // grow: dF (budget 3S): Y on S, X on 2S exits (its word {dF, 2S}); Y's grow to 2S charges S more, refused, drains
  // X's entry and is admitted on the retry.
  DomRecord *dF = nullptr, *dG = nullptr, *dH = nullptr, *dI = nullptr, *dJ = nullptr;
  const bool more = made && DomNew(root, true, 3 * S, &dF) == kDomOk && DomNew(root, true, 3 * S, &dG) == kDomOk &&
                    DomNew(root, true, 3 * S, &dH) == kDomOk && DomNew(root, true, 1 << 20, &dI) == kDomOk &&
                    DomNew(root, true, 1 << 20, &dJ) == kDomOk;
  uint64_t ry = 0, rx = 0;
  SccTcb* ty = more ? SbTake(root, dF, S, &ry) : nullptr;
  SccTcb* tx = ty != nullptr ? SbTake(root, dF, 2 * S, &rx) : nullptr;
  bool gr = tx != nullptr && SbExit(tx, dF, rx);
  uint64_t dr = StackTestDrains();
  gr = gr && StackTestGrow(ty, 2 * S) == kDomAdmitOk;
  SbInfo("grow: drains, dF held", StackTestDrains() - dr, more ? Ld(&dF->held) : 0);
  SbCheck("grow: a refused tier-2 grow drains its record's free entries and is admitted on the retry",
          gr && StackTestDrains() == dr + 1 && Ld(&dF->held) == 2 * S);
  // stack_take: dG (budget 3S) with an exited 2S entry; a 2S growth charge (DomGrowCharge, the tier-1 grow's and
  // stack_take's) is refused, drains it and is admitted; spawnstack: the same for a spawn's stack charge in dH.
  SccTcb* me = Self();
  const uint64_t oldh = Ld(&me->home);
  uint64_t rg = 0, rh = 0, rec = 0;
  SccTcb* tg = more ? SbTake(root, dG, 2 * S, &rg) : nullptr;
  bool st = tg != nullptr && SbExit(tg, dG, rg);
  dr = StackTestDrains();
  if (st) {
    OrdStore64(&me->home, DomNameOf(dG));
    st = DomGrowCharge(2 * S, &rec) == kDomAdmitOk && rec == DomNameOf(dG);
    OrdStore64(&me->home, oldh);
    if (st) DomRecordRefund(rec, 2 * S);
  }
  SbCheck("stack_take: a refused growth charge drains its record's free entries and is admitted on the retry",
          st && StackTestDrains() == dr + 1);
  SccTcb* th = more ? SbTake(root, dH, 2 * S, &rh) : nullptr;
  bool sp = th != nullptr && SbExit(th, dH, rh);
  dr = StackTestDrains();
  rec = 0;
  if (sp) {
    OrdStore64(&me->home, DomNameOf(dH));
    sp = DomSpawnStackCharge(2 * S, &rec) == kDomAdmitOk && rec == DomNameOf(dH);
    OrdStore64(&me->home, oldh);
    if (sp) DomRecordRefund(rec, 2 * S);
  }
  SbCheck("spawnstack: a refused spawn stack charge drains its record's free entries and is admitted on the retry",
          sp && StackTestDrains() == dr + 1);
  // freebusy: dI's exited entry held by a claim (as a drain or a trim holds it); the free waits until a helper
  // lets go of it 50 ms later, then frees it: dI's held back to 0.
  uint64_t ri = 0;
  SccTcb* ti = more ? SbTake(root, dI, 2 * S, &ri) : nullptr;
  bool fb = ti != nullptr && SbExit(ti, dI, ri);
  if (fb) {
    OrdStore64(&gSbClaimed, ri);
    StackTestClaim(ri, true);
    fb = KernelSpawnDetached(reinterpret_cast<const void*>(&SbLetGo), 0) != nullptr;
    if (fb) StackFreeRec(DomNameOf(dI));
    fb = fb && Ld(&gSbLetGo) == 1;
  }
  SbInfo("freebusy: helper let go, dI held", Ld(&gSbLetGo), more ? Ld(&dI->held) : 0);
  SbCheck("freebusy: a record's free waits for a claimed entry of its own, then frees it",
          fb && Ld(&dI->held) == 0 && SbWord(ri, 1) == 0);
  // freestop: dJ's exited 4S entry; a drain stopped after 2 pages (as at a unit-end stop) keeps the word {dJ, 4S}
  // with the rest mapped; the free then drains the leftover: dJ's held 0.
  uint64_t rj = 0;
  SccTcb* tj = more ? SbTake(root, dJ, 4 * S, &rj) : nullptr;
  bool fs = tj != nullptr && SbExit(tj, dJ, rj);
  if (fs) {
    StackTestStopAt(2);
    fs = StackDrainRec(DomNameOf(dJ), true) == kStackDrainStopped && SbWord(rj, 0) == DomNameOf(dJ) && SbWord(rj, 1) == 4 * S;
    StackTestStopAt(0);
    StackFreeRec(DomNameOf(dJ));
  }
  SbInfo("freestop: word, dJ held", tj != nullptr ? SbWord(rj, 1) : 0, more ? Ld(&dJ->held) : 0);
  SbCheck("freestop: a drain stopped mid-entry keeps its word; the free drains the leftover",
          fs && Ld(&dJ->held) == 0 && SbWord(rj, 1) == 0);
  // idx: dX's one free entry, the newest, among kStackTestIdxMax free entries of dY's: dX's free examines at most 2
  // entries (its record's list, not the ring) and frees it.
  DomRecord *dX = nullptr, *dY = nullptr;
  uint64_t visits = ~uint64_t{0};
  const bool ix = made && DomNew(root, true, 1 << 20, &dX) == kDomOk && DomNew(root, true, 1 << 20, &dY) == kDomOk &&
                  StackTestIdx(DomNameOf(dX), DomNameOf(dY), kStackTestIdxMax, &visits);
  SbInfo("idx: visits, other's free entries", visits, kStackTestIdxMax);
  SbCheck("idx: a record's free examines at most 2 entries among the other record's free ones, and frees its own",
          ix && visits <= 2);
  StackTestTrimHold(0);
  DisplayString("stackb test: done, failures ");
  DisplayUint64(gSbFailed);
  DisplayString("\n");
  // stop (judged at the unit's end, from the stack line: "stopped drains 1 (word kept <dK> 800000)"): dK (budget
  // 9 MiB) holds an exited 8 MiB entry; the drainer's 2 MiB charge is refused and drains it; once 64 pages are
  // unmapped the main thread returns and the unit ends, mid-drain.
  DomRecord* dK = nullptr;
  uint64_t rk = 0;
  StackTestTrimHold(1);
  // STACKB_NEG=no_drain: not run (the drainer's refusal would abort the unit; this row is the honest image's).
#if defined(KRAKEN_STACKB_NEG) && KRAKEN_STACKB_NEG == 2
  constexpr bool stop_row = false;
#else
  constexpr bool stop_row = true;
#endif
  SccTcb* tk = stop_row && made && gCpuCount >= 2 && DomNew(root, true, uint64_t{9} << 20, &dK) == kDomOk ? SbTake(root, dK, uint64_t{8} << 20, &rk) : nullptr;
  SbInfo("stop: dK's take, reservation", tk != nullptr, rk);
  const bool kx = tk != nullptr && SbExit(tk, dK, rk, 30000);
  SbInfo("stop: dK's exit, word", kx, tk != nullptr ? SbWord(rk, 1) : 0);
  SbInfo("stop: dK's exit ms, held", gSbExitMs, dK != nullptr ? Ld(&dK->held) : 0);
  if (kx) {
    OrdStore64(&gSbStopHome, DomNameOf(dK));
    uint64_t out[3] = {};
    CpuCall(gCpuCount - 1, &SbDrainerSpawn, 0, 0, 0, out);
    const uint64_t end = rdtsc() + Ms(5000);
    while (StackTestDrainNow() < 64 && rdtsc() < end) cpu_relax();
    SbInfo("stop: drainer spawned, its charge's why", out[0] != 0, Ld(&gSbStopWhy));
  }
  SbInfo("stop: dK, its entry's pages unmapped when the unit ends", dK != nullptr ? DomNameOf(dK) : 0, StackTestDrainNow());
}
#endif
#if KRAKEN_STACKB_TEST == 2 || KRAKEN_STACKB_TEST == 3
/* The laggard (the flush-wait rows X-big and X-drain): CPU 1 runs one compute-bound kernel thread
   alone (los_selftest_x64.cc's setup): it neither blocks, yields nor idles, so its slice stops and it takes no tick;
   a retire's tag stays unflushed there until a wait's TlbLaggards wakes it. Stopped, it parks for good. */
uint64_t gSbLagGo = 0, gSbLagOn = 0;
#if defined(KRAKEN_STACKB_HOLD) && KRAKEN_STACKB_HOLD
/* STACKB_HOLD=1 (build.sh, test only): on gSbHold the laggard masks interrupts on CPU 1, so it
   takes no wake and never gates, and acks (gSbHeld 1); it unmasks once the driver's own drained take (its TCB in
   gSbHoldWaits) entered its flush wait, or the driver lets go (gSbHold 0), then acks again (gSbHeld 2). */
uint64_t gSbHold = 0, gSbHeld = 0, gSbHoldWaits = 0, gSbHoldBroken = 0, gSbFlipGate = 0, gSbFlipParked = 0;
}  // namespace
extern Cpu gCpus[kMaxCpus];     // stub_x64.cc: CPU 1's tlb_seen and call queue, read by X-drain's hold
uint64_t SmpRoundGenForTest();  // smp_x64.cc
/* The phase flipper (phase_x64.cc, PhaseFlipper) between two flips: while X-drain holds CPU 1 masked no flip may
   start, since a flip's round waits for every CPU's ack (smp_x64.cc RoundBounded). Parked here, preemptible. */
void StackbFlipGate() {
  if (Ld(&gSbFlipGate) == 0) return;
  OrdStore64(&gSbFlipParked, 1);
  while (Ld(&gSbFlipGate) != 0) cpu_relax();
  OrdStore64(&gSbFlipParked, 0);
}
void StackbFlipsEnded() { OrdStore64(&gSbFlipParked, 1); }  // for good: no gate is entered after the last flip
namespace {
#endif
[[noreturn]] KRAKEN_SCC_ABI void SbLaggard(uint64_t) {
  OrdStore64(&gSbLagOn, 1);
  while (Ld(&gSbLagGo) != 0) {  // compute-bound, alone on CPU 1
#if defined(KRAKEN_STACKB_HOLD) && KRAKEN_STACKB_HOLD
    if (Ld(&gSbHold) != 0 && Ld(&gSbHeld) == 0) {
      // Any other round or call for this CPU ends the hold early (gSbHoldBroken: the row reads VOID), not a hang.
      // A round CPU 1 has not served (one published before the mask included) is round_seen below the generation.
      const uint64_t f = IrqSaveCli();
      OrdStore64(&gSbHeld, 1);
      while (Ld(&gSbHold) != 0 && StackTestDrainedWaiter() != Ld(&gSbHoldWaits)) {
        if (OrdLoad64(&gCpus[1].round_seen) != SmpRoundGenForTest() ||
            OrdLoad64(reinterpret_cast<uint64_t*>(&gCpus[1].call_head)) != 0) {
          OrdStore64(&gSbHoldBroken, 1);
          break;
        }
        cpu_relax();
      }
      IrqRestore(f);
      OrdStore64(&gSbHeld, 2);
    }
#endif
    cpu_relax();
  }
  OrdStore64(&gSbLagOn, 0);
  ParkForever();
}
void SbLaggardSpawn(const uint64_t[3], uint64_t out[3]) {
  out[0] = reinterpret_cast<uint64_t>(KernelSpawnDetached(reinterpret_cast<const void*>(&SbLaggard), 0));
}
bool SbLaggardStart() {
  OrdStore64(&gSbLagGo, 1);
  uint64_t out[3] = {};
  CpuCall(1, &SbLaggardSpawn, 0, 0, 0, out);
  while (out[0] != 0 && Ld(&gSbLagOn) == 0) cpu_relax();
  return out[0] != 0;
}
// A thread of home's that takes c and exits: its reservation (0 if refused or not joined).
uint64_t SbEntry(DomRecord* root, DomRecord* home, uint64_t c) {
  uint64_t res = 0, id = 0;
  SccTcb* t = SbTake(root, home, c, &res, &id);
  return t != nullptr && SbSpawn(id, home) > 0 && SbJoin(res, id) ? res : 0;
}

void SbLaggardStop() {
  OrdStore64(&gSbLagGo, 0);
  while (Ld(&gSbLagOn) != 0) cpu_relax();
}
#endif

#if KRAKEN_STACKB_TEST == 2
/* Conservation, at quiescent points of X-churn and X-req (every thread the round spawned joined,
   no move in flight): per test domain D, H = D.held and W = the bytes of the free entries whose word names D, in one
   lock section (StackTestFreeBytes); T = the round's threads' charges whose TCB word names D; O = H - T - W, D's other
   thread charges, against its value at the row's start (gConsO). Every domain made so far is judged at each point. */
constexpr uint64_t kConsMax = 2 + 8 + 32;  // X-churn's domains (d = 2, 8, 32)
DomRecord* gConsD[kConsMax];
uint64_t gConsO[kConsMax];
uint64_t gConsN = 0, gConsRounds = 0, gConsBad = 0, gConsMaxDelta = 0, gConsNeg = 0, gConsMoving = 0;
void SbConsAdd(DomRecord* d) {
  uint64_t h = 0;
  const uint64_t w = StackTestFreeBytes(DomNameOf(d), &d->held, &h);
  gConsD[gConsN] = d;
  gConsO[gConsN++] = h - w;  // T = 0: none of its threads is live yet
}
// One domain's terms at a quiescent point; *o its O. False if a term is negative (H < T + W).
bool SbConsTerms(DomRecord* d, SccTcb* const* ts, uint64_t nt, uint64_t* h, uint64_t* t, uint64_t* w, uint64_t* o) {
  *w = StackTestFreeBytes(DomNameOf(d), &d->held, h);
  *t = 0;
  for (uint64_t k = 0; k < nt; ++k) {
    if (ts[k] != nullptr && Ld(&ts[k]->kernel_spare2[kDomStackWord]) == DomNameOf(d)) *t += ThreadStackOf(ts[k])->t2_charge.cur;
  }
  if (*h < *t + *w) return false;
  *o = *h - *t - *w;
  return true;
}
void SbConsLine(const char* row, uint64_t round, uint64_t h, uint64_t t, uint64_t w) {
  DisplayString("stackb test info: conservation: ");
  DisplayString(row);
  DisplayString(" round ");
  DisplayUint64(round);
  DisplayString(", H ");
  DisplayUint64(h);
  DisplayString(", T ");
  DisplayUint64(t);
  DisplayString(", W ");
  DisplayUint64(w);
  DisplayString("\n");
}
// Every domain made so far, at a quiescent point; the sums printed when print or when a domain differs.
void SbConserve(const char* row, uint64_t round, SccTcb* const* ts, uint64_t nt, bool print) {
  StackTestMoveCounts m{};
  StackTestMoves(&m);
  if (m.moving_n != 0) ++gConsMoving;
  uint64_t sh = 0, st = 0, sw = 0;
  bool differs = m.moving_n != 0;
  for (uint64_t k = 0; k < gConsN; ++k) {
    uint64_t h = 0, t = 0, w = 0, o = 0;
    if (!SbConsTerms(gConsD[k], ts, nt, &h, &t, &w, &o)) {
      ++gConsNeg;
      differs = true;
    } else if (o != gConsO[k]) {
      const uint64_t dlt = o > gConsO[k] ? o - gConsO[k] : gConsO[k] - o;
      if (dlt > gConsMaxDelta) gConsMaxDelta = dlt;
      differs = true;
    }
    sh += h;
    st += t;
    sw += w;
  }
  ++gConsRounds;
  if (differs) ++gConsBad;
  if (print || differs) SbConsLine(row, round, sh, st, sw);
}

/* X-churn: d = 2, 8, 32 domains (budget 1 MiB each); a round = the main thread (the one taker) takes one 2S thread
   per domain in turn, spawns each, then joins all d; 2048/d rounds per d (2048 thread lives), the trimmer held.
   Judged per d: no take refused; the row's own makes made1 - made0 <= P - live0, P the most live at once from the row's start
   (StackTestPeakFrom) and live0 the live count there: a take makes fresh only when no free entry may be taken, and with
   the trimmer held and no entry claimed but by the taker every entry the row frees can be, so each make finds only
   entries older than the row (ring <= its start's) and made - made0 <= live - live0; and made == live + ring at its end. */
void SbChurn(DomRecord* root) {
  constexpr uint64_t S = kSccStackBytes;
  bool ok = true;
  constexpr uint64_t kDs[] = {2, 8, 32};
  for (const uint64_t d : kDs) {
    DomRecord* ds[32];
    for (uint64_t k = 0; k < d && ok; ++k) {
      ok = DomNew(root, true, 1 << 20, &ds[k]) == kDomOk;
      if (ok) SbConsAdd(ds[k]);
    }
    StackTestMoveCounts m0{}, m1{};
    StackTestPeakFrom();
    StackTestMoves(&m0);
    const uint64_t rounds = 2048 / d;
    uint64_t refused = 0, r = 0;
    for (; r < rounds && ok; ++r) {
      SccTcb* ts[32] = {};
      uint64_t res[32] = {}, id[32] = {};
      for (uint64_t k = 0; k < d; ++k) {
        ts[k] = SbTake(root, ds[k], 2 * S, &res[k], &id[k]);
        if (ts[k] == nullptr) ++refused;
      }
      for (uint64_t k = 0; k < d; ++k) ok = ok && ts[k] != nullptr && SbSpawn(id[k], ds[k]) > 0;
      for (uint64_t k = 0; k < d; ++k) ok = ok && SbJoin(res[k], id[k]);
      SbConserve(d == 2 ? "xchurn d=2" : d == 8 ? "xchurn d=8" : "xchurn d=32", r, ts, d, r == 0 || r + 1 == rounds);
    }
    StackTestMoves(&m1);
    SbInfo("xchurn: d, rounds run", d, r);
    SbInfo("xchurn: peak live from the row's start P, live at its start L0", m1.live_peak, m0.live);
    SbInfo("xchurn: made, live plus ring", m1.made, m1.live + m1.ring);
    SbInfo("xchurn: moves, reuses", m1.moves - m0.moves, m1.reuses - m0.reuses);
    SbInfo("xchurn: fresh, refused takes", m1.made - m0.made, refused);
    ok = ok && refused == 0 && r == rounds && m1.made - m0.made <= m1.live_peak - m0.live &&
         m1.made == m1.live + m1.ring;
  }
  SbCheck("xchurn: one taker's churn over 2, 8 and 32 domains makes at most its own peak rise, no take refused", ok);
}

/* X-req: one domain per request (budget 64 KiB), 512 requests, each one 2S take, spawned and joined; judged at its
   round's end (O = 0, H = W: its thread has exited). (a) An even request's entry is moved by the next take, before its
   reclaim (StackFreeRec after that take); (b) an odd request is reclaimed at once, so the next take finds its drained
   top. The trimmer held. Its own makes are judged as X-churn's (SbChurn): every free here runs on the taker's
   thread and returns before the next take, so no entry is claimed but by the taker at a take; made == live + ring
   at its end. */
void SbReq(DomRecord* root) {
  constexpr uint64_t S = kSccStackBytes;
  bool ok = true;
  uint64_t moves_a = 0, drained_b = 0, refused = 0, i = 0, bad = 0;
  DomRecord* prev = nullptr;
  StackTestMoveCounts m0{};
  StackTestPeakFrom();
  StackTestMoves(&m0);
  for (; i < 512 && ok; ++i) {
    DomRecord* di = nullptr;
    ok = DomNew(root, true, 64 << 10, &di) == kDomOk;
    if (!ok) break;
    StackTestMoveCounts mb{}, ma{};
    StackTestMoves(&mb);
    uint64_t res = 0, id = 0;
    SccTcb* t = SbTake(root, di, 2 * S, &res, &id);
    StackTestMoves(&ma);
    if (i % 2 == 1) moves_a += ma.moves - mb.moves;
    if (i % 2 == 0 && i != 0) drained_b += ma.drained_takes - mb.drained_takes;
    if (prev != nullptr) StackFreeRec(DomNameOf(prev));  // (a): after the take that moved its entry
    prev = nullptr;
    if (t == nullptr) {
      ++refused;
      ok = false;
      break;
    }
    ok = SbSpawn(id, di) > 0 && SbJoin(res, id);
    uint64_t h = 0, tt = 0, w = 0, o = 0;
    if (!SbConsTerms(di, &t, 1, &h, &tt, &w, &o) || o != 0 || h != w) ++bad;
    SbConserve("xreq", i, nullptr, 0, i == 0 || i == 511);
    if (i % 2 == 1) {
      StackFreeRec(DomNameOf(di));  // (b): before the next take
    } else {
      prev = di;
    }
  }
  if (prev != nullptr) StackFreeRec(DomNameOf(prev));
  gConsBad += bad;
  StackTestMoveCounts m{};
  StackTestMoves(&m);
  SbInfo("xreq: requests, refused takes", i, refused);
  SbInfo("xreq: (a) moves, (b) drained takes", moves_a, drained_b);
  SbInfo("xreq: peak live from the row's start P, live at its start L0", m.live_peak, m0.live);
  SbInfo("xreq: fresh, made", m.made - m0.made, m.made);
  SbInfo("xreq: made, live plus ring", m.made, m.live + m.ring);
  SbInfo("xreq: request domains judged off (O != 0 or H != W)", bad, 0);
  SbCheck("xreq: one domain per request reuses its predecessor's reservation, moved or drained, within its own peak "
          "rise",
          ok && i == 512 && refused == 0 && moves_a >= 1 && drained_b >= 1 &&
              m.made - m0.made <= m.live_peak - m0.live && m.made == m.live + m.ring);
}

/* X-trial: X-big's w > c setup without the laggard: F's 8S entry on top; a fresh domain whose budget fits c = 2S, not
   8S, takes 2S. The trial charge of 8S is not admitted and leaves no brake (rc 0), no t_brakes, no drain; the take
   is admitted at c (the u path). */
void SbTrial(DomRecord* root) {
  constexpr uint64_t S = kSccStackBytes;
  DomRecord *dF = nullptr, *dS = nullptr;
  const bool made = DomNew(root, true, 1 << 20, &dF) == kDomOk && DomNew(root, true, 4 * S, &dS) == kDomOk && SbQuiesce("xtrial");
  const uint64_t rF = made ? SbEntry(root, dF, 8 * S) : 0;
  SbInfo1("xtrial: rc before", dS != nullptr ? Ld(&dS->rc) : 1);
  const uint64_t tb0 = DomTestTBrakes(), dr0 = StackTestDrains(), h0 = dS != nullptr ? Ld(&dS->held) : 0;
  StackTestMoveCounts m0{}, m1{};
  StackTestMoves(&m0);
  uint64_t r = 0, id = 0;
  SccTcb* t = rF != 0 ? SbTake(root, dS, 2 * S, &r, &id) : nullptr;
  StackTestMoves(&m1);
  const uint64_t tb = DomTestTBrakes() - tb0, dr = StackTestDrains() - dr0, hd = dS != nullptr ? Ld(&dS->held) - h0 : 0;
  SbInfo("xtrial: rc after, t_brakes delta", dS != nullptr ? Ld(&dS->rc) : 1, tb);
  SbInfo("xtrial: drains delta, held delta", dr, hd);
  SbInfo("xtrial: trial refusals delta, t2_reused", m1.trial_refusals - m0.trial_refusals, t != nullptr ? ThreadStackOf(t)->t2_reused : 0);
  const bool ok = t != nullptr && r == rF && Ld(&dS->rc) == 0 && tb == 0 && dr == 0 && hd == 2 * S &&
                  m1.trial_refusals - m0.trial_refusals == 1;
  SbCheck("xtrial: a trial charge not admitted sets no brake, counts no brake and drains nothing", ok);
  if (t != nullptr && SbSpawn(id, dS) > 0) SbJoin(r, id);
}

/* X-zero: A's 2S entry, its pages written with a pattern before its exit; B (another HOME) takes 2S, moving it, and
   reads every word of its committed pages before any write. */
void SbZero(DomRecord* root) {
  constexpr uint64_t S = kSccStackBytes;
  DomRecord *dA = nullptr, *dB = nullptr;
  const bool made = DomNew(root, true, 1 << 20, &dA) == kDomOk && DomNew(root, true, 1 << 20, &dB) == kDomOk && SbQuiesce("xzero");
  uint64_t ra = 0, ida = 0, rb = 0, idb = 0, nonzero = 0, words = 0;
  SccTcb* ta = made ? SbTake(root, dA, 2 * S, &ra, &ida) : nullptr;
  if (ta != nullptr) {
    const uint64_t top = ThreadStackOf(ta)->reserve_hi;
    for (uint64_t a = top - 2 * S; a < top; a += 8) *reinterpret_cast<volatile uint64_t*>(a) = 0xa5a5a5a5a5a5a5a5;
  }
  const bool ea = ta != nullptr && SbSpawn(ida, dA) > 0 && SbJoin(ra, ida);
  SccTcb* tb = ea ? SbTake(root, dB, 2 * S, &rb, &idb) : nullptr;
  if (tb != nullptr) {
    const uint64_t top = ThreadStackOf(tb)->reserve_hi;
    for (uint64_t a = top - 2 * S; a < top; a += 8, ++words) nonzero += *reinterpret_cast<volatile uint64_t*>(a) != 0 ? 1 : 0;
  }
  SbInfo("xzero: words read, nonzero", words, nonzero);
  SbCheck("xzero: every word of a moved reservation's pages reads 0 before the taker's first write",
          tb != nullptr && rb == ra && words == 2 * S / 8 && nonzero == 0);
  if (tb != nullptr && SbSpawn(idb, dB) > 0) SbJoin(rb, idb);
}

/* X-claim: dA's exited entry r, the only free entry, on top with its word claimed (as a trim or a drain holds it);
   a dB take of 2S falls past it to a trimmed or fresh range; then the claim is let go and dA freed. */
void SbClaim(DomRecord* root) {
  constexpr uint64_t S = kSccStackBytes;
  DomRecord *dA = nullptr, *dB = nullptr;
  const bool made = DomNew(root, true, 1 << 20, &dA) == kDomOk && DomNew(root, true, 1 << 20, &dB) == kDomOk && SbQuiesce("xclaim");
  const uint64_t r = made ? SbEntry(root, dA, 2 * S) : 0;
  StackTestMoveCounts m0{}, m1{};
  StackTestMoves(&m0);
  if (r != 0) StackTestClaim(r, true);
  const uint64_t hA = made ? Ld(&dA->held) : 0, hB = made ? Ld(&dB->held) : 0;
  uint64_t rb = 0, idb = 0;
  SccTcb* tb = r != 0 && m0.free == 1 ? SbTake(root, dB, 2 * S, &rb, &idb) : nullptr;
  const uint64_t w0 = r != 0 ? SbWord(r, 0) : 0, w1 = r != 0 ? SbWord(r, 1) : 0;
  const uint64_t dA0 = made ? Ld(&dA->held) - hA : 1, dB0 = made ? Ld(&dB->held) - hB : 0;
  StackTestMoves(&m1);
  SbInfo1("xclaim: moves of claimed", m1.moved_claimed - m0.moved_claimed);
  SbInfo("xclaim: reservation, the claimed entry", rb, r);
  SbInfo("xclaim: dA held delta, dB held delta", dA0, dB0);
  if (r != 0) StackTestClaim(r, false);
  const uint64_t pre = made ? Ld(&dA->held) : 0;
  if (r != 0) StackFreeRec(DomNameOf(dA));
  const uint64_t post = made ? Ld(&dA->held) : 0;
  SbInfo("xclaim: dA held before, after the free", pre, post);
  SbCheck("xclaim: a claimed foreign top is not moved",
          tb != nullptr && rb != r && w0 == (DomNameOf(dA) | 1) && w1 == 2 * S && dA0 == 0 && dB0 == 2 * S &&
              m1.moved_claimed == m0.moved_claimed && post == pre - 2 * S);
  if (tb != nullptr && SbSpawn(idb, dB) > 0) SbJoin(rb, idb);
}

/* X-big: F's 8S entry on top; S's budget fits c = 2S, not 8S; the laggard on CPU 1. The move's trial is refused, c
   admitted: the u path unmaps (8S - 2S)/4 KiB pages and waits for their flush. A move makes nothing fresh (fresh
   delta 0), and made == live + ring. */
void SbBig(DomRecord* root) {
  constexpr uint64_t S = kSccStackBytes;
  DomRecord *dF = nullptr, *dS = nullptr;
  const bool made = DomNew(root, true, 1 << 20, &dF) == kDomOk && DomNew(root, true, 4 * S, &dS) == kDomOk && SbQuiesce("xbig");
  const uint64_t rF = made ? SbEntry(root, dF, 8 * S) : 0;
  const bool lag = rF != 0 && SbLaggardStart();
  const uint64_t h0 = made ? Ld(&dS->held) : 0;
  StackTestMoveCounts m0{}, m1{};
  StackTestMoves(&m0);
  uint64_t r = 0, id = 0;
  SccTcb* t = lag ? SbTake(root, dS, 2 * S, &r, &id) : nullptr;
  StackTestMoves(&m1);
  SbLaggardStop();
  SbInfo1("xbig: unflushed seen", m1.unflushed - m0.unflushed);
  const uint64_t hd = made ? Ld(&dS->held) - h0 : 0;
  SbInfo("xbig: held delta, t2_reused", hd, t != nullptr ? ThreadStackOf(t)->t2_reused : 0);
  SbInfo("xbig: move unmapped pages delta, move waits delta", m1.unmapped - m0.unmapped, m1.waits - m0.waits);
  SbInfo("xbig: trial refusals delta, fresh delta", m1.trial_refusals - m0.trial_refusals, m1.made - m0.made);
  SbInfo("xbig: made, live plus ring", m1.made, m1.live + m1.ring);
  SbInfo1("xbig: laggard", lag);
  SbCheck("xbig: a move whose entry its budget cannot hold is charged c and unmaps the excess after a flush wait",
          t != nullptr && r == rF && hd == 2 * S && ThreadStackOf(t)->t2_reused == 2 * S &&
              m1.unmapped - m0.unmapped == 6 * S / 4096 && m1.waits - m0.waits == 1 &&
              m1.trial_refusals - m0.trial_refusals == 1 && m1.made == m0.made && m1.made == m1.live + m1.ring);
  if (t != nullptr && SbSpawn(id, dS) > 0) SbJoin(r, id);
}

/* X-recl: the move on CPU 0 held between its pop and its charge (StackTestMoveHold) until a StackFreeRec pass found
   F's entry claimed (busy) or the reclaimer's free returned; the reclaimer on CPU 1 calls StackFreeRec(F) as soon as
   the pop is seen; right after it returns, and before it lets the hold go, no word and no moving slot names F. */
uint64_t gSbReclName = 0, gSbReclDone = 0, gSbReclWaited = 0, gSbReclNames = 1, gSbReclMoving = 1;
[[noreturn]] KRAKEN_SCC_ABI void SbReclaimer(uint64_t) {
  while (StackTestMovePopped() == 0) cpu_relax();
  const uint64_t t0 = rdtsc();
  StackFreeRec(Ld(&gSbReclName));
  const uint64_t t1 = rdtsc();
  OrdStore64(&gSbReclNames, StackResNames(Ld(&gSbReclName)) ? 1 : 0);
  OrdStore64(&gSbReclMoving, StackTestMovingNames(Ld(&gSbReclName)) ? 1 : 0);
  StackTestReclReturned();
  OrdStore64(&gSbReclWaited, Ms(1) != 0 ? (t1 - t0) / Ms(1) : 0);
  OrdStore64(&gSbReclDone, 1);
  ParkForever();
}
void SbReclaimerSpawn(const uint64_t[3], uint64_t out[3]) {
  out[0] = reinterpret_cast<uint64_t>(KernelSpawnDetached(reinterpret_cast<const void*>(&SbReclaimer), 0));
}
void SbRecl(DomRecord* root) {
  constexpr uint64_t S = kSccStackBytes;
  DomRecord *dR = nullptr, *dM = nullptr;
  const bool made = DomNew(root, true, 1 << 20, &dR) == kDomOk && DomNew(root, true, 1 << 20, &dM) == kDomOk && SbQuiesce("xrecl");
  const uint64_t rF = made ? SbEntry(root, dR, 2 * S) : 0;
  StackTestMoveCounts m0{}, m1{};
  StackTestMoves(&m0);
  uint64_t out[3] = {}, r = 0, id = 0;
  SccTcb* t = nullptr;
  if (rF != 0) {
    OrdStore64(&gSbReclName, DomNameOf(dR));
    StackTestMoveHold();
    CpuCall(1, &SbReclaimerSpawn, 0, 0, 0, out);
    t = out[0] != 0 ? SbTake(root, dM, 2 * S, &r, &id) : nullptr;
    while (out[0] != 0 && Ld(&gSbReclDone) == 0) cpu_relax();
  }
  StackTestMoves(&m1);
  DisplayString("stackb test info: xrecl: busy passes ");
  DisplayUint64(m1.busy - m0.busy);
  DisplayString(", waited ms ");
  DisplayUint64(Ld(&gSbReclWaited));
  DisplayString("\n");
  SbInfo("xrecl: reservation, F's", r, rF);
  SbInfo("xrecl: names F after the free, a moving slot names F", Ld(&gSbReclNames), Ld(&gSbReclMoving));
  SbInfo("xrecl: reclaimer done, F held", Ld(&gSbReclDone), made ? Ld(&dR->held) : 1);
  SbCheck("xrecl: the reclaim returns only after the move let go of F",
          t != nullptr && r == rF && Ld(&gSbReclDone) == 1 && Ld(&gSbReclNames) == 0 && Ld(&gSbReclMoving) == 0 &&
              m1.busy - m0.busy >= 1 && Ld(&dR->held) == 0);
  if (t != nullptr && SbSpawn(id, dM) > 0) SbJoin(r, id);
}

/* X-drain: F's entry drained (its record freed: kResDrained) on top, the trimmer held, the laggard on CPU 1; the take
   waits for the flush of the drain's clears and takes it, no fresh range. */
void SbDrainTop(DomRecord* root) {
  constexpr uint64_t S = kSccStackBytes;
  DomRecord *dF = nullptr, *dX = nullptr;
  const bool made = DomNew(root, true, 1 << 20, &dF) == kDomOk && DomNew(root, true, 1 << 20, &dX) == kDomOk && SbQuiesce("xdrain");
  const uint64_t rD = made ? SbEntry(root, dF, 2 * S) : 0;
  const bool lag = rD != 0 && SbLaggardStart();
#if defined(KRAKEN_STACKB_HOLD) && KRAKEN_STACKB_HOLD
  if (lag) {  // the flipper parked, then CPU 1 masked before the drain's retire, so it cannot flush for that tag
    OrdStore64(&gSbFlipGate, 1);
    while (Ld(&gSbFlipParked) == 0) cpu_relax();  // parked between flips, or its flips are all made
    StackTestDrainedWaiterClear();  // an earlier drained take of the driver's must not end this hold
    SbInfo1("xdrain: drained takes before the hold", StackTestDrainedTakes());
    OrdStore64(&gSbHoldWaits, reinterpret_cast<uint64_t>(Self()));  // the driver: only its drained take unmasks CPU 1
    OrdStore64(&gSbHold, 1);
    while (Ld(&gSbHeld) == 0) cpu_relax();
  }
#endif
  if (lag) StackFreeRec(DomNameOf(dF));
#if defined(KRAKEN_STACKB_HOLD) && KRAKEN_STACKB_HOLD
  if (lag) {
    const uint64_t tag = StackTestTrimTag(), seen = OrdLoad64(&gCpus[1].tlb_seen);
    DisplayString("stackb test info: xdrain: held CPU 1 unflushed for the drain's tag: ");
    DisplayString(Ld(&gSbHeld) == 1 && (seen >> 63) == 0 && seen < tag ? "yes\n" : "no\n");  // still masked
  }
#endif
  StackTestMoveCounts m0{}, m1{};
  StackTestMoves(&m0);
  uint64_t r = 0, id = 0;
  SccTcb* t = lag ? SbTake(root, dX, 2 * S, &r, &id) : nullptr;
  StackTestMoves(&m1);
#if defined(KRAKEN_STACKB_HOLD) && KRAKEN_STACKB_HOLD
  OrdStore64(&gSbHold, 0);
  while (lag && Ld(&gSbHeld) == 1) cpu_relax();
  OrdStore64(&gSbFlipGate, 0);
  if (lag) SbInfo1("xdrain: hold broken by a round or call", Ld(&gSbHoldBroken));
#endif
  SbLaggardStop();
  SbInfo1("xdrain: unflushed seen", m1.unflushed - m0.unflushed);
  SbInfo("xdrain: drained takes delta, move waits delta", m1.drained_takes - m0.drained_takes, m1.waits - m0.waits);
  SbInfo("xdrain: reservation, the drained entry", r, rD);
  SbInfo("xdrain: fresh, laggard", m1.made - m0.made, lag);
  SbCheck("xdrain: a drained top is taken after the flush wait for its clears, no fresh range",
          t != nullptr && r == rD && m1.drained_takes - m0.drained_takes == 1 && m1.waits - m0.waits == 1 && m1.made == m0.made);
  if (t != nullptr && SbSpawn(id, dX) > 0) SbJoin(r, id);
}

/* SBM (STACKB_TEST=2): the boot's rows by its CPU count; one image booted at --smp 4 and at --smp 2. */
void StackbMoveRows(DomRecord* root) {
  StackTestTrimHold(1);
  if (gCpuCount == 4) {
    SbChurn(root);
    SbReq(root);
    SbTrial(root);
    SbZero(root);
    SbClaim(root);
    StackTestMoveCounts m{};
    StackTestMoves(&m);
    DisplayString("stackb test info: conservation: rounds ");
    DisplayUint64(gConsRounds);
    DisplayString(", domains ");
    DisplayUint64(gConsN);
    DisplayString(", max abs O delta ");
    DisplayUint64(gConsMaxDelta);
    DisplayString("\n");
    SbInfo("conservation: negative terms, points with a move in flight", gConsNeg, gConsMoving);
    SbInfo("conservation: moves plain c <= w, plain c > w", m.plain_cle_w, m.plain_cgt_w);
    SbInfo("conservation: moves u", m.u_moves, 0);
    SbCheck("conservation: each test domain's held less its live threads' charges and its free entries' bytes stays "
            "at its start at every quiescent point",
            gConsRounds != 0 && gConsBad == 0);
  } else if (gCpuCount == 2) {
    SbBig(root);
    SbRecl(root);
    SbDrainTop(root);
  } else {
    ++gSbFailed;
  }
  StackTestTrimHold(0);
  DisplayString("stackb test: done, failures ");
  DisplayUint64(gSbFailed);
  DisplayString("\n");
}
#endif

#if KRAKEN_STACKB_TEST == 3
/* SBS (STACKB_TEST=3): X-stop. F's 8S entry on top; the mover, on CPU 1 and the only unit-like thread
   (StackTestUnitLike: no stop point takes it, as a unit thread in a routine), takes 2S under S's HOME (budget 4S):
   the u path's flush wait. This CPU (0) masks interrupts before the mover's retire and keeps them masked to the
   unit's end, so it is the CPU not flushed: the wait ends only by its stop test. The main thread then returns and
   the unit ends; the mover's refused take aborts, loses the claim and acks (kStopAckLost). Judged at the unit's end
   from the stack line (`move waits stopped 1`, `; the last mover's CPU 1 acked at 5`). */
uint64_t gSbStopRoot = 0, gSbStopHomeS = 0, gSbStopGo = 0, gSbMoverWhy = ~uint64_t{0};
[[noreturn]] KRAKEN_SCC_ABI void SbMover(uint64_t) {
  StackTestUnitLike(Self());
  while (Ld(&gSbStopGo) == 0) cpu_relax();
  uint64_t r = 0;
  uint32_t why = kDomAdmitOk;
  SbTake(reinterpret_cast<DomRecord*>(Ld(&gSbStopRoot)), reinterpret_cast<DomRecord*>(Ld(&gSbStopHomeS)), 2 * kSccStackBytes, &r,
         nullptr, &why);
  OrdStore64(&gSbMoverWhy, why);
  if (why != kDomAdmitOk) DomChargeRefused(why, kAbortStack, 0);
  ParkForever();  // not stopped: the stack line then lacks `move waits stopped 1`
}
void SbMoverSpawn(const uint64_t[3], uint64_t out[3]) {
  out[0] = reinterpret_cast<uint64_t>(KernelSpawnDetached(reinterpret_cast<const void*>(&SbMover), 0));
}
void StackbStopRow(DomRecord* root) {
  constexpr uint64_t S = kSccStackBytes;
  DomRecord *dF = nullptr, *dS = nullptr;
  StackTestTrimHold(1);
  const bool made = gCpuCount >= 2 && DomNew(root, true, 1 << 20, &dF) == kDomOk && DomNew(root, true, 4 * S, &dS) == kDomOk &&
                    SbQuiesce("xstop");
  const uint64_t rF = made ? SbEntry(root, dF, 8 * S) : 0;
  uint64_t out[3] = {};
  if (rF != 0) {
    OrdStore64(&gSbStopRoot, reinterpret_cast<uint64_t>(root));
    OrdStore64(&gSbStopHomeS, reinterpret_cast<uint64_t>(dS));
    CpuCall(1, &SbMoverSpawn, 0, 0, 0, out);
  }
  StackTestMoveCounts m0{}, m1{};
  StackTestMoves(&m0);
  (void)IrqSaveCli();  // masked to the unit's end: this CPU is the one the mover's wait finds not flushed
  if (out[0] != 0) OrdStore64(&gSbStopGo, 1);
  do {  // polls with interrupts masked: never parks or yields (a park here would not return)
    StackTestMoves(&m1);
  } while (out[0] != 0 && m1.waits == m0.waits);
  while (out[0] != 0 && m1.unflushed == m0.unflushed) StackTestMoves(&m1);
  SbInfo1("xstop: unflushed seen", m1.unflushed - m0.unflushed);
  SbInfo("xstop: mover spawned, in its wait", out[0] != 0, m1.waits - m0.waits);
}
#endif
#endif
}  // namespace

void DomPubTestRoots() {
  const uint64_t n = Ld(&gRootN);
  for (uint64_t i = 0; i < n; ++i) MarkObjectUnder(gRootObj[i], gRootRec[i]);
  const uint64_t held = Ld(&gHoldN);
  for (uint64_t i = 0; i < held; ++i) MarkObjectUnder(gHoldObj[i], gHoldRec[i]);
}

uint64_t DomPubTestUncharge(uint64_t rec) {
  return rec != 0 && rec == Ld(&gUnchargeRec) && Epoch() == Ld(&gUnchargeEpoch) ? 0 : rec;
}

KRAKEN_SCC_ABI void DomPubSelfTestMain(SccTcb* me, const SccStartBlock*) {
  DomRecord* root = DomRecordOfName(Ld(&me->home));
  DomRecord *dGarbage = nullptr, *dLive = nullptr, *dUntouched = nullptr, *dWindow = nullptr, *dInexact = nullptr, *dRoundB = nullptr;
  DomRecord *dHeld = nullptr, *dHeldKid = nullptr, *dRefund = nullptr, *dRetest = nullptr;
  // Every test domain first, then ACTING (no record page of a test domain lands in a test slot).
  bool made = root != nullptr && DomNew(root, true, 256 << 10, &dGarbage) == kDomOk && DomNew(root, true, 1 << 20, &dLive) == kDomOk &&
              DomNew(root, true, 1 << 20, &dUntouched) == kDomOk && DomNew(root, true, 1 << 20, &dWindow) == kDomOk &&
              DomNew(root, true, 1 << 20, &dInexact) == kDomOk && DomNew(root, true, 1 << 20, &dRoundB) == kDomOk &&
              DomNew(root, true, 2 << 20, &dHeld) == kDomOk && DomNew(dHeld, true, 1 << 20, &dHeldKid) == kDomOk &&
              DomNew(root, true, 1 << 20, &dRefund) == kDomOk && DomNew(root, true, 64 * kO + (32 << 10), &dRetest) == kDomOk;
  Check("setup: the test domains", made);
  if (!made) {
    DisplayString("dom pub test: done, failures ");
    DisplayUint64(gFailed);
    DisplayString("\n");
    SccRtExitProcess(0);
  }
  gReader = KernelSpawnDetached(reinterpret_cast<const void*>(&Reader), 0);
  const uint64_t e_start = Epoch();

  // live: 64 live objects of O in the live domain; the published slot is exactly 64 x O for three EXACT generations.
  Wear(dLive);
  bool live = true;
  for (uint32_t i = 0; i < 64; ++i) live = live && Keep(dLive, 128);
  Wear(nullptr);
  uint64_t e = Epoch();
  uint32_t exact_same = 0;
  for (uint32_t i = 0; live && i < 6 && exact_same < 3; ++i) {
    live = WaitEpoch(e + 2 + i);
    if (DomPubTestTraced(dLive) == 64 * kO) ++exact_same;
    else exact_same = 0;
    Info("live: epoch, slot", Epoch(), DomPubTestTraced(dLive));
  }
  Check("live: the slot holds exactly 64 x O for three generations", live && exact_same == 3);

  // retest: the retest domain holds 64 x O live; once published, the asm pair's re-test (DomOverBudget) agrees with the
  // brake sum, which is over budget only through the traced slot.
  Wear(dRetest);
  bool retest = true;
  for (uint32_t i = 0; i < 64; ++i) retest = retest && Keep(dRetest, 128);
  Wear(nullptr);
  e = Epoch();
  retest = retest && WaitEpoch(e + 3) && DomPubTestTraced(dRetest) == 64 * kO;
  const uint64_t rb = Ld(&dRetest->budget), rs = DomBrakeSum(dRetest), rr = Ld(&dRetest->reserved), rt = DomPubTestTraced(dRetest);
  const bool over = rs + rr > rb, over_without = rs - rt + rr > rb;
  Info("retest: brake sum, traced", rs, rt);
  Check("retest: DomOverBudget agrees with the brake sum, over budget only through the slot",
        retest && over && !over_without && DomOverBudget(dRetest) == 1);

  // garbage: garbage only, 4 MiB through a 256 KiB domain at 64 KiB per epoch.
  Wear(dGarbage);
  bool garbage = true;
  uint32_t resets = 0;
  for (uint64_t done = 0; garbage && done < (4 << 20); done += 64 << 10) {
    uint64_t ce = 0;
    const uint32_t c = ClaimOf(dGarbage, &ce);
    if (c == 1) ++resets;
    garbage = Garbage(dGarbage, (64 << 10) - kO64) && WaitEpoch(ce + 1);
  }
  Wear(nullptr);
  Info("garbage: claims reset, brake sum", resets, DomBrakeSum(dGarbage));
  Check("garbage: 4 MiB through a 256 KiB domain, the room never short, claims reset >= 16", garbage && resets >= 16);

  // window: 32 live objects of O born after a flip in epoch k; the window domain keeps admitting; the reader never
  // reads below 32 x O.
  Wear(dWindow);
  const uint64_t start4 = MarkDomStart();
  bool window = WaitFlipPast(start4);
  const uint64_t ep4 = Epoch();
  for (uint32_t i = 0; window && i < 32; ++i) window = Keep(dWindow, 128);
  DomPubTestLateArm(gReader, dWindow, ep4);
  ReadOn(dWindow);
  for (uint64_t i = 0; window && i < 6; ++i) {
    uint64_t ce = 0;
    ClaimOf(dWindow, &ce);
    window = Garbage(dWindow, (8 << 10) - kO64) && WaitEpoch(ce + 1);
  }
  ReadOff();
  Wear(nullptr);
  Info("window: reader min, samples", gReadMin, gReadSamples);
  Check("window: every brake sum sample of the window domain is at least 32 x O", window && gReadSamples != 0 && gReadMin >= 32 * kO);

  // inexact: 32 live objects of O born after a flip in epoch e; the generation that ends e + 1 is made INEXACT for the
  // inexact domain (named by the epoch it ends, armed while the epoch is still e: a generation start read after the
  // flip can be one generation stale on a busy host).
  Wear(dInexact);
  const uint64_t start5 = MarkDomStart();
  bool inexact = WaitFlipPast(start5);
  const uint64_t ep5 = Epoch();
  OrdStore64(&gUnchargeEpoch, ep5 + 1);
  OrdStore64(&gUnchargeRec, DomNameOf(dInexact));
  const bool armed = Epoch() == ep5;  // else the generation that ends e + 1 may have charged before the arming
  for (uint32_t i = 0; inexact && i < 32; ++i) inexact = Keep(dInexact, 128);
  ReadOn(dInexact);
  uint32_t claim_e2 = 0, claim_e4 = 0;
  uint64_t exact_at_e2 = 0, slot_e3 = 0;
  // Each sample is of the epoch its name says, or it is missing: an iteration across which two epochs end (a
  // busy TCG host) skips one, and a claim an earlier step's garbage made first is not this step's to classify;
  // a missing sample makes the row VOID below, never a verdict on its zero.
  bool saw_e2 = false, saw_e3 = false, saw_e4 = false;
  uint64_t claimed_first = 0;  // bits 0, 1: the e + 2, e + 4 claim was made by the previous step's garbage
  uint64_t first_ce = 0;  // the first step's epoch: above ep5 + 2 means the skip came before the loop, not in it
  for (uint64_t i = 0; inexact && i < 6; ++i) {
    uint64_t ce = 0;
    bool raced = false;    // ClaimOf's 0 only because its epoch ended right after the masked section
    bool claimed = false;  // the epoch's claim was made before this step's admission
    const uint32_t c = ClaimOf(dInexact, &ce, &raced, &claimed);
    if (i == 0) first_ce = ce;
    if (claimed && (ce == ep5 + 2 || ce == ep5 + 4)) claimed_first |= ce == ep5 + 2 ? 1 : 2;
    if (ce == ep5 + 2 && !raced && !claimed && !KRAKEN_DOM_PUB_SKIP_E2()) {
      claim_e2 = c;
      exact_at_e2 = LastExact();
      saw_e2 = true;
    }
    if (ce == ep5 + 3) {
      slot_e3 = DomPubTestTraced(dInexact);
      saw_e3 = true;
    }
    if (ce == ep5 + 4 && !raced && !claimed) {
      claim_e4 = c;
      saw_e4 = true;
    }
    inexact = Garbage(dInexact, (8 << 10) - kO64) && WaitEpoch(ce + 1);
  }
  ReadOff();
  OrdStore64(&gUnchargeRec, 0);
  Wear(nullptr);
  Info("inexact: claim at e+2, gDomExact there", claim_e2, exact_at_e2);
  Info("inexact: slot at e+3, claim at e+4", slot_e3, claim_e4);
  Info("inexact: reader min, samples", gReadMin, gReadSamples);
  const uint64_t seen = (saw_e2 ? 1 : 0) | (saw_e3 ? 2 : 0) | (saw_e4 ? 4 : 0);
  Info("inexact: sampled e+2, e+3, e+4 (bits 0-2), first step at e+", seen, first_ce - ep5);
  Info("inexact: armed in epoch e, claims made first (e+2 bit 0, e+4 bit 1)", armed ? 1 : 0, claimed_first);
  if (inexact && !armed) {
    DisplayString("dom pub test: inexact: VOID, the epoch ended before the diversion was armed\n");
  } else if (inexact && !(saw_e2 && saw_e3 && saw_e4)) {
    DisplayString("dom pub test: inexact: VOID, an epoch was not sampled (before the loop, within one step, or its claim "
                  "made by the step before)\n");
  } else {
    Check("inexact: gDomExact holds, the e+2 claim keeps, the next slot holds 32 x O, the e+4 claim resets, no sample low",
          inexact && exact_at_e2 == ep5 + 1 && claim_e2 == 2 && slot_e3 == 32 * kO && claim_e4 == 1 &&
              gReadSamples != 0 && gReadMin >= 32 * kO);
  }
  OrdStore64(&gReadStop, 1);

  // round_b: an allowance held across an epoch end on an otherwise quiet CPU is gone after it.
  gRoundBDom = dRoundB;
  uint64_t round_b_out[3] = {};
  if (gCpuCount >= 2) CpuCall(gCpuCount - 1, &PinnedSpawn, 0, 0, 0, round_b_out);
  const uint64_t round_b_end = rdtsc() + Ms(60000);
  while (round_b_out[0] != 0 && Ld(&gRoundBDone) == 0 && rdtsc() < round_b_end) BusyMs(2);
  Info("round_b: tries, judged", gRoundBTries, gRoundBJudged);
  Check("round_b: a held allowance is dropped at its epoch's end", round_b_out[0] != 0 && gRoundBJudged == 1 && gRoundBEmpty == 1);

  // refund: a refund under a stale half is dropped; one whose half moves between its add and re-load is undone.
  Wear(dRefund);
  const bool refund_obj = Made(dRefund, 7);
  const uint64_t refund_p = Epoch() & 1;
  Wear(nullptr);
  uint64_t word0[2], word1[2], word2[2];
  DomPubTestWord(dRefund, refund_p, word0);
  const uint64_t drops_before = Count(4), undos_before = Count(5);
  DomPubTestUnadmit(dRefund, refund_p, static_cast<uint32_t>(word0[0]) ^ 1, kO64);
  DomPubTestWord(dRefund, refund_p, word1);
  DomPubTestArmUndo(dRefund);
  DomPubTestUnadmit(dRefund, refund_p, static_cast<uint32_t>(word1[0]), kO64);
  DomPubTestWord(dRefund, refund_p, word2);
  Check("refund: a stale half drops, a moved half undoes, the word unchanged",
        refund_obj && Count(4) == drops_before + 1 && Count(5) == undos_before + 1 && word1[1] == word0[1] && word2[1] == word0[1]);

  // held: 4 threads; slots and first stacks on the held domain; 1-3 exit, the 4th (HOME the held kid, tier-2 on the held kid) killed.
  const uint64_t held_base = Ld(&dHeld->held);
  SccTcb* held_t[4] = {};
  for (uint32_t i = 0; i < 3; ++i) held_t[i] = SpawnCharged(dHeld, dHeld, dHeld, &HeldExit);
  held_t[3] = SpawnCharged(dHeld, dHeldKid, dHeldKid, &HeldSpin);
  bool held = held_t[0] != nullptr && held_t[1] != nullptr && held_t[2] != nullptr && held_t[3] != nullptr;
  if (held) BusyMs(50);
  if (held) held = DomKill(dHeldKid, dHeldKid, me) == kDomOk;
  const uint64_t held_want = held_base + 4 * DomSlotChargeBytes();
  const uint64_t held_end = rdtsc() + Ms(30000);
  gMain = me;
  SccTcb* partner = KernelSpawnDetached(reinterpret_cast<const void*>(&Partner), 0);
  held = held && partner != nullptr;
  while (held && (Ld(&dHeld->held) != held_want || Ld(&dHeldKid->held) != 0) && rdtsc() < held_end) SwitchWait(partner);
  if (partner != nullptr) {
    OrdStore64(&gPartnerStop, 1);
    Routine<UnparkFn>(kSccRtUnpark)(reinterpret_cast<uint64_t>(partner));
  }
  Info("held: held of the domain, of its kid", Ld(&dHeld->held), Ld(&dHeldKid->held));
  Check("held: the held domain keeps exactly its 4 slots, the held kid nothing, after the exits, the kill and the reaps",
        held && Ld(&dHeld->held) == held_want && Ld(&dHeldKid->held) == 0);

  // untouched: a domain never used was never written.
  uint64_t untouched0[2], untouched1[2];
  DomPubTestWord(dUntouched, 0, untouched0);
  DomPubTestWord(dUntouched, 1, untouched1);
  Info("untouched: epochs run, pub_ep", Epoch() - e_start, Ld(&dUntouched->pub_ep));
  Check("untouched: pub_ep, the slots, the alloc words and alloc_ep stay 0",
        Epoch() - e_start >= 8 && Ld(&dUntouched->pub_ep) == 0 && Ld(&dUntouched->traced[0]) == 0 && Ld(&dUntouched->traced[1]) == 0 &&
            untouched0[0] == 0 && untouched0[1] == 0 && untouched1[0] == 0 && untouched1[1] == 0);

#if defined(KRAKEN_LINE_HEAL_TEST) && KRAKEN_LINE_HEAL_TEST
  LineHealRows(me, root);
#elif defined(KRAKEN_LINE_REC_TEST) && KRAKEN_LINE_REC_TEST
  LineRecRows(me, root);
#endif
#if defined(KRAKEN_STACKB_TEST) && KRAKEN_STACKB_TEST == 1
  StackbRows(root);
#elif defined(KRAKEN_STACKB_TEST) && KRAKEN_STACKB_TEST == 2
  StackbMoveRows(root);
#elif defined(KRAKEN_STACKB_TEST) && KRAKEN_STACKB_TEST == 3
  StackbStopRow(root);  // returns with interrupts masked on this CPU, to the unit's end (StackbStopRow)
#endif
  DisplayString("dom pub test: done, failures ");
  DisplayUint64(gFailed);
  DisplayString("\n");
  SccRtExitProcess(0);
}
