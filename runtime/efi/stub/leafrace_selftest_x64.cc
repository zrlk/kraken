/*
 * Kraken EFI stub, x86-64: LEAF_RACE_TEST (build.sh LEAF_RACE_TEST=1; a test build with
 * DOMAINS_K6=1 DOMAINS_OPASS=1 DEVMEM_SELFTEST=1 LEND_MODE=vouched K6_PROD_RETURN=1), DOMAINS
 * I-TB C3's leaf race, the (f) entry gate (DOMAINS.md (f) item 4). It runs in place of the unit's
 * main thread, in place of the K6 self-test (which leaves the lend pool exhausted), on the
 * virtio-net function (vouched), and needs 4 CPUs.
 * Leaf 48 (take_back_v) holds a thread between its one load of the state word and its plain
 * store while gLeafHold is set (devmem_x64.h, KRAKEN_LEAF_RACE_HOOK).
 *   Case P (I-TB holds): a unit thread (its entry outside the kernel's image, so kernel_code 0),
 *   HOME = D, the device's owner, enters leaf 48 through the routine table's word on CPU 1 and is
 *   held. The main thread (CPU 0) kills D; a test thread on CPU 2 releases the hold 50 ms after
 *   kill step 3 starts. Step 3 must wait for the holder (a thread in a leaf is not switched out:
 *   ThreadPreemptCheck refuses kernel_code == 0 inside the kernel's image), so step 3's wait is
 *   at least the hold, the holder's store comes before the return's Reclaim, q ends Free, the
 *   kill completes and nothing PANICs.
 *   Case N (I-TB violated by the test): a self-test thread on CPU 3 whose HOME is E, not the
 *   owner, is held in leaf 48; the main thread tears the device down, returns it to A and lends
 *   q again as A, then releases the hold. The late store writes Free over A's lend: "q is Lent"
 *   FAILS. That failure is this case's expected outcome: it shows that the race needs a
 *   non-owner holder, which I-TB excludes. The image passes only if it is observed.
 * Lines: "leafrace: P: <check>: ok|FAILED", "leafrace: N: ...", "leafrace: info (hex): ...", then
 * "leafrace: self-test ok" or "leafrace: self-test FAILED (n)", and the exit status n.
 */
#include "debug.h"
#include "devmem_x64.h"
#include "domain_x64.h"
#include "ord_x64.h"
#include "runtime_x64.h"
#include "thread_x64.h"
#include "windows_x64.h"
#include "x64.h"
#include "x64_mmu.h"

#if defined(KRAKEN_LEAF_RACE_TEST) && KRAKEN_LEAF_RACE_TEST

extern uint64_t gTicksPerSecond;      // stub_x64.cc
extern "C" uint32_t gCpuCount;        // stub_x64.cc
extern uint64_t gSpawnLocalTest;      // thread_x64.cc: spawns stay on their CPU

extern "C" {
uint64_t gLeafAt = 0, gLeafHold = 0, gLeafTimedOut = 0;  // leaf 48's hold (devmem_x64.h)
}
uint64_t gLeafRaceStep3[2];  // domain_x64.cc: kill step 3's start and end (TSC)
uint64_t gLeafRaceDev = 0;   // stub_x64.cc: the virtio-net function's device, after the K6 self-test

// The holder's code for case P: entered as a call with rdi = q, rsi = the cells, rdx = the
// routine word 48; it calls it, then spins (preemptible: outside the kernel's image). Mapped,
// read-only and executable, at an address in the unit window past the unit (MapUnitCode).
__asm__(".text\n.balign 4096\n.globl LeafRaceUnitCode\nLeafRaceUnitCode:\n"
        "  call *%rdx\n1:\n  pause\n  jmp 1b\n.balign 4096\n");
extern "C" const uint8_t LeafRaceUnitCode[];

namespace {
using Fn = uint64_t(KRAKEN_SCC_ABI*)(uint64_t, uint64_t);
using ReserveFn = KRAKEN_SCC_ABI uint64_t (*)();
using AllocTcbFn = KRAKEN_SCC_ABI uint64_t (*)(uint64_t, uint64_t);
using InitFn = KRAKEN_SCC_ABI uint64_t (*)(uint64_t);
using SpawnFn = KRAKEN_SCC_ABI int64_t (*)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
using ExitFn = KRAKEN_SCC_ABI void (*)(uint64_t);
constexpr unsigned kHeaderNShift = 8;
constexpr uint64_t kHeader = 3 | (kSccTcbFieldBytes / 8 + 1) << kHeaderNShift;
constexpr uint64_t kK = 512;          // the cells (as the K6 self-test's)
constexpr uint64_t kHoldMs = 50;      // the hold after step 3 starts
constexpr uint64_t kCodeVa = kUnitWindowBase + kUnitWindowBytes - 16 * 4096;

const void* Word(uint64_t n) { return gKabi.routine[n]; }      // what a unit calls
const void* Impl(uint64_t n) { return KabiRoutine(n); }        // the routine itself
Fn AsFn(const void* p) { return reinterpret_cast<Fn>(const_cast<void*>(p)); }

uint32_t gFailed = 0;
void Check(const char* c, const char* what, bool ok) {
  DisplayString("leafrace: ");
  DisplayString(c);
  DisplayString(": ");
  DisplayString(what);
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
  if (!ok) ++gFailed;
}
void Info(const char* what, uint64_t a, uint64_t b) {
  DisplayString("leafrace: info (hex): ");
  DisplayString(what);
  DisplayString(" ");
  DisplayUint64(a);
  DisplayString(" ");
  DisplayUint64(b);
  DisplayString("\n");
}
uint64_t Ms(uint64_t ms) { return gTicksPerSecond / 1000 * ms; }
uint64_t ToMs(uint64_t ticks) { return ticks / (gTicksPerSecond / 1000); }
SccTcb* Self() {
  SccTcb* t;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(t));
  return t;
}
void SetHome(uint64_t name) { OrdStore64(&Self()->home, name); }
// Waits (bounded) until *p is nonzero; true if it became so.
bool WaitSet(const uint64_t* p, uint64_t ms) {
  const uint64_t end = rdtsc() + Ms(ms);
  while (OrdLoad64(p) == 0) {
    if (rdtsc() > end) return false;
    __asm__ volatile("pause");
  }
  return true;
}

// Case P's shared words.
uint64_t gPq = 0, gPdom = 0, gPtcb = 0, gPspawned = 0;
// On CPU 1 (TestThreadOn): spawns the holder there, its HOME D (a spawn gives the child the
// spawner's HOME, K3), its entry the unit-window alias of LeafRaceUnitCode.
uint64_t gJobIn[3];  // diagnostics: each job reached (P spawn, release, N holder), its CPU + 1
void PSpawnJob() {
  OrdStore64(&gJobIn[0], ThisCpuIndex() + 1);
  const uint64_t old = OrdLoad64(&Self()->home);
  SetHome(OrdLoad64(&gPdom));
  OrdStore64(&gSpawnLocalTest, 1);
  reinterpret_cast<ReserveFn>(const_cast<void*>(Word(kSccRtThreadReserve)))();
  const uint64_t tcb = reinterpret_cast<AllocTcbFn>(const_cast<void*>(Word(kSccRtAllocTcb)))(kHeader, 1);
  const uint64_t top = reinterpret_cast<InitFn>(const_cast<void*>(Word(kSccRtThreadInit)))(tcb);
  // Published before the spawn: the child may run at once on this CPU and, held in the leaf
  // (not switched out), keep this thread off it until the hold ends.
  OrdStore64(&gPtcb, tcb & ~kColourMask);
  const int64_t r = reinterpret_cast<SpawnFn>(const_cast<void*>(Word(kSccRtSpawn)))(
      tcb, top, kCodeVa, OrdLoad64(&gPq), kK, reinterpret_cast<uint64_t>(Word(kSccRtTakeBackV)));
  OrdStore64(&gSpawnLocalTest, 0);
  SetHome(old);
  OrdStore64(&gPspawned, r > 0 ? 1 : 2);
}
// On CPU 2: releases the hold kHoldMs after kill step 3 starts.
uint64_t gReleasedAt = 0;
void ReleaseJob() {
  OrdStore64(&gJobIn[1], ThisCpuIndex() + 1);
  if (!WaitSet(&gLeafRaceStep3[0], 5000)) return;  // never started: the hook's bound ends the hold
  const uint64_t at = OrdLoad64(&gLeafRaceStep3[0]) + Ms(kHoldMs);
  while (rdtsc() < at) __asm__ volatile("pause");
  OrdStore64(&gReleasedAt, rdtsc());
  OrdStore64(&gLeafHold, 0);
}

// Case N's shared words.
uint64_t gNq = 0, gNhome = 0, gNret = 0, gNdone = 0;
// On CPU 3: a self-test thread whose HOME is E (not the owner) calls routine word 48.
void NHolderJob() {
  OrdStore64(&gJobIn[2], ThisCpuIndex() + 1);
  SetHome(OrdLoad64(&gNhome));
  const uint64_t r = AsFn(Word(kSccRtTakeBackV))(OrdLoad64(&gNq), kK);
  OrdStore64(&gNret, r);
  OrdStore64(&gNdone, 1);
}

bool MapUnitCode() {
  const uint64_t page = reinterpret_cast<uint64_t>(LeafRaceUnitCode);
  if (page % 4096 != 0) return false;
  constexpr uint32_t kPfX = 1, kPfR = 4;
  KRAKEN_UNIT_MAP(kCodeVa, PhysicalAddressForVirtualAddress(page), kPfR | kPfX);
  // The alias must be R|X, never a writable alias of kernel text (build.sh requires UNIT_PERMS=1).
  const uint64_t e = Leaf4kRaw(kCodeVa);
  const bool rx = (e & 1) != 0 && (e & kPteWritable) == 0 && (e & kPteXd) == 0;
  Info("P the code page's leaf: W, XD (0 0 wanted)", (e & kPteWritable) != 0 ? 1 : 0, (e & kPteXd) != 0 ? 1 : 0);
  Check("P", "the holder's code page is mapped R|X (leaf present, W 0, XD 0)", rx);
  return rx && !InKernelImage(kCodeVa) && *reinterpret_cast<const volatile uint16_t*>(kCodeVa) == 0xD2FF;  // call *%rdx
}

// Makes a buffer for dev and lends it, as the thread whose HOME is home; returns q (0 if not).
uint64_t MakeLent(uint64_t dev, uint64_t home, uint64_t back) {
  SetHome(home);
  const uint64_t tr = AsFn(Impl(kSccRtLnTry))(dev, kK);
  const uint64_t q = tr == 1 ? AsFn(Impl(kSccRtLnNewV))(dev, kK) : 0;
  const uint64_t lr = q != 0 ? AsFn(Word(kSccRtLend))(dev, q) : 0;
  const bool lent = q != 0 && lr == q && DevMemLendState(q) == kLendLent;
  SetHome(back);
  Info("make: ln_try, q", tr, q);
  Info("make: lend's result, q's state", lr, q != 0 ? DevMemLendState(q) : 0);
  return lent ? q : 0;
}

void CaseP(uint64_t dev, uint64_t root) {
  DomRecord* d = nullptr;
  const bool mk = DomNew(DomRoot(), true, uint64_t{8} << 20, &d) == kDomOk && d != nullptr;
  const uint64_t dn = mk ? DomNameOf(d) : 0;
  if (mk) {
    DevMemSetGen(dev, 0);
    DevMemSetOwner(dev, dn);
  }
  const uint64_t q = mk ? MakeLent(dev, dn, root) : 0;
  const bool mapped = MapUnitCode();
  Info("P setup: D made (1 yes), the code mapped (1 yes)", mk ? 1 : 0, mapped ? 1 : 0);
  Check("P", "setup: D made, the device D's, q made and lent as D, the holder's code mapped outside the kernel image",
        mk && q != 0 && DevMemOwner(dev) == dn && mapped);
  if (!(mk && q != 0 && mapped)) return;
  OrdStore64(&gLeafAt, 0);
  OrdStore64(&gLeafTimedOut, 0);
  OrdStore64(&gLeafRaceStep3[0], 0);
  OrdStore64(&gLeafRaceStep3[1], 0);
  OrdStore64(&gLeafHold, 1);
  OrdStore64(&gPq, q);
  OrdStore64(&gPdom, dn);
  TestThreadOn(1, &PSpawnJob);
  const bool held = WaitSet(&gLeafAt, 2000) && OrdLoad64(&gPtcb) != 0;
  const SccTcb* h = reinterpret_cast<const SccTcb*>(OrdLoad64(&gPtcb));
  const uint64_t kc = h != nullptr ? h->kernel_code : ~uint64_t{0};
  const uint64_t cpu = h != nullptr ? h->cpu_home : ~uint64_t{0};
  const uint64_t hhome = h != nullptr ? OrdLoad64(&h->home) : 0;
  Info("P holder: kernel_code, CPU", kc, cpu);
  Info("P spawn job reached (its CPU + 1), gLeafAt", OrdLoad64(&gJobIn[0]), OrdLoad64(&gLeafAt));
  Info("P the spawn job's spawn returned while held (1 yes, 2 refused, 0 not yet)", OrdLoad64(&gPspawned), 0);
  Check("P", "the holder (HOME D, kernel_code 0, on CPU 1) is held in leaf 48 (gLeafAt)",
        held && kc == 0 && cpu == 1 && hhome == dn && DevMemLendState(q) == kLendLent);
  if (!held) {
    OrdStore64(&gLeafHold, 0);
    return;
  }
  TestThreadOn(2, &ReleaseJob);
  const DomResult kr = DomKill(DomRoot(), d, nullptr);
  const uint64_t t0 = OrdLoad64(&gLeafRaceStep3[0]), t1 = OrdLoad64(&gLeafRaceStep3[1]);
  const uint64_t wait_ms = t1 > t0 ? ToMs(t1 - t0) : 0;
  const uint64_t rel = OrdLoad64(&gReleasedAt);
  Info("P kill step 3's wait (ms), the hold (ms)", wait_ms, kHoldMs);
  Info("P step 3 ended after the release (1 yes), gLeafTimedOut", rel != 0 && t1 >= rel ? 1 : 0,
       OrdLoad64(&gLeafTimedOut));
  Info("P after the kill: q's state, the device's generation", DevMemLendState(q), DevMemGen(dev));
  Check("P", "kill D completes (kDomOk), no PANIC, step 3 waited for the holder: wait >= the 50 ms hold, ended after the release",
        kr == kDomOk && wait_ms >= kHoldMs && rel != 0 && t1 >= rel && OrdLoad64(&gLeafTimedOut) == 0);
  Check("P", "after the kill's return: q Free, the device returned to the root (the nearest ALIVE ancestor)",
        DevMemLendState(q) == kLendFree && DevMemOwner(dev) == root && !DevMemIsTorn(dev));
}

void CaseN(uint64_t dev, uint64_t root) {
  DomRecord *a = nullptr, *e = nullptr;
  const bool mk = DomNew(DomRoot(), false, uint64_t{1} << 16, &a) == kDomOk && a != nullptr &&
                  DomNew(DomRoot(), false, uint64_t{1} << 16, &e) == kDomOk && e != nullptr;
  const uint64_t an = mk ? DomNameOf(a) : 0, en = mk ? DomNameOf(e) : 0;
  if (mk) {
    DevMemSetGen(dev, 0);  // case P's return bumped it; leaf 48 takes generation 0 only (test only)
    DevMemSetOwner(dev, root);
  }
  const uint64_t q = mk ? MakeLent(dev, root, root) : 0;
  Check("N", "setup: A and E made, the device the root's, q made and lent as the root", mk && q != 0);
  if (!(mk && q != 0)) return;
  OrdStore64(&gLeafAt, 0);
  OrdStore64(&gLeafTimedOut, 0);
  OrdStore64(&gLeafHold, 1);
  OrdStore64(&gNq, q);
  OrdStore64(&gNhome, en);
  TestThreadOn(3, &NHolderJob);  // CPU 3: free of case P's threads
  const bool held = WaitSet(&gLeafAt, 2000);
  Info("N holder job reached (its CPU + 1), gLeafAt", OrdLoad64(&gJobIn[2]), OrdLoad64(&gLeafAt));
  Check("N", "the holder (a self-test thread, HOME E, not the owner) is held in leaf 48 (gLeafAt)", held);
  if (!held) {
    OrdStore64(&gLeafHold, 0);
    return;
  }
  const bool torn = DevMemTeardown(dev);
  const bool ret = torn && DevMemReturn(dev, an);
  const uint64_t after_ret = DevMemLendState(q);
  SetHome(an);
  const bool relent = ret && AsFn(Word(kSccRtLend))(dev, q) == q;
  SetHome(root);
  const uint64_t before = DevMemLendState(q);
  OrdStore64(&gLeafHold, 0);
  const bool done = WaitSet(&gNdone, 2000);
  const uint64_t st = DevMemLendState(q);
  Info("N q's state: after the return, after A's lend", after_ret, before);
  Info("N q's state after the late store, the holder's result is q (1 yes)", st, OrdLoad64(&gNret) == q ? 1 : 0);
  Check("N", "setup: torn down, returned to A (Reclaim: q Free), lent again as A (q Lent), the holder released and done",
        torn && ret && after_ret == kLendFree && relent && before == kLendLent && done && OrdLoad64(&gLeafTimedOut) == 0);
  const bool is_lent = st == kLendLent;
  DisplayString(is_lent ? "leafrace: N: q is Lent: ok\n" : "leafrace: N: q is Lent: FAILED\n");
  Check("N", "EXPECTED: \"q is Lent\" FAILED above (the late store wrote Free over A's lend): the race needs a "
             "non-owner holder, which I-TB excludes",
        !is_lent && st == kLendFree);
}
}  // namespace

KRAKEN_SCC_ABI void LeafRaceSelfTestMain(SccTcb*, const SccStartBlock*) {
  const uint64_t dev = gLeafRaceDev, root = DomNameOf(DomRoot());
  DisplayString("leafrace: start, CPUs ");
  DisplayUint64(gCpuCount);
  DisplayString(", device ");
  DisplayUint64(dev);
  DisplayString("\n");
  const bool can = dev != 0 && gCpuCount >= 4 && DevMemLendMode(dev) == LendMode::kVouched &&
                   Word(kSccRtTakeBackV) == reinterpret_cast<const void*>(&SccKabiLeaf48);
  Check("setup", "a vouched device, 4 CPUs or more, routine word 48 is leaf 48", can);
  if (can) {
    SetHome(root);
    CaseP(dev, root);
    CaseN(dev, root);
  }
  if (gFailed == 0) {
    DisplayString("leafrace: self-test ok\n");
  } else {
    DisplayString("leafrace: self-test FAILED (");
    DisplayUint64(gFailed);
    DisplayString(")\n");
  }
  reinterpret_cast<ExitFn>(const_cast<void*>(Word(kSccRtExitProcess)))(gFailed);
}

#endif  // KRAKEN_LEAF_RACE_TEST
