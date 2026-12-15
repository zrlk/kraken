/*
 * Kraken EFI stub, x86-64: the DOMAINS K4 self-test (build.sh DOMAINS=1
 * DOM_SELFTEST=4; qemu_smoke.py --dom-test 4), in place of the raw unit's
 * main thread, after the boot self-test (K1-K3) has run. The allocation
 * counters and the brake (dom_alloc_x64.h), checked on kernel-code threads
 * (preemptible) in three domains at once, two of them yielding at every
 * object, so that domains interleave on one CPU; then exact admission of a
 * large object and of one larger than the allowance, the brake at budget
 * (rc set, SHORT_BUDGET, the global heap untouched), device-pool memory
 * charging no domain, a carve refused by the brake sum, a stack range charged to HOME and
 * refunded, a refused thread charge that charges nothing, a refill of a
 * dying domain's thread going to the kill path, and the spawn guard
 * charging nothing. One line per check, "domains: K4: <check>: ok" or
 * ": FAILED", then "domains: K4 self-test ok" or "... FAILED (n)", and the
 * exit status (the failures). K4_NEG=no_room_test (KRAKEN_K4_NEG=1) skips
 * the room tests: the storm and brake checks must FAIL; K4_NEG=pool_charge
 * (2) charges pool takes to the domain: the pool check must FAIL.
 */
#include "dom_alloc_selftest_x64.h"

#include "debug.h"
#include "domain_x64.h"
#include "runtime_x64.h"
#include "stack_x64.h"
#include "thread_x64.h"
#include "windows_x64.h"  // kColourMask, kSlotStride
#include "x64.h"

extern uint64_t gTicksPerSecond;      // stub_x64.cc
extern volatile uint64_t gAwakeCpus;  // stub_x64.cc
extern uint64_t gDomTestNc;           // dom_alloc_x64.cc (test 4)
extern uint64_t gDomViolations;
extern void (*gDomBrakeHook)(uint32_t why);
DomRecord* DomTestChargeRec();
void DomTestAllocCounts(uint64_t out[4]);
uint64_t DomTestSegRecords();
uint64_t DomTestPoolTake(uint64_t size);  // devmem_x64.cc (test 4)

namespace {
constexpr unsigned kHeaderNShift = 8;
constexpr uint64_t kHeader = 3 | (kSccTcbFieldBytes / 8 + 1) << kHeaderNShift;
using ParkFn = KRAKEN_SCC_ABI void (*)();
using UnparkFn = KRAKEN_SCC_ABI void (*)(uint64_t);
using ReserveFn = KRAKEN_SCC_ABI uint64_t (*)();
using AllocFn = KRAKEN_SCC_ABI uint64_t (*)(uint64_t, uint64_t, uint64_t);
using AllocTcbFn = KRAKEN_SCC_ABI uint64_t (*)(uint64_t, uint64_t);
using InitFn = KRAKEN_SCC_ABI uint64_t (*)(uint64_t);
using SpawnFn = KRAKEN_SCC_ABI int64_t (*)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
using StackTakeFn = KRAKEN_SCC_ABI uint64_t (*)(uint64_t);
using StackReleaseFn = KRAKEN_SCC_ABI void (*)(uint64_t, uint64_t);
using ExitThreadFn = KRAKEN_SCC_ABI void (*)();
using ExitFn = KRAKEN_SCC_ABI void (*)(uint64_t);
template <typename F>
F Routine(uint64_t n) {
  return reinterpret_cast<F>(const_cast<void*>(gKabi.routine[n]));
}

uint32_t gFailed = 0;
void Check(const char* what, bool ok) {
  DisplayString("domains: K4: ");
  DisplayString(what);
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
  if (!ok) ++gFailed;
}
void Info(const char* what, uint64_t a, uint64_t b) {
  DisplayString("domains: K4 info: ");
  DisplayString(what);
  DisplayString(" ");
  DisplayUint64(a);
  DisplayString(" ");
  DisplayUint64(b);
  DisplayString("\n");
}
uint64_t Ms(uint64_t ms) { return gTicksPerSecond / 1000 * ms; }
void BusyMs(uint64_t ms) {
  uint64_t end = rdtsc() + Ms(ms);
  while (rdtsc() < end) __asm__ volatile("pause");
}
SccTcb* Self() {
  SccTcb* t;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(t));
  return t;
}
uint64_t Load(const uint64_t* p) { return __atomic_load_n(p, __ATOMIC_ACQUIRE); }
uint64_t Alloc0(const DomRecord* r) { return Load(&r->alloc[0]) + Load(&r->alloc[1]); }
uint64_t Bytes(uint64_t words) { return (8 * (1 + words) + 15) & ~uint64_t{15}; }

/* SccRtAlloc's charge and bump for an object of `words` scalar words
   (k = 1, no trace words; k > 1 for the large ones), interrupts masked as
   in the routine (which is never preempted). False: refused. */
bool TestAlloc(uint64_t words, uint64_t k = 1) {
  uint64_t h = 1 | words << kHeaderNShift;
  uint64_t bytes = (8 * (1 + k * words) + 15) & ~uint64_t{15};
  uint64_t f;
  __asm__ volatile("pushfq; popq %0; cli" : "=r"(f)::"memory");
  bool ok = DomAllocCharge(h, k, bytes / 16);
  if (ok) {
    uint64_t slab = readgsqword(offsetof(Cpu, small_alloc_slab));
    writegsqword(offsetof(Cpu, small_alloc_slab), slab + bytes);
  }
  if (f & 0x200) __asm__ volatile("sti" ::: "memory");
  return ok;
}
// Main's charge record := d (its ACTING; nullptr: back to HOME), the allowance dropped.
void Wear(DomRecord* d) {
  __atomic_store_n(&Self()->acting, d != nullptr ? DomNameOf(d) : 0, __ATOMIC_RELEASE);
  DomAllocRepoint();
}

SccTcb* SpawnIn(DomRecord* d, KRAKEN_SCC_ABI void (*f)(uint64_t), uint64_t arg) {
  SccTcb* me = Self();
  uint64_t old = Load(&me->home);
  if (d != nullptr) __atomic_store_n(&me->home, DomNameOf(d), __ATOMIC_RELEASE);
  Routine<ReserveFn>(kSccRtThreadReserve)();
  uint64_t tcb = Routine<AllocTcbFn>(kSccRtAllocTcb)(kHeader, 1);
  uint64_t top = Routine<InitFn>(kSccRtThreadInit)(tcb);
  int64_t r = Routine<SpawnFn>(kSccRtSpawn)(tcb, top, reinterpret_cast<uint64_t>(f), arg, 0, 0);
  __atomic_store_n(&me->home, old, __ATOMIC_RELEASE);
  return r > 0 ? reinterpret_cast<SccTcb*>(tcb & ~kColourMask) : nullptr;
}
[[noreturn]] void ExitSelf() {
  __atomic_store_n(&Self()->exited, 1, __ATOMIC_RELEASE);
  Routine<ExitThreadFn>(kSccRtExitThread)();
  for (;;) {
  }
}
void Yield() {
  Routine<UnparkFn>(kSccRtUnpark)(reinterpret_cast<uint64_t>(Self()));
  Routine<ParkFn>(kSccRtPark)();
}

uint64_t gGo = 0;
void WaitGo() {
  while (Load(&gGo) == 0) __asm__ volatile("pause");
}

// 1. The storm: 6 threads, 2 per domain; those of domain 2 yield at every object.
constexpr uint32_t kStorm = 6;
constexpr uint64_t kStormBudget = 256 << 10;
uint64_t gUsed[kStorm], gObjs[kStorm], gStopped[kStorm], gRefused[kStorm];
SccTcb* gStormTcb[kStorm];
[[noreturn]] KRAKEN_SCC_ABI void Storm(uint64_t i) {
  WaitGo();
  uint64_t seed = i * 7919 + 1;
  // A cap past the budget, for the negative control (no room test: no refusal).
  while (gUsed[i] < 2 * kStormBudget) {
    seed = seed * 6364136223846793005ull + 1442695040888963407ull;
    uint64_t words = 1 + (seed >> 33) % 255;  // 16 B to 2 KiB
    if (!TestAlloc(words)) {
      gRefused[i] = 1;
      break;
    }
    gUsed[i] += Bytes(words);
    ++gObjs[i];
    if (i / 2 == 2) Yield();
  }
  __atomic_store_n(&gStopped[i], 1, __ATOMIC_RELEASE);
  ExitSelf();
}

// 7. A dying domain's refill: the kill path.
uint64_t gDyingProg = 0;
DomRecord* gDyingDom = nullptr;
// The thread stamps its own domain DYING (step 1, as a killer on another
// CPU would while it runs), interrupts masked so that no pick reaps it
// first, then refills.
[[noreturn]] KRAKEN_SCC_ABI void DyingAlloc(uint64_t) {
  TestAlloc(8);  // while ALIVE
  __atomic_store_n(&gDyingProg, 1, __ATOMIC_RELEASE);
  while (Load(&gGo) != 2) __asm__ volatile("pause");
  __asm__ volatile("cli" ::: "memory");
  DomTestStep1(gDyingDom);
  TestAlloc(kDomLargeBytes / 8);  // a refill: parks as killed
  __atomic_store_n(&gDyingProg, 2, __ATOMIC_RELEASE);  // never
  for (;;) {
  }
}
// 9. The spawn guard: alloc_tcb for a dying new-thread domain.
uint64_t gGuardProg = 0;
DomRecord* gGuardDom = nullptr;
[[noreturn]] KRAKEN_SCC_ABI void GuardAlloc(uint64_t) {
  __atomic_store_n(&gGuardProg, 1, __ATOMIC_RELEASE);
  while (Load(&gGo) != 3) __asm__ volatile("pause");
  __asm__ volatile("cli" ::: "memory");
  DomTestStep1(gGuardDom);
  Routine<AllocTcbFn>(kSccRtAllocTcb)(kHeader, 1);  // parks as killed
  __atomic_store_n(&gGuardProg, 2, __ATOMIC_RELEASE);  // never
  for (;;) {
  }
}

uint64_t gHookCalls = 0, gHookWhy = 0;
void BrakeHook(uint32_t why) {
  ++gHookCalls;
  gHookWhy = why;
}
bool WaitState(SccTcb* t, uint32_t st, uint64_t ms) {
  uint64_t end = rdtsc() + Ms(ms);
  while (t != nullptr && t->state != st && rdtsc() < end) BusyMs(2);
  return t != nullptr && t->state == st;
}
}  // namespace

KRAKEN_SCC_ABI void DomAllocSelfTestMain(SccTcb* me, const SccStartBlock*) {
  DomRecord* root = DomRoot();
  DisplayString("domains: K4 alloc test, CPUs ");
  DisplayUint64(gAwakeCpus);
  DisplayString(", root budget ");
  DisplayUint64(root->budget);
  DisplayString("\n");
  gDomBrakeHook = &BrakeHook;
  Check("the charge record at main's dispatch is its HOME (the root)", DomTestChargeRec() == root);

  // 1. The storm.
  DomRecord* sd[3] = {nullptr, nullptr, nullptr};
  bool mk = true;
  for (auto& d : sd) mk = mk && DomNew(root, true, kStormBudget, &d) == kDomOk;
  uint64_t segs0 = DomTestSegRecords();
  for (uint32_t i = 0; mk && i < kStorm; ++i) gStormTcb[i] = SpawnIn(sd[i / 2], &Storm, i);
  bool all = mk;
  for (uint32_t i = 0; i < kStorm; ++i) all = all && gStormTcb[i] != nullptr;
  uint64_t segs1 = DomTestSegRecords();
  uint64_t spawned[3];
  for (uint32_t j = 0; j < 3; ++j) spawned[j] = mk ? Alloc0(sd[j]) : 0;
  Check("spawn: each thread's slot and stack charged to its HOME (2 x (16 KiB + 16 KiB) per domain), the "
        "stacks recorded",
        all && spawned[0] == 2 * (kSlotStride + kSccStackBytes) && spawned[1] == spawned[0] &&
            spawned[2] == spawned[0] && segs1 - segs0 == kStorm);
  uint64_t c0[4];
  DomTestAllocCounts(c0);
  __atomic_store_n(&gGo, 1, __ATOMIC_RELEASE);
  uint64_t end = rdtsc() + Ms(20000);
  bool stopped = false;
  while (all && !stopped && rdtsc() < end) {
    BusyMs(5);
    stopped = true;
    for (uint32_t i = 0; i < kStorm; ++i) stopped = stopped && Load(&gStopped[i]) != 0;
  }
  for (uint32_t i = 0; all && i < kStorm; ++i) WaitState(gStormTcb[i], kThreadExited, 500);
  uint64_t c1[4];
  DomTestAllocCounts(c1);
  bool storm = all && stopped, refused = storm, exact = storm, rc = storm;
  for (uint32_t j = 0; j < 3 && storm; ++j) {
    uint64_t used = gUsed[2 * j] + gUsed[2 * j + 1];
    uint64_t a = Alloc0(sd[j]);
    Info("domain: used, alloc", used, a);
    // The two slots stay charged; the stack of the domain's thread that
    // stopped first is refunded at its exit, so its sibling, still holding
    // its own stack, may go on into that room.
    storm = storm && used + 2 * kSlotStride + kSccStackBytes <= kStormBudget;
    refused = refused && gRefused[2 * j] && gRefused[2 * j + 1];
    // At the last brake no more than one object (2 KiB) of room was left.
    refused = refused && used + 2 * kSlotStride + kSccStackBytes + 2048 + 16 > kStormBudget;
    exact = exact && a == used + 2 * kSlotStride;  // the stacks refunded at exit, the slots stay
    rc = rc && Load(&sd[j]->rc) != 0;
  }
  Info("storm objects (threads 0, 5)", gObjs[0], gObjs[5]);
  Info("refills, brakes", c1[0] - c0[0], c1[2] - c0[2]);
  Check("storm (3 domains, 6 preemptible threads, 2 yielding at each object): admitted never past the budget "
        "(no refill saw brake sum + reserved > budget)",
        storm && gDomViolations == 0);
  Check("storm: every thread stopped by its domain's brake within one object of the budget, rc set on each "
        "domain, SHORT_BUDGET to the hook",
        refused && rc && c1[2] - c0[2] >= kStorm && gHookWhy == kDomAdmitShortBudget);
  Check("storm: after the exits alloc = the bytes used + the slots exactly (allowances refunded at "
        "switch-out, interleaved domains charged only their own, stacks refunded to their records)",
        exact && DomTestSegRecords() == segs0);

  // 2. Exact admission: a 64 KiB+ object and one larger than the allowance.
  DomRecord* e = nullptr;
  bool m2 = DomNew(root, true, 1 << 20, &e) == kDomOk;
  if (m2) Wear(e);
  uint64_t a0 = m2 ? Alloc0(e) : 0, l0[4];
  DomTestAllocCounts(l0);
  bool big = m2 && TestAlloc(1024, 10);  // 8 * (1 + 10240) -> 81936 B
  uint64_t a1 = m2 ? Alloc0(e) : 0, l1[4];
  DomTestAllocCounts(l1);
  gDomTestNc = uint64_t{1} << 20;  // room / nc under the floor: the allowance is 4 KiB
  Wear(e);
  uint64_t a2 = m2 ? Alloc0(e) : 0;
  bool mid = m2 && TestAlloc(4095);  // 32768 B > the allowance
  uint64_t a3 = m2 ? Alloc0(e) : 0;
  gDomTestNc = 0;
  Check("M2: a 64 KiB+ object admitted as exactly its size (no allowance), counted large",
        big && a1 - a0 == 81936 && l1[3] == l0[3] + 1);
  Check("M2: an object larger than the allowance admitted as exactly its size", mid && a3 - a2 == 32768);
  // Through the routine itself: 10 objects of 64 B, then the allowance dropped.
  uint64_t r0 = Alloc0(e);
  for (uint32_t i = 0; m2 && i < 10; ++i) Routine<AllocFn>(kSccRtAlloc)(1 | 7 << kHeaderNShift, 1, 4);
  Wear(e);
  Check("scc_rt_alloc charges ACTING's domain: 10 objects of 64 B, alloc + 640 after the switch's refund",
        m2 && Alloc0(e) - r0 == 640);

  // 3. The brake at budget.
  DomRecord* f = nullptr;
  bool br = DomNew(root, true, 64 << 10, &f) == kDomOk;
  if (br) Wear(f);
  uint64_t used = 0, n = 0, hooks0 = gHookCalls, b0[4];
  DomTestAllocCounts(b0);
  while (br && n < 64 && TestAlloc(511)) {  // 4 KiB
    used += 4096;
    ++n;
  }
  uint64_t heap0 = HeapUse();
  bool again = br && TestAlloc(511);
  uint64_t heap1 = HeapUse(), b1[4];
  DomTestAllocCounts(b1);
  Wear(f);
  Info("brake: objects, alloc", n, br ? Alloc0(f) : 0);
  // Two refusals: the loop's 17th object and the one after it.
  Check("brake: 4 KiB objects stop at the budget (16 of 64 KiB), rc set, SHORT_BUDGET, the brake counted",
        br && n == 16 && used == (64 << 10) && !again && Load(&f->rc) != 0 &&
            gHookCalls == hooks0 + 2 && gHookWhy == kDomAdmitShortBudget && b1[2] == b0[2] + 2);
  Check("brake: the refused object charged no global heap cells (n1), alloc = the bytes used",
        br && heap1 == heap0 && Alloc0(f) == used);
  Check("brake: a 64 KiB+ object refused at budget", br && !TestAlloc(kDomLargeBytes / 8));

  // 4. Device-pool memory charges no domain (pools count against their own
  // capacity), at budget or with room; then a carve against the brake sum.
  uint64_t h0 = HeapUse(), af = br ? Alloc0(f) : 0;
  bool dv_full = br && DomTestPoolTake(4096) != 0 && HeapUse() == h0 + 256 && Alloc0(f) == af;
  Wear(e);
  uint64_t ae = Alloc0(e);
  bool dv_room = m2 && DomTestPoolTake(8192) != 0 && Alloc0(e) == ae && HeapUse() == h0 + 768;
  Check("devmem: a pool take (create, ln_try) charges the global cells only, never ACTING's domain (at budget "
        "or with room)",
        dv_full && dv_room);
  DomRecord* carve = nullptr;
  uint64_t fres = br ? Load(&f->reserved) : 0;
  Check("a carve (DomNew) from a domain whose budget the brake sum fills is refused, reserved unchanged",
        br && DomNew(f, true, 4096, &carve) == kDomNoRoom && Load(&f->reserved) == fres);

  // 5. A stack range charged to HOME, refunded at its release.
  uint64_t oldh = Load(&me->home);
  __atomic_store_n(&me->home, DomNameOf(e), __ATOMIC_RELEASE);
  Wear(nullptr);
  uint64_t s0 = Alloc0(e), sg0 = DomTestSegRecords();
  uint64_t base = Routine<StackTakeFn>(kSccRtStackTake)(2 * kSccStackBytes);
  uint64_t s1 = Alloc0(e), sg1 = DomTestSegRecords();
  Routine<StackReleaseFn>(kSccRtStackRelease)(base, 2 * kSccStackBytes);
  uint64_t s2 = Alloc0(e);
  __atomic_store_n(&me->home, oldh, __ATOMIC_RELEASE);
  Check("stack_take charges its class to HOME and records the range; the release refunds the record",
        base != 0 && s1 - s0 == 2 * kSccStackBytes && sg1 == sg0 + 1 && s2 == s0 && DomTestSegRecords() == sg0);
  // A stack range charged to HOME inside a build (ACTING = F, full): HOME's still.
  __atomic_store_n(&me->home, DomNameOf(e), __ATOMIC_RELEASE);
  Wear(f);
  uint64_t s3 = Alloc0(e), f3 = br ? Alloc0(f) : 0;
  base = Routine<StackTakeFn>(kSccRtStackTake)(kSccStackBytes);
  uint64_t s4 = Alloc0(e), f4 = br ? Alloc0(f) : 0;
  Routine<StackReleaseFn>(kSccRtStackRelease)(base, kSccStackBytes);
  Wear(nullptr);
  __atomic_store_n(&me->home, oldh, __ATOMIC_RELEASE);
  Check("stack growth with ACTING another (full) domain charges HOME, not ACTING",
        base != 0 && s4 - s3 == kSccStackBytes && f4 == f3 && Alloc0(e) == s3);

  // 6. A refused thread charge charges nothing (the brake side).
  DomRecord* g = nullptr;
  bool tc = DomNew(root, true, 8 << 10, &g) == kDomOk;
  __atomic_store_n(&me->home, tc ? DomNameOf(g) : oldh, __ATOMIC_RELEASE);
  uint64_t rec = 1, g0 = tc ? Alloc0(g) : 0, gr0 = tc ? Load(&g->reserved) : 0;
  uint32_t why = tc ? DomThreadCharge(kSlotStride, &rec) : kDomAdmitOk;
  __atomic_store_n(&me->home, oldh, __ATOMIC_RELEASE);
  Check("a thread slot past the budget: SHORT_BUDGET, no record, alloc and reserved unchanged",
        tc && why == kDomAdmitShortBudget && rec == 0 && Alloc0(g) == g0 && Load(&g->reserved) == gr0);

  // 7. A refill of a dying domain's thread: the kill path.
  DomRecord* k = nullptr;
  bool dk = DomNew(root, true, 1 << 20, &k) == kDomOk;
  gDyingDom = k;
  __atomic_store_n(&gGo, 0, __ATOMIC_RELEASE);
  SccTcb* dt = dk ? SpawnIn(k, &DyingAlloc, 0) : nullptr;
  end = rdtsc() + Ms(1000);
  while (dt != nullptr && Load(&gDyingProg) == 0 && rdtsc() < end) BusyMs(2);
  uint64_t k0 = dk ? Alloc0(k) : 0, kc0[6];
  DomK5ThreadCounts(kc0);
  __atomic_store_n(&gGo, 2, __ATOMIC_RELEASE);
  bool killed = WaitState(dt, kThreadKilled, 1000);
  uint64_t kc1[6];
  DomK5ThreadCounts(kc1);
  Info("dying refill: alloc before, after", k0, dk ? Alloc0(k) : 0);
  // The parked thread's stack may be refunded by then (K5's deferred free): alloc never grows.
  Check("a refill by a thread whose HOME is DYING goes to the kill path (parked killed by itself, nothing "
        "admitted)",
        dt != nullptr && killed && Load(&gDyingProg) == 1 && Alloc0(k) <= k0 && kc1[5] == kc0[5] + 1);
  if (dk) DomKill(k, k, me);

  // 8. The spawn guard charges nothing (the kill side).
  DomRecord* q = nullptr;
  bool sgd = DomNew(root, true, 1 << 20, &q) == kDomOk;
  gGuardDom = q;
  SccTcb* gt = sgd ? SpawnIn(q, &GuardAlloc, 0) : nullptr;
  end = rdtsc() + Ms(1000);
  while (gt != nullptr && Load(&gGuardProg) == 0 && rdtsc() < end) BusyMs(2);
  uint64_t q0 = sgd ? Alloc0(q) : 0, qr0 = sgd ? Load(&q->reserved) : 0;
  __atomic_store_n(&gGo, 3, __ATOMIC_RELEASE);
  bool gk = WaitState(gt, kThreadKilled, 1000);
  Info("spawn guard: alloc before, after", q0, sgd ? Alloc0(q) : 0);
  Check("spawn guard: alloc_tcb for a dying new-thread domain parks the caller, with nothing charged",
        gt != nullptr && gk && Load(&gGuardProg) == 1 && Alloc0(q) <= q0 && Load(&q->reserved) == qr0);
  if (sgd) DomKill(q, q, me);

  Wear(nullptr);
  gDomBrakeHook = nullptr;
  Info("violations, nc", gDomViolations, gAwakeCpus);
  if (gFailed == 0) {
    DisplayString("domains: K4 self-test ok\n");
  } else {
    DisplayString("domains: K4 self-test FAILED (");
    DisplayUint64(gFailed);
    DisplayString(")\n");
  }
  Routine<ExitFn>(kSccRtExitProcess)(gFailed);
}
