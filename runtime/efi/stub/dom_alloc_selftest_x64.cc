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
 * A storm thread on a CPU whose slab cannot hold its next object stops
 * there (a slab stop: SccRtAlloc would PANIC, and K4's refill admits
 * nothing for it), counted and printed ("slab stops"); the brake check
 * leaves out the domains with one. K4_SLAB_STRICT=1
 * (KRAKEN_K4_SLAB_STRICT) adds a check that there were none (for the
 * per-CPU slabs).
 */
#include "dom_alloc_selftest_x64.h"

#include "debug.h"
#include "domain_x64.h"
#include "heap_x64.h"  // kRunThreshold
#include "ord_x64.h"  // IrqSaveCli, IrqRestore
#include "runtime_x64.h"
#include "stack_x64.h"
#include "thread_x64.h"
#include "windows_x64.h"  // kColourMask, kSlotStride (the slot charge's bound)
#include "x64.h"
#include "zero_x64.h"  // ZeroNewBlock, ZeroRun: the refills with the zero wait

extern uint64_t gTicksPerSecond;      // stub_x64.cc
extern volatile uint64_t gAwakeCpus;  // stub_x64.cc
extern uint64_t gDomTestNc;           // dom_alloc_x64.cc (test 4)
extern uint64_t gDomViolations;
extern void (*gDomBrakeHook)(uint32_t why);
DomRecord* DomTestChargeRec();
void DomTestDropAllowance();
extern const DomRecord* gDomTestWatch[3];
extern uint64_t gDomTestAbandoned[3];
uint64_t DomTestHeldFor(const DomRecord* r);
#if defined(KRAKEN_K7BR_PROBE) && KRAKEN_K7BR_PROBE
void DomK7brProbeCounts(uint64_t out[6]);  // dom_alloc_x64.cc
uint64_t StackProbeTier2(SccTcb* t);       // stack_x64.cc: the tier-2 driver's reservation
#endif
uint64_t DomTestRoom();
void DomTestRoomReset();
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
uint64_t Load(const uint64_t* p) { return OrdLoad64(p); }
uint64_t Alloc0(const DomRecord* r) { return Load(&r->alloc[0]) + Load(&r->alloc[1]) + Load(&r->held); }
uint64_t Bytes(uint64_t words) { return (8 * (1 + words) + 15) & ~uint64_t{15}; }

/* SccRtAlloc's charge and bump for an object of `words` scalar words
   (k = 1, no trace words; k > 1 for the large ones) and one source unit per
   word and the header (so 16u is above its bytes: the charge is the bytes),
   interrupts masked as in the routine (which is never preempted). False: refused, by the
   domain's charge, or (*slab_stop set) because this CPU's slab cannot hold
   the object: SccRtAlloc would PANIC there, and K4's refill admits nothing
   for such an object, so it is neither charged nor bumped. On a refusal by the
   charge, *room_left (if given) := the room the refusing refill saw on its last
   round (DomTestRoom), read before interrupts come back. */
bool TestAlloc(uint64_t words, uint64_t k = 1, bool* slab_stop = nullptr, uint64_t* room_left = nullptr) {
  uint64_t h = 1 | words << kHeaderNShift;
  uint64_t bytes = (8 * (1 + k * words) + 15) & ~uint64_t{15};
  uint64_t f;
  __asm__ volatile("pushfq; popq %0; cli" : "=r"(f)::"memory");
  AllocBlock* blk = reinterpret_cast<AllocBlock*>(readgsqword(offsetof(Cpu, alloc_block)));
  // As SccRtAlloc: a block too short for an object of at most kRunThreshold
  // is retired and the next group taken (a slab stop only if S has none).
  bool room = bytes <= AllocLimHeap(blk) - blk->cur || (bytes <= kRunThreshold && ZeroNewBlock(bytes));
  uint64_t slab = blk->cur;
  DomTestRoomReset();  // a refusal with no refill round then reads ~0 and fails the brake check
  bool ok = room && DomAllocCharge(h, k, 1 + k * words);
  if (ok) blk->cur = slab + bytes;
  if (!ok && room && room_left != nullptr) *room_left = DomTestRoom();
  if (f & 0x200) __asm__ volatile("sti" ::: "memory");
  if (slab_stop != nullptr) *slab_stop = !room;
  return ok;
}
// Main's ACTING := d (nullptr: back to HOME), its allowance given back, so the next refill charges d.
void Wear(DomRecord* d) {
  OrdStore64(&Self()->acting, d != nullptr ? DomNameOf(d) : 0);
  DomTestDropAllowance();
}

SccTcb* SpawnIn(DomRecord* d, KRAKEN_SCC_ABI void (*f)(uint64_t), uint64_t arg) {
  SccTcb* me = Self();
  uint64_t old = Load(&me->home);
  if (d != nullptr) OrdStore64(&me->home, DomNameOf(d));
  Routine<ReserveFn>(kSccRtThreadReserve)();
  uint64_t tcb = Routine<AllocTcbFn>(kSccRtAllocTcb)(kHeader, 1);
  uint64_t top = Routine<InitFn>(kSccRtThreadInit)(tcb);
  int64_t r = Routine<SpawnFn>(kSccRtSpawn)(tcb, top, reinterpret_cast<uint64_t>(f), arg, 0, 0);
  OrdStore64(&me->home, old);
  return r > 0 ? reinterpret_cast<SccTcb*>(tcb & ~kColourMask) : nullptr;
}
[[noreturn]] void ExitSelf() {
  OrdStore64(&Self()->exited, 1);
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
uint64_t gUsed[kStorm], gObjs[kStorm], gStopped[kStorm], gRefused[kStorm], gSlabStop[kStorm];
// At a thread's refusal: the object's bytes and the room its refill saw.
uint64_t gRefBytes[kStorm], gRefRoom[kStorm];
SccTcb* gStormTcb[kStorm];
[[noreturn]] KRAKEN_SCC_ABI void Storm(uint64_t i) {
  WaitGo();
  uint64_t seed = i * 7919 + 1;
  // A cap past the budget, for the negative control (no room test: no refusal).
  while (gUsed[i] < 2 * kStormBudget) {
    seed = seed * 6364136223846793005ull + 1442695040888963407ull;
    uint64_t words = 1 + (seed >> 33) % 255;  // 16 B to 2 KiB
    bool slab_stop = false;
    uint64_t room_left = ~uint64_t{0};
    if (!TestAlloc(words, 1, &slab_stop, &room_left)) {
      (slab_stop ? gSlabStop : gRefused)[i] = 1;
      gRefBytes[i] = Bytes(words);
      gRefRoom[i] = room_left;
      break;
    }
    gUsed[i] += Bytes(words);
    ++gObjs[i];
    if (i / 2 == 2) Yield();
  }
  OrdStore64(&gStopped[i], 1);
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
  OrdStore64(&gDyingProg, 1);
  while (Load(&gGo) != 2) __asm__ volatile("pause");
  __asm__ volatile("cli" ::: "memory");
  DomTestStep1(gDyingDom);
  TestAlloc(kDomLargeBytes / 8);  // a refill: parks as killed
  OrdStore64(&gDyingProg, 2);  // never
  for (;;) {
  }
}
// 9. The spawn guard: alloc_tcb for a dying new-thread domain.
uint64_t gGuardProg = 0;
DomRecord* gGuardDom = nullptr;
[[noreturn]] KRAKEN_SCC_ABI void GuardAlloc(uint64_t) {
  OrdStore64(&gGuardProg, 1);
  while (Load(&gGo) != 3) __asm__ volatile("pause");
  __asm__ volatile("cli" ::: "memory");
  DomTestStep1(gGuardDom);
  Routine<AllocTcbFn>(kSccRtAllocTcb)(kHeader, 1);  // parks as killed
  OrdStore64(&gGuardProg, 2);  // never
  for (;;) {
  }
}

#if defined(KRAKEN_K7BR_PROBE) && KRAKEN_K7BR_PROBE
// The probe's tier-2 driver: the thread on its tier-2 reservation just exits (its exit refunds the reservation).
[[noreturn]] KRAKEN_SCC_ABI void K7brT2Exit(uint64_t) { ExitSelf(); }
#endif
// 11. The spawn fill: threads that exit at once.
[[noreturn]] KRAKEN_SCC_ABI void FillExit(uint64_t) { ExitSelf(); }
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
  Check("the charge domain of main (no build) is its HOME (the root)", DomTestChargeRec() == root);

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
  // A slot is charged its committed pages (DomSlotChargeBytes), not the window's stride.
  const uint64_t slot = DomSlotChargeBytes();
  bool slot_recs = all;
  for (uint32_t i = 0; all && i < kStorm; ++i)
    slot_recs = slot_recs && ThreadStackOf(gStormTcb[i])->slot_charge.cur == slot;
  Info("slot charge (SlotPages x 4 KiB), stack", slot, kSccStackBytes);
  Check("spawn: each thread's slot and stack charged to its HOME (2 x (slot + 16 KiB) per domain), the "
        "stacks recorded",
        all && spawned[0] == 2 * (slot + kSccStackBytes) && spawned[1] == spawned[0] &&
            spawned[2] == spawned[0] && segs1 - segs0 == kStorm);
  uint64_t c0[4];
  DomTestAllocCounts(c0);
  for (uint32_t j = 0; mk && j < 3; ++j) gDomTestWatch[j] = sd[j];
  OrdStore64(&gGo, 1);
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
  // The budget at quiescence (the storm threads joined): brake sum + reserved <= budget in each
  // domain. Read here, not at each refill: a refill's read can see another CPU's admission
  // between its add and its back-out (DomAdmitAdd), a sum that was never admitted.
  bool within = storm;
  for (uint32_t j = 0; j < 3 && storm; ++j) {
    uint64_t b = Load(&sd[j]->budget), s = DomBrakeSum(sd[j]), res = Load(&sd[j]->reserved);
    within = within && s <= b && res <= b - s;
  }
  uint64_t slab_stops = 0, braked = 0, checked = 0;
  for (uint32_t i = 0; i < kStorm; ++i) slab_stops += gSlabStop[i];
  for (uint32_t j = 0; j < 3 && storm; ++j) {
    uint64_t used = gUsed[2 * j] + gUsed[2 * j + 1];
    uint64_t a = Alloc0(sd[j]), gone = Load(&gDomTestAbandoned[j]), held = DomTestHeldFor(sd[j]);
    Info("domain: used, alloc", used, a);
    Info("domain: allowances abandoned to it, still held for it", gone, held);
    // The stacks refunded at exit, the slots stay (never reused); a refill that found this domain's
    // allowance on its CPU left it counted here (abandoned), and a CPU idle since holds its own.
    exact = exact && a == used + 2 * slot + gone + held;
    // A domain with a slab-stopped thread need not reach its budget: the brake check leaves it out.
    if (gSlabStop[2 * j] || gSlabStop[2 * j + 1]) continue;
    ++checked;
    braked += 2;
    // The two slots stay charged; the stack of the domain's thread that
    // stopped first is refunded at its exit, so its sibling, still holding
    // its own stack, may go on into that room.
    storm = storm && used + 2 * slot + kSccStackBytes <= kStormBudget;
    refused = refused && gRefused[2 * j] && gRefused[2 * j + 1];
    // The brake's own condition, at each refusal: the object did not fit the room the
    // refill saw (so no more than one object, 2 KiB + header, of room was left). The
    // final used is printed: whether the sibling's stack was refunded by then depends
    // on preemption (it exits after its stop).
    for (uint32_t i = 2 * j; i < 2 * j + 2; ++i) refused = refused && gRefBytes[i] > gRefRoom[i];
    Info("final room (budget - used - slots - one stack, signed), refusal room max", kStormBudget - used -
         2 * slot - kSccStackBytes, gRefRoom[2 * j] > gRefRoom[2 * j + 1] ? gRefRoom[2 * j] : gRefRoom[2 * j + 1]);
    rc = rc && Load(&sd[j]->rc) != 0;
  }
  Info("slab stops (threads), domains brake-checked", slab_stops, checked);
  Info("storm objects (threads 0, 5)", gObjs[0], gObjs[5]);
  Info("refills, brakes", c1[0] - c0[0], c1[2] - c0[2]);
  Check("storm (3 domains, 6 preemptible threads, 2 yielding at each object): admitted never past the budget "
        "(brake sum + reserved <= budget in each domain once the storm joined, the final used within it)",
        storm && within);
  Check("storm: every thread stopped by its domain's brake within one object of the budget, rc set on each "
        "domain, SHORT_BUDGET to the hook",
        refused && rc && checked >= 1 && c1[2] - c0[2] >= braked && gHookWhy == kDomAdmitShortBudget);
  Check("storm: after the exits alloc = the bytes used + the slots + the allowances abandoned to it or still "
        "held for it, exactly (interleaved domains charged only their own, stacks refunded to their records)",
        exact && DomTestSegRecords() == segs0);
#if defined(KRAKEN_K4_SLAB_STRICT)
  Check("storm: no thread stopped by its CPU's slab (K4_SLAB_STRICT: per-CPU slabs)", storm && slab_stops == 0);
#endif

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
  // Through the routine itself: 10 objects of 64 B (7 words and the header, 8 source units: 128 B at
  // 16u), then the allowance dropped.
  uint64_t r0 = Alloc0(e);
  for (uint32_t i = 0; m2 && i < 10; ++i) {  // each made and dropped masked: this kernel-code thread holds none of them
    const uint64_t fl = IrqSaveCli();
    Routine<AllocFn>(kSccRtAlloc)(1 | 7 << kHeaderNShift, 1, 8);
    IrqRestore(fl);
  }
  Wear(e);
  Check("scc_rt_alloc charges ACTING's domain: 10 objects of 64 B, alloc + 640 once the allowance is given back",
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
  bool again = br && TestAlloc(511);
  uint64_t b1[4];
  DomTestAllocCounts(b1);
  Wear(f);
  Info("brake: objects, alloc", n, br ? Alloc0(f) : 0);
  // Two refusals: the loop's 17th object and the one after it.
  Check("brake: 4 KiB objects stop at the budget (16 of 64 KiB), rc set, SHORT_BUDGET, the brake counted",
        br && n == 16 && used == (64 << 10) && !again && Load(&f->rc) != 0 &&
            gHookCalls == hooks0 + 2 && gHookWhy == kDomAdmitShortBudget && b1[2] == b0[2] + 2);
  Check("brake: the refused object admitted nothing (n1), alloc = the bytes used",
        br && Alloc0(f) == used);
  Check("brake: a 64 KiB+ object refused at budget", br && !TestAlloc(kDomLargeBytes / 8));

  // 4. Device-pool memory charges no domain (pools count against their own
  // capacity), at budget or with room; then a carve against the brake sum.
  uint64_t af = br ? Alloc0(f) : 0;
  bool dv_full = br && DomTestPoolTake(4096) != 0 && Alloc0(f) == af;
  Wear(e);
  uint64_t ae = Alloc0(e);
  bool dv_room = m2 && DomTestPoolTake(8192) != 0 && Alloc0(e) == ae;
  Check("devmem: a pool take (create, ln_try) takes pool memory only, never charging ACTING's domain (at "
        "budget or with room)",
        dv_full && dv_room);
  DomRecord* carve = nullptr;
  uint64_t fres = br ? Load(&f->reserved) : 0;
  Check("a carve (DomNew) from a domain whose budget the brake sum fills is refused, reserved unchanged",
        br && DomNew(f, true, 4096, &carve) == kDomNoRoom && Load(&f->reserved) == fres);

  // 5. A stack range charged to HOME, refunded at its release.
  uint64_t oldh = Load(&me->home);
  OrdStore64(&me->home, DomNameOf(e));
  Wear(nullptr);
  uint64_t s0 = Alloc0(e), sg0 = DomTestSegRecords();
  uint64_t base = Routine<StackTakeFn>(kSccRtStackTake)(2 * kSccStackBytes);
  uint64_t s1 = Alloc0(e), sg1 = DomTestSegRecords();
  Routine<StackReleaseFn>(kSccRtStackRelease)(base, 2 * kSccStackBytes);
  uint64_t s2 = Alloc0(e);
  OrdStore64(&me->home, oldh);
  Check("stack_take charges its class to HOME and records the range; the release refunds the record",
        base != 0 && s1 - s0 == 2 * kSccStackBytes && sg1 == sg0 + 1 && s2 == s0 && DomTestSegRecords() == sg0);
  // A stack range charged to HOME inside a build (ACTING = F, full): HOME's still.
  OrdStore64(&me->home, DomNameOf(e));
  Wear(f);
  uint64_t s3 = Alloc0(e), f3 = br ? Alloc0(f) : 0;
  base = Routine<StackTakeFn>(kSccRtStackTake)(kSccStackBytes);
  uint64_t s4 = Alloc0(e), f4 = br ? Alloc0(f) : 0;
  Routine<StackReleaseFn>(kSccRtStackRelease)(base, kSccStackBytes);
  Wear(nullptr);
  OrdStore64(&me->home, oldh);
  Check("stack growth with ACTING another (full) domain charges HOME, not ACTING",
        base != 0 && s4 - s3 == kSccStackBytes && f4 == f3 && Alloc0(e) == s3);

  // 6. A refused thread charge charges nothing (the brake side).
  DomRecord* g = nullptr;
  bool tc = DomNew(root, true, DomSlotChargeBytes() / 2, &g) == kDomOk;  // half a slot's charge
  OrdStore64(&me->home, tc ? DomNameOf(g) : oldh);
  uint64_t rec = 1, g0 = tc ? Alloc0(g) : 0, gr0 = tc ? Load(&g->reserved) : 0;
  uint32_t why = tc ? DomThreadCharge(DomSlotChargeBytes(), &rec) : kDomAdmitOk;
  OrdStore64(&me->home, oldh);
  Check("a thread slot past the budget: SHORT_BUDGET, no record, alloc and reserved unchanged",
        tc && why == kDomAdmitShortBudget && rec == 0 && Alloc0(g) == g0 && Load(&g->reserved) == gr0);

  // 7. A refill of a dying domain's thread: the kill path.
  DomRecord* k = nullptr;
  bool dk = DomNew(root, true, 1 << 20, &k) == kDomOk;
  gDyingDom = k;
  OrdStore64(&gGo, 0);
  SccTcb* dt = dk ? SpawnIn(k, &DyingAlloc, 0) : nullptr;
  end = rdtsc() + Ms(1000);
  while (dt != nullptr && Load(&gDyingProg) == 0 && rdtsc() < end) BusyMs(2);
  uint64_t k0 = dk ? Alloc0(k) : 0, kc0[6];
  DomK5ThreadCounts(kc0);
  OrdStore64(&gGo, 2);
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
  OrdStore64(&gGo, 3);
  bool gk = WaitState(gt, kThreadKilled, 1000);
  Info("spawn guard: alloc before, after", q0, sgd ? Alloc0(q) : 0);
  Check("spawn guard: alloc_tcb for a dying new-thread domain parks the caller, with nothing charged",
        gt != nullptr && gk && Load(&gGuardProg) == 1 && Alloc0(q) <= q0 && Load(&q->reserved) == qr0);
  if (sgd) DomKill(q, q, me);

  // 10. The slot charge, its give-back and its record agree. A charge of DomSlotChargeBytes() to a
  // domain with room, then DomSlotTaken(nullptr, rec) (alloc_tcb found no slot) gives back exactly it.
  DomRecord* sc = nullptr;
  bool scn = DomNew(root, true, 1 << 20, &sc) == kDomOk;
  OrdStore64(&me->home, scn ? DomNameOf(sc) : oldh);
  uint64_t srec = 0, sa0 = scn ? Alloc0(sc) : 0;
  uint32_t swhy = scn ? DomThreadCharge(DomSlotChargeBytes(), &srec) : kDomAdmitShortBudget;
  uint64_t sa1 = scn ? Alloc0(sc) : 0;
  if (swhy == kDomAdmitOk) DomSlotTaken(nullptr, srec);
  uint64_t sa2 = scn ? Alloc0(sc) : 0;
  OrdStore64(&me->home, oldh);
  if (scn) DomKill(sc, sc, me);
  Info("slot charge: alloc charged, alloc left after the give-back", sa1 - sa0, sa2 - sa0);
  Check("slot charge: SlotPages() x 4 KiB (at most the stride); the spawn's charge, alloc_tcb's give-back and "
        "every storm thread's slot record are that many bytes",
        slot == SlotPages() * 4096 && slot >= 4096 && slot <= kSlotStride && slot_recs && swhy == kDomAdmitOk &&
            srec != 0 && sa1 - sa0 == slot && sa2 == sa0);

  // 11. Spawn to refusal. In a domain of kFillBudget, spawn threads that exit at once, one at a
  // time: each exit refunds its stack, its slot stays charged (slots are not reused before T7b), so
  // spawn k + 1 fits iff (k + 1) x slot + one stack <= the budget, and the fill must stop at exactly
  // N = (budget - stack) / slot spawns. The refusal itself is then the next spawn's charges
  // (DomThreadCharge, the path alloc_tcb's and thread_init's hooks take), with the slot's given back
  // as alloc_tcb would: a real refused spawn ends the unit (abort 5 or 3).
  constexpr uint64_t kFillBudget = 1 << 20;
  const uint64_t fill_want = (kFillBudget - kSccStackBytes) / slot;
  DomRecord* fd = nullptr;
  bool fn = DomNew(root, true, kFillBudget, &fd) == kDomOk;
  uint64_t filled = 0;
  bool fill_ok = fn;
  while (fill_ok && Load(&fd->budget) - Alloc0(fd) >= slot + kSccStackBytes && filled <= fill_want) {
    SccTcb* ft = SpawnIn(fd, &FillExit, filled);
    ++filled;
    uint64_t fend = rdtsc() + Ms(1000);
    while (ft != nullptr && Alloc0(fd) != filled * slot && rdtsc() < fend) BusyMs(1);
    fill_ok = ft != nullptr && Alloc0(fd) == filled * slot;
  }
  OrdStore64(&me->home, fn ? DomNameOf(fd) : oldh);
  uint64_t fs_rec = 0, fk_rec = 0;
  uint32_t fs_why = fn ? DomThreadCharge(slot, &fs_rec) : kDomAdmitShortBudget;
  uint32_t fk_why = fs_why == kDomAdmitOk ? DomThreadCharge(kSccStackBytes, &fk_rec) : kDomAdmitShortBudget;
  if (fs_why == kDomAdmitOk) DomSlotTaken(nullptr, fs_rec);
  if (fk_why == kDomAdmitOk) DomSegTaken(0, kSccStackBytes, fk_rec);
  OrdStore64(&me->home, oldh);
  uint64_t fa = fn ? Alloc0(fd) : 0;
  if (fn) DomKill(fd, fd, me);
  Info("spawn fill: budget, slot", kFillBudget, slot);
  Info("spawn fill: spawned, expected (budget - stack) / slot", filled, fill_want);
  Check("spawn fill: in a 1 MiB domain, threads that exit at once fill it to exactly (budget - one stack) / slot "
        "spawns, each leaving its slot charged; the next spawn's charges are refused, nothing left charged",
        fill_ok && filled == fill_want && fa == filled * slot && fk_why == kDomAdmitShortBudget && fk_rec == 0);

  Wear(nullptr);
  gDomBrakeHook = nullptr;
#if defined(KRAKEN_K7BR_PROBE) && KRAKEN_K7BR_PROBE
  {
    // The tier-2 driver: a thread of its own domain on a tier-2 reservation charged to that domain
    // (StackProbeTier2), spawned; it exits at once, and its exit's ReleaseThreadStack moves the charge
    // to the reservation's word (the path K5's reap takes too), which the trim then refunds (DomResRefund).
    uint64_t pc0[6], pc[6];
    DomK7brProbeCounts(pc0);
    DomRecord* t2d = nullptr;
    bool t2n = DomNew(root, true, 1 << 20, &t2d) == kDomOk, t2s = false, t2w = false;
    SccTcb* t2t = nullptr;
    if (t2n) {
      uint64_t old = Load(&me->home);
      OrdStore64(&me->home, DomNameOf(t2d));
      Routine<ReserveFn>(kSccRtThreadReserve)();
      uint64_t tcb = Routine<AllocTcbFn>(kSccRtAllocTcb)(kHeader, 1);
      uint64_t top = Routine<InitFn>(kSccRtThreadInit)(tcb);
      t2t = reinterpret_cast<SccTcb*>(tcb & ~kColourMask);
      top = StackProbeTier2(t2t);
      t2w = top != 0 && Load(&t2t->kernel_spare2[kDomStackWord]) != 0;
      t2s = t2w && Routine<SpawnFn>(kSccRtSpawn)(tcb, top, reinterpret_cast<uint64_t>(&K7brT2Exit), 0, 0, 0) > 0;
      OrdStore64(&me->home, old);
    }
    bool t2x = t2s && WaitState(t2t, kThreadExited, 1000);
    uint64_t t2end = rdtsc() + Ms(1000);
    do {
      DomK7brProbeCounts(pc);
    } while (t2x && pc[3] + pc[4] + pc[5] == pc0[3] + pc0[4] + pc0[5] && rdtsc() < t2end && (BusyMs(2), true));
    if (t2n) DomKill(t2d, t2d, me);
    Info("k7br probe: seg refunds ok, bad", pc[0], pc[1]);
    Info("k7br probe: t2 refunds ok, bad", pc[3], pc[4]);
    Check("k7br probe: T2 driver: a thread on a tier-2 reservation charged to its HOME exited and its exit "
          "refunded the reservation",
          t2w && t2s && t2x && pc[3] + pc[4] + pc[5] > pc0[3] + pc0[4] + pc0[5]);
    Check("k7br probe: every pool-range refund saw its charge word still naming the record (at least one)",
          pc[0] >= 1 && pc[1] == 0);
    Check("k7br probe: every tier-2 refund saw its charge word still naming the record (at least one)",
          pc[3] >= 1 && pc[4] == 0);
  }
#endif
  Info("refill-time over sightings (racy, not a check), nc", gDomViolations, gAwakeCpus);
  if (gFailed == 0) {
    DisplayString("domains: K4 self-test ok\n");
  } else {
    DisplayString("domains: K4 self-test FAILED (");
    DisplayUint64(gFailed);
    DisplayString(")\n");
  }
  Routine<ExitFn>(kSccRtExitProcess)(gFailed);
}
