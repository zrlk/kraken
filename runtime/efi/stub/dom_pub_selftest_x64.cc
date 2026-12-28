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

extern uint64_t gTicksPerSecond;   // stub_x64.cc
extern "C" uint32_t gCpuCount;
SccTcb* KernelSpawnDetached(const void* entry, uint64_t arg);  // thread_x64.cc
[[noreturn]] KRAKEN_SCC_ABI void SccRtExitProcess(uint64_t status);  // runtime_x64.cc
uint64_t StackProbeTier2(SccTcb* t);  // stack_x64.cc: a fresh thread moved onto a charged tier-2 reservation
uint64_t DomPubTestSwitches();           // thread_x64.cc: this CPU's dispatch switches
// dom_alloc_x64.cc's test entry points.
void DomPubTestWord(const DomRecord* r, uint64_t p, uint64_t out[2]);
uint64_t DomPubTestAllowance();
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
// This thread's charge record := d (ACTING; nullptr: back to HOME), the allowance dropped.
void Wear(DomRecord* d) {
  OrdStore64(&Self()->acting, d != nullptr ? DomNameOf(d) : 0);
  DomAllocRepoint();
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
bool Keep(const DomRecord* r, uint64_t words) {
  const uint64_t n = Ld(&gRootN);
  if (n >= kRoots) return false;
  const uint64_t o = Obj(r, words);
  if (o == 0) return false;
  gRootObj[n] = o;
  gRootRec[n] = DomNameOf(r);
  OrdStore64(&gRootN, n + 1);
  return true;
}
// Garbage: bytes worth of 64-byte objects kept nowhere; false if the room ran out first.
bool Garbage(const DomRecord* r, uint64_t bytes) {
  for (uint64_t b = 0; b < bytes; b += kO64) {
    if (Obj(r, 7) == 0) return false;
  }
  return true;
}
// The record's first admission of the epoch, classified: 1 its claim reset the word, 2 kept it,
// 0 unclassified (an admission of this epoch came first, or a switch moved the allowance). The
// thread is the record's only admitter; the admission and the reads are masked.
uint32_t ClaimOf(const DomRecord* r, uint64_t* epoch) {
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
  if (o == 0 || !fresh || (static_cast<uint32_t>(after[0]) & 0x7FFFFFFFu) != want || Epoch() != e) return 0;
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

// inexact's diversion: in the generation whose start is gUnchargeStart, every charge to gUnchargeRec
// goes to no record.
uint64_t gUnchargeRec = 0, gUnchargeStart = 0;

// round_b, on CPU n - 1.
uint64_t gRoundBDone = 0, gRoundBJudged = 0, gRoundBEmpty = 0, gRoundBTries = 0;
DomRecord* gRoundBDom = nullptr;
[[noreturn]] KRAKEN_SCC_ABI void Pinned(uint64_t) {
  Wear(gRoundBDom);
  for (uint32_t i = 0; i < 8 && gRoundBJudged == 0; ++i) {
    ++gRoundBTries;
    if (Obj(gRoundBDom, 7) == 0) break;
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
}  // namespace

void DomPubTestRoots() {
  const uint64_t n = Ld(&gRootN);
  for (uint64_t i = 0; i < n; ++i) MarkObjectUnder(gRootObj[i], gRootRec[i]);
}

uint64_t DomPubTestUncharge(uint64_t rec) {
  return rec != 0 && rec == Ld(&gUnchargeRec) && MarkDomStart() == Ld(&gUnchargeStart) ? 0 : rec;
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

  // inexact: 32 live objects of O born after a flip in epoch e; the next generation is made INEXACT for the inexact domain.
  Wear(dInexact);
  const uint64_t start5 = MarkDomStart();
  bool inexact = WaitFlipPast(start5);
  const uint64_t start5b = MarkDomStart(), ep5 = Epoch();
  for (uint32_t i = 0; inexact && i < 32; ++i) inexact = Keep(dInexact, 128);
  OrdStore64(&gUnchargeStart, start5b + 1);
  OrdStore64(&gUnchargeRec, DomNameOf(dInexact));
  ReadOn(dInexact);
  uint32_t claim_e2 = 0, claim_e4 = 0;
  uint64_t exact_at_e2 = 0, slot_e3 = 0;
  for (uint64_t i = 0; inexact && i < 6; ++i) {
    uint64_t ce = 0;
    const uint32_t c = ClaimOf(dInexact, &ce);
    if (ce == ep5 + 2) {
      claim_e2 = c;
      exact_at_e2 = LastExact();
    }
    if (ce == ep5 + 3) slot_e3 = DomPubTestTraced(dInexact);
    if (ce == ep5 + 4) claim_e4 = c;
    inexact = Garbage(dInexact, (8 << 10) - kO64) && WaitEpoch(ce + 1);
  }
  ReadOff();
  OrdStore64(&gUnchargeRec, 0);
  Wear(nullptr);
  Info("inexact: claim at e+2, gDomExact there", claim_e2, exact_at_e2);
  Info("inexact: slot at e+3, claim at e+4", slot_e3, claim_e4);
  Info("inexact: reader min, samples", gReadMin, gReadSamples);
  Check("inexact: gDomExact holds, the e+2 claim keeps, the next slot holds 32 x O, the e+4 claim resets, no sample low",
        inexact && exact_at_e2 == ep5 + 1 && claim_e2 == 2 && slot_e3 == 32 * kO && claim_e4 == 1 && gReadSamples != 0 &&
            gReadMin >= 32 * kO);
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
  const bool refund_obj = Obj(dRefund, 7) != 0;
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

  DisplayString("dom pub test: done, failures ");
  DisplayUint64(gFailed);
  DisplayString("\n");
  SccRtExitProcess(0);
}
