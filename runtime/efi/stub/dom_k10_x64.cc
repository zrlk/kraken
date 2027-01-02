// Kraken EFI stub, x86-64: DOMAINS K10a, the handle routines as internal
// kernel calls (dom_k10_x64.h).

#include "dom_k10_x64.h"

#include <stddef.h>  // offsetof

#include "debug.h"
#include "stat_x64.h"    // the K10 counts, per CPU
#include "domain_x64.h"
#include "runtime_x64.h"  // SccTcb, gKabi, the routine numbers
#include "stack_x64.h"    // SccThreadStack, DomBuildChain
#include "thread_x64.h"   // ThreadStackOf
#include "windows_x64.h"  // kColourMask

// The K10 TCB word sits apart from K5's (DeferLink [0] at 464, the kill
// flags [1] at 472) and K9's group word ([2] at 480).
static_assert(offsetof(SccTcb, kernel_spare2) == 464, "kernel_spare2 at TCB 464");
static_assert(offsetof(SccTcb, kernel_spare2) + 8 * kDomK10SpawnTargetWord == 488,
              "the K10 spawn target word is kernel_spare2[3], TCB 488");
static_assert(kDomK10SpawnTargetWord > 2 && kDomK10SpawnTargetWord < 6,
              "not K5's [0]/[1], not K9's [2], inside kernel_spare2[6]");

namespace {
// The K10 counts, one block per CPU (stat_x64.h): every bump runs in a
// kernel routine (a K10 call, a spawn, a build enter or exit, a refill's
// brake) or at a thread's exit, on the CPU that runs it.
// Word indices into a CPU's block.
enum K10Word : uint32_t {
  kCalls = 0,  // + 0..8: new, newHere, kill, grow, give, spawn, isDead, isDeadName, mine
  kElse = 9, kRefused, kTargetSpawns, kTargetOk,
  kEnters, kExits, kMaxDepth, kUnbalanced,
  kElseEnter,                 // + 0..4: NO-BUILD, n != 0, not a handle, not ALIVE, full
  kElseExit = kElseEnter + 5,  // + 0..2: mismatch/depth 0 (reset), D not ALIVE at exit, p = 0
  kNoBuildSet = kElseExit + 3, kInherited, kInSpawns,
  // Refused refills inside a build, by whose budget refused them; kWaits stays 0 until builds
  // can wait (none does today).
  kBrakeAborts, kHomeBrakes, kWaits,
  kK10Words
};
struct alignas(64) K10Stat {
  uint64_t w[kK10Words];
};
K10Stat gK10Stat[kMaxCpus];
void Cnt(uint32_t k) { StatAdd(&gK10Stat[StatCpu()].w[k], 1); }
// One count summed over every CPU's block (kMaxDepth: the largest).
uint64_t Sum(uint32_t k) {
  uint64_t n = 0;
  for (uint32_t c = 0; c < kStatCpus; ++c) {
    uint64_t v = StatLoad(&gK10Stat[c].w[k]);
    n = k == kMaxDepth ? (v > n ? v : n) : n + v;
  }
  return n;
}
void Count(uint32_t k) { Cnt(kCalls + k); }
DomKRes Ok(uint64_t w) { return DomKRes{1, w}; }
DomKRes Else(DomResult r) {
  Cnt(kElse);
  if (r == kDomRefused) Cnt(kRefused);
  return DomKRes{0, r};
}
DomKRes Of(DomResult r) { return r == kDomOk ? Ok(0) : Else(r); }
uint8_t StateOf(const DomRecord* r) { return OrdLoad64(&r->hdr) & 0xFF; }

// Item 2: the one decoder for a handle argument (domain_x64.h rule 4).
DomRecord* Decode(uint64_t w) {
#if KRAKEN_DOM_NEG == 1
  // DOM_NEG=handle_no_bit3, the negative control: a name word passes as a
  // handle (t2's name-word refusal and t3 must FAIL).
  if ((w & kDomHandleBit) == 0) return DomRecordOfName(w);
#endif
  return DomRecordOfHandle(w);
}
// Item 3: auth = the record of h_auth when given (refused: nullptr, so
// `else`), else the caller's HOME; never ACTING.
DomRecord* Auth(const SccTcb* self, uint64_t h_auth) {
  return h_auth != 0 ? Decode(h_auth) : DomHomeOf(self);
}

// spawn's routines, called as a unit calls them (the slot functions).
constexpr unsigned kHeaderNShift = 8;
// A TCB object of no trace words and the scc TCB fields (allocF's header,
// as the K5 self-test's SpawnIn).
constexpr uint64_t kTcbHeader = 3 | (kSccTcbFieldBytes / 8 + 1) << kHeaderNShift;
using ReserveFn = KRAKEN_SCC_ABI uint64_t (*)();
using AllocTcbFn = KRAKEN_SCC_ABI uint64_t (*)(uint64_t, uint64_t);
using InitFn = KRAKEN_SCC_ABI uint64_t (*)(uint64_t);
using SpawnFn = KRAKEN_SCC_ABI int64_t (*)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
template <typename F>
F Routine(uint64_t n, bool direct = false) {  // direct: the routine itself (inside a slot entry)
  return reinterpret_cast<F>(const_cast<void*>(direct ? KabiRoutine(n) : gKabi.routine[n]));
}
}  // namespace

DomKRes DomKNew(SccTcb* self, uint64_t h, uint64_t strict, uint64_t budget) {
  (void)self;  // its bad mask colours the handle (DomHandleMint)
  Count(0);
  DomRecord* p = Decode(h);
  if (p == nullptr || strict > 1) return Else(kDomRefused);
  if (strict == 1 && budget == 0) return Else(kDomRefused);  // unsized is lax only
  DomRecord* c = nullptr;
  DomResult r = DomNew(p, strict == 1, budget, &c);  // placement: p's slab pages
  return r == kDomOk ? Ok(DomHandleMint(c, self->bad_mask)) : Else(r);
}

DomKRes DomKNewHere(SccTcb* self, uint64_t strict, uint64_t budget) {
  Count(1);
  DomRecord* p = DomActingOf(self);  // the bare form inside f is ACTING's
  if (p == nullptr || strict > 1) return Else(kDomRefused);
  if (strict == 1 && budget == 0) return Else(kDomRefused);
  DomRecord* c = nullptr;
  DomResult r = DomNew(p, strict == 1, budget, &c);
  return r == kDomOk ? Ok(DomHandleMint(c, self->bad_mask)) : Else(r);
}

DomKRes DomKKill(SccTcb* self, uint64_t h) {
  Count(2);
  DomRecord* d = Decode(h);
  if (d == nullptr) return Else(kDomRefused);
  return Of(DomKill(d, d, self));  // auth = D: its holder; parks self if inside
}

DomKRes DomKGrow(SccTcb* self, uint64_t h, uint64_t n, uint64_t h_auth) {
  Count(3);
  DomRecord* d = Decode(h);
  DomRecord* auth = Auth(self, h_auth);
  if (d == nullptr || auth == nullptr) return Else(kDomRefused);
  return Of(DomGrow(auth, d, n));  // auth must be parent(d) or an ancestor
}

DomKRes DomKGive(SccTcb* self, uint64_t h_m, uint64_t h_b, uint64_t h_auth) {
  Count(4);
  DomRecord* m = Decode(h_m);
  DomRecord* b = Decode(h_b);  // B by a handle the caller holds
  DomRecord* auth = Auth(self, h_auth);
  if (m == nullptr || b == nullptr || auth == nullptr) return Else(kDomRefused);
  return Of(DomGive(auth, m, b));
}

#if defined(KRAKEN_DOM_SELFTEST) && KRAKEN_DOM_SELFTEST
void (*gDomK10SpawnMidHook)(DomRecord* d) = nullptr;
#endif

DomKRes DomKSpawnAt(SccTcb* self, uint64_t h, uint64_t entry, uint64_t a0, uint64_t a1, uint64_t a2, bool direct) {
  Count(5);
  DomRecord* d = Decode(h);
  if (d == nullptr) return Else(kDomRefused);
  if (StateOf(d) != kDomAlive) return Else(kDomRDying);  // p3, before any TCB
  uint64_t* tw = &self->kernel_spare2[kDomK10SpawnTargetWord];
  if (OrdLoad64(tw) != 0) PANIC("K10: a spawn target is already set");
  OrdStore64(tw, DomNameOf(d));
  DomKRes res;
#if defined(KRAKEN_DOM_SELFTEST) && KRAKEN_DOM_SELFTEST
  if (gDomK10SpawnMidHook != nullptr) gDomK10SpawnMidHook(d);
#endif
  uint64_t tcb = Routine<AllocTcbFn>(kSccRtAllocTcb, direct)(kTcbHeader, 1);  // the guard tests D
  if (StateOf(d) != kDomAlive) {
    // D died since the test: `else` before a stack is taken and before the
    // spawn is counted (reserve comes after this test); the
    // TCB stays Allocated and never runs (TCB slots are not reused before
    // slot reuse exists).
    res = Else(kDomRDying);
  } else {
    Routine<ReserveFn>(kSccRtThreadReserve, direct)();
    uint64_t top = Routine<InitFn>(kSccRtThreadInit, direct)(tcb);
    // From here the thread is made even if D dies now: HOME = D makes it a
    // victim, reaped at its first dispatch (K5's lazy reap), so the ThreadId stands.
    // Inside slot 34's entry: scc_rt_spawn would read the child's words 4-6
    // from the unit's stack above its return address (its 7th-9th
    // arguments), which dom_spawn does not pass. The saved rsp points at the
    // stack's top for the call, so they read as 0, then is put back.
    uint64_t usp = self->gprs.rsp;
    if (direct) self->gprs.rsp = self->stack_top - 8;
    int64_t r = Routine<SpawnFn>(kSccRtSpawn, direct)(tcb, top, entry, a0, a1, a2);
    if (direct) self->gprs.rsp = usp;
    res = r > 0 ? Ok(tcb) : Else(kDomNoSpace);
  }
  OrdStore64(tw, 0);
  return res;
}

DomKRes DomKIsDead(SccTcb* self, uint64_t h) {
  (void)self;
  Count(6);
  DomRecord* d = Decode(h);
  if (d == nullptr) return Else(kDomRefused);
  return Ok(StateOf(d) == kDomDead ? 1 : 0);  // one acquire load: yes only after DEAD
}

DomKRes DomKIsDeadName(SccTcb* self, uint64_t name) {
  (void)self;
  Count(7);
  DomRecord* d = DomRecordOfName(name);
  if (d == nullptr) return Else(kDomRefused);
  return Ok(StateOf(d) == kDomDead ? 1 : 0);
}

DomKPair DomKMine(SccTcb* self, uint64_t p) {
  Count(8);
  return DomKPair{DomNameOf(DomActingOf(self)), p};
}

uint64_t DomK10SpawnTarget(const SccTcb* spawner) {
  return OrdLoad64(&spawner->kernel_spare2[kDomK10SpawnTargetWord]);
}

uint64_t DomNewThreadHome(const SccTcb* spawner) {
  uint64_t target = DomK10SpawnTarget(spawner);
  if (target != 0) return target;
  // The chain is the spawner's own: read by its thread (spawn runs on it).
  uint64_t top = DomBuildTop(const_cast<SccTcb*>(spawner));
  return top != 0 ? top : OrdLoad64(&spawner->home);
}

// ---- K10b-1: build enter/exit, the kernel-held chain, NO-BUILD ----------
// The build chain fits the slot's one page (K4 charges one slot; SlotPages,
// runtime_x64.cc): the TCB prefix, the TCB rounded to 64, SccThreadStack.
static_assert(kTcbPrefix + ((sizeof(SccTcb) + 63) & ~uint64_t{63}) + sizeof(SccThreadStack) <= 4096,
              "the TCB, SccThreadStack and the build chain fit one page");
namespace {
// The build counts are words of K10Stat (above).
DomBuildChain& ChainOf(SccTcb* t) { return ThreadStackOf(t)->build; }
// ACTING's one writer is its own thread; other CPUs (K7's root scan) read it
// with one MOV load (OrdLoad64); x86 keeps stores in order, so the chain stores before it are visible to them.
void SetActing(SccTcb* self, uint64_t name) {
  OrdStore64(&self->acting, name);  // K4's next refill reads it (its charge domain)
}
// The reset: every chain entry dropped, ACTING := 0 (HOME).
void Reset(SccTcb* self, DomBuildChain& ch) {
  OrdStore32(&ch.depth, 0);
  SetActing(self, 0);
}
}  // namespace

uint32_t DomBuildDepth(SccTcb* t) { return OrdLoad32(&ChainOf(t).depth); }
bool DomBuildNoBuild(SccTcb* t) { return (OrdLoad32(&ChainOf(t).flags) & kDomBuildNoBuild) != 0; }
uint64_t DomBuildTop(SccTcb* t) {
  DomBuildChain& ch = ChainOf(t);
  uint32_t d = OrdLoad32(&ch.depth);
  return d == 0 || d > kDomBuildMax ? 0 : ch.name[d - 1];
}

DomKRes DomKBuildEnter(SccTcb* self, uint64_t h, uint64_t n) {
  DomBuildChain& ch = ChainOf(self);
  // Every refusal first, before any side effect.
  if ((OrdLoad32(&ch.flags) & kDomBuildNoBuild) != 0) {
    Cnt(kElseEnter);
    return Else(kDomRefused);
  }
  if (n != 0) {  // reserve-at-entry is deferred: slot 35 reads n from day one
    Cnt(kElseEnter + 1);
    return Else(kDomRefused);
  }
  DomRecord* d = Decode(h);
  if (d == nullptr) {
    Cnt(kElseEnter + 2);
    return Else(kDomRefused);
  }
  if (StateOf(d) != kDomAlive) {  // t6a: nothing changes
    Cnt(kElseEnter + 3);
    return Else(kDomRDying);
  }
  uint32_t depth = ch.depth;
  if (depth >= kDomBuildMax) {  // no wrap: a run-chosen else
    Cnt(kElseEnter + 4);
    return Else(kDomNoSpace);
  }
  ch.name[depth] = DomNameOf(d);
  OrdStore32(&ch.depth, depth + 1);
  SetActing(self, DomNameOf(d));
  Cnt(kEnters);
  StatMax(&gK10Stat[StatCpu()].w[kMaxDepth], depth + 1);
  return Ok(0);
}

DomKPair DomKBuildExit(SccTcb* self, uint64_t h, uint64_t p) {
  DomBuildChain& ch = ChainOf(self);
  uint32_t depth = ch.depth;
  DomRecord* d = Decode(h);
#if KRAKEN_DOM_NEG == 6
  // DOM_NEG=build_trust_frame, the negative control: exit trusts its caller's
  // h as the domain to return to instead of popping the chain (t6h must FAIL).
  if (d != nullptr && depth > 0) {
    OrdStore32(&ch.depth, depth - 1);
    SetActing(self, DomNameOf(d));
    Cnt(kExits);
    return DomKPair{DomNameOf(d), p};
  }
#endif
  if (depth == 0 || depth > kDomBuildMax || d == nullptr || ch.name[depth - 1] != DomNameOf(d)) {
    Cnt(kElseExit);
    Reset(self, ch);
    return DomKPair{0, 0};
  }
  // A live invariant, not a debug check: ACTING's one writer is this thread (enter/exit/thread_init/reset).
#if KRAKEN_DOM_NEG != 4
  if (OrdLoad64(&self->acting) != ch.name[depth - 1])
    PANIC("K10b: the build chain's top is not ACTING");
#endif
  OrdStore32(&ch.depth, depth - 1);
#if KRAKEN_DOM_NEG == 4
  // DOM_NEG=build_no_restore: exit leaves ACTING at D (t6c must FAIL).
  (void)0;
#else
  SetActing(self, depth - 1 > 0 ? ch.name[depth - 2] : 0);
#endif
  Cnt(kExits);
#if KRAKEN_DOM_NEG == 5
  // DOM_NEG=build_no_retest: no state load at exit (t6f must FAIL).
  bool alive = true;
#else
  bool alive = StateOf(d) == kDomAlive;  // the ONE acquire load
#endif
  if (!alive) {
    Cnt(kElseExit + 1);
    return DomKPair{0, 0};
  }
  if (p == 0) {  // E8: f's own failure
    Cnt(kElseExit + 2);
    return DomKPair{0, 0};
  }
  return DomKPair{DomNameOf(d), p};
}

#if defined(KRAKEN_DOM_SELFTEST) && KRAKEN_DOM_SELFTEST
uint64_t DomK10BuildCounter(uint32_t which) {
  static const uint32_t w[6] = {kUnbalanced, kInSpawns, kInherited, kElseExit, kBrakeAborts, kHomeBrakes};
  return which < 6 ? Sum(w[which]) : 0;
}
#endif

void DomBuildBrake(SccTcb* self) {
  if (self == nullptr || DomBuildDepth(self) == 0) return;
  uint64_t a = OrdLoad64(&self->acting);
  if (a == 0) return;
  const DomRecord* d = reinterpret_cast<const DomRecord*>(a & kDomRecordAddrMask);
  bool alive = StateOf(d) == kDomAlive;
  Cnt(alive ? kBrakeAborts : kHomeBrakes);
}

DomKRes DomKNoBuild(SccTcb* self) {
  DomBuildChain& ch = ChainOf(self);
  if (OrdLoad32(&ch.depth) != 0) return Else(kDomRefused);
  OrdFetchOr32(&ch.flags, kDomBuildNoBuild);
  Cnt(kNoBuildSet);
  return Ok(0);
}

void DomBuildInherit(SccTcb* t, SccTcb* spawner) {
  if (DomBuildDepth(spawner) != 0 && DomK10SpawnTarget(spawner) == 0) Cnt(kInSpawns);
  if ((OrdLoad32(&ChainOf(spawner).flags) & kDomBuildNoBuild) == 0) return;
  OrdFetchOr32(&ChainOf(t).flags, kDomBuildNoBuild);
  Cnt(kInherited);
}

void DomBuildThreadExit(SccTcb* t) {
  DomBuildChain& ch = ChainOf(t);
  if (OrdLoad32(&ch.depth) == 0) return;
  // Thread exit inside f: the chain and ACTING reset; an allowance the CPU
  // holds for the build's record goes back at the next round's drop, or is
  // left counted there by the next refill (K4's Abandon).
  Cnt(kUnbalanced);
  OrdStore32(&ch.depth, 0);
  OrdStore64(&t->acting, 0);
}

void DomK10CountSpawn(bool ok) {
  Cnt(kTargetSpawns);
  if (ok) Cnt(kTargetOk);
}

void DomK10Report() {
  uint64_t any = 0;
  for (uint32_t k = 0; k < 9; ++k) any += Sum(kCalls + k);
  if (any == 0) return;
  static const char* const kNames[9] = {"new ", ", new-here ", ", kill ", ", grow ", ", give ",
                                        ", spawn ", ", isDead ", ", isDead-name ", ", mine "};
  DisplayString("domains: K10 calls: ");
  for (uint32_t k = 0; k < 9; ++k) {
    DisplayString(kNames[k]);
    DisplayUint64(Sum(kCalls + k));
  }
  DisplayString("; else ");
  DisplayUint64(Sum(kElse));
  DisplayString(" (refused words ");
  DisplayUint64(Sum(kRefused));
  DisplayString("); target spawns ");
  DisplayUint64(Sum(kTargetSpawns));
  DisplayString(" (HOME = target, ACTING 0: ");
  DisplayUint64(Sum(kTargetOk));
  DisplayString(")\n");
  if (Sum(kEnters) + Sum(kElseEnter) + Sum(kElseEnter + 1) + Sum(kElseEnter + 2) + Sum(kElseEnter + 3) +
          Sum(kElseEnter + 4) + Sum(kElseExit) + Sum(kNoBuildSet) + Sum(kBrakeAborts) + Sum(kHomeBrakes) ==
      0)
    return;
  DisplayString("domains: K10 builds: enters ");
  DisplayUint64(Sum(kEnters));
  DisplayString(", exits ");
  DisplayUint64(Sum(kExits));
  DisplayString(", max depth ");
  DisplayUint64(Sum(kMaxDepth));
  DisplayString("; enter else (no-build ");
  DisplayUint64(Sum(kElseEnter));
  DisplayString(", n ");
  DisplayUint64(Sum(kElseEnter + 1));
  DisplayString(", word ");
  DisplayUint64(Sum(kElseEnter + 2));
  DisplayString(", dying ");
  DisplayUint64(Sum(kElseEnter + 3));
  DisplayString(", full ");
  DisplayUint64(Sum(kElseEnter + 4));
  DisplayString("); exit else (reset ");
  DisplayUint64(Sum(kElseExit));
  DisplayString(", dead ");
  DisplayUint64(Sum(kElseExit + 1));
  DisplayString(", p0 ");
  DisplayUint64(Sum(kElseExit + 2));
  DisplayString("); unbalanced builds ");
  DisplayUint64(Sum(kUnbalanced));
  DisplayString("; no-build set ");
  DisplayUint64(Sum(kNoBuildSet));
  DisplayString(", inherited ");
  DisplayUint64(Sum(kInherited));
  DisplayString("; in-build spawns ");
  DisplayUint64(Sum(kInSpawns));
  DisplayString("; build brakes ");
  DisplayUint64(Sum(kBrakeAborts));
  DisplayString(" (HOME's ");
  DisplayUint64(Sum(kHomeBrakes));
  DisplayString("), build waits ");
  DisplayUint64(Sum(kWaits));
  DisplayString("\n");
}

DomKRes DomKSpawn(SccTcb* self, uint64_t h, uint64_t entry, uint64_t a0, uint64_t a1, uint64_t a2) {
  return DomKSpawnAt(self, h, entry, a0, a1, a2, false);
}

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
/* The domain kabi slots 24-38 (runtime_x64.h, added in one change with
   scc's side): scc's raw ABI on top of the K10
   routines. Each runs inside its slot entry (below; KRAKEN_KABI_ENTRY_CALL:
   the guard, the unit's registers into the TCB, the kernel stack), so the
   caller is the running thread (%fs:0) and UnitReturnAddress is the unit's
   call. Conventions (scc emits them; K10's DomKRes has ok = 1 for the value,
   so the status slots invert it):
   - new / new_here: {1, handle} or {0, the DomResult reason} (tag 0 = else);
   - grow, give, build_enter, spawn: rax 0 = ok/started, 1 = else;
   - kill: rax is ignored by scc (0 ok, 1 else);
   - isdead / isdeadp: rax 1 = DEAD, 0 = not (ALIVE or DYING). A word
     that names no record is a broken contract (scc's types make handles and
     dptrs only from the kernel's results): the unit faults at the slot,
     never a guess of 0 or 1. isdeadp's null dptr (name 0, an else result)
     names no domain: 1;
   - mine, build_exit: the pair {name, p} ({0, 0} = else for build_exit);
   - grow and give take no h_auth word: auth is the caller's HOME (h_auth 0).
   Slots 24, 25, 37 (refill_try) and 38 (heal_barrier, S5b-2) are not
   provided: their routines end the unit with a fault frame naming the slot
   instead, never a return. */
namespace {
SccTcb* SlotSelf() {
  SccTcb* t;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(t));  // SccTcb::self
  return t;
}
uint64_t Status(const DomKRes& r) { return r.ok == 1 ? 0 : 1; }
SccRtPair PairOf(const DomKRes& r) { return SccRtPair{r.ok, r.word}; }
[[noreturn]] void NotProvided(uint64_t slot, const char* why) { UnitFault(slot, UnitReturnAddress(), why); }
}  // namespace

extern "C" {
KRAKEN_SCC_ABI void SccRtCounter() { NotProvided(kSccRtCounter, "slot 24 (counter) is not provided by this kernel"); }
KRAKEN_SCC_ABI void SccRtDevmemMapRead() {
  NotProvided(kSccRtDevmemMapRead, "slot 25 (devmem_map_read) is not provided by this kernel");
}
KRAKEN_SCC_ABI SccRtPair SccRtDomNew(uint64_t h, uint64_t strict, uint64_t bytes) {
  return PairOf(DomKNew(SlotSelf(), h, strict, bytes));
}
KRAKEN_SCC_ABI SccRtPair SccRtDomNewHere(uint64_t strict, uint64_t bytes) {
  return PairOf(DomKNewHere(SlotSelf(), strict, bytes));
}
KRAKEN_SCC_ABI uint64_t SccRtDomKill(uint64_t h) { return Status(DomKKill(SlotSelf(), h)); }
KRAKEN_SCC_ABI uint64_t SccRtDomGrow(uint64_t h, uint64_t n) { return Status(DomKGrow(SlotSelf(), h, n, 0)); }
KRAKEN_SCC_ABI uint64_t SccRtDomGive(uint64_t h_m, uint64_t h_b) {
  return Status(DomKGive(SlotSelf(), h_m, h_b, 0));
}
KRAKEN_SCC_ABI uint64_t SccRtDomIsdead(uint64_t h) {
  DomKRes r = DomKIsDead(SlotSelf(), h);
  if (r.ok != 1) NotProvided(kSccRtDomIsdead, "isdead: the word is not a domain handle");
  return r.word;
}
KRAKEN_SCC_ABI uint64_t SccRtDomIsdeadp(uint64_t name, uint64_t target) { KRAKEN_NE_STEP_GATE(name, target)
  (void)target;
  if (name == 0) return 1;  // a null dptr names no domain
  DomKRes r = DomKIsDeadName(SlotSelf(), name);
  if (r.ok != 1) NotProvided(kSccRtDomIsdeadp, "isdeadp: the name word is not a domain's");
  return r.word;
}
KRAKEN_SCC_ABI SccRtPair SccRtDomMine(uint64_t p) {
  DomKPair r = DomKMine(SlotSelf(), p);
  return SccRtPair{r.name, r.target};
}
KRAKEN_SCC_ABI uint64_t SccRtDomSpawn(uint64_t h, uint64_t entry, uint64_t w0, uint64_t w1, uint64_t w2) {
  // Inside the slot entry: the thread routines are called directly (their
  // slot entries would save over this entry's TCB words and stack).
  return Status(DomKSpawnAt(SlotSelf(), h, entry, w0, w1, w2, true));
}
KRAKEN_SCC_ABI uint64_t SccRtDomBuildEnter(uint64_t h, uint64_t n) {
  return Status(DomKBuildEnter(SlotSelf(), h, n));
}
KRAKEN_SCC_ABI SccRtPair SccRtDomBuildExit(uint64_t h, uint64_t p) {
  DomKPair r = DomKBuildExit(SlotSelf(), h, p); KRAKEN_YIELD_HOLD_MARK(r.name)
  return SccRtPair{r.name, r.target};
}
KRAKEN_SCC_ABI void SccRtDomRefillTry() {
  NotProvided(kSccRtDomRefillTry, "slot 37 (dom_refill_try) is not provided by this kernel");
}
KRAKEN_SCC_ABI void SccRtDomHealBarrier() {
  NotProvided(kSccRtDomHealBarrier, "slot 38 (dom_heal_barrier) is not provided by this kernel");
}
}  // extern "C"

static_assert(kSccKabiSlotCountDom == 39 && kSccRtDomHealBarrier == 38, "the domain slots end at 38");
static_assert(16 + 8 * kSccKabiSlotCountDom <= kSccUnitKabiAlign, "a 39-slot table fits its page");

// The slot entries 24-38: every one guarded (none is handler-safe).
#define KRAKEN_DOM_KABI_ENTRY(n) KRAKEN_KABI_ENTRY_CALL("SccKabiEntry" #n, n, "*gSccKabiTarget+8*" #n "(%rip)")
__asm__(".text\n" KRAKEN_DOM_KABI_ENTRY(24) KRAKEN_DOM_KABI_ENTRY(25) KRAKEN_DOM_KABI_ENTRY(26)
            KRAKEN_DOM_KABI_ENTRY(27) KRAKEN_DOM_KABI_ENTRY(28) KRAKEN_DOM_KABI_ENTRY(29)
                KRAKEN_DOM_KABI_ENTRY(30) KRAKEN_DOM_KABI_ENTRY(31) KRAKEN_DOM_KABI_ENTRY(32)
                    KRAKEN_DOM_KABI_ENTRY(33) KRAKEN_DOM_KABI_ENTRY(34) KRAKEN_DOM_KABI_ENTRY(35)
                        KRAKEN_DOM_KABI_ENTRY(36) KRAKEN_DOM_KABI_ENTRY(37) KRAKEN_DOM_KABI_ENTRY(38));
#undef KRAKEN_DOM_KABI_ENTRY

#if defined(KRAKEN_ALARM_SLOTS) && KRAKEN_ALARM_SLOTS
/* TIMER K1/K3 in DOMAINS images with the alarm slots (who may arm): the
   timer domain's name word, 0 until alarm_register sets it, once. The set
   is one LOCK CMPXCHG from 0 (Cas64), so of two racing calls one wins; a
   reader (DomTimerFlagsOk, on any CPU) loads it with one MOV (OrdLoad64).
   No other word is published with it: a reader that still sees 0 refuses
   the flags, the safe side, and one that sees the name compares it only. */
uint64_t gTimerDomain = 0;

extern "C" KRAKEN_SCC_ABI int64_t SccRtAlarmRegister(uint64_t h) {
  SccTcb* self = SlotSelf();
  DomRecord* t = Decode(h);
  if (t == nullptr || t == DomRoot() || DomHomeOf(self) != DomRoot()) return -1;
  return Cas64(&gTimerDomain, 0, DomNameOf(t)) == 0 ? 0 : -1;
}

bool DomTimerFlagsOk(const SccTcb* self, const SccTcb* t) {
  uint64_t td = OrdLoad64(&gTimerDomain);
  uint64_t home = OrdLoad64(&self->home);
#if KRAKEN_ALARM_NEG == 5
  (void)td;  // ALARM_NEG=any_domain: the timer-domain test dropped (k7 must FAIL)
#else
  if (td == 0 || home != td) return false;
#endif
  // t's slot was charged to self's HOME (DomSlotTaken: the record's name |
  // the parity), so t is a thread self's domain made.
  return (OrdLoad64(&t->kernel_spare2[kDomSlotWord]) & kDomRecordAddrMask) == (home & kDomRecordAddrMask);
}
#endif  // KRAKEN_ALARM_SLOTS
#endif  // KRAKEN_DOMAINS

#if defined(KRAKEN_DOMAINS_OPASS) && KRAKEN_DOMAINS_OPASS
/* The pass slots 39-48 (runtime_x64.h) are devmem_x64.cc's routines. */

static_assert(kSccKabiSlotCountPreTimer == 49 && kSccRtTakeBackV == 48 && kSccRtDomPassN == kSccKabiSlotCountDom,
              "the pass slots are 39-48");
static_assert(16 + 8 * kSccKabiSlotCount <= kSccUnitKabiAlign, "a 55-slot table fits its page");

// The slot entries 39-48: every one guarded (none is handler-safe); 48's is
// its full entry, which its leaf (devmem_x64.cc, SccKabiLeaf48) goes on to.
#define KRAKEN_DOM_KABI_ENTRY(n) KRAKEN_KABI_ENTRY_CALL("SccKabiEntry" #n, n, "*gSccKabiTarget+8*" #n "(%rip)")
__asm__(".text\n" KRAKEN_DOM_KABI_ENTRY(39) KRAKEN_DOM_KABI_ENTRY(40) KRAKEN_DOM_KABI_ENTRY(41)
            KRAKEN_DOM_KABI_ENTRY(42) KRAKEN_DOM_KABI_ENTRY(43) KRAKEN_DOM_KABI_ENTRY(44)
                KRAKEN_DOM_KABI_ENTRY(45) KRAKEN_DOM_KABI_ENTRY(46) KRAKEN_DOM_KABI_ENTRY(47)
                    KRAKEN_KABI_ENTRY_CALL("SccKabiFull48", 48, "*gSccKabiTarget+8*48(%rip)"));
#undef KRAKEN_DOM_KABI_ENTRY
#endif  // KRAKEN_DOMAINS_OPASS
