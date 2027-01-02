/*
 * Kraken EFI stub, x86-64: DOMAINS K7b's thread walk (dom_k7b_x64.h). Built only with K7B
 * (build.sh: DOMAINS=1 DOM_SELFTEST=3, never with DOM_RECLAIM).
 */
#include "dom_k7b_x64.h"

#include "debug.h"
#include "dom_alloc_x64.h"  // kDomStackWord
#include "runtime_x64.h"    // SccTcb, ThreadState
#include "stack_x64.h"      // ThreadStackOf, DomBuildChain
#include "stub.h"           // memset
#include "windows_x64.h"    // kSlotStride, kTcbPrefix
#include "x64.h"

#if !defined(KRAKEN_K7B) || !KRAKEN_K7B
#error "dom_k7b_x64.cc is built only with K7B (build.sh)"
#endif
// The walk reads the slot window's mark in C++, which the isl gate (I4) admits only in test
// code: K7B is a self-test build (build.sh: DOMAINS=1 DOM_SELFTEST=3). REVISIT: a production TCB
// walk needs an I4 rule change, or an asm mark reader like IsSlotTcb, through the gates owner.
#if !defined(KRAKEN_DOM_SELFTEST) || !KRAKEN_DOM_SELFTEST
#error "dom_k7b_x64.cc reads the slot window's mark: a DOM_SELFTEST build only"
#endif

extern "C" uint64_t gSlotWindowBounds[2];  // runtime_x64.cc: [0] the base, [1] the mark

#if defined(KRAKEN_DOM_SELFTEST) && KRAKEN_DOM_SELFTEST
void (*gDomK7bInCycleHook)() = nullptr;
void (*gDomK7bPreHandOffHook)() = nullptr;
#endif

namespace {
// No heap: every root of a K7B cycle is a name, so nothing is marked (one bitmap word for
// DomGcBegin's clear).
uint64_t gK7bBases[1], gK7bMarks[1];
DomGcHeap gK7bHeap = {0, 0, gK7bBases, gK7bMarks, nullptr};
#if KRAKEN_K7B == 11  // K7B=cap1: one victim remembered, so the others overflow (test-only)
constexpr uint64_t kCap = 1;
#else
constexpr uint64_t kCap = kDomK7bVictimCap;
#endif
SccTcb* gVictim[kDomK7bVictimCap];
SccTcb* gNeverRun[kDomK7bVictimCap];
uint64_t gNVictim = 0, gNNeverRun = 0, gWalkErrors = 0;

uint64_t State(const SccTcb* t) { return OrdLoad64(reinterpret_cast<const uint64_t*>(&t->state)); }

void Root(DomGcRootKind k, uint64_t name) {
  if (name == 0) return;
  DomGcRoot r = {};
  r.kind = k;
  r.word = name;
  DomGcAddRoot(r);
}

// A thread's names: HOME, ACTING (0: acting as HOME), the open builds' domains. Each word is one
// load (one MOV: the 7e accessor; reads are not reordered with other reads,
// Intel SDM Vol. 3A (253668-090US) §11.2.2). kDomGcLent in the first phase: the record lives,
// nothing is traced or charged; kDomGcVictim in the second.
void Names(SccTcb* t, DomGcRootKind k, uint64_t* n) {
  Root(k, OrdLoad64(&t->home));
  ++*n;
  const uint64_t a = OrdLoad64(&t->acting);
  if (a != 0) {
    Root(k, a);
    ++*n;
  }
  const DomBuildChain& b = ThreadStackOf(t)->build;
  uint32_t d = *reinterpret_cast<const volatile uint32_t*>(&b.depth);
  if (d > kDomBuildMax) d = kDomBuildMax;
  for (uint32_t i = 0; i < d; ++i) {
    Root(k, OrdLoad64(&b.name[i]));
    ++*n;
  }
}

void ChargeRoot(uint64_t name) { Root(kDomGcStackCharge, name); }

bool Listed(const DomRecord* r, const DomK7bResult* o) {
  for (uint64_t i = 0; i < o->n; ++i)
    if (o->list[i] == r) return true;
  return false;
}
}  // namespace

bool DomGcThreadsCycle(DomK7bResult* o) {
  memset(o, 0, sizeof(*o));
  if (!DomGcTryBegin(&gK7bHeap, false)) return false;  // no release: names only
  gNVictim = gNNeverRun = gWalkErrors = 0;
  // The first phase. The mark once: every slot below it is mapped, and one whose state reads
  // nonzero is a TCB whose words were written before its state (SlotPublish). A slot handed out after
  // this load is a spawn after the walk: its HOME is its spawner's ACTING (the spawn guard
  // refuses a dying one), reached through the spawner or made this cycle.
  const uint64_t base = gSlotWindowBounds[0];
  uint64_t hi = 0;
#if defined(KRAKEN_DOM_SELFTEST) && KRAKEN_DOM_SELFTEST  // the mark: test code only (I4, above)
  hi = OrdLoad64(&gSlotWindowBounds[1]);
#endif
#if KRAKEN_K7B == 7  // K7B=short_walk: the last slot below the mark is left out
  if (hi > base) hi -= kSlotStride;
#endif
  for (uint64_t s = base; s < hi; s += kSlotStride) {
    ++o->walked;
    SccTcb* t = reinterpret_cast<SccTcb*>(s + kTcbPrefix);
    const uint64_t st = State(t);  // the state first, every other word of t after it
    if (st < kThreadAllocated || st > kThreadBlocked) continue;  // exited or killed: no name
    if (OrdLoad64(&t->home) == 0) continue;                      // no HOME yet: names nothing
    if (!DomDoomed(t)) {
      Names(t, kDomGcLent, &o->live_roots);
      continue;
    }
    // A list full: an error, and the thread's names are still taken in the second phase (the
    // overflow pass below); an overflowed victim is not handed off.
    if (st == kThreadAllocated) {  // never run: the spawn guard re-tests at thread_init
      if (gNNeverRun == kCap) {
        ++gWalkErrors;
        continue;
      }
      gNeverRun[gNNeverRun++] = t;
      continue;
    }
    if (gNVictim == kCap) {
      ++gWalkErrors;
      continue;
    }
    gVictim[gNVictim++] = t;
  }
  o->victims = gNVictim;
  o->never_run = gNNeverRun;
#if defined(KRAKEN_DOM_SELFTEST) && KRAKEN_DOM_SELFTEST
  if (gDomK7bInCycleHook != nullptr) gDomK7bInCycleHook();
#endif
  uint64_t vn = 0;
#if KRAKEN_K7B == 5  // K7B=phase1_victims: the victims' roots before the second phase (refused)
  for (uint64_t i = 0; i < gNVictim; ++i) Names(gVictim[i], kDomGcVictim, &vn);
#endif
  DomGcPhase2();
  // The second phase: record-only roots only.
#if KRAKEN_K7B != 5
  for (uint64_t i = 0; i < gNVictim; ++i) Names(gVictim[i], kDomGcVictim, &vn);
#endif
  for (uint64_t i = 0; i < gNNeverRun; ++i) Names(gNeverRun[i], kDomGcVictim, &vn);
  // The overflow pass: with a list full, every victim's names again (a record reached twice is
  // reached once: NameEdge stops at a reached record), so none of them goes without its root.
  if (gWalkErrors != 0) {
    for (uint64_t s = base; s < hi; s += kSlotStride) {
      SccTcb* t = reinterpret_cast<SccTcb*>(s + kTcbPrefix);
      const uint64_t st = State(t);
      if (st < kThreadAllocated || st > kThreadBlocked || OrdLoad64(&t->home) == 0 || !DomDoomed(t)) continue;
      Names(t, kDomGcVictim, &vn);
    }
  }
  // Every TCB's tier-2 stack-charge word, whatever the thread's state (a reaped thread keeps its
  // word until its release moves the charge to the reservation's word, which comes before the clear:
  // DomT2Moved; the free reservations' words are DomK7bChargeWords'), read after the state.
#if KRAKEN_K7B != 3  // K7B=skip_t2: no TCB word taken
  for (uint64_t s = base; s < hi; s += kSlotStride) {
    SccTcb* t = reinterpret_cast<SccTcb*>(s + kTcbPrefix);
#if KRAKEN_K7B == 4  // K7B=skip_killed: a reaped thread's word left out
    if (State(t) == kThreadKilled) continue;
#else
    (void)State(t);
#endif
    const uint64_t w = OrdLoad64(&t->kernel_spare2[kDomStackWord]);
    if (w == 0) continue;
    ++o->charge_words;
    Root(kDomGcStackCharge, w & kDomRecordAddrMask);
  }
#endif
  DomK7bChargeWords(&ChargeRoot);  // tier-1 pool ranges, CPU charge records
  DomGcDrain();
  o->n = DomGcVictimOnly(o->list, kDomGcVictimOnlyCap);
  const DomGcStats gs = DomGcEnd();  // the cycle-end count; the owner word cleared
  o->charge_roots = gs.charge_roots;
  o->errors = gs.errors + gWalkErrors;
  o->overflow = gWalkErrors;
#if defined(KRAKEN_DOM_SELFTEST) && KRAKEN_DOM_SELFTEST
  if (gDomK7bPreHandOffHook != nullptr) gDomK7bPreHandOffHook();
#endif
  // The hand-off: after the cycle's end, no lock held (an unpark may send an IPI).
#if KRAKEN_K7B != 6  // K7B=no_handoff: none
  for (uint64_t i = 0; i < gNVictim; ++i) {
    SccTcb* t = gVictim[i];
#if KRAKEN_K7B != 9  // K7B=handoff_killed: a reaped or exited victim handed off too
    const uint64_t st = State(t);
    if (st < kThreadInit || st > kThreadBlocked) {  // reaped since the walk: nothing to hand
      ++o->skipped;
      continue;
    }
#endif
    if (!Listed(DomHomeOf(t), o) && !Listed(DomActingOf(t), o)) continue;
    DomHandOffVictim(t);
    ++o->handoffs;
  }
#endif
#if KRAKEN_K7B == 8  // K7B=handoff_live: the calling (live) thread handed off too: its PANIC
  SccTcb* self;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(self));
  DomHandOffVictim(self);
#endif
  return true;
}
