/*
 * Kraken EFI stub, x86-64: memory domains, step K4: the allocation
 * counters and the brake (dom_alloc_x64.h).
 * Built only with KRAKEN_DOMAINS=1.
 */
#include "dom_alloc_x64.h"

#include <stddef.h>  // clang's own header: offsetof

#include "debug.h"
#include "dom_k10_x64.h"  // DomNewThreadHome
#include "domain_x64.h"
#include "dom_ord_x64.h"  // DomAdmitAdd, DomXadd64, DomStore64, DomXchg64
#include "gc_driver_x64.h"  // GcRaise: the domain wait's first refusal
#include "heap_x64.h"     // kRunThreshold
#include "ord_x64.h"      // IrqSaveCli, IrqRestore
#include "runtime_x64.h"  // SccTcb, UnitAbort
#include "stack_x64.h"    // kSccStackBytes, kSccStackCapBytes, StackTableCover
#include "stat_x64.h"     // StatSum: the thread charges' report counts
#include "thread_x64.h"
#include "windows_x64.h"  // kSlotStride (the walk below)
#include "x64.h"  // Cpu, readgsqword
#include "x64_mmu.h"  // AllocateUpperVirtualAddress: the charge words' table

extern volatile uint64_t gAwakeCpus;  // stub_x64.cc: the CPUs up, the BSP included

// The kernel's TCB words (dom_alloc_x64.h): K5, K9, K10, K4.
static_assert(offsetof(SccTcb, kernel_spare2) + 8 * kDomDeferWord == 464, "K5 deferred-free link at TCB 464");
static_assert(offsetof(SccTcb, kernel_spare2) + 8 * kDomFlagsWord == 472, "the kernel flags word (K5 in-kill) at TCB 472");
static_assert(offsetof(SccTcb, kernel_spare2) + 8 * kDomGroupWord == 480, "K9 group word at TCB 480");
static_assert(offsetof(SccTcb, kernel_spare2) + 8 * kDomSpawnTargetWord == 488, "K10 spawn target at TCB 488");
static_assert(offsetof(SccTcb, kernel_spare2) + 8 * kDomStackWord == 496, "K4 tier-2 stack record at TCB 496");
static_assert(offsetof(SccTcb, kernel_spare2) + 8 * kDomSlotWord == 504, "K4 slot record at TCB 504");
static_assert(sizeof(SccTcb) == 512, "the K4 words are the TCB's last");

#if KRAKEN_DOM_SELFTEST == 4
uint64_t gDomTestNc = 0;
uint64_t gDomViolations = 0;
void (*gDomBrakeHook)(uint32_t why) = nullptr;
const DomRecord* gDomTestWatch[3];  // the storm's domains: the allowances abandoned to each (Abandon)
uint64_t gDomTestAbandoned[3];
extern AllocBlock gAllocBlocks[kMaxCpus];  // stub_x64.cc: DomTestHeldFor reads each CPU's cursor
#endif
#if defined(KRAKEN_K7BR_PROBE) && KRAKEN_K7BR_PROBE
/* K7BR_PROBE=1 (build.sh; test-only, DOMAINS=1 DOM_SELFTEST=4): the probe of K7b-R's order (refund FIRST,
   then clear the charge word). DomSegRefund and DomResRefund (a tier-2 reservation word, at its trim) arm it with their word (by CPU, with the
   arming thread); DomRecordRefund, before Refund's XADD, reads that word: it must still name the record
   being refunded. A refund made with the word already cleared (the old order) counts as bad. The hook is
   in the refund, not between the two statements, so it holds whatever order they are written in. */
struct K7brArm { const SccTcb* t; const uint64_t* w; uint64_t kind; };
K7brArm gK7brArm[kMaxCpus];
uint64_t gK7brOk[2], gK7brBad[2], gK7brZero[2];  // [0] a pool range's (seg), [1] a tier-2 reservation's
#endif

namespace {
constexpr unsigned kRetries = 4;               // store-fence-retest rounds lost to a racing admission

/* A CPU's allocation words, three 64-byte lines per CPU, indexed by LAPIC id
   (the xAPIC limit, as K5's running[]); touched by this CPU only, with
   interrupts masked (the refill, a round's drop) or inside a routine (never
   preempted). The allowance is [bump, soft_end): charged ahead to
   rec's alloc[parity] and not yet bumped. */
struct alignas(64) DomCpu {
  DomRecord* rec;     // the record the allowance is charged to (Refill; a round's drop clears it); nullptr: none
  uint64_t soft_end;  // the allowance's end (soft end = bump: empty)
  uint64_t parity;    // the parity the allowance was charged to
  uint64_t refills, refunds, brakes, large;
  uint64_t t2_pending;  // DomT2Grow's charge, until the commit is done
  uint64_t retries_out;  // admissions that lost every retry to racing admissions (not brakes)
  uint32_t aep, pad;     // the alloc_ep half the allowance was charged under (Ready); pad zero
  // The thread charges' report counts (DomRecordCharge, ChargeTo, DomRecordRefund): bumped
  // with Xadd64 on this CPU's record, never with StatAdd, since a preempted thread may finish
  // the add on another CPU; summed by DomAllocReport (stat_x64.h's readers, kStatCpus).
  uint64_t t_charges, t_bytes, t_refunds, t_brakes;
  uint64_t spare[1], lim_heap;  // spare[0]: DomTestRoom (DOM_SELFTEST=4); lim_heap: the heap side's lim (AllocLimSet)
  uint64_t abandoned, abandons;  // the bytes and the allowances a refill left charged to another record (Abandon)
};
static_assert(sizeof(DomCpu) == 192, "three lines per CPU");
DomCpu gDomCpu[kMaxCpus];  // by dense index (Cpu::index)
#if defined(KRAKEN_DOM_ALLOC_AUDIT) && KRAKEN_DOM_ALLOC_AUDIT
/* DOM_ALLOC_AUDIT=1 (a test build): a CPU's cursor found past its admitted end at a refill or a
   drop, which only a bump outside the allowance makes (an object charged to no word). The admitted
   end is soft_end plus the bytes a refill admitted as a run: under the marker's clamp Refill reads
   the clamped lim and admits exactly the object as a run (soft_end stays at the slab), while Place,
   which reads the held allowance, puts it in the block. And lim <= soft_end at each audit point (AllocLimSet,
   LimSoft), else a PANIC: the routine's room test (cur, lim) then never passes the allowance.
   And the allowance bytes are conserved, per CPU, at each round's drop (DomAllocH1Refund), else a PANIC:
   admitted + unrecorded - refunded - dropped - abandoned - bumped - left == 0. admitted: the bytes a refill
   added to a record's word; refunded: given back (a drop, or the leftover a refill folds into its add);
   dropped: a give-back that the half's move kept counted (Unadmit); abandoned: DomCpu's (Abandon); bumped:
   the cursor's moves, summed at each audit point (a run's bytes when the cursor did not move by more:
   under the marker's clamp the run's object may be placed in the block instead); unrecorded: the bytes
   a refill with no record let the cursor pass uncharged; left: the allowance still held. */
struct alignas(64) DomAudit {
  uint64_t admitted, refunded, dropped, bumped, unrecorded;
  uint64_t mark;    // the cursor at the last audit point
  uint64_t run;     // a run's bytes admitted at the last refill, not yet counted bumped
  uint64_t checks;  // the identity's checks (DomAllocReport)
};
uint64_t gDomOverbump[kMaxCpus];
uint64_t gDomRunCredit[kMaxCpus];
DomAudit gDomAudit[kMaxCpus];
DomAudit& AuditOf(const DomCpu& d) { return gDomAudit[&d - gDomCpu]; }
void Audit(const DomCpu& d, uint64_t slab) {
  const uint64_t i = static_cast<uint64_t>(&d - gDomCpu);
  if (d.soft_end != 0 && slab > d.soft_end + gDomRunCredit[i]) Xadd64(&gDomOverbump[i], 1);
  DomAudit& a = gDomAudit[i];
  const uint64_t moved = slab - a.mark;
  a.bumped += moved > a.run ? moved : a.run;  // nothing else moves the cursor after a run's refill
  a.run = 0;
  a.mark = slab;
  const AllocBlock* b = reinterpret_cast<const AllocBlock*>(readgsqword(offsetof(Cpu, alloc_block)));
  if (OrdLoad64(&b->lim) > d.soft_end) PANIC("dom alloc audit: lim above soft_end");
}
#define KRAKEN_DOM_AUDIT(d, slab) Audit(d, slab);
#define KRAKEN_DOM_AUDIT_CREDIT(d, bytes) \
  {                                        \
    const uint64_t c_ = (bytes);           \
    gDomRunCredit[&(d) - gDomCpu] = c_;    \
    AuditOf(d).run = c_;                   \
  }
#else
#define KRAKEN_DOM_AUDIT(d, slab)
#define KRAKEN_DOM_AUDIT_CREDIT(d, bytes)
#endif
// The audit's counts at an admission, a refill with no record, a new block and a round's drop
// (DOM_ALLOC_AUDIT=1; no code otherwise).
void AuditAdmit(const DomCpu& d, uint64_t out, uint64_t a) {
#if defined(KRAKEN_DOM_ALLOC_AUDIT) && KRAKEN_DOM_ALLOC_AUDIT
  AuditOf(d).refunded += out;
  AuditOf(d).admitted += a;
#else
  (void)d, (void)out, (void)a;
#endif
}
void AuditUnrecorded(const DomCpu& d, uint64_t bytes) {
#if defined(KRAKEN_DOM_ALLOC_AUDIT) && KRAKEN_DOM_ALLOC_AUDIT && \
    !(defined(KRAKEN_DOM_AUDIT_NEG) && KRAKEN_DOM_AUDIT_NEG == 2)  // DOM_AUDIT_NEG=unrecorded_uncounted
  AuditOf(d).unrecorded += bytes;
#else
  (void)d, (void)bytes;
#endif
}
void AuditMark(const DomCpu& d, uint64_t cur) {
#if defined(KRAKEN_DOM_ALLOC_AUDIT) && KRAKEN_DOM_ALLOC_AUDIT
  AuditOf(d).mark = cur;
#else
  (void)d, (void)cur;
#endif
}
void AuditConserved(const DomCpu& d, uint64_t cur) {
#if defined(KRAKEN_DOM_ALLOC_AUDIT) && KRAKEN_DOM_ALLOC_AUDIT
  DomAudit& a = AuditOf(d);
  const uint64_t left = d.soft_end > cur ? d.soft_end - cur : 0;
  if (a.admitted + a.unrecorded - a.refunded - a.dropped - d.abandoned - a.bumped - left != 0) {
    PANIC("dom alloc audit: allowance bytes not conserved");
  }
  ++a.checks;
#else
  (void)d, (void)cur;
#endif
}
// Field f summed over the CPUs' records, as stat_x64.h's StatSum (STAT_NEG=1: CPU 0's only).
uint64_t DomCpuSum(uint64_t DomCpu::*f) { return StatSum(gDomCpu, f); }

DomCpu& Here() { return gDomCpu[ThisCpuIndex()]; }
SccTcb* Self() {
  SccTcb* t;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(t));  // SccTcb::self
  return t;
}
uint64_t Ld(const uint64_t* p) { return OrdLoad64(p); }
DomRecord* Rec(uint64_t word) { return reinterpret_cast<DomRecord*>(word & kDomRecordAddrMask); }
bool Alive(const DomRecord* r) { return (Ld(&r->hdr) & 0xFF) == kDomAlive; }
bool Lax(const DomRecord* r) { return (Ld(&r->hdr) & kDomStrictBit) == 0; }

/* t's ACTING, else HOME (raw name words: no record-space lookup on the
   refill path; both are set from records). */
DomRecord* ChargeRecOf(const SccTcb* t) {
  if (t == nullptr) return nullptr;
  uint64_t a = Ld(&t->acting);
  if (a == 0) a = Ld(&t->home);
  return a != 0 ? Rec(a) : nullptr;
}
/* The ONE charge domain of a new thread's slot and first stack: the new
   thread's HOME. At a spawn that is the spawner's HOME (K3: the new thread
   inherits it); K10's spawn target, or the chain top inside a build:
   DomNewThreadHome (K10b-1). */
DomRecord* HomeRec(const SccTcb* t) {
  uint64_t h = Ld(&t->home);
  return h != 0 ? Rec(h) : nullptr;
}
DomRecord* ThreadChargeDomain(const SccTcb* spawner) {
  uint64_t h = DomNewThreadHome(spawner);
  return h != 0 ? Rec(h) : nullptr;
}
/* The ONE charge domain of the running thread's own allocations (refills,
   stack growth): ACTING, else HOME; an ACTING not ALIVE while HOME is (a
   build of a dying domain, K10) is HOME's, through HOME's own budget. The
   build-exit decision's branches go here. */
DomRecord* ChargeDomain(const SccTcb* t) {
  DomRecord* r = ChargeRecOf(t);
  if (r != nullptr && !Alive(r)) r = HomeRec(t);
  return r;
}
#if KRAKEN_DOM_WAIT
bool DomWaitTurn(const SccTcb* self, const DomRecord* r);  // the domain wait's FIFO (below)
#else
constexpr bool DomWaitTurn(const SccTcb*, const DomRecord*) { return true; }
#endif

/* The allocation epoch E and its parity. gDomEpoch is E (it starts at 0); the flipper ends an
   epoch in each generation's publication (DomPublishEnd), and the round that follows drops every
   CPU's allowance (MarkDomPublish's DropFn: DomAllocH1Refund), so no allowance outlives its epoch.
   An object's charge and bump are one masked section (SccRtAlloc, from Place to the bump), so every
   object of epoch E is placed before the next generation starts, and that generation traces it if
   it is live: one bumped but not yet born when the generation starts lies below its CPU's TAMS, so
   the generation counts it as existing (marker_colour_x64.cc, MarkNewGroup and MarkBirth). An
   admission of epoch E adds to alloc[E & 1]. The record's first admission of epoch E claims E in
   that parity's alloc_ep half (bits 30:0: the low 31 bits of E + 1; bit 31: the claim is decided)
   and zeroes the word iff gDomExact >= E, that is, iff the generation that published while the
   epoch was E - 1 was EXACT: the word then holds only epochs E - 2 and before, which that
   generation traced where they live. Otherwise the word is kept (an over-count until that parity's
   next allowed claim). One claim per record and epoch: an admission that finds the epoch claimed
   waits for the decision, a few masked instructions on another CPU. gDomExact is E + 1 of the last
   EXACT publication (0: none), stored before the epoch ends, so the decision for an epoch is known
   before it begins. Halves repeat after 2^31 epochs and slot tags after 2^32 (the bound, as
   DomDeadAtStart's 32-bit epochs). Epochs 0 and 1 claim words never used, so they reset nothing.
   Thread memory (slots, stacks, tier-2 commits) is charged to held, which no claim resets: no
   generation traces it. */
constexpr uint32_t kAepDone = 0x80000000u;
uint64_t gDomEpoch = 0;  // the flipper's (DomPublishEnd)
uint64_t gDomExact = 0;  // the flipper's (DomPublishEnd)
uint64_t gDomPubResets = 0, gDomPubKept = 0, gDomPubDrops = 0, gDomPubUndos = 0;  // Xadd64 only (DomPubCounts)
uint32_t AepOf(uint64_t w, uint64_t p) { return static_cast<uint32_t>(w >> (32 * (p & 1))); }
// Epoch e's claim of its parity's alloc_ep half, from the half's word w (one LOCK CMPXCHG; w := the
// word found on a loss): true if this caller claimed it, the half then holding e + 1 undecided.
bool ClaimHalf(DomRecord* r, uint64_t* w, uint64_t e) {
  const uint64_t sh = 32 * (e & 1);
  const uint32_t want = static_cast<uint32_t>(e + 1) & ~kAepDone;
  return DomCas64(&r->alloc_ep, w, (*w & ~(uint64_t{0xFFFFFFFFu} << sh)) | (uint64_t{want} << sh)) != 0;
}
// The claimer's decision for epoch e, interrupts masked: the word reset iff the publication allows
// it, then the half marked decided.
void DecideHalf(DomRecord* r, uint64_t e) {
  if (KRAKEN_DOM_PUB_RESET_OK(e, Ld(&gDomExact) >= e)) {
    DomXchg64(DomAllocWord(r, e & 1), 0);
    Xadd64(&gDomPubResets, 1);
  } else {
    Xadd64(&gDomPubKept, 1);
  }
  DomFetchOr64(&r->alloc_ep, uint64_t{kAepDone} << (32 * (e & 1)));
}
// The epoch an admission to r is made under, with alloc[E & 1] claimed and decided for it;
// *aep := the half it is made under (decided).
uint64_t Ready(DomRecord* r, uint32_t* aep) {
  for (;;) {
    const uint64_t e = Ld(&gDomEpoch), p = e & 1;
    const uint32_t want = static_cast<uint32_t>(e + 1) & ~kAepDone;
    uint64_t w = Ld(&r->alloc_ep);
    const uint32_t h = AepOf(w, p);
    if ((h & ~kAepDone) == want) {
      if ((h & kAepDone) != 0) {
        *aep = h;
        return e;
      }
      cpu_relax();  // another admission's decision
      continue;
    }
    if (Ld(&gDomEpoch) != e) continue;  // the epoch ended meanwhile (h may be a later epoch's)
    const uint64_t fl = IrqSaveCli();
    if (ClaimHalf(r, &w, e)) {
      DecideHalf(r, e);
      IrqRestore(fl);
      *aep = want | kAepDone;
      return e;
    }
    IrqRestore(fl);
  }
}
/* K9 seams (the group credit of a LAX member): no-ops until K9. */
uint32_t GroupDebit(DomRecord*, uint64_t) { return kDomAdmitOk; }
void GroupRefund(DomRecord*, uint64_t) {}

uint64_t Nc() {
#if KRAKEN_DOM_SELFTEST == 4
  if (gDomTestNc != 0) return gDomTestNc;
#endif
  uint64_t n = gAwakeCpus;
  return n != 0 ? n : 1;
}

// Whether brake sum + reserved > budget.
bool Over(const DomRecord* r) {
  uint64_t b = Ld(&r->budget), s = DomBrakeSum(r), res = Ld(&r->reserved);
  return s > b || res > b - s;
}
// budget - brake sum - reserved, or 0.
uint64_t Slack(const DomRecord* r) {
  uint64_t b = Ld(&r->budget), s = DomBrakeSum(r), res = Ld(&r->reserved);
  return s <= b && res <= b - s ? b - s - res : 0;
}
void Brake(DomRecord* r) { DomStore64(&r->rc, 1); }
/* n bytes back to alloc[p], only under the half aep they were charged under (Ready, before their
   locked add): load the half, drop the refund if it moved, else LOCK XADD it, load the half again,
   and undo if it moved. A claim is a LOCK CMPXCHG of the half before its exchange of the word, so of
   a claim and this refund at least one sees the other: the bytes go back exactly, or stay counted
   (an over-count until the word's next reset). True: the bytes went back (or there was nothing to
   give back: no record, or none).*/
bool Unadmit(DomRecord* r, uint64_t p, uint32_t aep, uint64_t n) {
  if (r == nullptr || n == 0) return true;
  KRAKEN_DOM_RET_TOUCH(DomNameOf(r));
  uint64_t* w = DomAllocWord(r, p);
  if (AepOf(Ld(&r->alloc_ep), p) != aep) {
    Xadd64(&gDomPubDrops, 1);
    return false;
  }
  DomXadd64(w, 0 - n);
  KRAKEN_DOM_PUB_UNDO_HOOK(r, p);
  if (KRAKEN_DOM_PUB_UNDO_CHECK(AepOf(Ld(&r->alloc_ep), p) != aep)) {
    DomXadd64(w, n);
    Xadd64(&gDomPubUndos, 1);
    return false;
  }
  if (Lax(r)) GroupRefund(r, n);
  return true;
}
// Unadmit, counted by the audit: refunded, or dropped when the half moved.
void Give(const DomCpu& d, DomRecord* r, uint64_t p, uint32_t aep, uint64_t n) {
  const bool back = Unadmit(r, p, aep, n);
#if defined(KRAKEN_DOM_ALLOC_AUDIT) && KRAKEN_DOM_ALLOC_AUDIT
  (back ? AuditOf(d).refunded : AuditOf(d).dropped) += n;
#else
  (void)d, (void)back;
#endif
}
// n bytes of thread memory back to held (exact: held is never reset).
void Unheld(DomRecord* r, uint64_t n) {
  if (r == nullptr || n == 0) return;
  KRAKEN_DOM_RET_TOUCH(DomNameOf(r));
  DomXadd64(&r->held, 0 - n);
  if (Lax(r)) GroupRefund(r, n);
}
/* After each soft_end store, on this CPU's block (every caller runs on d's CPU, masked or in a round's
   handler): lim := min(the heap side's limit, soft_end). 3 loads (gs alloc_block, lim_heap, soft_end), 1 store.
   lim_heap starts at 0 (gDomCpu is zeroed), as the block's words do: a CPU's first block is set through
   AllocLimSet (HeapCpuNewBlock) before anything reads AllocLimHeap for a room test. */
void LimSoft(const DomCpu& d) {
  AllocBlock* b = reinterpret_cast<AllocBlock*>(readgsqword(offsetof(Cpu, alloc_block)));
  OrdStore64(&b->lim, d.lim_heap < d.soft_end ? d.lim_heap : d.soft_end);
}
// The CPU's allowance back: its unbumped bytes to the word and half they were charged under.
void Drop(DomCpu& d, uint64_t slab) {
  KRAKEN_DOM_AUDIT(d, slab)
  if (d.soft_end > slab) {
    Give(d, d.rec, d.parity, d.aep, d.soft_end - slab);
    ++d.refunds;
  }
  d.soft_end = slab;
  LimSoft(d);
  KRAKEN_DOM_AUDIT_CREDIT(d, 0)
}
/* The allowance left charged to d.rec when a refill's charge domain is another record: abandoned, with
   no locked op. Its bytes stay counted on d.rec, an over-count until that parity's next EXACT reset, and
   d.abandoned counts them. Each abandon is at most one refill's allowance, but they add up: one per
   record change on each CPU within a parity. */
void Abandon(DomCpu& d, uint64_t slab) {
  const uint64_t n = d.soft_end - slab;
#if !(defined(KRAKEN_DOM_AUDIT_NEG) && KRAKEN_DOM_AUDIT_NEG == 1)  // DOM_AUDIT_NEG=abandon_uncounted
  d.abandoned += n;
#else
  (void)n;
#endif
  ++d.abandons;
#if KRAKEN_DOM_SELFTEST == 4
  for (uint32_t k = 0; k < 3; ++k) {
    if (gDomTestWatch[k] == d.rec) Xadd64(&gDomTestAbandoned[k], n);
  }
#endif
  d.soft_end = slab;
  LimSoft(d);
  KRAKEN_DOM_AUDIT_CREDIT(d, 0)
}

/* *w (one of r's alloc words, or held) += add - out, admitted only if brake sum + reserved <= budget
   after it: one LOCK XADD and the re-test after it, in one routine
   (DomAdmitAdd, whose re-test is DomOverBudget; reserved is another word: domain_x64.cc's Reserve does the same, so
   of a refill and a carve racing at least one sees the other's write and
   backs out). out is bytes of the same
   word this CPU gives back in the same atomic (its allowance left). */
bool Admit(DomRecord* r, uint64_t* w, uint64_t out, uint64_t add) {
  KRAKEN_DOM_RET_TOUCH(DomNameOf(r));
  uint32_t over = DomAdmitAdd(r, w, add - out);  // mod 2^64: add < out lowers it
#if KRAKEN_K4_NEG != 1
  if (add > out && over != 0) {
    DomXadd64(w, out - add);
    return false;
  }
#else
  (void)over;
#endif
  return true;
}
// held += n, as Admit (thread memory: slots, stacks, tier-2 commits).
// A refusal records its class-free cause (stack_x64.h): every caller's refusal reaches DomChargeRefused, which
// classes it, or is a self-test's.
bool CheckAndAdd(DomRecord* r, uint64_t n) {
  for (unsigned i = 0; i < kRetries; ++i) {
#if KRAKEN_K4_NEG != 1
    if (n > Slack(r)) {
      RecordAbortCause(kCauseDomShortUnclassed);
      return false;
    }
#endif
    if (Admit(r, &r->held, 0, n)) {
      if (Lax(r) && GroupDebit(r, n) != kDomAdmitOk) {
        Unheld(r, n);
        RecordAbortCause(kCauseDomShortUnclassed);
        return false;
      }
      return true;
    }
  }
  Xadd64(&Here().retries_out, 1);  // every round lost to a race
  RecordAbortCause(kCauseDomLostUnclassed);
  return false;
}

/* The refill, interrupts masked; ONE return point, which
   is the brake's SHORT_BUDGET (rc set) or OK. A victim's refill is the kill
   path (K5: DomParkKilled, never returns). */
static_assert(kRunThreshold >= kDomLargeBytes, "a run is always admitted exactly (BLOCK_KB >= 256)");

// No record (a kernel thread, or no domain yet): the object's bytes are its allowance, charged to no
// word (a run's are spent at once); the audit counts them as unrecorded.
void NoRecord(DomCpu& d, uint64_t slab, uint64_t bytes, bool run) {
  Drop(d, slab);  // a leftover of the same kind: nothing was charged for it
  d.soft_end = run ? slab : slab + bytes;
  LimSoft(d);
  KRAKEN_DOM_AUDIT_CREDIT(d, run ? bytes : 0)
  AuditUnrecorded(d, bytes);
}

uint32_t Refill(uint64_t bytes) {
  uint32_t res = kDomAdmitOk;
  uint64_t fl = IrqSaveCli();
  DomCpu& d = Here();
  const AllocBlock* b = reinterpret_cast<const AllocBlock*>(readgsqword(offsetof(Cpu, alloc_block)));
  uint64_t slab = b->cur;
  uint64_t limit = AllocLimHeap(b);  // the heap side's limit, not lim's clamp to soft_end
  KRAKEN_DOM_AUDIT(d, slab)
  SccTcb* self = Self();
  if (DomDoomedRunnable(self)) DomParkKilled(self);
  // SccRtAlloc placed the object first (its Place): either the block holds
  // it, or it is a run of its own (above kRunThreshold, so kDomLargeBytes and
  // up), whose exact bytes are admitted while the block keeps no allowance
  // (what it had goes back first), so that no later object uses bytes
  // admitted for the run.
  const bool run = bytes > limit - slab;
  // The charge domain is read here, at the refill; no switch and no build entry or exit moves an
  // allowance. ACTING, else HOME; an ACTING not ALIVE while HOME is (K10's build of a dying D) is
  // HOME's, through HOME's own budget (D [BUILD-EXIT] (b)). An allowance still charged to another
  // record is abandoned to it.
#if KRAKEN_DOM_NEG != 7
  DomRecord* r = ChargeDomain(self);
#else
  DomRecord* r = ChargeRecOf(self);  // DOM_NEG=build_brake_home: the refill stays on the dying D (t7b must FAIL)
#endif
  if (!DomWaitTurn(self, r)) {  // r's waiters go first (the domain wait's FIFO): refused, with no brake
    IrqRestore(fl);
    return kDomAdmitShortBudget;
  }
  if (d.rec != r) {
    if (d.rec == nullptr) {
      Drop(d, slab);  // a no-record allowance: nothing was charged for it
    } else if (d.soft_end > slab) {
      Abandon(d, slab);
    }
    d.rec = r;
  }
  if (r == nullptr) {
    NoRecord(d, slab, bytes, run);
  } else {
    uint32_t aep = 0;
    uint64_t e = Ready(r, &aep) & 1;  // the epoch's word, claimed for it
    uint64_t out = d.soft_end > slab ? d.soft_end - slab : 0;
    if (out != 0 && (run || d.parity != e || d.aep != aep)) {  // charged to another word or half, or a run: back there
      Drop(d, slab);
      out = 0;
    }
    res = kDomAdmitShortBudget;
    uint64_t cause = kCauseHeapDomShort;
    unsigned i = 0;
    for (; r != nullptr && i < kRetries; ++i) {
      uint64_t room = Slack(r) + out;  // this CPU's allowance left is inside the brake sum
#if KRAKEN_DOM_SELFTEST == 4
      d.spare[0] = room;  // DomTestRoom: the K4 storm's brake-condition check
#endif
      uint64_t a = bytes;              // kDomLargeBytes and up: exactly the object
      if (!run && bytes < kDomLargeBytes) {
        uint64_t f = room / Nc();
        a = f > kDomAllowanceFloor ? f : kDomAllowanceFloor;
        if (a > room) a = room;
        if (a > limit - slab) a = limit - slab;
        if (a < bytes) a = bytes;  // never split an object: exactly it, if the room holds it
      }
#if KRAKEN_K4_NEG != 1
      if (a > room) break;
#endif
      if (!Admit(r, DomAllocWord(r, e), out, a)) continue;
      AuditAdmit(d, out, a);  // the leftover folded into the add, and the new allowance
      if (Lax(r)) {
        GroupRefund(r, out);
        if (GroupDebit(r, a) != kDomAdmitOk) {
          Give(d, r, e, aep, a);
          d.soft_end = slab;
          LimSoft(d);
          KRAKEN_DOM_AUDIT_CREDIT(d, 0)
          cause = kCauseHeapDomGroup;
          break;
        }
      }
#if KRAKEN_DOM_NEG != 7 && KRAKEN_DOM_NEG != 12  // DOM_NEG=refill_no_recheck (12): no re-check after the add
      if (!Alive(r)) {
        // r left ALIVE after the charge domain was read (its kill's stamp, or a build's D killed):
        // nothing is admitted to it. The add goes back under the half it was made under (the folded
        // leftover with it), and the refill goes on with the charge domain read again. That read
        // spends a round: ACTING's kill leaves HOME, and HOME's kill parks a doomed thread here, so
        // at most two rounds go this way. No record left (a kernel thread's build): the no-record arm.
        Give(d, r, e, aep, a);
        d.soft_end = slab;
        LimSoft(d);
        KRAKEN_DOM_AUDIT_CREDIT(d, 0)
        out = 0;
        if (DomDoomedRunnable(self)) DomParkKilled(self);
        r = ChargeDomain(self);
        d.rec = r;
        if (r == nullptr) {
          NoRecord(d, slab, bytes, run);
          res = kDomAdmitOk;
          break;
        }
        if (!DomWaitTurn(self, r)) {  // the new charge domain's waiters go first, as above: no brake
          IrqRestore(fl);
          return kDomAdmitShortBudget;
        }
        e = Ready(r, &aep) & 1;
        continue;
      }
#endif
#if KRAKEN_DOM_SELFTEST == 4
      // Printed only (the K4 storm's Info line): racy by construction, since another CPU's
      // admission is visible between its add and its back-out (DomAdmitAdd). The storm checks
      // the budget once its threads have joined.
      if (Over(r)) Xadd64(&gDomViolations, 1);
#endif
      d.soft_end = run ? slab : slab + a;  // a run's bytes are spent at once
      LimSoft(d);
      KRAKEN_DOM_AUDIT_CREDIT(d, run ? a : 0) KRAKEN_ALLOC_LIM_NEG_RUN(d, b, slab, run)
      d.parity = e;
      d.aep = aep;
      ++d.refills;
      if (bytes >= kDomLargeBytes) ++d.large;
      res = kDomAdmitOk;
      break;
    }
    if (res != kDomAdmitOk) RecordAbortCause(i == kRetries ? uint64_t{kCauseHeapDomRetries} : cause);  // SccRtAlloc's heap abort
    if (res != kDomAdmitOk && r != nullptr) {
      if (i == kRetries) ++d.retries_out;  // every round lost to a racing admission
      Brake(r);
      ++d.brakes;
    }
  }
  IrqRestore(fl);
  return res;
}
}  // namespace

/* The block limit (dom_alloc_x64.h): the heap side's limit in lim_heap, lim := min(it, soft_end). This CPU's
   own block, interrupts masked or in a round's handler, as every caller. */
void AllocLimSet(AllocBlock* b, uint64_t v) {
  DomCpu& d = Here();
  d.lim_heap = v;
  OrdStore64(&b->lim, v < d.soft_end ? v : d.soft_end);
}
uint64_t AllocLimHeap(const AllocBlock*) { return Here().lim_heap; }
uint64_t AllocLimHeapOf(uint32_t cpu, const AllocBlock*) { return gDomCpu[cpu].lim_heap; }
#if defined(KRAKEN_ALLOC_LIM_NEG) && KRAKEN_ALLOC_LIM_NEG
uint64_t gDomLimRaw[kMaxCpus];  // ALLOC_LIM_NEG=tams_raw: raw stores above soft_end, by CPU (its own word)
void AllocLimTams(AllocBlock* b, uint64_t v) {
  DomCpu& d = Here();
  d.lim_heap = v;
  if (v > d.soft_end) ++gDomLimRaw[ThisCpuIndex()];
  OrdStore64(&b->lim, v);  // raw: lim may pass soft_end, which DOM_ALLOC_AUDIT's check must catch
}
#else
void AllocLimTams(AllocBlock* b, uint64_t v) { AllocLimSet(b, v); }
#endif

/* The traced bytes of the last EXACT publication (the slot tagged gDomExact; 0 when the record
   has none, which under an EXACT generation means none of its objects was live) + alloc[0] +
   alloc[1] + held, every word read in one window: gDomExact and the tags first, the counters next,
   then both again; a move of either means a publication (or this record's other slot written)
   meanwhile, and the sum is read again. A claim's reset needs gDomExact to have moved first, so a
   sum read in a window never pairs a slot with a word reset after it. An alloc word at or above 2^63
   (a refund and its undo, Unadmit) reads as 0; between an Unadmit's refund and its undo, a few masked
   instructions on one CPU, the sum may read low by that refund. */
uint64_t DomBrakeSum(const DomRecord* r) {
  KRAKEN_DOM_PUB_LATE_ALLOC(r);
  for (;;) {
    const uint64_t l = Ld(&gDomExact), tags = Ld(&r->pub_ep);
    const uint32_t tag = static_cast<uint32_t>(l);
    uint64_t t = 0;
    if (l != 0 && static_cast<uint32_t>(tags) == tag) {
      t = Ld(&r->traced[0]);
    } else if (l != 0 && static_cast<uint32_t>(tags >> 32) == tag) {
      t = Ld(&r->traced[1]);
    }
    const uint64_t a0 = Ld(&r->alloc[0]), a1 = Ld(&r->alloc[1]), h = Ld(&r->held);
    if (Ld(&gDomExact) == l && Ld(&r->pub_ep) == tags) {
      return t + (a0 >> 63 != 0 ? 0 : a0) + (a1 >> 63 != 0 ? 0 : a1) + h;
    }
  }
}

KRAKEN_SCC_ABI uint32_t DomOverBudget(const DomRecord* r) {
  KRAKEN_DOM_PUB_RETEST(r);
  return Over(r) ? 1 : 0;
}

void DomPublishTraced(DomRecord* r, uint64_t bytes) {
  const uint32_t last = static_cast<uint32_t>(Ld(&gDomExact));
  const uint64_t tag = static_cast<uint32_t>(Ld(&gDomEpoch) + 1), tags = Ld(&r->pub_ep);
  const uint64_t k = last != 0 && static_cast<uint32_t>(tags) == last ? 1 : 0;  // the slot not read
  OrdStore64(&r->traced[k], bytes);
  OrdStore64(&r->pub_ep, k == 0 ? (tags & ~uint64_t{0xFFFFFFFFu}) | tag : (tags & 0xFFFFFFFFu) | tag << 32);
}

void DomPublishEnd(bool exact) {
  const uint64_t e = Ld(&gDomEpoch);
  if (exact) OrdStore64(&gDomExact, e + 1);
  OrdStore64(&gDomEpoch, e + 1);
}
uint64_t DomEpochNow() { return Ld(&gDomEpoch); }

void DomPubCounts(uint64_t out[6]) {
  out[0] = Ld(&gDomEpoch);
  out[1] = Ld(&gDomExact);
  out[2] = Ld(&gDomPubResets);
  out[3] = Ld(&gDomPubKept);
  out[4] = Ld(&gDomPubDrops);
  out[5] = Ld(&gDomPubUndos);
}

bool DomAllocCharge(uint64_t h, uint64_t k, uint64_t u) {
  // SccRtAlloc's layout (k < 2^28 and u < 2^59 were tested before this call).
  uint64_t n = (h >> 8) & ((uint64_t{1} << 14) - 1);
  uint64_t m = (h >> 22) & ((uint64_t{1} << 14) - 1);
  uint64_t bytes = (8 * (1 + k * (n + m)) + 15) & ~uint64_t{15};
  // bytes > 16 u: SccRtAlloc's fault follows, and the domain admits nothing.
  // The slab moves by the object's bytes (SccRtAlloc), so the allowance is taken in bytes too.
  if (u < (uint64_t{1} << 59) && bytes <= 16 * u) {
    const uint64_t take = bytes;
    uint64_t slab = reinterpret_cast<const AllocBlock*>(readgsqword(offsetof(Cpu, alloc_block)))->cur;
    if (take >= kDomLargeBytes || slab + take > Here().soft_end) {
      uint32_t why = Refill(take);
      if (why != kDomAdmitOk) {
        DomBuildBrake(Self());  // K10b-2a: counted inside a build (D [BUILD-EXIT] (d))
#if KRAKEN_DOM_SELFTEST == 4
        if (gDomBrakeHook != nullptr) gDomBrakeHook(why);
#endif
        return false;  // the heap abort (interim, until K8 and the build-exit decision)
      }
    }
  }
  return true;
}

void DomAllocBlockNew(uint64_t old_cur, uint64_t new_start) {
  uint64_t fl = IrqSaveCli();
  DomCpu& d = Here();
  Drop(d, old_cur);
  AuditMark(d, new_start);
  d.soft_end = new_start;
  LimSoft(d);
  KRAKEN_DOM_AUDIT_CREDIT(d, 0)
  IrqRestore(fl);
}

void DomAllocH1Refund() {
  KRAKEN_DOM_PUB_NO_ROUND_B();
  uint64_t fl = IrqSaveCli();
  DomCpu& d = Here();
  const uint64_t cur = reinterpret_cast<const AllocBlock*>(readgsqword(offsetof(Cpu, alloc_block)))->cur;
  Drop(d, cur);
#if !(defined(KRAKEN_DOM_NEG) && KRAKEN_DOM_NEG == 11)  // DOM_NEG=keep_rec: the record stays named past the round
  d.rec = nullptr;  // no CPU keeps a record named past the round (DomChargeNames, DomK7bChargeWords)
#endif
  AuditConserved(d, cur);
  IrqRestore(fl);
}

namespace {
// A check-and-add of bytes to r's held; *rec := r's name, 0 when nothing was charged.
uint32_t ChargeTo(DomRecord* r, uint64_t bytes, uint64_t* rec) {
  *rec = 0;
  if (r == nullptr || bytes == 0) return kDomAdmitOk;
  if (!CheckAndAdd(r, bytes)) {
    // Before a stack charge's drain (StackChargeRetry): a retry the drain admits leaves rc set, the
    // request for a cycle only (no product code reads rc as "short"; the self-tests read it).
    Brake(r);
    Xadd64(&Here().t_brakes, 1);
    return kDomAdmitShortBudget;
  }
  *rec = DomNameOf(r);
  Xadd64(&Here().t_charges, 1);
  Xadd64(&Here().t_bytes, bytes);
  return kDomAdmitOk;
}

/* Each tier-1 pool range's charge record, by granule (stack_x64.cc's
   gLive twin): written at the take, read and cleared at the release
   under the pool's lock. A table in the upper half, as gLive is: its
   addresses reserved for every granule of the pool (DomSegReserve), its
   pages mapped as the pool's cursor first reaches the granules they cover
   (DomSegCover, under the pool's lock). gDomSegGranules is the granules
   it covers, stored (DomStore64) after their pages are mapped and only
   ever raised; whoever reads the table reads it first (Ld) and reads no
   entry at or past it. */
uint64_t* gDomSeg = nullptr;
uint64_t gDomSegTop = 0;  // the table's bytes mapped (under the pool's lock)
uint64_t gDomSegGranules = 0;
uint64_t* SegOf(uint64_t base) {
  uint64_t pb = DomStackPoolBase();
  if (pb == 0 || base < pb || (base - pb) % kSccStackBytes != 0 || (base - pb) / kSccStackBytes >= Ld(&gDomSegGranules)) {
    return nullptr;
  }
  return &gDomSeg[(base - pb) / kSccStackBytes];
}
}  // namespace

void DomSegReserve(uint64_t granules) {
  const uint64_t page = 4096;
  gDomSeg = reinterpret_cast<uint64_t*>(AllocateUpperVirtualAddress((granules * sizeof(uint64_t) + page - 1) / page));
}

bool DomSegCover(uint64_t g) {
  gDomSegTop = StackTableCover(reinterpret_cast<uint64_t>(gDomSeg), gDomSegTop, g * sizeof(uint64_t));
  const uint64_t n = gDomSegTop / sizeof(uint64_t);
  if (n > gDomSegGranules) DomStore64(&gDomSegGranules, n);
  return n >= g;
}

uint64_t DomSegGranules() { return Ld(&gDomSegGranules); }

uint32_t DomThreadCharge(uint64_t bytes, uint64_t* rec) {
  SccTcb* self = Self();
  *rec = 0;
  if (DomDoomedRunnable(self)) return kDomAdmitDying;
  DomRecord* const r = ThreadChargeDomain(self);
  if (!DomWaitTurn(self, r)) return kDomAdmitShortBudget;  // r's waiters first
  return ChargeTo(r, bytes, rec);
}

/* A stack charge refused for a short budget (every stack charge: the spawn's stack, stack_take, grow,
   a tier-2 take or commit): the free reservations whose word names that record are drained first
   (stack_x64.h, StackDrainRec; stopped at a unit-end stop), and the charge is retried once if any was;
   a second refusal, or a stop, is the caller's refusal. */
uint32_t StackChargeRetry(uint32_t why, DomRecord* r, uint64_t bytes, uint64_t* rec) {
  if (why != kDomAdmitShortBudget || r == nullptr) return why;
  const uint64_t d = StackDrainRec(DomNameOf(r), true);
  return d != 0 && d != kStackDrainStopped ? ChargeTo(r, bytes, rec) : why;
}

/* Stack growth (stack_take, grow, a tier-2 reservation) is the thread's
   HOME's, inside a build too: the trace charges a stack to HOME. */
uint32_t DomGrowCharge(uint64_t bytes, uint64_t* rec) {
  SccTcb* self = Self();
  *rec = 0;
  if (DomDoomedRunnable(self)) return kDomAdmitDying;
  DomRecord* h = HomeRec(self);
  return StackChargeRetry(ChargeTo(h, bytes, rec), h, bytes, rec);
}

uint32_t DomSpawnStackCharge(uint64_t bytes, uint64_t* rec) {
  SccTcb* self = Self();
  *rec = 0;
  if (DomDoomedRunnable(self)) return kDomAdmitDying;
  DomRecord* r = ThreadChargeDomain(self);
  if (!DomWaitTurn(self, r)) return kDomAdmitShortBudget;  // r's waiters first
  return StackChargeRetry(ChargeTo(r, bytes, rec), r, bytes, rec);
}

uint32_t DomTakeCharge(uint64_t bytes, uint64_t* rec) {
  SccTcb* self = Self();
  *rec = 0;
  if (DomDoomedRunnable(self)) return kDomAdmitDying;
  DomRecord* h = HomeRec(self);
  if (!DomWaitTurn(self, h)) return kDomAdmitShortBudget;  // HOME's waiters first
  return StackChargeRetry(ChargeTo(h, bytes, rec), h, bytes, rec);
}

uint64_t DomGrowHome() {
  DomRecord* h = HomeRec(Self());
  return h != nullptr ? DomNameOf(h) : 0;
}

uint32_t DomT2TakeCharge(uint64_t c, uint64_t w, uint64_t home, uint64_t* rec) {
  if (c > w) return DomGrowCharge(c - w, rec);
  *rec = 0;
  if (DomDoomedRunnable(Self())) return kDomAdmitDying;
  *rec = home;  // the reused pages' charge goes on; nothing more to charge
  return kDomAdmitOk;
}

uint32_t DomT2TryCharge(uint64_t home, uint64_t bytes, uint64_t* rec) {
  *rec = 0;
  if (DomDoomedRunnable(Self())) return kDomAdmitDying;
#if defined(KRAKEN_STACKB_NEG) && KRAKEN_STACKB_NEG == 7  // STACKB_NEG=trial_brakes (a test build): as a refusal
  return ChargeTo(Rec(home), bytes, rec);
#else
  if (!CheckAndAdd(Rec(home), bytes)) return kDomAdmitShortBudget;  // its race count (retries_out) only
  *rec = home;
  Xadd64(&Here().t_charges, 1);
  Xadd64(&Here().t_bytes, bytes);
  return kDomAdmitOk;
#endif
}

#if defined(KRAKEN_STACKB_TEST) && KRAKEN_STACKB_TEST
uint64_t DomTestTBrakes() { return DomCpuSum(&DomCpu::t_brakes); }  // STACKB_TEST: X-trial's t_brakes delta
#endif

uint64_t DomSlotChargeBytes() { return SlotPages() * 4096; }

void DomSlotTaken(SccTcb* t, uint64_t rec) {
  if (t == nullptr) {
    DomRecordRefund(rec, DomSlotChargeBytes());  // no slot: the charge back
    return;
  }
  t->kernel_spare2[kDomSlotWord] = rec;  // slots are not reused: it stays
  ThreadStackOf(t)->slot_charge = DomChargeRec{0, rec != 0 ? DomSlotChargeBytes() : 0};
}

void DomSegTaken(uint64_t base, uint64_t size, uint64_t rec) {
  uint64_t* w = base != 0 ? SegOf(base) : nullptr;
  if (w == nullptr) {
    DomRecordRefund(rec, size);  // no range: the charge back
    return;
  }
  DomStore64(w, rec);
}

/* The two stack refunds (a pool range's, a tier-2 reservation's) make the
   refund FIRST and clear the charge word AFTER it, so a reader of the word
   (DomChargeNames, the reclaim's test) that sees 0 sees a refund already
   made: the refund's writes are locked instructions (Refund's XADD) and the
   clear is a later store, and stores are not reordered with older stores
   or locked instructions (Intel SDM Vol. 3A (253668-090US) §11.2.2). The
   other order (clear, then refund) let a reader see 0 while the refund to
   the record was still to come. Each word has one writer, so no exchange
   is needed: a pool range's is written under the pool's lock, or at its
   release by the one CPU whose claim of it won (stack_x64.cc,
   ClaimLive: of two releases exactly one claims), its take stored after
   the take returns it, a reservation's by its own thread
   or, once reaped, by the deferred free alone. In between, the word still
   names the record: a reclaim then refuses it (it fails closed). */
void DomSegRefund(uint64_t base, uint64_t size) {
  uint64_t* w = SegOf(base);
  if (w == nullptr) return;
#if defined(KRAKEN_K7BR_PROBE) && KRAKEN_K7BR_PROBE
  gK7brArm[ThisCpuIndex()] = K7brArm{Self(), w, 0};
#endif
  const uint64_t rec = Ld(w);
  DomRecordRefund(rec, KRAKEN_DOM_PUB_SEG_SHORT(size));
  DomStore64(w, 0);
}

#if defined(KRAKEN_LOS) && KRAKEN_LOS
namespace {
uint64_t gDomLos[kLosFrames];  // a large object's charge record, by its first 2 MiB page in L (dom_alloc_x64.h)
}  // namespace

uint32_t DomLosCharge(uint64_t bytes, uint64_t* rec) {
  *rec = 0;
  if (DomDoomedRunnable(Self())) return kDomAdmitDying;
  DomRecord* const r = ChargeDomain(Self());
  if (!DomWaitTurn(Self(), r)) return kDomAdmitShortBudget;  // r's waiters first
  return ChargeTo(r, bytes, rec);
}

void DomLosTaken(uint64_t i, uint64_t rec) {
  if (i >= kLosFrames) PANIC("domains: a large object's charge word outside L");
  if (Ld(&gDomLos[i]) != 0) PANIC("domains: a large object's charge word already set at its take");
  DomStore64(&gDomLos[i], rec);
}

void DomLosRefund(uint64_t i, uint64_t bytes) {  // the refund, then the clear (above DomSegRefund)
  if (i >= kLosFrames) PANIC("domains: a large object's charge word outside L");
  const uint64_t rec = Ld(&gDomLos[i]);
  DomRecordRefund(rec, bytes);
  DomStore64(&gDomLos[i], 0);
}
#endif

uint32_t DomT2GrowCharge(SccTcb* t, uint64_t top, uint64_t committed_lo, uint64_t want) {
  // Tier2Commit's sizes (stack_x64.cc): nc = max(want in pages, 2 c), capped.
  uint64_t c = top - committed_lo;
  uint64_t pw = (want + 4095) & ~uint64_t{4095};
  uint64_t nc = pw > 2 * c ? pw : 2 * c;
  if (nc > kSccStackCapBytes) nc = kSccStackCapBytes;
  if (nc <= c) return kDomAdmitOk;
  // Only the pages beyond those charged: a reused reservation's run (t2_charge.cur from its word) is paid.
  const uint64_t rec = t->kernel_spare2[kDomStackWord], cur = ThreadStackOf(t)->t2_charge.cur;
  const uint64_t add = rec != 0 && nc > cur ? nc - cur : 0;
  uint32_t why = DomDoomedRunnable(t) ? uint32_t{kDomAdmitDying} : DomRecordCharge(rec, add);
  if (why == kDomAdmitShortBudget && rec != 0) {
    const uint64_t d = StackDrainRec(rec, true);
    if (d != 0 && d != kStackDrainStopped) why = DomRecordCharge(rec, add);
  }
  if (why != kDomAdmitOk) return why;
  Here().t2_pending = add;  // a routine: no preemption until the commit's end
  ThreadStackOf(t)->t2_charge.cur += add;
  return kDomAdmitOk;
}

void DomT2Grow(SccTcb* t, uint64_t top, uint64_t committed_lo, uint64_t want, uint64_t ret) {
  if (uint32_t why = DomT2GrowCharge(t, top, committed_lo, want)) DomChargeRefused(why, kAbortStack, ret);
}

void DomT2Charged(SccTcb* t, uint64_t rec, uint64_t bytes, uint64_t reused) {
  ThreadStackOf(t)->t2_charge = DomChargeRec{0, rec != 0 ? (bytes > reused ? bytes : reused) : 0};
  ThreadStackOf(t)->t2_reused = rec != 0 ? reused : 0;
}

void DomT2Undo(SccTcb* t) {
  DomCpu& d = Here();
  DomRecordRefund(t->kernel_spare2[kDomStackWord], d.t2_pending);
  ThreadStackOf(t)->t2_charge.cur -= d.t2_pending;
  d.t2_pending = 0;
}

void DomT2Moving(SccTcb* t, uint64_t committed, uint64_t* rec, uint64_t* bytes) {
  SccThreadStack* ts = ThreadStackOf(t);
  *rec = Ld(&t->kernel_spare2[kDomStackWord]);
  const uint64_t want = committed > ts->t2_reused ? committed : ts->t2_reused;
  // held is never reset, so a word other than the bytes charged would refund wrong for good.
  if (*rec != 0 && ts->t2_charge.cur != KRAKEN_DOM_PUB_T2_SHORT(want)) PANIC("domains: a tier-2 release other than its charge");
  *bytes = *rec != 0 ? ts->t2_charge.cur : 0;
}

void DomT2Moved(SccTcb* t) {  // after the reservation's word names the record (the order above DomSegRefund)
  ThreadStackOf(t)->t2_charge = DomChargeRec{};
  ThreadStackOf(t)->t2_reused = 0;
  DomStore64(&t->kernel_spare2[kDomStackWord], 0);
}

void DomResRefund(uint64_t rec, uint64_t bytes, const uint64_t* word) {  // the refund, then the word's clear
#if defined(KRAKEN_K7BR_PROBE) && KRAKEN_K7BR_PROBE
  gK7brArm[ThisCpuIndex()] = K7brArm{Self(), word, 1};
#else
  (void)word;
#endif
  DomRecordRefund(rec, bytes);
}

uint32_t DomRecordCharge(uint64_t rec, uint64_t bytes) {
  if (DomDoomedRunnable(Self())) return kDomAdmitDying;
  if (rec == 0 || bytes == 0) return kDomAdmitOk;
  if (!CheckAndAdd(Rec(rec), bytes)) {
    Brake(Rec(rec));
    Xadd64(&Here().t_brakes, 1);
    return kDomAdmitShortBudget;
  }
  Xadd64(&Here().t_charges, 1);
  Xadd64(&Here().t_bytes, bytes);
  return kDomAdmitOk;
}

void DomRecordRefund(uint64_t rec, uint64_t bytes) {
#if defined(KRAKEN_K7BR_PROBE) && KRAKEN_K7BR_PROBE
  {
    K7brArm& a = gK7brArm[ThisCpuIndex()];
    if (a.w != nullptr && a.t == Self()) {
      if (rec == 0) Xadd64(&gK7brZero[a.kind], 1);
      else if ((Ld(a.w) & kDomRecordAddrMask) == rec) Xadd64(&gK7brOk[a.kind], 1);  // a reservation word's claim bit masked
      else Xadd64(&gK7brBad[a.kind], 1);
    }
    a = K7brArm{nullptr, nullptr, 0};
  }
#endif
  if (rec == 0 || bytes == 0) return;
  Unheld(Rec(rec), bytes);
  Xadd64(&Here().t_refunds, 1);
}

#if KRAKEN_DOM_WAIT
/* The domain budget wait (dom_alloc_x64.h, DomWaitRefused). A unit thread whose charge at a waiting site was refused
   for a short budget waits in its domain D instead of ending the unit: its block (stack_x64.h, dw_*) holds E0, the
   epoch of the first refusal + 1, which only the thread writes; it is linked on the FIFO of every domain's waiters
   (gDomWaitHead, in the order of the first refusals, under gDomWaitLock), D's waiter count (the record's `waiters`
   word) and the global count (gDomWaiters) go up by one, D's side entry counts the wait, and the collection driver is
   raised. It blocks (thread_x64.cc, WaitDom) until the next publication (WaitWakeDom, from the publication, after the
   epoch's words and the allowances' drop) or a kill, and its retry re-enters the routine from the unit's call.
   - FIFO: while D has a waiter, a unit thread's charge at a waiting site in D is refused unless the thread is D's
     first waiter (DomWaitTurn: one load of D's `waiters`, on the line the refill reads for held; the FIFO's scan only
     while it is nonzero). Kernel code never queues and never waits.
   - The gate: each retry refused again claims D for the current epoch e (Ready), and notes, once per epoch, whether
     that claim reset e's word: it did iff the publication that ended e - 1 was EXACT (gDomExact == e, read while the
     epoch is e). With both parities reset at claims of epochs after E0, the retry's own inequality (bytes <= budget
     - brake sum - reserved, read fresh) decides: it holds, the thread waits its turn (or retries at once if first);
     it fails, the gate's kill (DomWaitGateKill). An INEXACT publication seen after E0 prints the stale line.
   - The ends: the retry admitted (DomWaitAdmitted, from the retry's wrapper: thread_x64.cc), the gate's kill, a kill
     of D (the retry then parks killed, or, for a thread whose HOME is outside D, is charged to HOME and waits there
     afresh), a reap (DomWaitDrop). Each end unlinks the thread and lowers both counts.
   Cost: nothing on the asm bump; per refill or waiting-site charge, one load of D's `waiters`; per first refusal, the
   FIFO append (O(1)), two locked adds for the counts, one DomSlotNumber scan and one locked add for the side entry,
   one GcRaise; per retry, one claim, about 10 loads for the gate, the FIFO scan to D's first waiter (O(waiters
   ahead)); per end, the FIFO unlink (O(waiters ahead)) and two locked adds. No table, no fixed count, no maximum. */
namespace {
uint32_t gDomWaitLock;           // the FIFO's
SccTcb* gDomWaitHead = nullptr;  // every domain's waiters, first refusal order (dw_next); under gDomWaitLock
SccTcb* gDomWaitTail = nullptr;
uint64_t gDomWaiters = 0;        // every domain's waiters, first refusal to end (Xadd64): the driver's run rule
uint64_t gDomHeldEpoch = 0;      // the epoch a cycle the driver ran for the waiters alone begins (set before its flip)
struct DomWaitN {
  uint64_t waits, held_cycles, gate_kills;  // the three totals, added with the side entries (held: by the driver)
  uint64_t stale, admits, moved;             // stale lines; retries admitted; waits left for HOME after D died
  uint64_t unit, no_build, kernel;           // first refusals by class (the kernel's return at once)
};
DomWaitN gDomWaitN;  // Xadd64 only

#if defined(KRAKEN_DOM_WAIT_NEG) && KRAKEN_DOM_WAIT_NEG == 3
constexpr bool kDomWaitFifo = false;  // DOM_WAIT_NEG=fifo_off (a test build): no queue, every waiter may admit
#else
constexpr bool kDomWaitFifo = true;
#endif

// Whether self is the first waiter on the FIFO whose record is name (gDomWaitLock held).
bool FirstOf(const SccTcb* self, uint64_t name) {
  for (SccTcb* t = gDomWaitHead; t != nullptr; t = ThreadStackOf(t)->dw_next) {
    if (ThreadStackOf(t)->dw_rec == name) return t == self;
  }
  return false;
}
// Whether self is D's first waiter (FIFO on), or may admit (FIFO off).
bool DomWaitFirst(const SccTcb* self, const DomRecord* r) {
  if (!kDomWaitFifo) return true;
  const uint64_t fl = SpinAcquireIrq32(&gDomWaitLock);
  const bool f = FirstOf(self, DomNameOf(r));
  SpinReleaseIrq32(&gDomWaitLock, fl);
  return f;
}
// Whether a charge of self's in r may go ahead of r's waiters: always for kernel code, or with no waiter in r.
bool DomWaitTurn(const SccTcb* self, const DomRecord* r) {
  if (r == nullptr || self == nullptr || self->kernel_code != 0 || Ld(&r->waiters) == 0) return true;
  return DomWaitFirst(self, r);
}

/* The end of t's wait (any end: its admit, the gate's kill, a kill of its record, a reap): off the FIFO, both
   counts lowered, the block cleared. Two ends can race for one waiter (its own admit or reap against a kill's
   DomWaitKilled on another CPU): the one that unlinks t, under gDomWaitLock, is the end; another finds t off the
   FIFO and does nothing. The block's words are read and cleared under the lock. */
bool DomWaitEnd(SccTcb* t) {
  SccThreadStack* const ts = ThreadStackOf(t);
  const uint64_t fl = SpinAcquireIrq32(&gDomWaitLock);
  SccTcb* prev = nullptr;
  SccTcb* at = gDomWaitHead;
  while (at != nullptr && at != t) {
    prev = at;
    at = ThreadStackOf(at)->dw_next;
  }
  if (at == nullptr) {  // not waiting, or another end unlinked it first
    SpinReleaseIrq32(&gDomWaitLock, fl);
    return false;
  }
  if (prev == nullptr) gDomWaitHead = ts->dw_next; else ThreadStackOf(prev)->dw_next = ts->dw_next;
  if (gDomWaitTail == t) gDomWaitTail = prev;
  DomRecord* const r = Rec(ts->dw_rec);
  ts->dw_next = nullptr;
  ts->dw_e0 = 0;
  ts->dw_rec = 0;
  ts->dw_bits = 0;
  DomXadd64(&r->waiters, ~uint64_t{0});  // under the lock: only the unlinking end lowers the counts
  Xadd64(&gDomWaiters, ~uint64_t{0});
  SpinReleaseIrq32(&gDomWaitLock, fl);
  return true;
}

// self's E0 + 1 if self waits on name (0: not waiting), read under gDomWaitLock, so a kill's end of the wait on
// another CPU is seen whole. A wait on another record (its charge domain died under it and the kill's end has not
// run yet) is ended here: the refusal is then a first refusal for name.
uint64_t DomWaitE0(SccTcb* self, uint64_t name) {
  SccThreadStack* const ts = ThreadStackOf(self);
  const uint64_t fl = SpinAcquireIrq32(&gDomWaitLock);
  const uint64_t e0 = ts->dw_e0, rec = ts->dw_rec;
  SpinReleaseIrq32(&gDomWaitLock, fl);
  if (e0 == 0 || rec == name) return e0;
  if (DomWaitEnd(self)) Xadd64(&gDomWaitN.moved, 1);
  return 0;
}

void PrintCounts(const DomRecord* r) {
  const DomSide* const s = DomSideOf(r);
  DisplayString(" waits ");
  DisplayUint64(Ld(&s->waits));
  DisplayString(" held ");
  DisplayUint64(Ld(&s->held_cycles));
  DisplayString(" gate kills ");
  DisplayUint64(Ld(&s->gate_kills));
}
// The gate kill's cause line, by the one caller whose step-1 CAS moved d from ALIVE (DomBudgetKill).
void Announce(DomRecord* d) {
  Xadd64(&DomSideOf(d)->gate_kills, 1);
  Xadd64(&gDomWaitN.gate_kills, 1);
  DisplayString("domains: budget short, live set over budget: ");
  DisplayHex(DomNameOf(d), 16);
  PrintCounts(d);
  DisplayString("\n");
}

/* The gate failed for self, waiting in r (interrupts on, no lock held, on self's kernel stack: as a unit's `kill h`).
   Its block is cleared first, so nothing sees a dead waiter. The root: the backstop abort, its cause named. Else
   DomBudgetKill(r): the winner prints the cause and runs steps 1-4; self in r's subtree parks killed there. A caller
   that returns (HOME outside r, or the claim lost) re-enters its routine: charged to HOME (r is not ALIVE) or parked
   killed (self doomed). */
[[noreturn]] void DomWaitGateKill(SccTcb* self, DomRecord* r, uint64_t a0, uint64_t a1, uint64_t a2,
                                   uint64_t abort_kind, uint64_t ret) {
#if !(defined(KRAKEN_DOM_WAIT_NEG) && KRAKEN_DOM_WAIT_NEG == 12)
  DomWaitEnd(self);  // DOM_WAIT_NEG=no_clear (a test build): the block kept, the counts not lowered
#endif
  if (Ld(&r->parent) == 0) {
    DisplayString("domains: budget short, live set over budget: the root");
    PrintCounts(r);
    DisplayString("\n");
    UnitAbort(abort_kind, ret);
  }
#if defined(KRAKEN_DOM_WAIT_NEG) && KRAKEN_DOM_WAIT_NEG == 7
  UnitAbort(abort_kind, ret);  // DOM_WAIT_NEG=kill_skip (a test build): the site's abort instead of the kill
#else
  DomBudgetKill(r, self, &Announce);
#endif
  WaitDom(a0, a1, a2, Ld(&gDomEpoch) + 1);  // a retry at once (the epoch given is not the current one)
}
}  // namespace

uint64_t DomWaitersNow() { return Ld(&gDomWaiters); }
void DomWaitHeldCycle() {
  Xadd64(&gDomWaitN.held_cycles, 1);
  OrdStore64(&gDomHeldEpoch, Ld(&gDomEpoch) + 1);  // the epoch this cycle's publication begins (the driver flips alone)
}

void DomWaitRefused(uint64_t slot, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t bytes, uint64_t abort_kind,
                    uint64_t ret) {
  SccTcb* const self = Self();
  if (self == nullptr || self->kernel_code != 0) {
    Xadd64(&gDomWaitN.kernel, 1);
    return;  // kernel code never waits: the site's abort
  }
#if defined(KRAKEN_DOM_WAIT_NEG) && KRAKEN_DOM_WAIT_NEG == 6
  return;  // DOM_WAIT_NEG=wait_skip (a test build): the site's abort, as before the wait
#endif
  if ((readrflags() & kRflagsIf) == 0) PANIC("domain wait: a refused charge with interrupts off");
  SccThreadStack* const ts = ThreadStackOf(self);
  // The site's charge domain: HOME for SccRtStackTake, the new thread's for a spawn, else the running thread's.
  DomRecord* const r = slot == 8                  ? HomeRec(self)
                        : (slot == 1 || slot == 12) ? ThreadChargeDomain(self)
                                                    : ChargeDomain(self);
  if (r == nullptr) return;
  const uint64_t w0 = DomWaitE0(self, DomNameOf(r));
  uint64_t fl = IrqSaveCli();
  if (w0 == 0) {  // the first refusal
    uint32_t aep = 0;
    const uint64_t e = Ready(r, &aep);
    ts->dw_e0 = e + 1;
    ts->dw_rec = DomNameOf(r);
    ts->dw_seen = e + 1;
    ts->dw_bits = 0;
    ts->dw_slot = slot;
    ts->dw_next = nullptr;
    const uint64_t lf = SpinAcquireIrq32(&gDomWaitLock);
    if (gDomWaitTail != nullptr) ThreadStackOf(gDomWaitTail)->dw_next = self; else gDomWaitHead = self;
    gDomWaitTail = self;
    SpinReleaseIrq32(&gDomWaitLock, lf);
    DomXadd64(&r->waiters, 1);
    Xadd64(&gDomWaiters, 1);
    Xadd64(&DomSideOf(r)->waits, 1);
    Xadd64(&gDomWaitN.waits, 1);
    Xadd64(DomBuildNoBuild(self) ? &gDomWaitN.no_build : &gDomWaitN.unit, 1);
    IrqRestore(fl);
    if (slot != 0) GcRaise(kGcRaiseDomain);  // S raised at its refusal already (KRAKEN_GC_REFUSED_RAISE)
    WaitDom(a0, a1, a2, e);
  }
  // A retry refused again: the claim, the epoch's note, the gate.
  uint32_t aep = 0;
#if defined(KRAKEN_DOM_WAIT_NEG) && KRAKEN_DOM_WAIT_NEG == 10
  const uint64_t e = Ld(&gDomEpoch);  // DOM_WAIT_NEG=claim_skip (a test build): no claim at the wake
  (void)aep;
#else
  const uint64_t e = Ready(r, &aep);
#endif
  const uint64_t x = Ld(&gDomExact);
  const bool still = Ld(&gDomEpoch) == e;
  const uint64_t e0 = w0 - 1;
  bool stale = false;
  if (still && ts->dw_seen != e + 1) {
    ts->dw_seen = e + 1;
    if (e > e0 && x == e) ts->dw_bits |= uint64_t{1} << (e & 1);
    if (e > e0 && x < e) stale = true;  // the publication that ended e - 1 was INEXACT
    if (Ld(&gDomHeldEpoch) == e && DomWaitFirst(self, r)) Xadd64(&DomSideOf(r)->held_cycles, 1);  // once per record
  }
#if defined(KRAKEN_DOM_WAIT_NEG) && KRAKEN_DOM_WAIT_NEG == 4
  const bool ready = e > e0;  // DOM_WAIT_NEG=gate_stale (a test build): the gate at the first claim after E0
#else
  const bool ready = ts->dw_bits == 3;
#endif
  const bool pass = ready && bytes <= Slack(r);
  IrqRestore(fl);
#if !(defined(KRAKEN_DOM_WAIT_NEG) && KRAKEN_DOM_WAIT_NEG == 14)
  if (stale) {  // DOM_WAIT_NEG=stale_off (a test build): not printed
    Xadd64(&gDomWaitN.stale, 1);
    DisplayString("domains: ");
    DisplayHex(DomNameOf(r), 16);
    DisplayString(" waiting, trace stale (no EXACT since E0 ");
    DisplayUint64(e0);
    DisplayString("), epoch ");
    DisplayUint64(e);
    DisplayString("\n");
  }
#else
  (void)stale;
#endif
  if (ready && !pass) DomWaitGateKill(self, r, a0, a1, a2, abort_kind, ret);
  // Not ready, or room for it but not first: the next publication. First with room: at once.
  WaitDom(a0, a1, a2, pass && DomWaitFirst(self, r) ? e + 1 : e);
}

void DomWaitAdmitted() {
  SccTcb* const self = Self();
  if (self == nullptr || !DomWaitEnd(self)) return;  // not waiting (or a kill ended the wait first)
  Xadd64(&gDomWaitN.admits, 1);
  WaitWakeDom();  // the next waiter's turn, in this epoch
}

void DomWaitDrop(SccTcb* t) { DomWaitEnd(t); }

void DomWaitKilled() {
  // Every waiter whose record a kill left not ALIVE: its wait ended here, at the kill, so that no block names a
  // record past its death (a DEAD record's reclaim finds `waiters` 0: DomRecordReclaim's check). O(waiters).
  for (;;) {
    SccTcb* hit = nullptr;
    const uint64_t fl = SpinAcquireIrq32(&gDomWaitLock);
    for (SccTcb* t = gDomWaitHead; t != nullptr && hit == nullptr; t = ThreadStackOf(t)->dw_next) {
      if (!Alive(Rec(ThreadStackOf(t)->dw_rec))) hit = t;
    }
    SpinReleaseIrq32(&gDomWaitLock, fl);
    if (hit == nullptr) return;
    if (DomWaitEnd(hit)) Xadd64(&gDomWaitN.moved, 1);  // its retry (woken by the kill) parks killed or waits afresh
  }
}

void DomWaitReport() {
  uint64_t lines = 0;
  const uint64_t n = uint64_t{DomFrameCountNow()} * kDomSlotsPerFrame;
  for (uint64_t i = 0; i < n; ++i) {
    const uint64_t a = DomSlotAddress(static_cast<uint32_t>(i));
    const DomRecord* const r = a != 0 ? DomRecordOfName(a) : nullptr;
    if (r == nullptr || Ld(&DomSideOf(r)->waits) == 0) continue;
    DisplayString("domains: wait ");
    DisplayHex(a, 16);
    PrintCounts(r);
    DisplayString("\n");
    ++lines;
  }
  DisplayString("domains: wait totals: waits ");
  DisplayUint64(Ld(&gDomWaitN.waits));
  DisplayString(" held cycles ");
  DisplayUint64(Ld(&gDomWaitN.held_cycles));
  DisplayString(" gate kills ");
  DisplayUint64(Ld(&gDomWaitN.gate_kills));
  DisplayString(" stale ");
  DisplayUint64(Ld(&gDomWaitN.stale));
  DisplayString(" admits ");
  DisplayUint64(Ld(&gDomWaitN.admits));
  DisplayString(" moved ");
  DisplayUint64(Ld(&gDomWaitN.moved));
  DisplayString(", records ");
  DisplayUint64(lines);
  DisplayString(", waiting now ");
  DisplayUint64(Ld(&gDomWaiters));
  DisplayString("\nwait: domain by class unit ");
  DisplayUint64(Ld(&gDomWaitN.unit));
  DisplayString(" no-build ");
  DisplayUint64(Ld(&gDomWaitN.no_build));
  DisplayString(" kernel ");
  DisplayUint64(Ld(&gDomWaitN.kernel));
  DisplayString("\n");
}
#endif  // KRAKEN_DOM_WAIT

void DomChargeRefused(uint32_t why, uint64_t abort_kind, uint64_t ret) {
  if (why == kDomAdmitDying) DomParkKilled(Self());
  // The refusing CheckAndAdd's class-free cause, classed: one store.
  const bool lost = ThisAbortCause() == kCauseDomLostUnclassed;
  RecordAbortCause(abort_kind == kAbortStack  ? (lost ? kCauseStackDomRetries : kCauseStackDomShort)
                   : abort_kind == kAbortHeap ? (lost ? kCauseHeapDomRetries : kCauseHeapDomShort)  // L's charge
                                              : (lost ? kCauseThreadsDomRetries : kCauseThreadsDomShort));
  UnitAbort(abort_kind, ret);
}

void DomChargeRefusedAt(uint32_t why, uint64_t abort_kind, uint64_t ret, uint64_t slot, uint64_t a0, uint64_t a1,
                        uint64_t bytes) {
#if KRAKEN_DOM_WAIT
  if (why == kDomAdmitShortBudget) DomWaitRefused(slot, a0, a1, 0, bytes, abort_kind, ret);
#else
  (void)slot, (void)a0, (void)a1, (void)bytes;
#endif
  DomChargeRefused(why, abort_kind, ret);
}

void DomAllocReport() {
  uint64_t refills = 0, refunds = 0, brakes = 0, large = 0, retries_out = 0, abandons = 0, abandoned = 0;
  for (const DomCpu& d : gDomCpu) {
    abandons += d.abandons;
    abandoned += d.abandoned;
    refills += d.refills;
    refunds += d.refunds;
    brakes += d.brakes;
    large += d.large;
    retries_out += d.retries_out;
  }
  DisplayString("domains: K4 alloc: refills ");
  DisplayUint64(refills);
  DisplayString(" (large ");
  DisplayUint64(large);
  DisplayString("), refunds ");
  DisplayUint64(refunds);
  DisplayString(", brakes ");
  DisplayUint64(brakes);
  DisplayString("; thread charges ");
  DisplayUint64(DomCpuSum(&DomCpu::t_charges));
  DisplayString(" (bytes ");
  DisplayUint64(DomCpuSum(&DomCpu::t_bytes));
  DisplayString("), refunds ");
  DisplayUint64(DomCpuSum(&DomCpu::t_refunds));
  DisplayString(", brakes ");
  DisplayUint64(DomCpuSum(&DomCpu::t_brakes));
  DisplayString(", retries out ");
  DisplayUint64(retries_out);
  DisplayString(", abandoned ");
  DisplayUint64(abandons);
  DisplayString(" (bytes ");
  DisplayUint64(abandoned);
  DisplayString(")");
#if defined(KRAKEN_DOM_ALLOC_AUDIT) && KRAKEN_DOM_ALLOC_AUDIT
  uint64_t over = 0, unrecorded = 0, checks = 0;
  for (const uint64_t& v : gDomOverbump) over += OrdLoad64(&v);
  for (const DomAudit& a : gDomAudit) {
    unrecorded += OrdLoad64(&a.unrecorded);
    checks += OrdLoad64(&a.checks);
  }
  DisplayString("; unrecorded bytes ");
  DisplayUint64(unrecorded);
  DisplayString(", conserved at ");
  DisplayUint64(checks);
  DisplayString(" drops");
#if defined(KRAKEN_ALLOC_LIM_NEG) && KRAKEN_ALLOC_LIM_NEG
  uint64_t raw = 0;
  for (const uint64_t& v : gDomLimRaw) raw += OrdLoad64(&v);
  DisplayString("; raw above soft_end ");
  DisplayUint64(raw);
#endif
  DisplayString("; over-bumps ");
  DisplayUint64(over);
#endif
  DisplayString("\n"); DomRootReport();
#if KRAKEN_DOM_WAIT
  DomWaitReport();
#endif
}

#if KRAKEN_K4_NEG == 2
bool DomNegPoolCharge(uint64_t bytes) {
  DomRecord* r = Here().rec;
  return r == nullptr || CheckAndAdd(r, bytes);
}
#endif

#if KRAKEN_DOM_SELFTEST == 4
DomRecord* DomTestChargeRec() { return ChargeDomain(Self()); }
// The allowances still held for r, over every CPU (the storm's check, once its threads joined). Every
// slot up to kMaxCpus is read: a CPU never started has no record and adds 0.
uint64_t DomTestHeldFor(const DomRecord* r) {
  uint64_t n = 0;
  for (uint32_t i = 0; i < kMaxCpus; ++i) {
    const DomCpu& d = gDomCpu[i];
    const uint64_t cur = OrdLoad64(&gAllocBlocks[i].cur), end = Ld(&d.soft_end);
    if (Ld(reinterpret_cast<const uint64_t*>(&d.rec)) == reinterpret_cast<uint64_t>(r) && end > cur) n += end - cur;
  }
  return n;
}
// The room this CPU's last refill saw on its last round (spare[0], set in Refill);
// DomTestRoomReset makes it ~0 first, so a refusal that reaches no refill round reads ~0.
uint64_t DomTestRoom() { return Here().spare[0]; }
void DomTestRoomReset() { Here().spare[0] = ~uint64_t{0}; }
// Refills, refunds, brakes and large objects, over every CPU.
void DomTestAllocCounts(uint64_t out[4]) {
  out[0] = out[1] = out[2] = out[3] = 0;
  for (const DomCpu& d : gDomCpu) {
    out[0] += d.refills;
    out[1] += d.refunds;
    out[2] += d.brakes;
    out[3] += d.large;
  }
}
// The live pool ranges with a charge record.
uint64_t DomTestSegRecords() {
  uint64_t n = 0;
  for (uint64_t i = 0, e = Ld(&gDomSegGranules); i < e; ++i) n += gDomSeg[i] != 0 ? 1 : 0;
  return n;
}
#endif
#if KRAKEN_DOM_SELFTEST == 4 || KRAKEN_DOM_SELFTEST == 5 || \
    (defined(KRAKEN_DOM_PUB_SELFTEST) && KRAKEN_DOM_PUB_SELFTEST) || \
    (defined(KRAKEN_DOM_RETURN_TEST) && KRAKEN_DOM_RETURN_TEST) || KRAKEN_MARKQ_SELFTEST >= 3
// The self-tests' give-back, where a row reads a record's words exactly: this CPU's allowance back to
// the record it is charged to, as a round's drop gives it (nothing else moves an allowance).
void DomTestDropAllowance() {
  const uint64_t fl = IrqSaveCli();
  Drop(Here(), reinterpret_cast<const AllocBlock*>(readgsqword(offsetof(Cpu, alloc_block)))->cur);
  IrqRestore(fl);
}
#endif

#if defined(KRAKEN_DOM_RECLAIM) && KRAKEN_DOM_RECLAIM
/* K7-free-a (domain_x64.h, DomRecordReclaim): whether a stack charge word
   still names r, so that its refund would still reach r: a tier-1 pool
   range's (gDomSeg), a CPU's charge record (DomCpu::rec), or a TCB's tier-2
   reservation word (kDomStackWord), every slot below the slot window's mark
   (slots are never reused), whatever the thread's state. Every real thread's
   TCB is a slot (AllocSlot); a self-test's own TCB outside the window is not
   read: REVISIT if one, wearing a HOME, ever takes a tier-2 stack (dom_k7b_x64.h).
   The TCB pass reads the slot window's mark in C++, which the isl gate (I4)
   admits only in test code: the record reclaim's only callers are the devmem
   self-test's (DEVMEM_SELFTEST), so without it the pass is not built and a
   reclaim PANICs here (fails closed). REVISIT: a production reclaim needs an I4
   rule change or an asm mark reader.
 */
extern "C" uint64_t gSlotWindowBounds[2];  // runtime_x64.cc
bool DomChargeNames(const DomRecord* r) {
  for (uint64_t i = 0, e = Ld(&gDomSegGranules); i < e; ++i) {
    const uint64_t v = Ld(&gDomSeg[i]);
    if (v != 0 && Rec(v) == r) return true;
  }
  for (const DomCpu& d : gDomCpu) {
    if (Rec(Ld(reinterpret_cast<const uint64_t*>(&d.rec))) == r) return true;
  }
  if (StackResNames(DomNameOf(r))) return true;  // a free tier-2 reservation's word (stack_x64.h)
#if defined(KRAKEN_LOS) && KRAKEN_LOS && !(defined(KRAKEN_LOS_NEG_dom_los_dropped) && KRAKEN_LOS_NEG_dom_los_dropped)
  for (uint64_t i = 0; i < kLosFrames; ++i) {  // a live large object's charge (LOS_NEG=dom_los_dropped: skipped)
    const uint64_t v = Ld(&gDomLos[i]);
    if (v != 0 && Rec(v) == r) return true;
  }
#endif
#if defined(KRAKEN_DEVMEM_SELFTEST) && KRAKEN_DEVMEM_SELFTEST
  const uint64_t hi = Ld(&gSlotWindowBounds[1]);
  for (uint64_t s = gSlotWindowBounds[0]; s < hi; s += kSlotStride) {
    const SccTcb* t = reinterpret_cast<const SccTcb*>(s + kTcbPrefix);
    const uint64_t v = Ld(&t->kernel_spare2[kDomStackWord]);
    if (v != 0 && Rec(v) == r) return true;
  }
  return false;
#else
  PANIC("reclaim: no TCB charge-word pass outside the devmem self-test");
  return true;  // not reached
#endif
}
#if defined(KRAKEN_DOM_RECLAIM_END) && KRAKEN_DOM_RECLAIM_END == 7
// DOM_RECLAIM_END=charged: the last mapped granule's charge word made to name r.
void DomTestChargeName(const DomRecord* r) { DomStore64(&gDomSeg[Ld(&gDomSegGranules) - 1], DomNameOf(r)); }
#endif
#if defined(KRAKEN_DOM_RECLAIM_END) && KRAKEN_DOM_RECLAIM_END == 9
// DOM_RECLAIM_END=charged_res: bytes added to a DEAD record's held by hand (no budget test: the record is dead), for a
// free reservation's word to name (stack_x64.cc, StackTestNameRes); the reclaim's free refunds them.
void DomTestChargeHeld(uint64_t rec, uint64_t bytes) { Xadd64(&Rec(rec)->held, bytes); }
#endif
#if defined(KRAKEN_DOM_RECLAIM_END) && KRAKEN_DOM_RECLAIM_END == 8
// DOM_RECLAIM_END=charged_t2: the tier-2 TCB charge word of a slot TCB made to name r. The K6
// self-test runs on its own TCB, outside the slot window, before any unit thread exists, so it
// takes one slot (never run) for it.
SccTcb* AllocSlot(uint64_t header, bool unit);  // runtime_x64.cc
void DomTestChargeNameT2(const DomRecord* r) {
  SccTcb* t = AllocSlot(3 | (kSccTcbFieldBytes / 8 + 1) << 8 | uint64_t{1} << 36, false);  // as KernelSpawn's
  DomStore64(&t->kernel_spare2[kDomStackWord], DomNameOf(r));
}
#endif
#endif

#if (defined(KRAKEN_K7B) && KRAKEN_K7B) || (defined(KRAKEN_MARKER) && KRAKEN_MARKER)
/* K7B (dom_k7b_x64.h) and the marker's phase 2 (marker_dom_x64.cc): every nonzero stack-charge word that is not a TCB's, as a record name:
   the tier-1 pool ranges' (gDomSeg), each CPU's charge record (DomCpu::rec) and the free tier-2 reservations' words. */
void DomK7bChargeWords(void (*f)(uint64_t name)) {
  for (uint64_t i = 0, e = Ld(&gDomSegGranules); i < e; ++i) {
    const uint64_t v = Ld(&gDomSeg[i]);
    if (v != 0) f(v & kDomRecordAddrMask);
  }
  for (const DomCpu& d : gDomCpu) {
    const uint64_t v = Ld(reinterpret_cast<const uint64_t*>(&d.rec));
    if (v != 0) f(v & kDomRecordAddrMask);
  }
  StackResWords(f);  // and each free tier-2 reservation's word (stack_x64.h): its record is reached while named
#if defined(KRAKEN_LOS) && KRAKEN_LOS && !(defined(KRAKEN_LOS_NEG_dom_los_dropped) && KRAKEN_LOS_NEG_dom_los_dropped)
  for (uint64_t i = 0; i < kLosFrames; ++i) {  // each live large object's charge record
    const uint64_t v = Ld(&gDomLos[i]);
    if (v != 0) f(v & kDomRecordAddrMask);
  }
#endif
  KRAKEN_DOM_RET_WORDS(f);  // the carve return self-test's charge words
  KRAKEN_DOM_FREE_TEST_WORDS(f)  // the record free self-test's root words
}
#endif

#if defined(KRAKEN_K7BR_PROBE) && KRAKEN_K7BR_PROBE
void DomK7brProbeCounts(uint64_t out[6]) {
  for (int k = 0; k < 2; ++k) {
    out[3 * k] = OrdLoad64(&gK7brOk[k]);
    out[3 * k + 1] = OrdLoad64(&gK7brBad[k]);
    out[3 * k + 2] = OrdLoad64(&gK7brZero[k]);
  }
}
#endif

#if defined(KRAKEN_DOM_PUB_SELFTEST) && KRAKEN_DOM_PUB_SELFTEST
/* DOM_PUB_SELFTEST's entry points (dom_pub_selftest_x64.cc). */
void DomPubTestWord(const DomRecord* r, uint64_t p, uint64_t out[2]) {
  out[0] = AepOf(Ld(&r->alloc_ep), p);
  out[1] = Ld(&r->alloc[p & 1]);
}
uint64_t DomPubTestAllowance() {
  const DomCpu& d = Here();
  const uint64_t cur = reinterpret_cast<const AllocBlock*>(readgsqword(offsetof(Cpu, alloc_block)))->cur;
  return d.soft_end > cur ? d.soft_end - cur : 0;
}
uint64_t DomPubTestTraced(const DomRecord* r) {
  const uint64_t l = Ld(&gDomExact), tags = Ld(&r->pub_ep);
  if (l == 0) return 0;
  if (static_cast<uint32_t>(tags) == static_cast<uint32_t>(l)) return Ld(&r->traced[0]);
  if (static_cast<uint32_t>(tags >> 32) == static_cast<uint32_t>(l)) return Ld(&r->traced[1]);
  return 0;
}
void DomPubTestUnadmit(DomRecord* r, uint64_t p, uint32_t aep, uint64_t n) { Unadmit(r, p, aep, n); }
// refund (b): the next Unadmit of r has its half moved between its add and its re-load.
const DomRecord* gDomPubUndoRec = nullptr;
void DomPubTestArmUndo(const DomRecord* r) { gDomPubUndoRec = r; }
void DomPubUndoHook(DomRecord* r, uint64_t p) {
  if (r != gDomPubUndoRec) return;
  gDomPubUndoRec = nullptr;
  uint64_t w = Ld(&r->alloc_ep);
  while (DomCas64(&r->alloc_ep, &w, w ^ (uint64_t{1} << (32 * (p & 1)))) == 0) {
  }
}
// window's reader under DOM_PUB_NEG=late_alloc (KRAKEN_DOM_PUB_LATE_ALLOC): armed for one reader thread and one record.
const SccTcb* gDomPubLateReader = nullptr;
const DomRecord* gDomPubLateRec = nullptr;
uint64_t gDomPubLateEpoch = 0;
void DomPubTestLateArm(const SccTcb* reader, const DomRecord* r, uint64_t epoch) {
  gDomPubLateEpoch = epoch;
  gDomPubLateRec = r;
  gDomPubLateReader = reader;
}
#if defined(KRAKEN_DOM_PUB_NEG) && KRAKEN_DOM_PUB_NEG == 3
bool DomPubLateWanted(const DomRecord* r) { return r == gDomPubLateRec && Self() == gDomPubLateReader; }
/* DOM_PUB_NEG=late_alloc: the slot read and checked first, then (once) a wait until r's epoch k + 2 claim
   has decided alloc[k & 1], then the counters: the order the window forbids. */
uint64_t DomPubLateSum(const DomRecord* r) {
  uint64_t l, tags, t;
  for (;;) {
    l = Ld(&gDomExact), tags = Ld(&r->pub_ep), t = 0;
    if (l != 0 && static_cast<uint32_t>(tags) == static_cast<uint32_t>(l)) t = Ld(&r->traced[0]);
    else if (l != 0 && static_cast<uint32_t>(tags >> 32) == static_cast<uint32_t>(l)) t = Ld(&r->traced[1]);
    if (Ld(&gDomExact) == l && Ld(&r->pub_ep) == tags) break;
  }
  const uint64_t k = gDomPubLateEpoch, want = (static_cast<uint32_t>(k + 3) & ~kAepDone) | kAepDone;
  if (l <= k + 1) {
    gDomPubLateReader = nullptr;
    while (AepOf(Ld(&r->alloc_ep), k) != want && Ld(&gDomEpoch) <= k + 4) cpu_relax();
  }
  const uint64_t a0 = Ld(&r->alloc[0]), a1 = Ld(&r->alloc[1]), h = Ld(&r->held);
  return t + (a0 >> 63 != 0 ? 0 : a0) + (a1 >> 63 != 0 ? 0 : a1) + h;
}
#endif
#if defined(KRAKEN_DOM_PUB_NEG) && KRAKEN_DOM_PUB_NEG == 9
// DOM_PUB_NEG=retest_no_traced: the re-test's sum without the traced slot.
uint32_t DomPubOverNoTraced(const DomRecord* r) {
  const uint64_t a0 = Ld(&r->alloc[0]), a1 = Ld(&r->alloc[1]);
  const uint64_t s = (a0 >> 63 != 0 ? 0 : a0) + (a1 >> 63 != 0 ? 0 : a1) + Ld(&r->held);
  const uint64_t b = Ld(&r->budget), res = Ld(&r->reserved);
  return s > b || res > b - s ? 1 : 0;
}
#endif
#endif

#if defined(KRAKEN_ALLOC_FAST_DOM_WIDE)
/* ALLOC_FAST_NEG=dom_wide (a test build): SccRtAllocFast's window widened by 4000 pauses
   (alloc_fast_x64.asm), their TSC length printed (Q-POS's premise: the window shorter than the interrupt spacing
   the rseq line reports). Once, at DomainInit, before any unit thread. */
extern uint64_t gTicksPerUsec;  // stub_x64.cc
namespace {
uint64_t PauseTicks(uint32_t n) {
  const uint64_t t0 = rdtsc();
  for (uint32_t i = 0; i < n; ++i) __builtin_ia32_pause();
  return rdtsc() - t0;
}
}  // namespace
void DomAllocFastWindowInit() {
  const uint64_t t = PauseTicks(4000);
  DisplayString("alloc fast: wide window ");
  DisplayUint64(t);
  DisplayString(" ticks, ");
  if (gTicksPerUsec != 0) {
    DisplayUint64(t * 1000 / gTicksPerUsec);
    DisplayString(" ns\n");
  } else {
    DisplayString("rate unknown\n");
  }
}
#endif

#if defined(KRAKEN_DOM_RETURN_TEST) && KRAKEN_DOM_RETURN_TEST
/* DOM_RETURN_TEST's entry points (dom_return_selftest_x64.cc): admissions to a record made through the
   admission writer itself (Ready, Admit; ClaimHalf and DecideHalf, which Ready runs). */
// One admission of n bytes to r, as a refill's: the epoch it was made under.
uint64_t DomRetTestAdmit(DomRecord* r, uint64_t n) {
  uint32_t aep;
  const uint64_t e = Ready(r, &aep);
  const uint64_t fl = IrqSaveCli();
  if (!Admit(r, DomAllocWord(r, e), 0, n)) PANIC("dom ret test: a test admission was refused");
  IrqRestore(fl);
  return e;
}
// Ready's claim alone, at the current epoch (retried until claimed): the epoch claimed, undecided.
uint64_t DomRetTestClaim(DomRecord* r) {
  for (;;) {
    const uint64_t e = Ld(&gDomEpoch);
    uint64_t w = Ld(&r->alloc_ep);
    const uint64_t fl = IrqSaveCli();
    const bool won = Ld(&gDomEpoch) == e && ClaimHalf(r, &w, e);
    IrqRestore(fl);
    if (won) return e;
  }
}
// Ready's decision for the claim of epoch e.
void DomRetTestDecide(DomRecord* r, uint64_t e) {
  const uint64_t fl = IrqSaveCli();
  DecideHalf(r, e);
  IrqRestore(fl);
}
// alloc_ep's half p and alloc[p].
void DomRetTestWord(const DomRecord* r, uint64_t p, uint64_t out[2]) {
  out[0] = AepOf(Ld(&r->alloc_ep), p);
  out[1] = Ld(&r->alloc[p & 1]);
}
#endif

// The root domain at the report: what it is charged (its brake sum: the last exact publication's traced bytes,
// its allowance words and held) and what its children's carves reserve, against its budget (DomainInit).
void DomRootReport() {
  const DomRecord* r = DomRoot();
  if (r == nullptr) return;
  DisplayString("domains: root at the report: charged ");
  DisplayUint64(DomBrakeSum(r));
  DisplayString(", reserved ");
  DisplayUint64(OrdLoad64(&r->reserved));
  DisplayString(", budget ");
  DisplayUint64(OrdLoad64(&r->budget));
  DisplayString("\n");
}
