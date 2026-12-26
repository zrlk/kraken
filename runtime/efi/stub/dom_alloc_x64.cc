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
#include "heap_x64.h"     // kRunThreshold
#include "ord_x64.h"      // IrqSaveCli, IrqRestore
#include "runtime_x64.h"  // SccTcb, UnitAbort
#include "stack_x64.h"    // kSccStackBytes, kSccStackPoolBytes, kSccStackCapBytes
#include "stat_x64.h"     // StatSum: the thread charges' report counts
#include "thread_x64.h"
#include "windows_x64.h"  // kSlotStride (the walk below)
#include "x64.h"  // Cpu, readgsqword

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
#endif
#if defined(KRAKEN_K7BR_PROBE) && KRAKEN_K7BR_PROBE
/* K7BR_PROBE=1 (build.sh; test-only, DOMAINS=1 DOM_SELFTEST=4): the probe of K7b-R's order (refund FIRST,
   then clear the charge word). DomSegRefund and DomT2Refund arm it with their word (by CPU, with the
   arming thread); DomRecordRefund, before Refund's XADD, reads that word: it must still name the record
   being refunded. A refund made with the word already cleared (the old order) counts as bad. The hook is
   in the refund, not between the two statements, so it holds whatever order they are written in. */
struct K7brArm { const SccTcb* t; const uint64_t* w; uint64_t kind; };
K7brArm gK7brArm[kMaxCpus];
uint64_t gK7brOk[2], gK7brBad[2], gK7brZero[2];  // [0] a pool range's (seg), [1] a tier-2 reservation's
#endif

namespace {
constexpr unsigned kRetries = 4;               // store-fence-retest rounds lost to a racing admission

/* A CPU's allocation words, two 64-byte lines per CPU, indexed by LAPIC id
   (the xAPIC limit, as K5's running[]); touched by this CPU only, with
   interrupts masked (the refill, the dispatch) or inside a routine (never
   preempted). The allowance is [bump, soft_end): charged ahead to
   rec's alloc[parity] and not yet bumped. */
struct alignas(64) DomCpu {
  DomRecord* rec;     // the charge record: the running thread's ACTING, else HOME; nullptr: none
  uint64_t soft_end;  // the allowance's end (soft end = bump: empty)
  uint64_t parity;    // the parity the allowance was charged to
  uint64_t refills, refunds, brakes, large;
  uint64_t t2_pending;  // DomT2Grow's charge, until the commit is done
  uint64_t retries_out;  // admissions that lost every retry to racing admissions (not brakes)
  uint32_t ep, aep;      // the allowance's charge record: R's pub_ep and alloc_ep at the charge
  // The thread charges' report counts (DomRecordCharge, ChargeTo, DomRecordRefund): bumped
  // with Xadd64 on this CPU's record, never with StatAdd, since a preempted thread may finish
  // the add on another CPU; summed by DomAllocReport (stat_x64.h's readers, kStatCpus).
  uint64_t t_charges, t_bytes, t_refunds, t_brakes;
  uint64_t spare[2];
};
static_assert(sizeof(DomCpu) == 128, "two lines per CPU");
DomCpu gDomCpu[kMaxCpus];  // by dense index (Cpu::index)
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

/* The charge record of t at a switch: ACTING, else HOME (raw name words: no
   record-space lookup on the dispatch path; both are set from records). */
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

/* K8 seams: the allocation parity e (flips at each cycle start) and
   alloc[e]@end (saved at the cycle end, after the allowance refunds). No cycle runs
   before K7/K8, so e = 0 and alloc_end = 0. dom_ord_x64.asm's re-test
   (DomAdmitAdd, DomReserveCommit) reads the brake sum as charge_last +
   alloc[0] + alloc[1], which is DomBrakeSum only while both return 0. */
uint64_t Parity() { return 0; }
uint64_t AllocEnd(const DomRecord*) { return 0; }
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
void Refund(DomRecord* r, uint64_t parity, uint64_t n) {
  if (r == nullptr || n == 0) return;
  DomXadd64(DomAllocWord(r, parity), 0 - n);
  if (Lax(r)) GroupRefund(r, n);
}
// The CPU's allowance back: its unbumped bytes to the parity they were charged to.
void Drop(DomCpu& d, uint64_t slab) {
  if (d.soft_end > slab) {
    Refund(d.rec, d.parity, d.soft_end - slab);
    ++d.refunds;
  }
  d.soft_end = slab;
}

/* alloc[e] += add - out, admitted only if brake sum + reserved <= budget
   after it: one LOCK XADD and the re-test after it, in one routine
   (DomAdmitAdd; reserved is another word: K2's Reserve does the same, so
   of a refill and a carve racing at least one sees the other's write and
   backs out). out is bytes of r's
   alloc[e] this CPU gives back in the same atomic (its allowance left). */
bool Admit(DomRecord* r, uint64_t e, uint64_t out, uint64_t add) {
  uint64_t* w = DomAllocWord(r, e);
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
bool CheckAndAdd(DomRecord* r, uint64_t e, uint64_t n) {
  for (unsigned i = 0; i < kRetries; ++i) {
#if KRAKEN_K4_NEG != 1
    if (n > Slack(r)) return false;
#endif
    if (Admit(r, e, 0, n)) {
      if (Lax(r) && GroupDebit(r, n) != kDomAdmitOk) {
        Refund(r, e, n);
        return false;
      }
      return true;
    }
  }
  Xadd64(&Here().retries_out, 1);  // every round lost to a race
  return false;
}

/* The refill, interrupts masked; ONE return point, which
   is the brake's SHORT_BUDGET (rc set) or OK. A victim's refill is the kill
   path (K5: DomParkKilled, never returns). */
static_assert(kRunThreshold >= kDomLargeBytes, "a run is always admitted exactly (BLOCK_KB >= 256)");

uint32_t Refill(uint64_t bytes) {
  uint32_t res = kDomAdmitOk;
  uint64_t fl = IrqSaveCli();
  DomCpu& d = Here();
  const AllocBlock* b = reinterpret_cast<const AllocBlock*>(readgsqword(offsetof(Cpu, alloc_block)));
  uint64_t slab = b->cur;
  uint64_t limit = b->lim;
  SccTcb* self = Self();
  if (DomDoomedRunnable(self)) DomParkKilled(self);
  // SccRtAlloc placed the object first (its Place): either the block holds
  // it, or it is a run of its own (above kRunThreshold, so kDomLargeBytes and
  // up), whose exact bytes are admitted while the block keeps no allowance
  // (what it had goes back first), so that no later object uses bytes
  // admitted for the run. No record (no thread or no domain yet): nothing.
  const bool run = bytes > limit - slab;
  if (d.rec != nullptr) {
#if KRAKEN_DOM_NEG != 7  // DOM_NEG=build_brake_home: the refill stays on the dying D (t7b must FAIL)
    if (!Alive(d.rec)) {
      // ACTING not ALIVE while HOME is (K10's build of a dying D): the
      // refill is HOME's, through HOME's own budget (D [BUILD-EXIT] (b)).
      Drop(d, slab);
      d.rec = ChargeDomain(self);
    }
#endif
    DomRecord* r = d.rec;
    uint64_t e = Parity();
    uint64_t out = d.soft_end > slab ? d.soft_end - slab : 0;
    if (out != 0 && (run || d.parity != e)) {  // charged to the other parity, or a run: back there
      Drop(d, slab);
      out = 0;
    }
    res = kDomAdmitShortBudget;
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
      if (!Admit(r, e, out, a)) continue;
      if (Lax(r)) {
        GroupRefund(r, out);
        if (GroupDebit(r, a) != kDomAdmitOk) {
          Refund(r, e, a);
          d.soft_end = slab;
          break;
        }
      }
#if KRAKEN_DOM_SELFTEST == 4
      // Printed only (the K4 storm's Info line): racy by construction, since another CPU's
      // admission is visible between its add and its back-out (DomAdmitAdd). The storm checks
      // the budget once its threads have joined.
      if (Over(r)) Xadd64(&gDomViolations, 1);
#endif
      d.soft_end = run ? slab : slab + a;  // a run's bytes are spent at once
      d.parity = e;
      d.ep = static_cast<uint32_t>(Ld(&r->pub_ep));  // 0 until K8 publishes
      d.aep = 0;
      ++d.refills;
      if (bytes >= kDomLargeBytes) ++d.large;
      res = kDomAdmitOk;
      break;
    }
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

uint64_t DomBrakeSum(const DomRecord* r) {
  uint64_t e = Parity();
  uint64_t ae = Ld(&r->alloc[e & 1]), ao = Ld(&r->alloc[(e & 1) ^ 1]);
  return Ld(&r->charge_last) + (ae - AllocEnd(r)) + ao;
}

bool DomAllocCharge(uint64_t h, uint64_t k, uint64_t u) {
  // SccRtAlloc's layout (k < 2^28 and u < 2^59 were tested before this call).
  uint64_t n = (h >> 8) & ((uint64_t{1} << 14) - 1);
  uint64_t m = (h >> 22) & ((uint64_t{1} << 14) - 1);
  uint64_t bytes = (8 * (1 + k * (n + m)) + 15) & ~uint64_t{15};
  // bytes > 16 u: SccRtAlloc's fault follows, and the domain admits nothing.
  // The slab moves by 16u (SccRtAlloc), so the allowance is taken in 16u too.
  if (u < (uint64_t{1} << 59) && bytes <= 16 * u) {
    const uint64_t take = 16 * u;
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

void DomAllocSwitch(Cpu& c, SccTcb* t) {
  DomCpu& d = gDomCpu[c.index];
  Drop(d, c.alloc_block->cur);
  d.rec = ChargeRecOf(t);
}

void DomAllocBlockNew(uint64_t old_cur, uint64_t new_start) {
  uint64_t fl = IrqSaveCli();
  DomCpu& d = Here();
  Drop(d, old_cur);
  d.soft_end = new_start;
  IrqRestore(fl);
}

void DomAllocRepoint() {
  uint64_t fl = IrqSaveCli();
  DomCpu& d = Here();
  Drop(d, reinterpret_cast<const AllocBlock*>(readgsqword(offsetof(Cpu, alloc_block)))->cur);
  d.rec = ChargeRecOf(Self());
  IrqRestore(fl);
}

void DomAllocH1Refund() {
  uint64_t fl = IrqSaveCli();
  Drop(Here(), reinterpret_cast<const AllocBlock*>(readgsqword(offsetof(Cpu, alloc_block)))->cur);
  IrqRestore(fl);
}

namespace {
// A check-and-add of bytes to r; *rec := r's name | the parity (names are
// 32-aligned: bit 0 holds it), 0 when nothing was charged.
uint32_t ChargeTo(DomRecord* r, uint64_t bytes, uint64_t* rec) {
  *rec = 0;
  if (r == nullptr || bytes == 0) return kDomAdmitOk;
  uint64_t e = Parity();
  if (!CheckAndAdd(r, e, bytes)) {
    Brake(r);
    Xadd64(&Here().t_brakes, 1);
    return kDomAdmitShortBudget;
  }
  *rec = DomNameOf(r) | (e & 1);
  Xadd64(&Here().t_charges, 1);
  Xadd64(&Here().t_bytes, bytes);
  return kDomAdmitOk;
}

/* Each tier-1 pool range's charge record, by granule (stack_x64.cc's
   gLive[] twin): written at the take, read and cleared at the release
   under the pool's lock. */
constexpr uint64_t kSegGranules = kSccStackPoolBytes / kSccStackBytes;
uint64_t gDomSeg[kSegGranules];
struct DomSegEp {
  uint32_t ep, aep;  // the charged record's pub_ep and alloc_ep at the take
};
DomSegEp gDomSegEp[kSegGranules];
// pub_ep of the record a charge record word names (0 until K8 publishes).
uint32_t PubEp(uint64_t rec) { return rec != 0 ? static_cast<uint32_t>(Ld(&Rec(rec)->pub_ep)) : 0; }
uint64_t* SegOf(uint64_t base) {
  uint64_t pb = DomStackPoolBase();
  if (pb == 0 || base < pb || base - pb >= kSccStackPoolBytes || (base - pb) % kSccStackBytes != 0) return nullptr;
  return &gDomSeg[(base - pb) / kSccStackBytes];
}
}  // namespace

uint32_t DomThreadCharge(uint64_t bytes, uint64_t* rec) {
  SccTcb* self = Self();
  *rec = 0;
  if (DomDoomedRunnable(self)) return kDomAdmitDying;
  return ChargeTo(ThreadChargeDomain(self), bytes, rec);
}

/* Stack growth (stack_take, grow, a tier-2 reservation) is the thread's
   HOME's, inside a build too: the trace charges a stack to HOME. */
uint32_t DomGrowCharge(uint64_t bytes, uint64_t* rec) {
  SccTcb* self = Self();
  *rec = 0;
  if (DomDoomedRunnable(self)) return kDomAdmitDying;
  return ChargeTo(HomeRec(self), bytes, rec);
}

uint64_t DomSlotChargeBytes() { return SlotPages() * 4096; }

void DomSlotTaken(SccTcb* t, uint64_t rec) {
  if (t == nullptr) {
    DomRecordRefund(rec, DomSlotChargeBytes());  // no slot: the charge back
    return;
  }
  t->kernel_spare2[kDomSlotWord] = rec;  // slots are not reused: it stays
  ThreadStackOf(t)->slot_charge = DomChargeRec{PubEp(rec), 0, rec != 0 ? DomSlotChargeBytes() : 0};
}

void DomSegTaken(uint64_t base, uint64_t size, uint64_t rec) {
  uint64_t* w = base != 0 ? SegOf(base) : nullptr;
  if (w == nullptr) {
    DomRecordRefund(rec, size);  // no range: the charge back
    return;
  }
  gDomSegEp[w - gDomSeg] = DomSegEp{PubEp(rec), 0};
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
   is needed: a pool range's is written under the pool's lock (its take
   is stored after the take returns it), a reservation's by its own thread
   or, once reaped, by the deferred free alone. In between, the word still
   names the record: a reclaim then refuses it (it fails closed). */
void DomSegRefund(uint64_t base, uint64_t size) {
  uint64_t* w = SegOf(base);
  if (w == nullptr) return;
#if defined(KRAKEN_K7BR_PROBE) && KRAKEN_K7BR_PROBE
  gK7brArm[ThisCpuIndex()] = K7brArm{Self(), w, 0};
#endif
  const uint64_t rec = Ld(w);
  DomRecordRefund(rec, size);
  DomStore64(w, 0);
}

void DomT2Grow(SccTcb* t, uint64_t top, uint64_t committed_lo, uint64_t want, uint64_t ret) {
  // Tier2Commit's sizes (stack_x64.cc): nc = max(want in pages, 2 c), capped.
  uint64_t c = top - committed_lo;
  uint64_t pw = (want + 4095) & ~uint64_t{4095};
  uint64_t nc = pw > 2 * c ? pw : 2 * c;
  if (nc > kSccStackCapBytes) nc = kSccStackCapBytes;
  if (nc <= c) return;
  uint32_t why = DomDoomedRunnable(t) ? uint32_t{kDomAdmitDying}
                                      : DomRecordCharge(t->kernel_spare2[kDomStackWord], nc - c);
  if (why != kDomAdmitOk) DomChargeRefused(why, kAbortStack, ret);
  Here().t2_pending = nc - c;  // a routine: no preemption until the commit's end
  ThreadStackOf(t)->t2_charge.cur += nc - c;
}

void DomT2Charged(SccTcb* t, uint64_t rec, uint64_t bytes) {
  ThreadStackOf(t)->t2_charge = DomChargeRec{PubEp(rec), 0, rec != 0 ? bytes : 0};
}

void DomT2Undo(SccTcb* t) {
  DomCpu& d = Here();
  DomRecordRefund(t->kernel_spare2[kDomStackWord], d.t2_pending);
  ThreadStackOf(t)->t2_charge.cur -= d.t2_pending;
  d.t2_pending = 0;
}

void DomT2Refund(SccTcb* t, uint64_t bytes) {  // the refund, then the clear (above DomSegRefund)
#if defined(KRAKEN_K7BR_PROBE) && KRAKEN_K7BR_PROBE
  gK7brArm[ThisCpuIndex()] = K7brArm{Self(), &t->kernel_spare2[kDomStackWord], 1};
#endif
  const uint64_t rec = Ld(&t->kernel_spare2[kDomStackWord]);
  ThreadStackOf(t)->t2_charge = DomChargeRec{};
  DomRecordRefund(rec, bytes);
  DomStore64(&t->kernel_spare2[kDomStackWord], 0);
}

uint32_t DomRecordCharge(uint64_t rec, uint64_t bytes) {
  if (DomDoomedRunnable(Self())) return kDomAdmitDying;
  if (rec == 0 || bytes == 0) return kDomAdmitOk;
  if (!CheckAndAdd(Rec(rec), rec & 1, bytes)) {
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
      else if (Ld(a.w) == rec) Xadd64(&gK7brOk[a.kind], 1);
      else Xadd64(&gK7brBad[a.kind], 1);
    }
    a = K7brArm{nullptr, nullptr, 0};
  }
#endif
  if (rec == 0 || bytes == 0) return;
  Refund(Rec(rec), rec & 1, bytes);
  Xadd64(&Here().t_refunds, 1);
}

void DomChargeRefused(uint32_t why, uint64_t abort_kind, uint64_t ret) {
  if (why == kDomAdmitDying) DomParkKilled(Self());
  UnitAbort(abort_kind, ret);
}

void DomAllocReport() {
  uint64_t refills = 0, refunds = 0, brakes = 0, large = 0, retries_out = 0;
  for (const DomCpu& d : gDomCpu) {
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
  DisplayString("\n");
}

#if KRAKEN_K4_NEG == 2
bool DomNegPoolCharge(uint64_t bytes) {
  DomRecord* r = Here().rec;
  return r == nullptr || CheckAndAdd(r, Parity(), bytes);
}
#endif

#if KRAKEN_DOM_SELFTEST == 4
DomRecord* DomTestChargeRec() { return Here().rec; }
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
  for (uint64_t w : gDomSeg) n += w != 0 ? 1 : 0;
  return n;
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
   rule change or an asm mark reader, through the gates owner.
   At the file's end, so that no line moves. */
extern "C" uint64_t gSlotWindowBounds[2];  // runtime_x64.cc
bool DomChargeNames(const DomRecord* r) {
  for (const uint64_t& w : gDomSeg) {
    const uint64_t v = Ld(&w);
    if (v != 0 && Rec(v) == r) return true;
  }
  for (const DomCpu& d : gDomCpu) {
    if (Rec(Ld(reinterpret_cast<const uint64_t*>(&d.rec))) == r) return true;
  }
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
// DOM_RECLAIM_END=charged: the last pool range's charge word made to name r.
void DomTestChargeName(const DomRecord* r) { DomStore64(&gDomSeg[kSegGranules - 1], DomNameOf(r)); }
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

#if defined(KRAKEN_K7B) && KRAKEN_K7B
/* K7B (dom_k7b_x64.h): every nonzero stack-charge word that is not a TCB's, as a record name:
   the tier-1 pool ranges' (gDomSeg) and each CPU's charge record (DomCpu::rec). */
void DomK7bChargeWords(void (*f)(uint64_t name)) {
  for (const uint64_t& w : gDomSeg) {
    const uint64_t v = Ld(&w);
    if (v != 0) f(v & kDomRecordAddrMask);
  }
  for (const DomCpu& d : gDomCpu) {
    const uint64_t v = Ld(reinterpret_cast<const uint64_t*>(&d.rec));
    if (v != 0) f(v & kDomRecordAddrMask);
  }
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
