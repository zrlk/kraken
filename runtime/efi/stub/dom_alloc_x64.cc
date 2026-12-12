/*
 * Kraken EFI stub, x86-64: memory domains: the allocation
 * counters and the brake (dom_alloc_x64.h). Built only with
 * KRAKEN_DOMAINS=1.
 */
#include "dom_alloc_x64.h"

#include <stddef.h>  // clang's own header: offsetof

#include "debug.h"
#include "domain_x64.h"
#include "runtime_x64.h"  // SccTcb, HeapCharge, UnitAbort
#include "stack_x64.h"    // kSccStackBytes, kSccStackPoolBytes, kSccStackCapBytes
#include "thread_x64.h"
#include "windows_x64.h"  // kSlotStride
#include "x64.h"  // Cpu, readgsqword

extern volatile uint64_t gAwakeCpus;  // stub_x64.cc: the CPUs up, the BSP included

// The kernel's TCB words (dom_alloc_x64.h): kill, group, spawn target, charges.
static_assert(offsetof(SccTcb, kernel_spare2) + 8 * kDomDeferWord == 464, "K5 deferred-free link at TCB 464");
static_assert(offsetof(SccTcb, kernel_spare2) + 8 * kDomInKillWord == 472, "K5 in-kill flag at TCB 472");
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

namespace {
constexpr uint64_t kRcBit = uint64_t{1} << 9;  // hdr: request-cycle
constexpr unsigned kRetries = 4;               // store-fence-retest rounds lost to a racing admission

/* A CPU's allocation words, one 64-byte line per CPU, indexed by LAPIC id
   (the xAPIC limit, as the kill's running[]); touched by this CPU only, with
   interrupts masked (the refill, the dispatch) or inside a routine (never
   preempted). The allowance is [bump, soft_end): charged ahead to
   rec's alloc[parity] and not yet bumped. */
struct alignas(64) DomCpu {
  DomRecord* rec;     // the charge record: the running thread's ACTING, else HOME; nullptr: none
  uint64_t soft_end;  // the allowance's end (soft end = bump: empty)
  uint64_t parity;    // the parity the allowance was charged to
  uint64_t refills, refunds, brakes, large;
  uint64_t t2_pending;  // DomT2Grow's charge, until the commit is done
};
static_assert(sizeof(DomCpu) == 64, "one line per CPU");
DomCpu gDomCpu[256];
uint64_t gThreadCharges = 0, gThreadBytes = 0, gThreadRefunds = 0, gThreadBrakes = 0;
uint64_t gHeapCharges = 0, gHeapBrakes = 0;

DomCpu& Here() { return gDomCpu[readgsqword(offsetof(Cpu, lapic_id)) & 0xFF]; }
SccTcb* Self() {
  SccTcb* t;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(t));  // SccTcb::self
  return t;
}
uint64_t IrqSave() {
  uint64_t f;
  __asm__ volatile("pushfq; popq %0; cli" : "=r"(f)::"memory");
  return f;
}
void IrqRestore(uint64_t f) {
  if (f & 0x200) __asm__ volatile("sti" ::: "memory");
}
uint64_t Ld(const uint64_t* p) { return __atomic_load_n(p, __ATOMIC_ACQUIRE); }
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
   thread's HOME. At a spawn that is the spawner's HOME (the new thread
   inherits it). TODO: a spawn into a named domain (DomNewThreadHome). */
DomRecord* HomeRec(const SccTcb* t) {
  uint64_t h = Ld(&t->home);
  return h != 0 ? Rec(h) : nullptr;
}
DomRecord* ThreadChargeDomain(const SccTcb* spawner) { return HomeRec(spawner); }
/* The ONE charge domain of the running thread's own allocations (refills,
   stack growth): ACTING, else HOME; an ACTING not ALIVE while HOME is (a
   build of a dying domain) is HOME's, through HOME's own budget. The
   build-exit decision's branches go here. */
DomRecord* ChargeDomain(const SccTcb* t) {
  DomRecord* r = ChargeRecOf(t);
  if (r != nullptr && !Alive(r)) r = HomeRec(t);
  return r;
}

/* Cycle seams: the allocation parity e (flips at each cycle start) and
   alloc[e]@end (saved at the cycle end, after the allowance refunds). No cycle runs
   before collection, so e = 0 and alloc_end = 0. */
uint64_t Parity() { return 0; }
uint64_t AllocEnd(const DomRecord*) { return 0; }
/* Group seams (the group credit of a LAX member): no-ops until groups exist. */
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
void Brake(DomRecord* r) { __atomic_fetch_or(&r->hdr, kRcBit, __ATOMIC_ACQ_REL); }
void Refund(DomRecord* r, uint64_t parity, uint64_t n) {
  if (r == nullptr || n == 0) return;
  __atomic_fetch_sub(DomAllocWord(r, parity), n, __ATOMIC_ACQ_REL);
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
   after it: one atomic, a full fence, the re-test (reserved is another
   word: carving's Reserve does the same, so of a refill and a carve racing at
   least one sees the other's store and backs out). out is bytes of r's
   alloc[e] this CPU gives back in the same atomic (its allowance left). */
bool Admit(DomRecord* r, uint64_t e, uint64_t out, uint64_t add) {
  uint64_t* w = DomAllocWord(r, e);
  __atomic_fetch_add(w, add - out, __ATOMIC_ACQ_REL);  // mod 2^64: add < out lowers it
  __atomic_thread_fence(__ATOMIC_SEQ_CST);
#if KRAKEN_K4_NEG != 1
  if (add > out && Over(r)) {
    __atomic_fetch_sub(w, add - out, __ATOMIC_ACQ_REL);
    return false;
  }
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
  return false;
}

/* The refill, interrupts masked; ONE return point, which
   is the brake's SHORT_BUDGET (rc set) or OK. A victim's refill is the kill
   path (DomParkKilled, never returns). */
uint32_t Refill(uint64_t bytes) {
  uint32_t res = kDomAdmitOk;
  uint64_t fl = IrqSave();
  DomCpu& d = Here();
  uint64_t slab = readgsqword(offsetof(Cpu, small_alloc_slab));
  uint64_t limit = readgsqword(offsetof(Cpu, small_alloc_slab_limit));
  SccTcb* self = Self();
  if (DomDoomedRunnable(self)) DomParkKilled(self);
  // No record (no thread or no domain yet), or a slab too short for the
  // object (SccRtAlloc's PANIC follows): nothing to admit.
  if (d.rec != nullptr && bytes <= limit - slab) {
    if (!Alive(d.rec)) {
      // ACTING not ALIVE while HOME is (a build of a dying D): the
      // refill is HOME's, through HOME's own budget (D [BUILD-EXIT] (b)).
      Drop(d, slab);
      d.rec = ChargeDomain(self);
    }
    DomRecord* r = d.rec;
    uint64_t e = Parity();
    uint64_t out = d.soft_end > slab ? d.soft_end - slab : 0;
    if (out != 0 && d.parity != e) {  // charged to the other parity: back there
      Drop(d, slab);
      out = 0;
    }
    res = kDomAdmitShortBudget;
    for (unsigned i = 0; r != nullptr && i < kRetries; ++i) {
      uint64_t room = Slack(r) + out;  // this CPU's allowance left is inside the brake sum
      uint64_t a = bytes;              // kDomLargeBytes and up: exactly the object
      if (bytes < kDomLargeBytes) {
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
      if (Over(r)) __atomic_fetch_add(&gDomViolations, 1, __ATOMIC_RELAXED);
#endif
      d.soft_end = slab + a;
      d.parity = e;
      ++d.refills;
      if (bytes >= kDomLargeBytes) ++d.large;
      res = kDomAdmitOk;
      break;
    }
    if (res != kDomAdmitOk && r != nullptr) {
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
  // SccRtAlloc's layout (k < 2^28 was tested before this call).
  uint64_t n = (h >> 8) & ((uint64_t{1} << 14) - 1);
  uint64_t m = (h >> 22) & ((uint64_t{1} << 14) - 1);
  uint64_t bytes = (8 * (1 + k * (n + m)) + 15) & ~uint64_t{15};
  // bytes > 16 u: SccRtAlloc's fault follows, and the domain admits nothing.
  if (u < (uint64_t{1} << 59) && bytes <= 16 * u) {
    uint64_t slab = readgsqword(offsetof(Cpu, small_alloc_slab));
    if (bytes >= kDomLargeBytes || slab + bytes > Here().soft_end) {
      uint32_t why = Refill(bytes);
      if (why != kDomAdmitOk) {
#if KRAKEN_DOM_SELFTEST == 4
        if (gDomBrakeHook != nullptr) gDomBrakeHook(why);
#endif
        return false;  // the heap abort (interim, until cycles and the build-exit decision)
      }
    }
  }
  return HeapCharge(u);
}

bool DomHeapCharge(uint64_t cells, uint64_t bytes) {
  DomRecord* r = Here().rec;
  uint64_t e = Parity();
  if (r != nullptr && !CheckAndAdd(r, e, bytes)) {
    Brake(r);
    __atomic_fetch_add(&gHeapBrakes, 1, __ATOMIC_RELAXED);
    return false;
  }
  if (!HeapCharge(cells)) {
    Refund(r, e, bytes);
    return false;
  }
  if (r != nullptr) __atomic_fetch_add(&gHeapCharges, 1, __ATOMIC_RELAXED);
  return true;
}

void DomAllocSwitch(Cpu& c, SccTcb* t) {
  DomCpu& d = gDomCpu[c.lapic_id & 0xFF];
  Drop(d, reinterpret_cast<uint64_t>(c.small_alloc_slab));
  d.rec = ChargeRecOf(t);
}

void DomAllocRepoint() {
  uint64_t fl = IrqSave();
  DomCpu& d = Here();
  Drop(d, readgsqword(offsetof(Cpu, small_alloc_slab)));
  d.rec = ChargeRecOf(Self());
  IrqRestore(fl);
}

void DomAllocH1Refund() {
  uint64_t fl = IrqSave();
  Drop(Here(), readgsqword(offsetof(Cpu, small_alloc_slab)));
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
    __atomic_fetch_add(&gThreadBrakes, 1, __ATOMIC_RELAXED);
    return kDomAdmitShortBudget;
  }
  *rec = DomNameOf(r) | (e & 1);
  __atomic_fetch_add(&gThreadCharges, 1, __ATOMIC_RELAXED);
  __atomic_fetch_add(&gThreadBytes, bytes, __ATOMIC_RELAXED);
  return kDomAdmitOk;
}

/* Each tier-1 pool range's charge record, by granule (stack_x64.cc's
   gLive[] twin): written at the take, read and cleared at the release
   under the pool's lock. */
constexpr uint64_t kSegGranules = kSccStackPoolBytes / kSccStackBytes;
uint64_t gDomSeg[kSegGranules];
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
   HOME's, inside a build too: a stack is charged to HOME, never ACTING. */
uint32_t DomGrowCharge(uint64_t bytes, uint64_t* rec) {
  SccTcb* self = Self();
  *rec = 0;
  if (DomDoomedRunnable(self)) return kDomAdmitDying;
  return ChargeTo(HomeRec(self), bytes, rec);
}

void DomSlotTaken(SccTcb* t, uint64_t rec) {
  if (t == nullptr) {
    DomRecordRefund(rec, kSlotStride);  // no slot: the charge back
    return;
  }
  t->kernel_spare2[kDomSlotWord] = rec;  // slots are not reused: it stays
}

void DomSegTaken(uint64_t base, uint64_t size, uint64_t rec) {
  uint64_t* w = base != 0 ? SegOf(base) : nullptr;
  if (w == nullptr) {
    DomRecordRefund(rec, size);  // no range: the charge back
    return;
  }
  __atomic_store_n(w, rec, __ATOMIC_RELEASE);
}

void DomSegRefund(uint64_t base, uint64_t size) {
  uint64_t* w = SegOf(base);
  if (w == nullptr) return;
  uint64_t rec = __atomic_exchange_n(w, 0, __ATOMIC_ACQ_REL);
  DomRecordRefund(rec, size);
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
}

void DomT2Undo(SccTcb* t) {
  DomCpu& d = Here();
  DomRecordRefund(t->kernel_spare2[kDomStackWord], d.t2_pending);
  d.t2_pending = 0;
}

void DomT2Refund(SccTcb* t, uint64_t bytes) {
  uint64_t rec = __atomic_exchange_n(&t->kernel_spare2[kDomStackWord], 0, __ATOMIC_ACQ_REL);
  DomRecordRefund(rec, bytes);
}

uint32_t DomRecordCharge(uint64_t rec, uint64_t bytes) {
  if (DomDoomedRunnable(Self())) return kDomAdmitDying;
  if (rec == 0 || bytes == 0) return kDomAdmitOk;
  if (!CheckAndAdd(Rec(rec), rec & 1, bytes)) {
    Brake(Rec(rec));
    __atomic_fetch_add(&gThreadBrakes, 1, __ATOMIC_RELAXED);
    return kDomAdmitShortBudget;
  }
  __atomic_fetch_add(&gThreadCharges, 1, __ATOMIC_RELAXED);
  __atomic_fetch_add(&gThreadBytes, bytes, __ATOMIC_RELAXED);
  return kDomAdmitOk;
}

void DomRecordRefund(uint64_t rec, uint64_t bytes) {
  if (rec == 0 || bytes == 0) return;
  Refund(Rec(rec), rec & 1, bytes);
  __atomic_fetch_add(&gThreadRefunds, 1, __ATOMIC_RELAXED);
}

void DomChargeRefused(uint32_t why, uint64_t abort_kind, uint64_t ret) {
  if (why == kDomAdmitDying) DomParkKilled(Self());
  UnitAbort(abort_kind, ret);
}

void DomAllocReport() {
  uint64_t refills = 0, refunds = 0, brakes = 0, large = 0;
  for (const DomCpu& d : gDomCpu) {
    refills += d.refills;
    refunds += d.refunds;
    brakes += d.brakes;
    large += d.large;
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
  DisplayUint64(gThreadCharges);
  DisplayString(" (bytes ");
  DisplayUint64(gThreadBytes);
  DisplayString("), refunds ");
  DisplayUint64(gThreadRefunds);
  DisplayString(", brakes ");
  DisplayUint64(gThreadBrakes);
  DisplayString("; heap charges ");
  DisplayUint64(gHeapCharges);
  DisplayString(", brakes ");
  DisplayUint64(gHeapBrakes);
  DisplayString("\n");
}

#if KRAKEN_DOM_SELFTEST == 4
DomRecord* DomTestChargeRec() { return Here().rec; }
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
