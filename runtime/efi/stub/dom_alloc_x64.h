/*
 * Kraken EFI stub, x86-64: memory domains, step K4: the allocation counters and the brake. Built only
 * with KRAKEN_DOMAINS=1; without it every hook below expands to exactly the tokens its line held
 * before, so no object changes.
 *
 * Admission is lazy charge-ahead, per CPU (dom_alloc_x64.cc): each CPU keeps the charge record (the
 * running thread's ACTING domain, else its HOME), the bump pointer at the last refill (base), the soft
 * end, the allowance and the parity the allowance was charged to. 1. Switch-in (the dispatch,
 * DomAllocSwitch) sets an EMPTY allowance
 *    (soft end = bump); switch-out refunds (allowance - used) to the saved parity: one atomic, none
 *    when nothing was charged ahead.
 * 2. A bump past the soft end is the refill (irqs masked): ONE atomic on
 *    alloc[e], + (used - old allowance + new allowance), with the room test on the new value.
 *    Allowance = min(slab left, max(4 KiB, room / nc), room), room = budget - brake sum - reserved
 *    read fresh, nc = the CPUs up. An object larger than that takes exactly its size if the room holds
 *    it; an object of kDomLargeBytes or more skips the allowance and is a check-and-add of its size.
 * 3. Room short: the brake. The record's request-cycle bit (hdr bit 9) is
 *    set and the refill returns SHORT_BUDGET from its one return point; SccRtAlloc then ends the unit
 *    with the heap abort, as when the global budget is crossed. That abort is interim, until K8's
 *    cycles and the build-exit decision give the slow path its wait; the "SHORT_BUDGET since" word is
 *    neither written nor read here.
 * 4. Check-and-add (thread slots and stacks): one atomic
 *    on held (thread memory, never reset), fence, re-test against the brake sum. A new thread's slot
 *    and first stack are charged to its HOME (today the spawner's HOME, K3; K10's spawn target later);
 *    stack growth (stack_take, grow, a tier-2 commit) to the growing thread's HOME, inside a build
 *    too. Each charge is recorded with its record, per slot (TCB word 504), per tier-1 pool range (a
 *    table by granule) and per tier-2 reservation (TCB word 496), and refunded to that record when the
 *    range goes back. Slots are never reused, so a slot's charge stays until then.
 * 5. A refill, or a thread charge, of a thread whose HOME is not ALIVE is
 *    the kill path (DomParkKilled, K5); a refused spawn charges nothing (the K5 spawn guard runs
 *    first).
 * alloc[e] and reserved are two words: each admission stores, fences and re-tests the sum (and K2's
 * Reserve does the same), so a refill and a carve racing cannot both pass on the other's old value.
 * AArch64 obligation (a64 twin): the refill and refund atomics are LDADD / CAS (LSE), and the
 * store-fence-retest pairs need DMB ISH between the store and the re-read.
 */
#ifndef KRAKEN_EFI_DOM_ALLOC_X64_H_
#define KRAKEN_EFI_DOM_ALLOC_X64_H_

#include <stdint.h>  // clang's own header

/* devmem's PoolTake charge: none, with DOMAINS or without (device memory's
   budget is the pool, devmem_x64.h); K4_NEG=pool_charge (2), the negative
   control, charges the running thread's domain, as K4 first did. */
#if defined(KRAKEN_K4_NEG) && KRAKEN_K4_NEG == 2
bool DomNegPoolCharge(uint64_t bytes);
#define KRAKEN_DOM_POOL_CHARGE(bytes) DomNegPoolCharge(bytes)
#else
#define KRAKEN_DOM_POOL_CHARGE(bytes) true
#endif

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
struct SccTcb;
struct Cpu;
constexpr uint64_t kDomLargeBytes = 64 * 1024;   // and up: check-and-add, no allowance
constexpr uint64_t kDomAllowanceFloor = 4096;    // f, the refill's floor
/* The kernel's TCB words (SccTcb::kernel_spare2[i], TCB 464 + 8 i; the
   offsets are asserted in dom_alloc_x64.cc): K5's deferred-free link and
   its in-kill flag, K9's group word, K10's spawn target, and K4's stack
   and slot charge records (a domain name word). */
constexpr unsigned kDomDeferWord = 0;        // 464
constexpr unsigned kDomFlagsWord = 1;       // 472: the kernel's flags word (domain_x64.h, kDomInKill)
constexpr unsigned kDomGroupWord = 2;        // 480 (K9)
constexpr unsigned kDomSpawnTargetWord = 3;  // 488 (K10)
constexpr unsigned kDomStackWord = 4;        // 496: a tier-2 stack's charge record
constexpr unsigned kDomSlotWord = 5;         // 504: the TCB slot's charge record
enum DomAdmit : uint32_t {
  kDomAdmitOk = 0,
  kDomAdmitShortBudget = 1,  // the room test failed: the brake (rc set)
  kDomAdmitDying = 2,        // the charged thread is a victim: the kill path
};
/* SccRtAlloc's charge: the domain's admission of the object's 16-rounded
   bytes (the slab moves by them, runtime_x64.h); false: the heap abort. There is no
   global charge: the slab's limit is the heap budget. */
bool DomAllocCharge(uint64_t h, uint64_t k, uint64_t u);
/* Device-pool memory (devmem's PoolTake) is never charged to a domain:
   pools count against their own static capacity, never a heap budget
   (fixed pools), and the marker never traces them. */
/* The dispatch of t on this CPU (nullptr: idle), irqs masked: refunds the
   allowance, then the charge record := t's ACTING, else HOME. */
void DomAllocSwitch(Cpu& c, SccTcb* t);
/* The same for the running thread after its ACTING changed (K10's build
   entry and exit; the self-test). */
void DomAllocRepoint();
/* A check-and-add of bytes for a thread slot or stack, to the charge
   domain; *rec := the record to refund to (0: nothing charged). */
uint32_t DomThreadCharge(uint64_t bytes, uint64_t* rec);  // a new thread's: its HOME
/* A thread slot's charge: the slot's committed pages,
   SlotPages() x 4 KiB, not the window's stride (kSlotStride): the spawn's
   charge, its give-back (DomSlotTaken) and the slot's record all use it. */
uint64_t DomSlotChargeBytes();
uint32_t DomGrowCharge(uint64_t bytes, uint64_t* rec);    // growth: the thread's HOME
/* Refused: the kill path (DomParkKilled) for a victim, else the unit's
   abort of that kind (interim, as the heap's). */
[[noreturn]] void DomChargeRefused(uint32_t why, uint64_t abort_kind, uint64_t ret);
void DomSlotTaken(SccTcb* t, uint64_t rec);                  // t nullptr: the charge back
void DomSegTaken(uint64_t base, uint64_t size, uint64_t rec);  // base 0: the charge back
void DomSegRefund(uint64_t base, uint64_t size);  // a pool range's release (under the pool's lock, or after a class-0 range's claim)
/* The charge words' table (dom_alloc_x64.cc), like gLive (stack_x64.h): DomSegReserve reserves its
   addresses for the pool's granules (StackPoolInit); DomSegCover maps its pages to cover granules
   [0, g) and says whether they do (StackPoolTake, under the pool's lock, before the cursor hands out
   a granule below g). */
void DomSegReserve(uint64_t granules);
bool DomSegCover(uint64_t g);
uint64_t DomSegGranules();  // the granules the charge table covers now (only grows)
/* A tier-2 commit for want bytes below top (Tier2Commit's sizes): the pages beyond those charged
   (t2_charge.cur, which a reused reservation's bytes start) charged to the reservation's record;
   refused: DomChargeRefused. */
void DomT2Grow(SccTcb* t, uint64_t top, uint64_t committed_lo, uint64_t want, uint64_t ret);
uint32_t DomT2GrowCharge(SccTcb* t, uint64_t top, uint64_t committed_lo, uint64_t want);  // DomT2Grow's, the refusal returned
void DomT2Undo(SccTcb* t);  // the commit failed: DomT2Grow's charge back
/* A tier-2 take (stack_x64.cc, GrowOnKernelStack): home, the running thread's HOME name (0: none);
   the take's charge, c bytes less the w a reused reservation of home's already carries (TakeReservation),
   to HOME; *rec the record that then pays for the pages (home with nothing more to charge). */
uint64_t DomGrowHome();
uint32_t DomT2TakeCharge(uint64_t c, uint64_t w, uint64_t home, uint64_t* rec);
/* A move's trial charge (stack_x64.cc, TakeMove): bytes on HOME's held by CheckAndAdd alone. Admitted: *rec = home,
   counted as a thread charge. Not admitted (kDomAdmitShortBudget): nothing touched, no brake, no t_brakes, no
   drain, since the caller then makes the take's own charge. A victim's take is the kill path (kDomAdmitDying). */
uint32_t DomT2TryCharge(uint64_t home, uint64_t bytes, uint64_t* rec);
void DomT2Charged(SccTcb* t, uint64_t rec, uint64_t bytes, uint64_t reused);  // the reservation's charge record
/* A tier-2 reservation given back (its release, or its take's failed commit): the charge moves to the
   reservation's word with its pages, so nothing is refunded and nothing can fail. DomT2Moving checks
   that t2_charge.cur is max(committed, t2_reused) and gives the word's {rec, bytes}; DomT2Moved clears
   the TCB's word after the reservation's holds the charge (a reader never sees neither name it). */
void DomT2Moving(SccTcb* t, uint64_t committed, uint64_t* rec, uint64_t* bytes);
void DomT2Moved(SccTcb* t);
/* A reservation word's charge back (stack_x64.cc: its trim or drain, after the frames are free):
   word is the reservation's word, for K7BR_PROBE's order check (refund first, clear after). */
void DomResRefund(uint64_t rec, uint64_t bytes, const uint64_t* word);
/* A spawn's stack charge (KRAKEN_DOM_SPAWN_STACK): DomThreadCharge's, drained and retried once on a
   short budget as every stack charge is (StackDrainRec). */
uint32_t DomSpawnStackCharge(uint64_t bytes, uint64_t* rec);
uint64_t DomStackPoolBase();                  // stack_x64.cc
void DomSpawnGuard(SccTcb* self);
void DomAllocReport();
#if defined(KRAKEN_LOS) && KRAKEN_LOS
/* LOS=1 (runtime_x64.cc HeapCpuLos; heap_x64.h, L): a large object's charge, the exact check-and-add a
   stack takes (L objects are far above kDomLargeBytes), to the running thread's charge domain; *rec := the
   record (0: nothing charged). Its word, by the object's first 2 MiB page index i in L (gDomLos, one entry
   per page of L; only a slot's first page's is used): DomLosTaken stores rec before the publish (a PANIC if
   the word is not 0), DomLosRefund refunds then clears it at the release (DomSegRefund's order), between
   HeapLosHold and HeapLosRetire. Each entry has one writer at a time: the slot's taker until its publish,
   then the release that won Live -> Held, until its retire (heap_x64.h; nobody can take a Held slot). */
uint32_t DomLosCharge(uint64_t bytes, uint64_t* rec);
void DomLosTaken(uint64_t i, uint64_t rec);
void DomLosRefund(uint64_t i, uint64_t bytes);
#endif
#if defined(KRAKEN_GC_MARKER_TEST) && KRAKEN_GC_MARKER_TEST == 2
/* The marker's phase 2 (marker_dom_x64.cc): f(name) for every nonzero stack-charge word that is not a
   TCB's (the tier-1 pool ranges' and each CPU's charge record, and LOS=1's large objects' words);
   dom_k7b_x64.h declares it for K7B. */
void DomK7bChargeWords(void (*f)(uint64_t name));
#endif
#define KRAKEN_DOM_ALLOC_CHARGE(h, k, u) DomAllocCharge(h, k, u)
/* SccRtAlloc's refill moves this CPU to a new block (heap_x64.h): the old
   block's allowance (above its cursor old_cur) goes back to its domain, and
   the new block (from new_start, 0 if none) starts with none. */
void DomAllocBlockNew(uint64_t old_cur, uint64_t new_start);
#define KRAKEN_DOM_BLOCK_NEW(old_cur, new_start) DomAllocBlockNew(old_cur, new_start);
/* AllocBlock::lim (x64.h), this CPU's block, masked: lim := min(v, soft_end), v kept as the heap side's limit (1 call,
   1 load, 2 stores, 1 compare); AllocLimHeap reads it; AllocLimTams: ALLOC_LIM_NEG=tams_raw's raw store. */
struct AllocBlock; void AllocLimSet(AllocBlock* b, uint64_t v);
uint64_t AllocLimHeap(const AllocBlock* b); uint64_t AllocLimHeapOf(uint32_t cpu, const AllocBlock* b);  // ...Of: CPU cpu's
void AllocLimTams(AllocBlock* b, uint64_t v);
#if defined(KRAKEN_ALLOC_LIM_NEG) && KRAKEN_ALLOC_LIM_NEG == 2
/* ALLOC_LIM_NEG=run_raw (a test build): right after a run's refill sets soft_end to the slab (Refill, masked),
   the TAMS un-clamp's raw store (AllocLimTams with this CPU's allowance end), then the audit point. */
uint64_t HeapBudgetEnd();  // heap_budget_x64.h
#define KRAKEN_ALLOC_LIM_NEG_RUN(d, b, slab, run)                          \
  do {                                                                      \
    if ((run) && HeapBudgetEnd() > (slab)) {                                \
      AllocLimTams(const_cast<AllocBlock*>(b), HeapBudgetEnd());            \
      KRAKEN_DOM_AUDIT(d, slab)                                             \
    }                                                                       \
  } while (0);
#else
#define KRAKEN_ALLOC_LIM_NEG_RUN(d, b, slab, run)
#endif
#if defined(KRAKEN_ALLOC_FAST_COLOURS) && KRAKEN_ALLOC_FAST_COLOURS
#define KRAKEN_KABI_ALLOC_TARGET SccRtAllocFast  // alloc_fast_x64.asm: DomAllocCharge's no-refill case in the asm, else SccRtAlloc
#else
#define KRAKEN_KABI_ALLOC_TARGET SccRtAlloc  // the admission is C++ (runtime_x64.h)
#endif
/* The hooks below go at the ends of existing lines; each charge
   declares dom_rec_, which the TAKEN hook after the take reads. */
#define KRAKEN_DOM_SPAWN_SLOT(ret)                                 \
  DomSpawnGuard(CurrentTcb());                                     \
  uint64_t dom_rec_ = 0;                                           \
  if (uint32_t dom_why_ = DomThreadCharge(DomSlotChargeBytes(), &dom_rec_)) \
    DomChargeRefused(dom_why_, kAbortThreads, ret);
#define KRAKEN_DOM_SLOT_TAKEN(t) DomSlotTaken(t, dom_rec_);
#define KRAKEN_DOM_SPAWN_STACK(ret)                                   \
  DomSpawnGuard(CurrentTcb());                                        \
  uint64_t dom_rec_ = 0;                                              \
  if (uint32_t dom_why_ = DomSpawnStackCharge(kSccStackBytes, &dom_rec_)) \
    DomChargeRefused(dom_why_, kAbortStack, ret);
#define KRAKEN_DOM_GROW_CHARGE(size, ret)                 \
  uint64_t dom_rec_ = 0;                                  \
  if (uint32_t dom_why_ = DomGrowCharge(size, &dom_rec_)) \
    DomChargeRefused(dom_why_, kAbortStack, ret);
#define KRAKEN_DOM_SEG_TAKEN(base, size) DomSegTaken(base, size, dom_rec_);
#define KRAKEN_DOM_SEG_REFUND(base, size) DomSegRefund(base, size);
#define KRAKEN_DOM_SEG_RESERVE(granules) DomSegReserve(granules);
#define KRAKEN_DOM_SEG_COVER(g) DomSegCover(g)
#define KRAKEN_DOM_SEG_GRANULES DomSegGranules()
/* The tier-2 take with its charge (stack_x64.cc, TakeCharged): a refusal gives the reservation back with the charge
   it came with (a reuse's {HOME, w}, a move's {F, w}), so no record's bytes are left named by nothing; a unit-end stop
   in a flush wait leaves a move's charge named by the TCB and returns kDomAdmitShortBudget only as the carrier of the
   abort (the abort loses the claim and acks; no refusal is reported). */
#define KRAKEN_DOM_T2_TAKE(tcb, c, res, reused, why, ret)                                          \
  {                                                                                                \
    uint64_t dom_rec_ = 0;                                                                         \
    const uint32_t dom_why_ = TakeCharged(DomGrowHome(), c, &(res), &(reused), &dom_rec_, &(why)); \
    if (dom_why_ == kDomAdmitOk ? (res) != 0 : dom_rec_ != 0) {                                    \
      (tcb)->kernel_spare2[kDomStackWord] = dom_rec_;                                              \
      DomT2Charged(tcb, dom_rec_, c, reused);                                                      \
    }                                                                                              \
    if (dom_why_ != kDomAdmitOk) DomChargeRefused(dom_why_, kAbortStack, ret);                     \
  }
#define KRAKEN_DOM_T2_GIVE_BACK(t, res, committed)               \
  {                                                              \
    uint64_t dom_wr_ = 0, dom_wb_ = 0;                           \
    DomT2Moving(t, committed, &dom_wr_, &dom_wb_);               \
    GiveBackReservation(res, dom_wr_, dom_wb_);                  \
    DomT2Moved(t);                                               \
  }
#define KRAKEN_DOM_T2_GROW(tcb, ts, top, want, ret) DomT2Grow(tcb, top, (ts)->committed_lo, want, ret);
/* thread_init's zeroing of SccThreadStack keeps the slot's charge record
   (alloc_tcb filled it; the slot outlives the zeroing). */
#define KRAKEN_DOM_TS_ZERO(ts)                   \
  do {                                           \
    DomChargeRec dom_sc_ = (ts)->slot_charge;    \
    *(ts) = {};                                  \
    (ts)->slot_charge = dom_sc_;                 \
  } while (0)
#define KRAKEN_DOM_T2_UNDO(tcb) DomT2Undo(tcb),
#else
#define KRAKEN_DOM_ALLOC_CHARGE(h, k, u) true  // no domain; S's groups are the budget (runtime_x64.h)
#define KRAKEN_DOM_BLOCK_NEW(old_cur, new_start)
#define AllocLimSet(b, v) OrdStore64(&(b)->lim, v)  // the heap side's limit is lim itself: the calls as they were
#define AllocLimHeap(b) OrdLoad64(&(b)->lim)  // AllocLimHeapOf: another CPU's block, read plain
#define AllocLimHeapOf(cpu, b) ((b)->lim)
#define AllocLimTams(b, v) OrdStore64(&(b)->lim, v)
#if defined(KRAKEN_COLOURS) && KRAKEN_COLOURS && !(defined(KRAKEN_ALLOC_FAST_COLOURS) && KRAKEN_ALLOC_FAST_COLOURS)
#define KRAKEN_KABI_ALLOC_TARGET SccRtAlloc  // COLOURS=1: the colour at birth is SccRtAlloc's (KRAKEN_COLOUR_BIRTH)
#else
#define KRAKEN_KABI_ALLOC_TARGET SccRtAllocFast  // alloc_fast_x64.asm (runtime_x64.h)
#endif
#define KRAKEN_DOM_SPAWN_SLOT(ret) KRAKEN_DOM_SPAWN_GUARD()
#define KRAKEN_DOM_SLOT_TAKEN(t)
#define KRAKEN_DOM_SPAWN_STACK(ret) KRAKEN_DOM_SPAWN_GUARD()
#define KRAKEN_DOM_GROW_CHARGE(size, ret)
#define KRAKEN_DOM_SEG_TAKEN(base, size)
#define KRAKEN_DOM_SEG_REFUND(base, size)
#define KRAKEN_DOM_SEG_RESERVE(granules)
#define KRAKEN_DOM_SEG_COVER(g) true
#define KRAKEN_DOM_SEG_GRANULES (~uint64_t{0})
#define KRAKEN_DOM_T2_TAKE(tcb, c, res, reused, why, ret) (res) = TakeReservation(&(why)), (void)(reused);
#define KRAKEN_DOM_T2_GIVE_BACK(t, res, committed) GiveBackReservation(res);
#define KRAKEN_DOM_T2_GROW(tcb, ts, top, want, ret)
#define KRAKEN_DOM_T2_UNDO(tcb)
#define KRAKEN_DOM_TS_ZERO(ts) *(ts) = {}
#endif

#include "dom_unit_x64.h"  // DOMAINS K7b: the dom unit carrier hooks (none without DOMAINS)

#endif  // KRAKEN_EFI_DOM_ALLOC_X64_H_
