/*
 * Kraken EFI stub, x86-64: the timer library's kernel-test form (the
 * timer service's claims, slots, nodes, passes and end of pass),
 * TIMER_SELFTEST=4 only (build.sh). One shard per core c: T_c serves the
 * slots its own pass takes (held), test owners stand in for domains.
 *
 * Every word another thread reads or writes (a slot's inbox, due, flags,
 * list, idle_since; a node's fields; the claim block; the core header) is
 * accessed only through a NASM routine (ord_x64.asm, smp_ord_x64.asm,
 * timer_lib_x64.asm), one call per access; the steps whose loads must
 * follow a fence are whole routines (timer_lib_x64.asm). T_c's held table,
 * its clock and its scan list are T_c's own.
 *
 * The clock (TIMER.md 5.3): clock_c starts at 0 and changes only by adding
 * the returns of alarm_rearm (K1, slot 54), so it is the kernel's running
 * total S for T_c: never ahead of real time, and under 1 us behind it after
 * a return below the cap. A pass exchanges every held slot's inbox into the
 * slot's own `fresh` word first (5.2 step 2b), then reads the clock
 * (step 2c: rearm(NONE) until a return below the cap), then merges, so each
 * node's deadline is stamped from a clock reading taken after its exchange,
 * plus 1 us for the floor.
 */
#include "timer_lib_x64.h"

#include "debug.h"        // DisplayString
#include "ord_x64.h"      // OrdLoad64, OrdFetchOr64, OrdFetchAnd64, Xchg64, Cas64, OrdStore64, Xadd64
#include "smp_ord_x64.h"  // LfenceRdtsc (test: the TSC after a rearm)
#include "x64.h"          // rdtsc

#if !defined(KRAKEN_TIMER_SELFTEST) || KRAKEN_TIMER_SELFTEST != 4
#error "build with runtime/efi/build.sh TIMER_SELFTEST=4"
#endif

extern uint64_t gTicksPerSecond;  // stub_x64.cc (CalibrateTicks)

TlCore gTlCore[kTlCores];
TlOwner gTlOwner[kTlMaxOwners];
TlClaim gTlBlock[kTlMaxOwners][kTlCores];
TlStats gTlStats;
uint64_t gTlHomeCalls;
uint64_t gTlHold, gTlHeldAt, gTlHoldSlot, gTlHoldLeft, gTlHoldStamp;
uint64_t gTlPadUs;
uint64_t gTlWatchNode, gTlFireHook;

namespace {

template <typename Fn>
Fn Rt(uint64_t n) {
  return reinterpret_cast<Fn>(const_cast<void*>(gKabi.routine[n]));
}
using UnparkFn = KRAKEN_SCC_ABI void (*)(uint64_t);
using ParkFn = KRAKEN_SCC_ABI void (*)();
// The running thread's TCB: SccTcb::self at fs:0, as thread_x64.cc's
// CurrentTcb (file-local there).
uint64_t SelfTcb() {
  uint64_t self;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(self));
  return self;
}
using RearmFn = KRAKEN_SCC_ABI int64_t (*)(uint64_t);
using HomeFn = KRAKEN_SCC_ABI uint64_t (*)();

TlNode gNodes[kTlMaxNodes];
TlSlot gSlots[kTlMaxSlots];
uint64_t gNodeNext, gSlotNext;

uint64_t Ld(uint64_t& x) { return OrdLoad64(&x); }
void St(uint64_t& x, uint64_t v) { OrdStore64(&x, v); }
void Bump(uint64_t& x) { Xadd64(&x, 1); }

// Test: true when T_c was held here (it spun until the release).
bool Hold(uint64_t site, const TlSlot* s = nullptr) {
  if (Ld(gTlHold) != site) return false;
  uint64_t only = Ld(gTlHoldSlot);
  if (s != nullptr && only != 0 && only != reinterpret_cast<uint64_t>(s)) return false;
  St(gTlHeldAt, site);
  while (Ld(gTlHold) == site) __asm__ volatile("pause");
  St(gTlHoldLeft, rdtsc());  // the last test-only step: T_c's own code runs after it
  return true;
}

TlSlot* SlotNew(TlOwner* o) {
  uint64_t i = Xadd64(&gSlotNext, 1);
  if (i >= kTlMaxSlots) return nullptr;
  Bump(gTlStats.mints);
  TlSlot* s = &gSlots[i];
  St(s->inbox, 0);
  St(s->list, 0);
  St(s->due, kTlNever);
  St(s->flags, 0);
  St(s->idle_since, 0);
  St(s->fresh, 0);
  St(s->slot_owner, reinterpret_cast<uint64_t>(o));
  return s;
}

// TIMER.md 5.1 step 0 / 4.4: the home core, read once per thread.
uint64_t TlHome(TlOwner* o, TlThread* tw) {
#if defined(KRAKEN_TL_NEG_HOME_IN_TSTATE)
  // TIMER_NEG=home_in_tstate: the home cached per owner (test owner o's
  // slot 0 of a private table), not per thread.
  static uint64_t per_owner[kTlMaxOwners] = {};
  uint64_t k = static_cast<uint64_t>(o - gTlOwner);
  if (per_owner[k] == 0) {
    per_owner[k] = Rt<HomeFn>(kSccRtHomeCore)() + 1;
    Bump(gTlHomeCalls);
  }
  (void)tw;
  return per_owner[k] - 1;
#else
  (void)o;
  if (tw->home_c == ~uint64_t{0}) {
    tw->home_c = Rt<HomeFn>(kSccRtHomeCore)();
    Bump(gTlHomeCalls);
  }
  return tw->home_c;
#endif
}

// TIMER.md 4.2: the owner's claim block, published once (CAS on claims).
TlClaim* Block(TlOwner* o) {
  uint64_t b = Ld(o->claims);
  if (b != 0) return reinterpret_cast<TlClaim*>(b);
  uint64_t mine = reinterpret_cast<uint64_t>(gTlBlock[o - gTlOwner]);
  uint64_t seen = Cas64(&o->claims, 0, mine);
  return reinterpret_cast<TlClaim*>(seen == 0 ? mine : seen);
}

// TIMER.md 4.6: the lazy mint. The slot this thread pushes into, or null (else).
TlSlot* Current(TlOwner* o, uint64_t c) {
  for (;;) {
    TlClaim* blk = Block(o);
    uint64_t cur = Ld(blk[c].cur);
    if (cur != 0 && (Ld(reinterpret_cast<TlSlot*>(cur)->flags) & kTlRevoked) == 0)
      return reinterpret_cast<TlSlot*>(cur);
    if (Ld(blk[c].status) == 2) return nullptr;
    TlSlot* s = SlotNew(o);
    if (s == nullptr) return nullptr;
    uint64_t sv = reinterpret_cast<uint64_t>(s);
    if (Cas64(&blk[c].claim, 0, sv) != 0) continue;  // a claim pending on c: drop s, retry
    if (Cas64(&blk[c].cur, cur, sv) != cur) {         // another thread minted first
      OrdFetchOr64(&s->flags, kTlRevoked);
      continue;
    }
    return s;
  }
}

// A delay of d_us in TSC ticks, rounded up (as K1's AlarmTicks).
uint64_t AlarmTicksOf(uint64_t d_us) {
  uint64_t q = d_us / 1000000, r = d_us % 1000000;
  return q * gTicksPerSecond + (r * gTicksPerSecond + 999999) / 1000000;
}

uint64_t NodeNext(uint64_t n) { return Ld(reinterpret_cast<TlNode*>(n)->next); }
void SetNext(uint64_t n, uint64_t v) { St(reinterpret_cast<TlNode*>(n)->next, v); }
uint64_t Deadline(uint64_t n) { return Ld(reinterpret_cast<TlNode*>(n)->deadline); }
bool Cancelled(uint64_t n) { return Ld(reinterpret_cast<TlNode*>(n)->cancelled) != 0; }

// The sorted insert of node n (deadline dl) into the list at head.
uint64_t InsertSorted(uint64_t head, uint64_t n, uint64_t dl) {
  if (head == 0 || dl < Deadline(head)) {
    SetNext(n, head);
    return n;
  }
  uint64_t p = head;
  while (NodeNext(p) != 0 && Deadline(NodeNext(p)) <= dl) p = NodeNext(p);
  SetNext(n, NodeNext(p));
  SetNext(p, n);
  return head;
}

// TIMER.md 5.2 step 3: the chain x taken from the slot's `fresh` word
// merged into the list at head (deadline = stamp + wait, 5.3: stamp is
// clock + 1, the clock read after x's exchange), cancelled nodes dropped as
// they are met (a cancelled node is never kept), then every node due at
// clock popped and its waiter unparked.
uint64_t Serve(uint64_t head, uint64_t x, uint64_t stamp, uint64_t clock) {
  while (x != 0) {
    uint64_t n = x;
    x = NodeNext(x);
    if (Cancelled(n)) {
      Bump(gTlStats.dropped_cancelled);
      continue;
    }
    uint64_t dl = stamp + Ld(reinterpret_cast<TlNode*>(n)->wait);
    St(reinterpret_cast<TlNode*>(n)->deadline, dl);
    St(reinterpret_cast<TlNode*>(n)->merged_tsc, rdtsc());
    head = InsertSorted(head, n, dl);
  }
  while (head != 0 && Cancelled(head)) {
    head = NodeNext(head);
    Bump(gTlStats.dropped_cancelled);
  }
  for (uint64_t p = head; p != 0;) {
    uint64_t q = NodeNext(p);
    if (q != 0 && Cancelled(q)) {
      SetNext(p, NodeNext(q));
      Bump(gTlStats.dropped_cancelled);
    } else {
      p = q;
    }
  }
  while (head != 0 && Deadline(head) <= clock) {
    TlNode* n = reinterpret_cast<TlNode*>(head);
    head = NodeNext(head);
    if (uint64_t hook = Ld(gTlFireHook); hook != 0 && reinterpret_cast<uint64_t>(n) == Ld(gTlWatchNode)) {  // test hook
      if (uint64_t more = reinterpret_cast<TlFireHook>(hook)(reinterpret_cast<uint64_t>(n)); more != 0) {
        uint64_t dl = Ld(n->deadline) + more;
        St(n->deadline, dl);
        head = InsertSorted(head, reinterpret_cast<uint64_t>(n), dl);
        continue;
      }
    }
    // The waiter re-checks fired_tsc after every return from park (TIMER.md
    // 5.1 Permits); the stamp is stored before the unpark's release store
    // of the permit (scc_rt_unpark, runtime_x64.h:542).
    St(n->fired_tsc, rdtsc() | 1);
    Rt<UnparkFn>(kSccRtUnpark)(Ld(n->tid));
    Bump(gTlStats.unparks);
  }
  return head;
}

// T_c's own state (TIMER.md 5.2): the held table and the rescan list.
struct Shard {
  TlSlot* held[kTlMaxHeld];
  uint64_t n_held;
  TlScan scan[3 * kTlMaxHeld + kTlMaxOwners];
};
Shard gShard[kTlCores];

// TIMER.md 5.2 step 2, over the test owners (each owner stands in for a
// registered reg object; this form has no Dir walk).
void Take(Shard& sh, uint64_t c, uint64_t clock) {
  for (uint64_t k = 0; k < kTlMaxOwners; ++k) {
    uint64_t b = Ld(gTlOwner[k].claims);
    if (b == 0) continue;
    TlClaim* blk = reinterpret_cast<TlClaim*>(b);
    uint64_t cl = Ld(blk[c].claim);
    if (cl == 0 || Cas64(&blk[c].claim, cl, 0) != cl) continue;
    TlSlot* s = reinterpret_cast<TlSlot*>(cl);
    if ((Ld(s->flags) & kTlRevoked) != 0) continue;  // a losing mint's slot
    if (sh.n_held == kTlMaxHeld) {                    // FULL
      St(blk[c].status, 2);
      OrdFetchOr64(&s->flags, kTlRevoked);
      continue;
    }
    sh.held[sh.n_held++] = s;
    St(blk[c].status, 1);
    OrdFetchOr64(&s->flags, kTlLinked);
    St(s->idle_since, clock);
    Bump(gTlStats.takes);
  }
}

// Test: clock_c and the TSC around the rearm that made it, for the self-test
// (clock_seq odd while the three change; the reader retries).
void Publish(uint64_t clock, uint64_t before, uint64_t after) {
  Bump(gTlStats.clock_seq);
  St(gTlStats.clock_us, clock);
  St(gTlStats.clock_tsc_before, before);
  St(gTlStats.clock_tsc, after);
  Bump(gTlStats.clock_seq);
}

// TIMER.md 5.2 step 2b: every held slot's inbox exchanged with null, the
// chain kept in the slot's own `fresh` word (null at every step 2b: step 3
// of the same pass empties it). One walk, no kernel call.
void Exchange(Shard& sh) {
  for (uint64_t j = 0; j < sh.n_held; ++j) {
    TlSlot* s = sh.held[j];
    if (Ld(s->inbox) != 0) St(s->fresh, Xchg64(&s->inbox, 0));
  }
}

// TIMER.md 5.2 step 3 over the held slots; builds the rescan list (5.4
// step 4) from T_c's own data only: the held slots' fixed words, and each
// owner's claims pointer word (mode 3, the cell behind it loaded after the
// fence). Returns the earliest pending deadline, kTlNever when none.
uint64_t Scan(Shard& sh, uint64_t c, uint64_t stamp, uint64_t clock, uint64_t* n_scan) {
  uint64_t earliest = kTlNever, m = 0;
  for (uint64_t j = 0; j < sh.n_held;) {
    TlSlot* s = sh.held[j];
    bool work = false;
    uint64_t due0 = Ld(s->due);
    uint64_t head = Ld(s->list);
    uint64_t x = Ld(s->fresh);
    if (due0 <= clock || x != 0) {
      work = true;
      Bump(s->visits);
      St(s->fresh, 0);  // step 3 empties fresh in the pass that filled it
      head = Serve(head, x, stamp, clock);
      St(s->list, head);
      Cas64(&s->due, due0, head != 0 ? Deadline(head) : kTlNever);  // a cancel's due 0 wins
#if defined(KRAKEN_TL_NEG_DOUBLE_VISIT)
      // TIMER_NEG=double_visit: the slot visited a second time in the same pass.
      Bump(s->visits);
      head = Serve(head, 0, stamp, clock);
      St(s->list, head);
#endif
    }
    if (head == 0 && Ld(s->inbox) == 0 && !work && clock - Ld(s->idle_since) >= kTlIdleUs) {  // idle drop
      Hold(kTlHoldBeforeDrop, s);
      if (TlRevokeRecheck(&s->flags, &s->inbox) == 0) {
        Hold(kTlHoldAfterRecheck, s);
        OrdFetchAnd64(&s->flags, ~kTlLinked);
        sh.held[j] = sh.held[--sh.n_held];
        Bump(gTlStats.unlinks);
        Bump(gTlStats.idle_drops);
        continue;
      }
    }
    if (work) St(s->idle_since, clock);
    if (head != 0 && Deadline(head) < earliest) earliest = Deadline(head);
    sh.scan[m++] = TlScan{reinterpret_cast<uint64_t>(&s->inbox), 0, 0, 0};
    sh.scan[m++] = TlScan{reinterpret_cast<uint64_t>(&s->due), 1, 0, 0};
    ++j;
  }
  for (uint64_t k = 0; k < kTlMaxOwners; ++k) {
#if defined(KRAKEN_TL_NEG_PRERESOLVED_CLAIM)
    // TIMER_NEG=preresolved_claim: the claim cell's address resolved now,
    // from the claims pointer as it reads before the fence.
    uint64_t b = Ld(gTlOwner[k].claims);
    if (b != 0) sh.scan[m++] = TlScan{b + TlClaimCellOffset(c), 0, 0, 0};
#else
    sh.scan[m++] = TlScan{reinterpret_cast<uint64_t>(&gTlOwner[k].claims), 3, TlClaimCellOffset(c), 0};
#endif
  }
  St(gTlStats.scans_last, sh.n_held);
  *n_scan = m;
  return earliest;
}

}  // namespace

TlNode* TlNodeNew() {
  uint64_t i = Xadd64(&gNodeNext, 1);
  return i < kTlMaxNodes ? &gNodes[i] : nullptr;
}

uint64_t gTlWHold, gTlWHeldAt, gTlWHoldOwner;

// T_c (TIMER.md 5.2-5.4, 8): parks at once with no alarm; each return from
// park sets armed_c and runs passes until an end of pass finds nothing new.
// A pass: take (step 2), exchange (2b), the clock (2c), scan and merge
// (3), then the end of pass (5.4 step 1: one rearm, the alarm for the
// earliest deadline or none, its return added to the clock).
[[noreturn]] KRAKEN_SCC_ABI void TlTcMain(uint64_t c) {
  TlCore& h = gTlCore[c];
  Shard& sh = gShard[c];
  uint64_t clock = 0;
  // Test diagnostics: the delay of the last alarm (0: none) and the TSC
  // before the clock read it counts from; the TSC around the first rearm
  // (the clock checks, below); the start of the last pass's step 2b while
  // passes follow each other with no park (P, 5.3).
  uint64_t armed_d = 0, armed_from = 0, first_before = 0, first_after = 0, prev_2b = 0;
  for (;;) {
    Rt<ParkFn>(kSccRtPark)();
    uint64_t woke = rdtsc();
    St(gTlStats.wake_tsc, woke);
    {  // L, measured: how late T_c runs after the event that wakes it
      uint64_t cause = ~uint64_t{0};
      if (armed_d != 0) cause = armed_from + AlarmTicksOf(armed_d) - AlarmTicksOf(1);
      uint64_t k = Xchg64(&gTlStats.kick_tsc, 0);
      if (k != 0 && k < cause) cause = k;
      if (cause < woke) {
        uint64_t lat = woke - cause;
        for (uint64_t m = Ld(gTlStats.l_wake); lat > m && Cas64(&gTlStats.l_wake, m, lat) != m;)
          m = Ld(gTlStats.l_wake);
      }
    }
    St(h.armed, 1);
#if defined(KRAKEN_TL_NEG_CLOCK_FULL_DELAY)
    bool after_wake = true;
#endif
    prev_2b = 0;
    for (;;) {
      // Test: after the last rearm, before step 2b. Everything from here to
      // the stamp (step 2b, the clock of step 2c, Publish) is T_c's own
      // work, after gTlHoldLeft; a wait judged from gTlHoldLeft counts it.
      bool held = Hold(kTlHoldPassStart);
#if defined(KRAKEN_TL_NEG_SLOW_PASS_START)
      // TIMER_NEG=slow_pass_start: T_c slow for 50 ms after leaving the
      // hold, before the pass's start and its stamp (outside B).
      for (uint64_t t = rdtsc(); held && rdtsc() - t < AlarmTicksOf(50000);) __asm__ volatile("pause");
#endif
      uint64_t pass_tsc = rdtsc();
      if (Ld(h.tables) == 0) St(h.tables, 1);  // 5.2 step 1 (here the shard's tables are static)
      Bump(gTlStats.passes);
      Take(sh, c, clock);
#if defined(KRAKEN_TL_NEG_MERGE_STALE_CLOCK)
      uint64_t stale = clock;  // TIMER_NEG=merge_stale_clock: the clock from before step 2b
#endif
      Exchange(sh);
      // Step 2c: the clock, read after every exchange of step 2b; past the
      // cap (an idle longer than kAlarmCapUs) until a return below it.
      uint64_t before, after;
      int64_t e;
      do {
        before = rdtsc();
        e = Rt<RearmFn>(kSccRtAlarmRearm)(kAlarmNone);
        after = LfenceRdtsc();  // test: not before the kernel's reading
        if (e < 0) {
          DisplayString("timer lib: alarm_rearm refused\n");
          for (;;) __asm__ volatile("hlt");
        }
        if (first_before == 0) { first_before = before; first_after = after; }
#if defined(KRAKEN_TL_NEG_CLOCK_FULL_DELAY)
        // TIMER_NEG=clock_full_delay: on a wake, the last alarm's whole
        // delay counted instead of the return.
        if (after_wake && armed_d != 0) e = static_cast<int64_t>(armed_d);
        after_wake = false;
#endif
        clock += static_cast<uint64_t>(e);
        if (e == static_cast<int64_t>(kAlarmCapUs)) Bump(gTlStats.cap_returns);
#if defined(KRAKEN_TL_NEG_NO_SAT_LOOP)
        break;  // TIMER_NEG=no_sat_loop: one call, even at the cap
#endif
      } while (e == static_cast<int64_t>(kAlarmCapUs));
      armed_d = 0;
      {  // test: the clock against the TSC around the calls (5.3): never
         // ahead of the real time since the first call, and under 1 us
         // behind it after step 2c
        unsigned __int128 tps = gTicksPerSecond, us = 1000000;
        if (static_cast<unsigned __int128>(clock) * tps > static_cast<unsigned __int128>(after - first_before) * us)
          Bump(gTlStats.clock_ahead);
        if (static_cast<unsigned __int128>(clock + 1) * tps <= static_cast<unsigned __int128>(before - first_after) * us)
          Bump(gTlStats.clock_behind);
        uint64_t b = after - pass_tsc;  // B: the pass's start to its stamp
        for (uint64_t m = Ld(gTlStats.b_max); b > m && Cas64(&gTlStats.b_max, m, b) != m;) m = Ld(gTlStats.b_max);
        if (prev_2b != 0) {  // P: the last pass's step 2b to this stamp
          uint64_t pp = after - prev_2b;
          for (uint64_t m = Ld(gTlStats.p_max); pp > m && Cas64(&gTlStats.p_max, m, pp) != m;) m = Ld(gTlStats.p_max);
        }
        prev_2b = pass_tsc;
      }
      if (held) St(gTlHoldStamp, after);  // test: the TSC of this pass's stamp, after a pass-start hold
      Publish(clock, before, after);
      uint64_t stamp = clock + 1;  // 5.3: the floor of the reading, plus 1 us
#if defined(KRAKEN_TL_NEG_MERGE_STALE_CLOCK)
      stamp = stale;
#endif
      uint64_t n_scan = 0;
      uint64_t earliest = Scan(sh, c, stamp, clock, &n_scan);
      if (earliest <= clock) continue;  // already due: another pass (its step 2c rearms)
      // 5.4 step 1: the alarm for the earliest deadline, or none.
      for (uint64_t pad = Xchg64(&gTlPadUs, 0), t = rdtsc(); pad != 0 && rdtsc() - t < AlarmTicksOf(pad);)
        __asm__ volatile("pause");  // test: a pass padded before its rearm (rearm_target_now)
      uint64_t d = earliest != kTlNever ? earliest - clock : kAlarmNone;
      uint64_t before1 = rdtsc();
      e = Rt<RearmFn>(kSccRtAlarmRearm)(d);
      uint64_t after1 = LfenceRdtsc();
      if (e < 0) {
        DisplayString("timer lib: alarm_rearm refused\n");
        for (;;) __asm__ volatile("hlt");
      }
#if !defined(KRAKEN_TL_NEG_CLOCK_DROP_PASS)
      clock += static_cast<uint64_t>(e);  // TIMER_NEG=clock_drop_pass drops this return
#endif
      if (e == static_cast<int64_t>(kAlarmCapUs)) Bump(gTlStats.cap_returns);
      {
        unsigned __int128 tps = gTicksPerSecond, us = 1000000;
        if (static_cast<unsigned __int128>(clock) * tps > static_cast<unsigned __int128>(after1 - first_before) * us)
          Bump(gTlStats.clock_ahead);
      }
      Publish(clock, before1, after1);
      uint64_t ue = static_cast<uint64_t>(e);
      uint64_t bound = 0;
      if (d != kAlarmNone) {
        if (d <= ue) continue;  // the deadline passed during the pass: another pass
        bound = d - ue;         // the time still to go (an inserter's wake test compares w/8 with it)
        armed_d = d;
        armed_from = before;  // the alarm counts from step 2c's clock (S before this call)
        St(gTlStats.arm_tsc, after1);
        St(gTlStats.arm_d, d);
      }
#if defined(KRAKEN_TL_NEG_BOUND_INF_IDLE)
      if (d == kAlarmNone) bound = uint64_t{1} << 40;  // TIMER_NEG=bound_inf_idle
#elif defined(KRAKEN_TL_NEG_BOUND_STALE_IDLE)
      static uint64_t last = 0;  // TIMER_NEG=bound_stale_idle: idle keeps the last delay
      if (d == kAlarmNone) bound = last; else last = bound;
#endif
      Hold(kTlHoldBeforeEnd);
      if (d == kAlarmNone) Hold(kTlHoldBeforeEndIdle);
      if (TlEndPass(&h.armed, &h.bound, bound, sh.scan, n_scan, clock) < 0) break;  // park
      St(h.armed, 1);
    }
  }
}

bool TlInsert(TlOwner* o, TlThread* tw, uint64_t w_us, TlWaitRec* rec) {
  uint64_t c = TlHome(o, tw);
  TlCore& h = gTlCore[c];
  uint64_t w = w_us < kTlMaxWaitUs ? w_us : kTlMaxWaitUs;
  for (;;) {
    TlSlot* s = Current(o, c);  // step 0: read once (TM1)
    TlNode* n = TlNodeNew();
    if (s == nullptr || n == nullptr) return false;  // else
    if (Ld(gTlWHold) == 1 && Ld(gTlWHoldOwner) == reinterpret_cast<uint64_t>(o)) {
      St(gTlWHeldAt, 1);
      while (Ld(gTlWHold) == 1) __asm__ volatile("pause");
    }
    St(n->wait, w);  // step 1
    St(n->tid, SelfTcb());
    St(n->cancelled, 0);
    St(n->fired_tsc, 0);
    uint64_t nv = reinterpret_cast<uint64_t>(n);
    St(n->push_tsc, rdtsc());  // test: the wait's start, for its lateness
    for (;;) {  // step 2: the push (its LOCK CMPXCHG is step 5's barrier)
      uint64_t old = Ld(s->inbox);
      St(n->next, old);
#if defined(KRAKEN_TL_NEG_PLAIN_PUSH)
      St(s->inbox, nv);  // TIMER_NEG=plain_push: a plain store, no barrier before step 5's loads
      break;
#elif defined(KRAKEN_TL_NEG_PUSH_NOLOCK)
      // TIMER_NEG=push_nolock: CMPXCHG without LOCK (timer_lib_x64.asm): still
      // one instruction on this core, so a preemption cannot split it, but
      // neither atomic nor a barrier against another core.
      if (TlPushCasNoLock(&s->inbox, old, nv) == old) break;
#else
      if (Cas64(&s->inbox, old, nv) == old) break;
#endif
    }
    rec->node = n;
    rec->slot = s;
    rec->c = c;
    uint64_t r = TlInsertTail(&s->flags, &h.armed, &h.bound, w);  // steps 5-6
    if ((r & 1) != 0) {
      Cas64(&gTlStats.kick_tsc, 0, rdtsc());  // test: L's measure
      Rt<UnparkFn>(kSccRtUnpark)(Ld(h.tid));
    }
#if !defined(KRAKEN_TL_NEG_PUSH_NO_RECHECK)
    if ((r & 2) != 0) {  // step 6: revoked; this node may sit in an unlinked slot
      St(n->cancelled, 1);
      continue;
    }
#endif
    return true;
  }
}

void TlAwait(const TlWaitRec* rec) {
  while (Ld(rec->node->fired_tsc) == 0) Rt<ParkFn>(kSccRtPark)();
}

void TlCancel(const TlWaitRec* rec) {
  TlCore& h = gTlCore[rec->c];
  uint64_t r = TlCancelTail(&rec->node->cancelled, &rec->slot->due, &h.armed, &h.bound);
#if !defined(KRAKEN_TL_NEG_NO_CANCEL_WAKE)
  if (r != 0) {
    Cas64(&gTlStats.kick_tsc, 0, rdtsc());  // test: L's measure
    Rt<UnparkFn>(kSccRtUnpark)(Ld(h.tid));
  }
#else
  (void)r;
#endif
}
