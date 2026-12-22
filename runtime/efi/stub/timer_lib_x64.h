/*
 * Kraken EFI stub, x86-64: the timer library's kernel-test form:
 * TIMER_SELFTEST=4 (build.sh), timer_lib_x64.cc. Test-only: no production
 * path includes this header. The protocol is the unit-side library's, run
 * by kernel-test threads over test owners (an owner stands in for a domain
 * D: its slots, nodes and claim block are its own allocation), on top of
 * the kernel's K1/K2 routines (alarm_rearm, slot 54; home_core, slot 51)
 * reached through gKabi.
 *
 * Ordering: every shared word is accessed only through a NASM routine:
 * Xchg64, Cas64, OrdStore64, OrdLoad64, OrdFetchOr64, OrdFetchAnd64, or
 * one of the Tl* steps (timer_lib_x64.asm), which hold every store, fence
 * and later load of one protocol step and return values only.
 */
#ifndef KRAKEN_EFI_TIMER_LIB_X64_H_
#define KRAKEN_EFI_TIMER_LIB_X64_H_

#include <stddef.h>  // offsetof (clang's own header)
#include <stdint.h>  // clang's own header

#include "runtime_x64.h"

#if !defined(KRAKEN_TIMER_SELFTEST) || KRAKEN_TIMER_SELFTEST != 4
#error "timer_lib_x64.h: TIMER_SELFTEST=4 only"
#endif

// A slot's flags (TIMER.md 4.3); timer_lib_x64.asm's TL_* equs.
constexpr uint64_t kTlRevoked = 2, kTlLinked = 4;
constexpr uint64_t kTlNever = ~uint64_t{0};  // due: no deadline

// A wait node (TIMER.md 4.3), in the owner's data. fired_tsc is the test's
// stamp of T_c's unpark (written by T_c before it).
struct TlNode {
  uint64_t wait;       // the relative wait, microseconds
  uint64_t deadline;   // clock_c at merge + wait (T_c only)
  uint64_t tid;        // the waiter's TCB
  uint64_t cancelled;  // 0 or 1
  uint64_t next;       // TlNode*, the owner's own link
  uint64_t fired_tsc;  // test: rdtsc at T_c's unpark, 0 before
  uint64_t merged_tsc; // test: rdtsc at T_c's merge of the node
  uint64_t push_tsc;   // test: rdtsc just before the push (the insert's instant)
};

// A slot per (owner, core) (TIMER.md 4.3).
struct TlSlot {
  uint64_t inbox;       // TlNode*, pushed by the owner's threads (CAS)
  uint64_t list;        // TlNode*, T_c only
  uint64_t due;         // clock_c microseconds; kTlNever none; 0 visit now
  uint64_t flags;       // kTlRevoked | kTlLinked
  uint64_t idle_since;  // clock_c, T_c only
  uint64_t slot_owner;  // TlOwner*
  uint64_t visits;      // test: T_c's visits
  uint64_t fresh;       // TlNode*, T_c only: the chain step 2b exchanged out of inbox, emptied by step 3
};
static_assert(sizeof(TlSlot) == 64, "TlSlot: one line");

// One core's entry of the claim block. One-word cells: the test owners
// hold no dptr.
struct TlClaim {
  uint64_t claim;   // TlSlot*, a pending claim, 0 none
  uint64_t status;  // 0 none, 1 taken, 2 refused (written by T_c)
  uint64_t cur;     // TlSlot*, the owner's current slot on this core
};

// A test owner: a domain's stand-in. claims is published lazily, by the
// owner's first wait.
struct TlOwner {
  uint64_t claims;  // TlClaim[kTlCores]*, 0 until the first wait
};

// One core's header (TIMER.md 4.1): one line each.
struct alignas(64) TlCore {
  uint64_t tid;     // T_c's TCB
  uint64_t armed;   // 1 while T_c runs a pass
  uint64_t bound;   // the delay T_c armed, 0 when none
  uint64_t tables;  // 0 until T_c's first wake (5.2 step 1)
};

// The per-thread object (TIMER.md 4.4).
struct TlThread {
  uint64_t home_c;  // ~0: not read yet
};

// A rescan entry of TlEndPass (timer_lib_x64.asm, TL_SCAN_*).
struct TlScan {
  uint64_t addr;  // the word to load after the fence
  uint64_t mode;  // 0 not 0; 1 at most clock; 3 pointer, then +aux
  uint64_t aux;   // mode 3: the cell's offset from the pointer
  uint64_t pad;
};
static_assert(sizeof(TlScan) == 32 && offsetof(TlScan, addr) == 0 && offsetof(TlScan, mode) == 8 &&
              offsetof(TlScan, aux) == 16, "TlScan: timer_lib_x64.asm TL_SCAN_*");
static_assert(kTlRevoked == 2, "timer_lib_x64.asm TL_REVOKED");

extern "C" {
// timer_lib_x64.asm: the protocol's ordering steps.
KRAKEN_SCC_ABI uint64_t TlInsertTail(uint64_t* flags, uint64_t* armed, uint64_t* bound, uint64_t w);
KRAKEN_SCC_ABI uint64_t TlCancelTail(uint64_t* cancelled, uint64_t* due, uint64_t* armed, uint64_t* bound);
KRAKEN_SCC_ABI int64_t TlEndPass(uint64_t* armed, uint64_t* bound, uint64_t d, const TlScan* scan, uint64_t n,
                                 uint64_t clock);
KRAKEN_SCC_ABI uint64_t TlRevokeRecheck(uint64_t* flags, uint64_t* inbox);
}

// The library (timer_lib_x64.cc).
constexpr uint64_t kTlCores = 8;      // header lines: the cores this form can serve
constexpr uint64_t kTlMaxOwners = 16;
constexpr uint64_t kTlMaxHeld = 64;   // N_TS of a test build
constexpr uint64_t kTlMaxWaitUs = kAlarmMaxUs;  // MAX_WAIT_US = rearm's limit
#if defined(KRAKEN_TL_IDLE_US)
constexpr uint64_t kTlIdleUs = KRAKEN_TL_IDLE_US;
#else
constexpr uint64_t kTlIdleUs = 200000;  // a test build's IDLE_US (TIMER.md proposes 10^6)
#endif
// Mode 3's cell offset: claim[c] in the owner's block (TIMER.md 4.2).
constexpr uint64_t TlClaimCellOffset(uint64_t c) { return c * sizeof(TlClaim) + offsetof(TlClaim, claim); }
static_assert(sizeof(TlClaim) == 24 && offsetof(TlClaim, claim) == 0, "TlClaim: the mode 3 stride");

extern TlCore gTlCore[kTlCores];
extern TlOwner gTlOwner[kTlMaxOwners];
extern TlClaim gTlBlock[kTlMaxOwners][kTlCores];
// Counters T_c keeps for the tests (T_c writes them through OrdStore64).
struct TlStats {
  uint64_t passes, wakes_g2, unparks, dropped_cancelled, takes, unlinks, idle_drops, clock_us, scans_last;
  // Test diagnostics: rdtsc after T_c's last rearm that armed and its delay
  // (us), and at T_c's last return from park.
  uint64_t arm_tsc, arm_d, wake_tsc;
  // L as measured (TIMER.md 5.3: interrupt + T_c dispatch latency): kick_tsc
  // is rdtsc at an inserter's or canceller's unpark of T_c (0: none since
  // T_c's last wake); l_wake the largest, since the test last cleared it, of
  // T_c's return from park less the earlier of its alarm's deadline and
  // that unpark (ticks).
  uint64_t kick_tsc, l_wake;
  // The clock (TIMER.md 5.3), checked by T_c against the TSC around its
  // rearm calls: clock_ahead counts readings above the real time since its
  // first call, clock_behind readings after step 2c a whole us or more
  // below it; cap_returns counts returns equal to kAlarmCapUs. b_max: the
  // largest B (a pass's start to its stamp, step 2c), p_max the largest P
  // (a pass's step 2b to the next pass's stamp, with no park between),
  // ticks, since the test last cleared them.
  uint64_t clock_ahead, clock_behind, cap_returns, b_max, p_max;
  // The TSC before (rdtsc) and right after (LfenceRdtsc) the rearm whose
  // return made clock_us; clock_seq is odd while T_c updates the three.
  uint64_t clock_tsc_before, clock_tsc, clock_seq;
  // Slots minted (each lazy mint takes a fresh slot, TIMER.md 4.6).
  uint64_t mints;
};
extern TlStats gTlStats;
extern uint64_t gTlHomeCalls;  // home_core() calls through TlHome (Xadd64)

// Test hooks (timer_lib_selftest_x64.cc): T_c spins at site h while
// gTlHold == h, after storing h into gTlHeldAt; sites 1 and 2 only for the
// slot gTlHoldSlot names (0: any).
constexpr uint64_t kTlHoldBeforeDrop = 1;    // idle drop chosen, before the revoke
constexpr uint64_t kTlHoldAfterRecheck = 2;  // the revoke's re-read saw no push, before the unlink
constexpr uint64_t kTlHoldBeforeEnd = 3;     // the rescan list built, before TlEndPass
constexpr uint64_t kTlHoldPassStart = 4;     // a pass's start: after T_c's last rearm, before step 2b
constexpr uint64_t kTlHoldBeforeEndIdle = 5; // as 3, at an end of pass that armed no alarm
extern uint64_t gTlHold, gTlHeldAt, gTlHoldSlot;
// rdtsc as T_c leaves a hold (it spins there, so after the release it runs
// again only when next scheduled on the core), and the TSC after the clock
// read of the stamp (5.3) of the pass a kTlHoldPassStart hold started.
extern uint64_t gTlHoldLeft, gTlHoldStamp;
// Test: T_c spins gTlPadUs microseconds before its next end-of-pass rearm
// (5.4 step 1), then clears it (one pass padded).
extern uint64_t gTlPadUs;
// Test hook in Serve: when the node gTlWatchNode names falls due, T_c calls
// the function gTlFireHook holds (its address, written and read through
// OrdStore64/OrdLoad64) with it first; a non-zero return (us) moves that
// node's deadline later by as much, and it stays in the list.
using TlFireHook = uint64_t (*)(uint64_t node);
extern uint64_t gTlWatchNode, gTlFireHook;
// Pools (never reused, so a node or slot stays valid memory for T_c).
// 65536 nodes: the self-test's (xc) takes 2400 a core (8 cores: 19200).
constexpr uint64_t kTlMaxNodes = 65536, kTlMaxSlots = 512;
TlNode* TlNodeNew();

// The waiter's hook: TlInsert spins between its slot read (step 0) and its
// push (step 2) while gTlWHold is 1, after storing 1 into gTlWHeldAt; only
// a thread of the owner gTlWHoldOwner names.
extern uint64_t gTlWHold, gTlWHeldAt, gTlWHoldOwner;

// One wait as the waiter keeps it: the node it pushed and the slot it pushed into.
struct TlWaitRec {
  TlNode* node;
  TlSlot* slot;
  uint64_t c;
};
// T_c, core c's service thread (spawned with may_arm); never returns.
[[noreturn]] KRAKEN_SCC_ABI void TlTcMain(uint64_t c);
#if defined(KRAKEN_TL_NEG_PUSH_NOLOCK)
// TIMER_NEG=push_nolock (timer_lib_x64.asm): CMPXCHG without LOCK; the value
// it found at p.
extern "C" KRAKEN_SCC_ABI uint64_t TlPushCasNoLock(uint64_t* p, uint64_t old, uint64_t nv);
#endif
// Insert (TIMER.md 5.1 steps 0-6): w_us from now, for this thread, with a
// fresh node from the pool (and another if the slot shows revoked at step
// 6). False: else (no registration, or the pools are empty); the caller
// re-checks.
bool TlInsert(TlOwner* o, TlThread* tw, uint64_t w_us, TlWaitRec* rec);
// Parks until T_c unparked rec's node (its fired stamp set).
void TlAwait(const TlWaitRec* rec);
// Cancel (TIMER.md 5.1): the node cancelled, its slot visited now; T_c
// unparked when parked with an alarm.
void TlCancel(const TlWaitRec* rec);

#endif  // KRAKEN_EFI_TIMER_LIB_X64_H_
