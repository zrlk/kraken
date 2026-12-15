/*
 * Kraken EFI stub, x86-64: thread stacks for raw units (platform spec §3.4,
 * "Stacks"; scc's Linux runtime in Scc/Lower/Runtime.lean, "The stack pool"
 * and growF, is the reference). The twin of stack_a64.h.
 *
 * A thread's stack is one range [base, top) at a time, which its TCB names
 * (SccTcb::stack_base, stack_top). Ranges come in scc's size classes,
 * kSccStackBytes << k:
 *
 * - Tier 1, the pool: the classes below kStackTier2Bytes come from the
 *   stack pool, kSccStackPoolBytes of addresses in the stack window
 *   (windows_x64.h; thread-private: start.h, "Placement") with one free
 *   list per class and a bump cursor, as scc's pool has. Nothing is
 *   committed at boot: a range the bump cursor hands out is
 *   committed when it is taken, with unit pages (PageAllocForUnit, all
 *   asked for first, all or none: none left outside the reserve is scc's stack
 *   abort), never by a fault. A released range stays committed and goes on
 *   its class's free list, linked through the range's first word; per
 *   granule, gLive records the class of the live range that starts there,
 *   which a release is checked against. A range is not zeroed when it is
 *   handed out again (only the free list's link word is cleared): a
 *   thread's stack is private to it and scc's code reads only stack words
 *   it wrote, but a collector that scans never-written map slots would
 *   need ranges zeroed first (as stack_a64.h says). stack_limit is
 *   base + kSccTcbHeadroom. A thread's first stack is class 0 (AllocThread,
 *   scc_rt_thread_init); scc_rt_stack_take (slot 8) and
 *   scc_rt_stack_release (slot 9) hand out and take back these ranges.
 *
 * - Tier 2, the reservation (commit-by-check): when a
 *   thread first needs kStackTier2Bytes or more, it moves once into a
 *   reservation of its own in the stack window: a guard page, never
 *   mapped, then kSccStackCapBytes of addresses. Its range is then the
 *   whole reservation above the guard page; only the top part is
 *   committed, and stack_limit = committed_lo + kRawStackMargin, so a
 *   frame that would reach below the committed pages fails its prologue
 *   check and calls scc_rt_grow, which commits more (at least doubling the
 *   committed bytes, capped at the reservation) and lowers
 *   stack_limit; the stack never moves again. No page is ever committed by
 *   a fault: a page fault in unit code ends the unit (TrapStub, with
 *   a line saying what the address is: StackFaultWhere). exit_thread gives
 *   the reservation's pages back to the page allocator and the
 *   reservation's addresses to a free list for the next tier-2 thread
 *   (reused).
 *
 * - Growth (scc_rt_grow): a tier-1 thread whose prologue check fails moves
 *   to a range at least twice as large (tier 1) or to its reservation (tier
 *   2), as scc's compiled growF moves on Linux; a tier-2 thread commits.
 *   Past the cap, scc's stack abort; an exhausted pool or no unit pages
 *   left is also the stack abort, as an exhausted pool is on Linux.
 *
 * Pool stacks keep their pages mapped. An unmapped reservation page is
 * invalidated in this CPU's TLB only (INVLPG); a reservation range given
 * back may be taken again with new pages, which is safe only with
 * THREADS_SMP=0 (with THREADS_SMP=1 not handled).
 *
 * The sizes are scc's defaults (Scc/Config.lean, Layout): a raw unit does
 * not carry them, so a unit compiled with other values is not detected yet.
 * Where it would go wrong: a unit with a larger stackBytes would start on a
 * smaller stack than its frames assume; one with another stackCapBytes
 * would abort at the kernel's cap instead of its own (scc_rt_grow); the
 * place to refuse such a unit is the loader, once units carry their
 * layout.
 */
#ifndef KRAKEN_EFI_STACK_X64_H_
#define KRAKEN_EFI_STACK_X64_H_

#include <stdint.h>  // clang's own header

#include "runtime_x64.h"  // KRAKEN_SCC_ABI, SccTcb

/* scc's Layout.stackBytes: a thread's first range, size class 0. */
constexpr uint64_t kSccStackBytes = 16 * 1024;
/* scc's Layout.stackCapBytes: no range is larger. */
constexpr uint64_t kSccStackCapBytes = 64 * 1024 * 1024;
/* scc's Layout.stackPoolBytes: the pool's addresses (committed on demand). */
constexpr uint64_t kSccStackPoolBytes = 512 * 1024 * 1024;
/* The first size that is not tier 1 (spec §3.4's threshold). One constant,
   to be measured again as programs grow. */
constexpr uint64_t kStackTier2Bytes = 256 * 1024;
/* The tier-1 classes: kSccStackBytes << k for k below this. */
constexpr unsigned kStackTier1Classes = 4;
static_assert((kSccStackBytes << kStackTier1Classes) == kStackTier2Bytes);
/* scc's growSlack (Scc/Lower/Runtime.lean:380): bytes left free below the
   frame that did not fit, on top of the headroom (tier 1). */
constexpr uint64_t kSccGrowSlack = 256;
/* scc's growExtra (Scc/Lower/Program.lean): the most bytes the grow stub
   stores below the stack pointer of the frame that did not fit before
   scc_rt_morestack's frame (x86-64: six argument registers, morestack's
   return address and frame pointer, 64; the constant is the larger
   AArch64 one). */
constexpr uint64_t kSccGrowExtra = 96;
/* Defined once: the bytes kept committed below stack_limit at tier 2,
   for the unit's code that runs below the limit without a check. Every
   checked frame ends at or above the limit, and below a checked rsp the
   unit stores at most: a call's return address and the callee's saved
   rbp (16, before the callee's check), then the grow stub's growExtra
   when that check fails, or a routine call's return address (8; the slot
   entries switch to the kernel stack, KRAKEN_KABI_ENTRY_CALL, and
   interrupts run on IST 1). The kernel's routines never run on a unit's
   stack. */
constexpr uint64_t kRawStackMargin = 256;
static_assert(kRawStackMargin >= 16 + kSccGrowExtra && kRawStackMargin >= 8);
static_assert(kRawStackMargin % 16 == 0 && kRawStackMargin < 4096);

/* Reserves the pool's addresses (nothing is committed), sets up its lists,
   and runs its self-test (StackPoolSelfTest). Once, on the BSP, after
   PageAllocInit and before any thread exists. */
void StackPoolInit();
/* The pool's self-test: takes and releases ranges and checks that a released
   range is handed out again, zeroed (a canary written before the release is
   gone), that live ranges are disjoint and that a bad release is refused.
   Prints "stack pool self-test: reused range zeroed yes|NO, failures N"; returns
   whether N is 0. Leaves the pool's lists and cursor as it found them (the
   pages it committed stay committed, for the next ranges). */
bool StackPoolSelfTest();

/* A tier-1 range of `size` bytes (a tier-1 class size), committed and
   zeroed (a range given back is zeroed when it is handed out again), or 0 if
   the pool has none left or its pages are not there outside the reserve
   (nothing changed). Any CPU. */
uint64_t StackPoolTake(uint64_t size);
/* Gives back a range StackPoolTake handed out with the same size; returns
   false (and changes nothing) for anything else. Any CPU. */
bool StackPoolRelease(uint64_t base, uint64_t size);

/* The kernel's per-thread stack state, after the TCB in the TCB's slot
   (ThreadStackOf). `move` says whether the thread's stack is
   being copied (scc_rt_grow, between taking the new range and the switch
   point), from which old range to which new range, by which delta: for a
   collector that will need to know. Today no collection runs while a
   thread is in the stack routines (spec v3.6), so nothing reads it yet. */
enum StackMoveState : uint64_t {
  kStackMoveNone = 0,
  kStackMoveCopying = 1,
};
struct StackMove {
  uint64_t state;  // StackMoveState
  uint64_t old_base, old_top;
  uint64_t new_base, new_top;
  uint64_t delta;  // new_top - old_top, mod 2^64
};
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
/* DOMAINS K10 (domain_x64.h): the thread's
   kernel-held build chain. depth entries of name are the domains of the
   open builds, innermost last; flags bit 0 is NO-BUILD (set
   on the thread itself or inherited at spawn, never cleared). Kernel memory
   in the TCB's slot, zeroed with the rest of SccThreadStack at alloc and
   thread_init; no unit writes it. */
constexpr uint32_t kDomBuildMax = 16;
constexpr uint32_t kDomBuildNoBuild = 1;
struct DomBuildChain {
  uint32_t depth;
  uint32_t flags;
  uint64_t name[kDomBuildMax];
};
static_assert(sizeof(DomBuildChain) == 136, "DomBuildChain: depth, flags, 16 names");
/* A thread charge's record (K8's drop-or-undo rule reads it): the charged
   record's pub_ep and alloc_ep at the charge, and the bytes charged. */
struct DomChargeRec {
  uint32_t ep;
  uint32_t aep;
  uint64_t cur;
};
static_assert(sizeof(DomChargeRec) == 16, "DomChargeRec: ep, aep, cur");
#endif
struct SccThreadStack {
  StackMove move;
  uint64_t moves;  // how many times the stack has moved
  // The thread's tier-2 reservation [reserve_lo, reserve_hi) in the stack
  // window, 0 before its first tier-2 move: a guard page, never mapped, then
  // the stack cap's bytes, of which [committed_lo, reserve_hi) is committed
  // (0 without a reservation); stack_limit is committed_lo +
  // kRawStackMargin.
  uint64_t reserve_lo, reserve_hi;
  uint64_t committed_lo;
  uint64_t commits, commit_pages;  // tier-2 commits by the check, and their pages
  // Growth statistics, printed by StackReport rather than at each move (a
  // line on the serial console costs about 87 us per character, which no
  // routine may spend under K-6): the moves that went to tier 2, the most
  // live bytes, frames and TSC ticks of one move, and the total unlisted
  // slots (frame words no map covers).
  uint64_t tier2_moves;
  uint64_t max_live, max_frames, max_cycles;
  uint64_t unlisted;
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  DomBuildChain build;  // K10 builds; appended, so no offset above moves
  DomChargeRec slot_charge;  // the TCB slot's charge (the record word stays TCB 504)
  DomChargeRec t2_charge;    // the tier-2 stack's charge (the record word stays TCB 496)
#endif
};
/* Bytes from a TCB's address to its SccThreadStack (AllocThread reserves
   them in the TCB's slot): sizeof(SccTcb), rounded up to 64. */
uint64_t ThreadStackOffset();
SccThreadStack* ThreadStackOf(SccTcb* tcb);

/* scc_rt_stack_take(size) (slot 8): a fresh range of a tier-1 class size;
   none left is scc's stack abort (code 3), as on Linux; another size is a
   fault. scc_rt_stack_release(base, size) (slot 9): gives the range back; a
   range the kernel did not hand out with that size is a fault; size 0 gives
   back nothing (what scc_rt_morestack passes after a tier-2 commit). */
KRAKEN_SCC_ABI uint64_t SccRtStackTake(uint64_t size);
KRAKEN_SCC_ABI void SccRtStackRelease(uint64_t base, uint64_t size);

/* scc_rt_grow(fp, need) (slot 10): moves the thread's stack to a larger
   range, or commits more of its tier-2 reservation (stack_x64.cc,
   "scc_rt_grow"); returns (delta, old base, old bytes) in (rax, rdx, rcx),
   (0, 0, 0) after a commit, so it is assembler (runtime.asm), around
   GrowOnKernelStack, which does the work on the CPU's kernel stack. */
extern "C" void SccRtGrow();
extern "C" KRAKEN_SCC_ABI void GrowOnKernelStack(uint64_t fp, uint64_t need, uint64_t* out,
                                                 uint64_t ret);

/* scc_rt_exit_thread's part (thread_x64.cc): gives back t's stack, a pool
   range or its reservation's committed pages and addresses; false (nothing
   changed) if t's range is neither. */
bool ReleaseThreadStack(SccTcb* t);

/* What a faulting address is when it is thread stack memory (TrapStub):
   below the committed pages of the running thread's reservation, its guard
   page, another thread's reservation, the pool, or elsewhere in the stack
   window; nullptr otherwise. Reads only the running thread's TCB (FS base)
   and the pool's bounds; never faults. */
const char* StackFaultWhere(uint64_t cr2);

/* The pool's and the reservations' counts, over every thread. */
struct StackCounts {
  uint64_t live_ranges, free_ranges;  // tier-1 ranges handed out; on the free lists
  uint64_t pool_cursor;               // pool bytes the bump cursor handed out
  uint64_t pool_committed;            // pool bytes committed (only grows)
  uint64_t reservations_live;         // tier-2 reservations held by threads
  uint64_t reservations_made;         // reservations' addresses taken from the window
  uint64_t reservation_pages;         // pages committed in live reservations
  uint64_t moves, tier2_moves, commits, commit_pages;
  // Self-test builds: Lock entries from a thread's own stack with interrupts
  // on (stack_x64.cc, gPoolLock's invariant); 0 otherwise.
  uint64_t lock_thread_stack_if;
};
StackCounts StackGetCounts();

#if KRAKEN_THREAD_SELFTEST == 4
/* THREAD_SELFTEST=4 (thread_selftest_x64.cc). Whether the 4 KiB page at va
   is mapped (a walk that never faults; x64_mmu.cc, IsMapped4k). */
bool StackPageMapped(uint64_t va);
/* Gives t, initialised by scc_rt_thread_init and not yet spawned, a tier-2
   reservation as its stack in place of its pool range: the range given
   back, the reservation's top 32 KiB committed (stack_limit = committed_lo
   + kRawStackMargin), stack_base/top the reservation above its guard page.
   Returns the new top, for scc_rt_spawn. */
uint64_t StackSelfTestTier2(SccTcb* t);
#endif

/* The growth lines at the unit's end: the totals over every thread (moves,
   tier-2 moves, commits and their pages, the pool's committed bytes), then
   the running thread's summary if its stack ever moved: the growth
   statistics, its reservation and its lowest committed page
   (stack_x64.cc). GROW_REPORT=1 (build.sh) also prints one line per move
   from scc_rt_grow itself, as it did before. */
void StackReport();

#endif  // KRAKEN_EFI_STACK_X64_H_
