/*
 * Kraken EFI stub, x86-64: thread stacks for raw units (the platform's
 * "Stacks"; scc's Linux runtime in Scc/Lower/Runtime.lean, "The stack pool"
 * and growF, is the reference). The twin of stack_a64.h.
 *
 * A thread's stack is one range [base, top) at a time, which its TCB names
 * (SccTcb::stack_base, stack_top). Ranges come in scc's size classes,
 * kSccStackBytes << k:
 *
 * - Tier 1, the pool: the classes below kStackTier2Bytes come from the
 *   stack pool, whose addresses are a window of their own (windows_x64.h,
 *   kPoolWindowBase; thread-private: start.h, "Placement"): as many PML4
 *   entries of 512 GiB as StackPoolInit sizes from the memory the page
 *   allocator spans (one per 512 GiB, at least one), so the pool follows
 *   memory: a first stack commits its 16 KiB when it is taken, so memory
 *   runs out before the pool's addresses do. It has one free list per class
 *   and a bump cursor, as scc's pool has. Nothing is
 *   committed at boot: a range the bump cursor hands out is
 *   committed when it is taken, with unit pages (PageAllocForUnit, all
 *   asked for first, all or none: none left outside the reserve is scc's stack
 *   abort), never by a fault. A released range stays committed and goes on
 *   its class's free list, linked through the range's first word; nothing
 *   gives a free range's pages back yet, so after a peak the pool keeps the
 *   peak's live first stacks' 16 KiB each (and larger classes' sizes), which
 *   the stack report shows as "pool committed" and "pool free bytes". Per
 *   granule, gLive records the class of the live range that starts there,
 *   which a release is checked against. gLive (and, with DOMAINS, the
 *   ranges' charge words, dom_alloc_x64.cc) is a table in the upper half's
 *   kernel region (AllocateUpperVirtualAddress): its addresses are reserved
 *   for the whole pool at boot, and its pages are committed with unit pages
 *   (StackMapKeep, one page at a time) when the cursor first reaches the
 *   granules they cover, before the range is handed out; a table page that
 *   cannot be had refuses the take, as a range's own page does (scc's stack
 *   abort at a unit's spawn). scc's Layout.stackPoolBytes (Scc/Config.lean,
 *   512 MiB) is the size of the Linux runtime's pool only: a raw unit
 *   carries no data, so no raw code depends on the pool's size, and nothing
 *   here equals it. A range is not zeroed when it is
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
 *   mapped, then kSccStackCapBytes of addresses. The window holds
 *   2^39 / (4 KiB + 64 MiB), rounded down: 8191 reservations, so at most
 *   8191 tier-2 threads are live at once, a limit of addresses, not of
 *   memory (a reservation the window cannot give is scc's stack abort).
 *   Its range is then the
 *   whole reservation above the guard page; only the top part is
 *   committed, and stack_limit = committed_lo + kRawStackMargin (the margin), so a
 *   frame that would reach below the committed pages fails its prologue
 *   check and calls scc_rt_grow, which commits more (at least doubling the
 *   committed bytes, capped at the reservation) and lowers
 *   stack_limit; the stack never moves again. No page is ever committed by
 *   a fault: a page fault in unit code ends the unit (TrapStub, with
 *   a line saying what the address is: StackFaultWhere). exit_thread gives
 *   the reservation's addresses to a free list for the next tier-2 thread,
 *   its pages still mapped (below).
 *
 * - Growth (scc_rt_grow): a tier-1 thread whose prologue check fails moves
 *   to a range at least twice as large (tier 1) or to its reservation (tier
 *   2), as scc's compiled growF moves on Linux; a tier-2 thread commits.
 *   Past the cap, scc's stack abort; an exhausted pool or no unit pages
 *   left is also the stack abort, as an exhausted pool is on Linux.
 *
 * Translations. A page of the stack window, once mapped, could be held in
 * the TLB of any CPU that ran a thread on it; giving that address other
 * pages while such an entry may remain would send a correct access to the
 * wrong page. No stack-window entry ever goes from present to not
 * present: a released reservation keeps its pages mapped, on the free list
 * with its addresses, and a commit that fails part way keeps the pages it
 * mapped (StackMapKeep, StackResKeep). Those pages are held: mapped,
 * committed by no thread, still charged to the unit's pages (they never go
 * back to the page allocator), and the next commit over them zeroes and
 * reuses them in place, so no translation changes and no CPU has anything
 * to flush. Giving held pages back needs every CPU to have dropped the old
 * entries first, which is not done here. So on a reused reservation the
 * pages below committed_lo may be present: held pages that keep the last
 * thread's data (of any unit or domain) until a commit zeroes them. Only
 * the prologue's stack_limit check keeps a thread off them; a frame past
 * the limit does not fault there, as it does below a fresh reservation's
 * committed pages.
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
#if defined(KRAKEN_ALARM_SLOTS) && KRAKEN_ALARM_SLOTS
#include "x64.h"  // TimerEntry
#endif

/* scc's Layout.stackBytes: a thread's first range, size class 0. */
constexpr uint64_t kSccStackBytes = 16 * 1024;
/* scc's Layout.stackCapBytes: no range is larger. */
constexpr uint64_t kSccStackCapBytes = 64 * 1024 * 1024;
/* The per-CPU class-0 cache (stack_x64.cc): a thread's first stack is taken
   from, and given back to, its CPU's own cache of at most kStackCacheMax
   free class-0 ranges, so a spawn and an exit on one CPU take no lock; an
   empty cache takes up to kStackCacheBatch ranges under the pool's lock
   (one commit for the fresh ones), a full one gives the older half back.
   Cached ranges are committed and free, counted in "pool free bytes" and
   "cached ranges": at most kStackCacheMax x 16 KiB per CPU (128 KiB; 32 MiB
   at 256 CPUs). A CPU never refuses a take while its own cache holds a
   range, but at the pool's real exhaustion the other CPUs' cached ranges,
   at most kStackCacheMax x 16 KiB each, are memory this take cannot use: a
   stated bound, not a count. Classes 1 to 3 and tier 2 do not use it.
   A refill runs with interrupts masked (CacheTake): its batch commit maps
   at most kStackCacheBatch ranges' pages (16 pages through StackMapKeep,
   which zeroes any held page it takes) in one masked window, where a take
   without the cache mapped one range's 4 pages under the lock. */
constexpr uint64_t kStackCacheMax = 8;
constexpr uint64_t kStackCacheBatch = 4;
static_assert(kStackCacheBatch <= kStackCacheMax && kStackCacheMax % 2 == 0);
/* The first size that is not tier 1 (the tier threshold). One constant,
   to be measured again as programs grow. */
constexpr uint64_t kStackTier2Bytes = 256 * 1024;
/* The tier-1 classes: kSccStackBytes << k for k below this. */
constexpr unsigned kStackTier1Classes = 4;
static_assert((kSccStackBytes << kStackTier1Classes) == kStackTier2Bytes);
/* scc's growSlack (Scc/Lower/Runtime.lean): bytes left free below the
   frame that did not fit, on top of the headroom (tier 1). */
constexpr uint64_t kSccGrowSlack = 256;
/* scc's growExtra (Scc/Lower/Program.lean): the most bytes the grow stub
   stores below the stack pointer of the frame that did not fit before
   scc_rt_morestack's frame (x86-64: six argument registers, morestack's
   return address and frame pointer, 64; the constant is the larger
   AArch64 one). */
constexpr uint64_t kSccGrowExtra = 96;
/* The margin, defined once: the bytes kept committed below stack_limit at tier 2,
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

/* Sizes the pool's window from memory, checks its PML4 entries are empty,
   reserves the addresses of the pool and of its tables (nothing is
   committed), prints "stack pool: LO - HI, windows N, tier-1 classes 16 to
   128 KiB", and runs its self-test (StackPoolSelfTest). Once, on the BSP,
   after PageAllocInit and before any thread exists. */
void StackPoolInit();
/* The pool's self-test: takes and releases ranges and checks that a released
   range is handed out again, zeroed (a canary written before the release is
   gone), that live ranges are disjoint and that a bad release is refused.
   Prints "stack pool self-test: reused range zeroed yes|NO, failures N"; returns
   whether N is 0. If the two test ranges cannot be taken (no memory to commit
   them), it gives back what it took, prints "stack pool self-test: no memory
   for the test ranges" and returns false, before writing anything. Leaves the pool's lists and cursor as it found them (the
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
/* A per-granule table of the pool at base, top bytes of it mapped (a
   multiple of 4 KiB): maps its pages from top up to at least need bytes, one
   page at a time with unit pages (StackMapKeep; a page that cannot be had
   maps nothing), and returns the bytes now mapped, less than need when a
   page was refused. Under the pool's lock, before the cursor hands out a
   granule the table does not cover yet: gLive's here, and the DOMAINS charge
   words' (dom_alloc_x64.cc, DomSegCover). */
uint64_t StackTableCover(uint64_t base, uint64_t top, uint64_t need);

/* The kernel's per-thread stack state, after the TCB in the TCB's slot
   (ThreadStackOf). `move` says whether the thread's stack is
   being copied (scc_rt_grow, between taking the new range and the switch
   point), from which old range to which new range, by which delta: for a
   collector that will need to know. Today no collection runs while a
   thread is in the stack routines, so nothing reads it yet. */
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
/* DOMAINS K10b-1: the thread's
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
/* A thread charge's record: the bytes charged to the record its word names (thread memory is the
   record's held, so the refund is exact). pad is zero. */
struct DomChargeRec {
  uint64_t pad;
  uint64_t cur;
};
static_assert(sizeof(DomChargeRec) == 16, "DomChargeRec: pad, cur");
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
  // routine may spend under its time bound): the moves that went to tier 2, the most
  // live bytes, frames and TSC ticks of one move.
  uint64_t tier2_moves;
  uint64_t max_live, max_frames, max_cycles;
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  DomBuildChain build;  // K10b-1; appended, so no offset above moves
  DomChargeRec slot_charge;  // the TCB slot's charge (the record word stays TCB 504)
  DomChargeRec t2_charge;    // the tier-2 stack's charge (the record word stays TCB 496)
#endif
#if defined(KRAKEN_ALARM_SLOTS) && KRAKEN_ALARM_SLOTS
  // TIMER K1-K3, with the alarm slots (KRAKEN_ALARM_SLOTS, runtime_x64.cc).
  // The thread's alarm (TIMER K1, thread_x64.cc, SccRtAlarmRearm): an entry
  // of its home's deadline queue, queued only while armed; appended, so no
  // offset above moves. Slot pages are fresh, so it starts unqueued.
  TimerEntry alarm;
  // Nonzero once spawn_flags granted may-arm (thread_x64.cc,
  // SccRtSpawnFlags; OrdStore64), read by SccRtAlarmRearm (OrdLoad64); no
  // other code writes it. Slot pages are fresh, so it starts 0.
  uint64_t alarm_may;
  // The core spawn_flags pinned the thread to, plus 1, 0 if none
  // (kSpawnCore, spawn_on; thread_x64.cc, SccRtSpawnFlags), read by
  // SpawnTarget at the spawn. Both run on the spawning thread, before the
  // spawn returns the thread's id; plain accesses. Slot pages are fresh, so
  // it starts 0.
  uint64_t spawn_pin;
  // The thread's alarm clock (SccRtAlarmRearm): alarm_t0, the TSC at its
  // first rearm (0 until then), and alarm_s, the microseconds its rearms
  // returned so far. Only SccRtAlarmRearm reads or writes them, on the
  // thread's home with interrupts masked, run by the thread itself; plain
  // accesses. Slot pages are fresh, so both start 0.
  uint64_t alarm_t0;
  uint64_t alarm_s;
#endif
#if defined(KRAKEN_GC_RECLAIM) && KRAKEN_GC_RECLAIM
  // The allocation wait (thread_x64.cc, at its end), appended, so no offset above moves; zeroed with the
  // rest. wait_next links the wait list and wait_gen is its listed and armed bits and the generation
  // waited for (both under the list's lock, or the thread's own while it is not listed); wait_retry marks
  // the wait's retry, counts its capped re-waits and marks a wake before the settle; wait_permit is 1 + the
  // permit held at the block or set by the wake, kept for the next park. Only the wait reads or writes them.
  SccTcb* wait_next;
  uint64_t wait_gen;
  uint64_t wait_retry;
  uint64_t wait_permit;
#endif
};
#if defined(KRAKEN_ALARM_SLOTS) && KRAKEN_ALARM_SLOTS
static_assert(offsetof(SccThreadStack, alarm) % 8 == 0, "SccThreadStack::alarm: word-aligned");
#endif
/* Bytes from a TCB's address to its SccThreadStack (AllocThread reserves
   them in the TCB's slot): sizeof(SccTcb), rounded up to 64. */
uint64_t ThreadStackOffset();
SccThreadStack* ThreadStackOf(SccTcb* tcb);
#if defined(KRAKEN_ALARM_SLOTS) && KRAKEN_ALARM_SLOTS
/* ThreadStackOffset's value as a constant, for the paths that may not call
   (the reap and the exit test the alarm inline: thread_x64.cc). */
constexpr uint64_t kThreadStackOffset = (sizeof(SccTcb) + 63) & ~uint64_t{63};
static_assert(kThreadStackOffset == 512, "SccThreadStack sits at TCB + 512");
inline TimerEntry* ThreadAlarmOf(SccTcb* tcb) {
  return &reinterpret_cast<SccThreadStack*>(reinterpret_cast<uint64_t>(tcb) + kThreadStackOffset)->alarm;
}
inline uint64_t* ThreadAlarmMayOf(SccTcb* tcb) {
  return &reinterpret_cast<SccThreadStack*>(reinterpret_cast<uint64_t>(tcb) + kThreadStackOffset)->alarm_may;
}
inline uint64_t* ThreadSpawnPinOf(SccTcb* tcb) {
  return &reinterpret_cast<SccThreadStack*>(reinterpret_cast<uint64_t>(tcb) + kThreadStackOffset)->spawn_pin;
}
inline SccThreadStack* ThreadAlarmClockOf(SccTcb* tcb) {
  return reinterpret_cast<SccThreadStack*>(reinterpret_cast<uint64_t>(tcb) + kThreadStackOffset);
}
#endif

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
  uint64_t pool_free_bytes;           // the free ranges' bytes (committed: the free lists and the caches)
  uint64_t cached_ranges;             // class-0 ranges in the per-CPU caches (also in free_ranges)
  uint64_t reservations_live;         // tier-2 reservations held by threads
  uint64_t reservations_made;         // reservations' addresses taken from the window
#if KRAKEN_THREAD_SELFTEST == 4
  uint64_t reservations_free;  // reservations given back, for the next tier-2 thread
  uint64_t exits_released;     // thread exits past their stack's release (StackSelfTestRelease)
#endif
  uint64_t reservation_pages;         // pages committed in live reservations
  uint64_t held_pages;    // stack-window pages mapped and committed by nothing (StackMapKeep)
  uint64_t reused_pages;  // held pages a commit zeroed and took (StackMapKeep)
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  uint64_t t2_cap_pages;  // tier-2 pages under the held-stack cap (StackMapKeepTier2)
#endif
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
   from scc_rt_grow itself, as earlier builds did. */
void StackReport();

/* THREAD_NEG=leak_stack (KRAKEN_THREAD_NEG=11) and THREAD_NEG=lose_range (12), build.sh: the
   negative controls of THREAD_SELFTEST=4's stack check. leak_stack: one exiting thread's stack is
   never released (scc_rt_exit_thread). lose_range: one released pool range leaves the live count
   but never reaches its free list (StackPoolRelease). Either way the 500th such call. Without the
   knob the macros are the plain code. */
#if KRAKEN_THREAD_NEG == 11 || KRAKEN_THREAD_NEG == 12
inline bool StackNegOnce() {
  static uint64_t n = 0;
  return ++n == 500;
}
#endif
#if KRAKEN_THREAD_SELFTEST == 4
/* THREAD_SELFTEST=4: scc_rt_exit_thread's release (leak_stack: ReleaseThreadStack skipped once),
   then one count of an exit past that point, under the pool's lock (StackCounts::exits_released).
   Each thread wakes main before its exit gives its stack back, so the self-test waits for every
   thread it spawned to be counted before it takes its end sample. */
bool StackSelfTestRelease(SccTcb* t);
extern uint64_t gStackExitsReleased;  // under the pool's lock
#define KRAKEN_STACK_NEG_RELEASE(t) StackSelfTestRelease(t)
#else
#define KRAKEN_STACK_NEG_RELEASE(t) ReleaseThreadStack(t)
#endif
/* (stack_x64.cc, end): the stack window's mappings are never removed. MapUnitRange
   is StackMapKeep (pages already mapped there are held: zeroed and taken; the rest mapped
   fresh; a failure part way keeps what it mapped, as held), and a released reservation's pages
   are held instead of unmapped (StackResKeep). The held count is updated with Xadd64 (the
   commit paths run outside the pool's lock). */
bool StackMapKeep(uint64_t lo, uint64_t hi);
void StackResKeep(uint64_t lo, uint64_t hi);
void StackHeldCounts(StackCounts* c);
// Rule L's tier-2 trim (stack_x64.cc, end): the trimmer started (AllocThread, on the boot CPU); a pass asked for
// when a free reservation still has its pages (no lock held: ExitThreadIrqOff after the release, DeferPollSlow
// after its unlock); the reservations trimmed and their pages so far.
void StackTrimmerStart();
// TLB_NEG (build.sh; TLB_SELFTEST=1 only): each 1 in its negative control, else 0.
#ifndef KRAKEN_TLB_NEG_trim_partial
#define KRAKEN_TLB_NEG_trim_partial 0
#endif
#ifndef KRAKEN_TLB_NEG_trim_count
#define KRAKEN_TLB_NEG_trim_count 0
#endif
#ifndef KRAKEN_TLB_NEG_no_unpark
#define KRAKEN_TLB_NEG_no_unpark 0
#endif
#ifndef KRAKEN_TLB_NEG_no_check
#define KRAKEN_TLB_NEG_no_check 0
#endif
// TLB_SELFTEST=2: the probe (stack_x64.cc, end) is the unit's main thread; 3: the bound's
// test (tlb_selftest_x64.cc) is.
#if KRAKEN_TLB_SELFTEST == 2
KRAKEN_SCC_ABI void StackTlbProbeMain(SccTcb* me, const SccStartBlock* start);
#define KRAKEN_TLB_MAIN_ENTRY(e) reinterpret_cast<const void*>(&StackTlbProbeMain)
#elif KRAKEN_TLB_SELFTEST == 3
KRAKEN_SCC_ABI void TlbBoundMain(SccTcb* me, const SccStartBlock* start);
#define KRAKEN_TLB_MAIN_ENTRY(e) reinterpret_cast<const void*>(&TlbBoundMain)
#else
#define KRAKEN_TLB_MAIN_ENTRY(e) (e)
#endif
// LOS_SELFTEST=1: the large-object space's self-test (los_selftest_x64.cc) is the unit's main thread.
#if defined(KRAKEN_LOS_SELFTEST) && KRAKEN_LOS_SELFTEST
KRAKEN_SCC_ABI void LosSelfTestMain(SccTcb* me, const SccStartBlock* start);
#define KRAKEN_LOS_MAIN_ENTRY(e) reinterpret_cast<const void*>(&LosSelfTestMain)
#else
#define KRAKEN_LOS_MAIN_ENTRY(e) (e)
#endif
void StackTrimKick();
uint64_t StackTrims();
uint64_t StackTrimPages();
#if KRAKEN_TLB_SELFTEST == 1
// TLB_SELFTEST=1 (tlb_selftest_x64.cc): one trim pass (false: none to trim), and the ring's state (stack_x64.cc).
struct StackTlbRingState {
  uint64_t v[10];  // trimmed, their mapped pages, free, theirs, busy, held, trimmed reuses, made, live, self-gates
};
bool StackTlbTrimOne();
StackTlbRingState StackTlbRing();
// The state taken on the unit's thread, before the exit's switch to the kernel stack (SccRtExitProcess), so
// that the end path only prints it (StackTlbSelfTestReport takes no lock).
void StackTlbPreExit();
#define KRAKEN_TLB_PRE_EXIT() StackTlbPreExit();
#else
#define KRAKEN_TLB_PRE_EXIT()
#endif
#if KRAKEN_THREAD_SELFTEST == 4
uint64_t StackSelfTestHeldScan();  // THREAD_SELFTEST=4: the free reservations' mapped pages
bool StackSelfTestKeepUndo();      // THREAD_SELFTEST=4: StackMapKeep's undo keeps what it mapped
#endif
/* DOMAINS=1 (stack_x64.cc, end): the held-stack cap, HELD_STACK_CAP bytes
   (build.sh; required there, and reserved in the root's budget, domain_x64.cc). A tier-2 commit
   maps through StackMapKeepTier2, which takes the pages it maps fresh under the cap and refuses
   the commit past it ("stack: held-stack cap ... reached"; the caller's UnitAbort(kAbortStack)).
   Tier-1 pool commits are not counted. THREAD_SELFTEST=4's undo test maps through it too, and its
   kept-reservation check also asks t2 cap pages = reservation pages + held pages, and t2 cap
   pages within the cap. THREAD_NEG=cap_count_tier1 (KRAKEN_THREAD_NEG=23): the pool commit is
   counted too, and that check must FAIL (in a unit's run, qemu_smoke's --held-cap-equal).
   Otherwise the macros are the plain code. */
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
bool StackMapKeepTier2(uint64_t lo, uint64_t hi);
void StackT2CapCounts(StackCounts* c);
void StackT2CapPrint(const StackCounts& c);
#define KRAKEN_T2_MAP_RANGE(lo, hi) StackMapKeepTier2(lo, hi)
#define KRAKEN_T2_UNDO_MAP(lo, hi) StackMapKeepTier2(lo, hi)
#define KRAKEN_T2_CAP_COUNTS(c) StackT2CapCounts(c);
#define KRAKEN_T2_CAP_CHECK(e) \
  &&(e).t2_cap_pages == (e).reservation_pages + (e).held_pages && (e).t2_cap_pages * 4096 <= KRAKEN_HELD_STACK_CAP
#define KRAKEN_T2_CAP_PRINT(e) StackT2CapPrint(e);
// Rule L's trim (stack_x64.cc, TrimOne): each page it unmaps leaves the count as it leaves held_pages
// (held), with interrupts masked between the two, so no unit-end stop acks between them (thread_x64.h).
#define KRAKEN_TRIM_CAP_GIVE(held)          \
  {                                         \
    const uint64_t trim_if = IrqSaveCli();  \
    held;                                   \
    Xadd64(&gT2CapPages, 0 - uint64_t{1});  \
    IrqRestore(trim_if);                    \
  }
#if KRAKEN_THREAD_NEG == 23
#define KRAKEN_POOL_MAP_RANGE(lo, hi) StackMapKeepTier2(lo, hi)
#endif
#else
#define KRAKEN_T2_MAP_RANGE(lo, hi) MapUnitRange(lo, hi)
#define KRAKEN_T2_UNDO_MAP(lo, hi) StackMapKeep(lo, hi)
#define KRAKEN_T2_CAP_COUNTS(c)
#define KRAKEN_T2_CAP_CHECK(e)
#define KRAKEN_T2_CAP_PRINT(e)
#define KRAKEN_TRIM_CAP_GIVE(held) held;
#endif
#ifndef KRAKEN_POOL_MAP_RANGE
#define KRAKEN_POOL_MAP_RANGE(lo, hi) MapUnitRange(lo, hi)
#endif
/* THREAD_NEG=lose_res (KRAKEN_THREAD_NEG=13), build.sh: one reservation, the 50th given back,
   never reaches the free list and stays counted live (GiveBackReservation, under the pool's lock,
   unlocks and returns). */
#if KRAKEN_THREAD_NEG == 13
#define KRAKEN_STACK_NEG_LOSE_RES                 \
  {                                               \
    static uint64_t neg_n = 0;                    \
    if (++neg_n == 50) {                          \
      Unlock();                                   \
      return;                                     \
    }                                             \
  }
#else
#define KRAKEN_STACK_NEG_LOSE_RES
#endif
#if KRAKEN_THREAD_NEG == 12
#define KRAKEN_STACK_NEG_LOSE_BEGIN if (!StackNegOnce()) {
#define KRAKEN_STACK_NEG_LOSE_END }
#else
#define KRAKEN_STACK_NEG_LOSE_BEGIN
#define KRAKEN_STACK_NEG_LOSE_END
#endif

/* TIMER_SELFTEST=3 (timer_selftest_x64.cc): park's bound returns
   (ParkTake, thread_x64.cc) counted once more, by locked adds before the
   CPU's count moves: rule L's trimmer's apart from every other thread's, so
   the test checks its own threads' exactly and still sees the trimmer's.
   Else nothing. */
#if KRAKEN_TIMER_SELFTEST == 3
struct SccTcb;
SccTcb* StackTrimmerTcb();
extern uint64_t gTrimBoundReturns, gTestBoundReturns;
#define KRAKEN_BOUND_RETURN_COUNT(t) \
  Xadd64((t) == StackTrimmerTcb() ? &gTrimBoundReturns : &gTestBoundReturns, 1);
#else
#define KRAKEN_BOUND_RETURN_COUNT(t)
#endif

#if defined(KRAKEN_STACK_CACHE_NEG) && KRAKEN_STACK_CACHE_NEG == 1
/* STACK_NEG=no_cas (stack_x64.cc, ClaimLive): the class-0 range whose releases wait for each
   other, armed by THREAD_SELFTEST=4's double release before its two releasers start; every other
   release claims at once. */
inline uint64_t gNoCasHold = 0;
#define KRAKEN_NO_CAS_HOLD(r) OrdStore64(&gNoCasHold, (r));
#else
#define KRAKEN_NO_CAS_HOLD(r)
#endif

#endif  // KRAKEN_EFI_STACK_X64_H_
