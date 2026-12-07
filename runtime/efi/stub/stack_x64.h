/*
 * Kraken EFI stub, x86-64: thread stacks for raw units (platform spec §3.4,
 * "Stacks"; scc's Linux runtime in Scc/Lower/Runtime.lean, "The stack pool"
 * and growF, is the reference).
 *
 * A thread's stack is one range [base, top) at a time, which its TCB names
 * (SccTcb::stack_base, stack_top; stack_limit = base + kSccTcbHeadroom).
 * Ranges come in scc's size classes, kSccStackBytes << k:
 *
 * - Tier 1: the classes below kStackTier2Bytes come from the stack pool, a
 *   region of the stack window (windows_x64.h; thread-private: start.h,
 *   "Placement") committed at boot, with one free list per class and a bump cursor, as
 *   scc's pool has. A thread's first stack is class 0 (AllocThread).
 *   scc_rt_stack_take (slot 8) and scc_rt_stack_release (slot 9) hand out
 *   and take back these ranges.
 *
 * - Tier 2: when a thread first needs kStackTier2Bytes or more, it moves
 *   once into a reservation of its own in the stack window: a guard page,
 *   never mapped, then kSccStackCapBytes of addresses, whose pages are
 *   committed when the thread first touches them (StackPageFault, the page
 *   fault handler). Its stack range is then the whole reservation above the
 *   guard page, and it never moves again.
 * - Growth (scc_rt_grow): a thread whose prologue check fails moves to a
 *   range at least twice as large (tier 1) or to its reservation (tier 2),
 *   as scc's compiled growF moves on Linux; past the cap, scc's stack
 *   abort. The cap is the only place a stack abort happens (besides an
 *   exhausted pool, as on Linux).
 *
 * The sizes are scc's defaults (Scc/Config.lean, Layout): a raw unit does
 * not carry them, so a unit compiled with other values is not detected yet.
 * Where it would go wrong: a unit with a larger stackBytes would start on a
 * smaller stack than its frames assume; one with another stackCapBytes
 * would abort at the kernel's cap instead of its own (scc_rt_grow, step 4);
 * the place to refuse such a unit is the loader, once units carry their
 * layout.
 */
#ifndef KRAKEN_EFI_STACK_X64_H_
#define KRAKEN_EFI_STACK_X64_H_

#include <stdint.h>  // clang's own header

#include "runtime_x64.h"  // KRAKEN_SCC_ABI

/* scc's Layout.stackBytes: a thread's first range, size class 0. */
constexpr uint64_t kSccStackBytes = 16 * 1024;
/* scc's Layout.stackCapBytes: no range is larger. */
constexpr uint64_t kSccStackCapBytes = 64 * 1024 * 1024;
/* The first size that is not tier 1 (spec §3.4's threshold). One constant,
   to be measured again as programs grow. */
constexpr uint64_t kStackTier2Bytes = 256 * 1024;
/* The tier-1 classes: kSccStackBytes << k for k below this. */
constexpr unsigned kStackTier1Classes = 4;
static_assert((kSccStackBytes << kStackTier1Classes) == kStackTier2Bytes);
/* The stack pool's size: committed at boot. */
constexpr uint64_t kStackPoolBytes = 4 * 1024 * 1024;

/* Maps the pool (upper half), sets up its lists, and runs its self-test
   (StackPoolSelfTest). Once, on the BSP, before any thread exists. */
void StackPoolInit();
/* The pool's self-test: takes and releases ranges and checks that a released
   range is handed out again, that live ranges are disjoint and that a bad
   release is refused. Prints "stack pool self-test: ... failures N"; returns
   whether N is 0. Leaves the pool as it found it. */
bool StackPoolSelfTest();

/* A tier-1 range of `size` bytes (a tier-1 class size), or 0 if the pool has
   none left. Any CPU. */
uint64_t StackPoolTake(uint64_t size);
/* Gives back a range StackPoolTake handed out with the same size; returns
   false (and changes nothing) for anything else. Any CPU. */
bool StackPoolRelease(uint64_t base, uint64_t size);

/* The kernel's per-thread stack state, after the TCB's XSAVE area in the
   TCB's slot (ThreadStackOf). `move` says whether the thread's stack is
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
struct SccThreadStack {
  StackMove move;
  uint64_t moves;  // how many times the stack has moved
  // The thread's tier-2 reservation [reserve_lo, reserve_hi) in the stack
  // window, 0 before its first tier-2 move: a guard page, never mapped, then
  // the stack cap's bytes, committed on touch (StackPageFault). The lowest
  // page committed so far is committed_lo (0 without a reservation): below
  // it, down to the guard page, the pages are not there yet.
  uint64_t reserve_lo, reserve_hi;
  uint64_t committed_lo;
  uint64_t commits;  // pages committed on touch
  // Growth statistics, printed by StackReport rather than at each move (a
  // line on the serial console costs about 87 us per character, which no
  // routine may spend under K-6): the moves that went to tier 2, the most
  // live bytes, frames and TSC ticks of one move, and the total unlisted
  // slots (frame words no map covers).
  uint64_t tier2_moves;
  uint64_t max_live, max_frames, max_cycles;
  uint64_t unlisted;
};
/* Bytes from a TCB's address to its SccThreadStack (AllocThread reserves
   them in the TCB's slot): sizeof(SccTcb) and the XSAVE area, rounded up
   to 64. */
uint64_t ThreadStackOffset();
SccThreadStack* ThreadStackOf(SccTcb* tcb);

/* scc_rt_stack_take(size) (slot 8): a fresh range of a tier-1 class size;
   none left is scc's stack abort (code 3), as on Linux; another size is a
   fault. scc_rt_stack_release(base, size) (slot 9): gives the range back; a
   range the kernel did not hand out with that size is a fault. */
KRAKEN_SCC_ABI uint64_t SccRtStackTake(uint64_t size);
KRAKEN_SCC_ABI void SccRtStackRelease(uint64_t base, uint64_t size);

/* scc_rt_grow(fp, need) (slot 10): moves the thread's stack to a larger
   range (stack_x64.cc, "scc_rt_grow"); returns (delta, old base, old bytes)
   in (rax, rdx, rcx), so it is assembler (runtime.asm), around
   GrowOnKernelStack, which does the work on the CPU's kernel stack. */
extern "C" void SccRtGrow();
extern "C" KRAKEN_SCC_ABI void GrowOnKernelStack(uint64_t fp, uint64_t need, uint64_t* out,
                                                 uint64_t ret);

/* The page fault handler's question (entry.asm, isr_page_fault): whether
   the fault at cr2 is the running thread's touch of an uncommitted page of
   its tier-2 reservation, above the guard page; if so it maps a fresh
   zeroed page there and returns true, and the instruction runs again.
   Otherwise (a page that is there, the guard page, any other address, or
   the page allocator busy) false: a trap. */
extern "C" bool StackPageFault(uint64_t cr2, uint64_t error, uint64_t rip, uint64_t rsp);

/* Prints the running thread's stack summary, if it ever moved: moves,
   the growth statistics, pages committed on touch, the reservation
   (stack_x64.cc). For the paths that end the unit. GROW_REPORT=1 (build.sh)
   also prints one line per move from scc_rt_grow itself, as before K-6. */
void StackReport();

#endif  // KRAKEN_EFI_STACK_X64_H_
