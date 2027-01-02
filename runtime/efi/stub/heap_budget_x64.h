/*
 * Kraken EFI stub, x86-64: the heap budget, HEAP_MB, as per-CPU byte
 * allowances summed at each refill (per-CPU words summed lazily are not
 * global state; no word is shared by all CPUs).
 * Not trusted: heap_x64.* hand out S's groups only.
 *
 * Each CPU owns a charge word (one line): the bytes it has bumped, plus the
 * allowance it holds, [cur, allowance end) in its block, plus a run's bytes
 * while the run is placed, less what was credited back for its groups that
 * were released. The owner makes every add and every give-back; the one
 * write by another CPU is a credit (HeapBudgetCreditGroup): a LOCK XADD of
 * -bytes, made only after the group's release (heap_x64.h HeapReleaseGroup)
 * is visible, so a credited byte is never still held. A credit only lowers
 * a sum and does not touch the sequence word: a refill's room test then
 * sees it or not (early, never late), and the never-late argument below
 * (adds totally ordered) is unchanged. A refill (HeapBudgetTake; interrupts masked, on
 * the owning CPU) adds the new allowance a to its own word (LOCK XADD), then
 * sums every CPU's word (gCpuCount, fixed before the APs start; no CPU goes
 * offline, so none has an allowance to refund first) and, if the sum passes
 * HEAP_MB, takes a back out and tries again.
 * - Never late: locked RMWs are totally ordered, so of two adds that would
 *   pass HEAP_MB together, the later one's sum sees the earlier one's and
 *   backs out. Bytes bumped <= committed allowances <= HEAP_MB.
 * - A refusal (the heap abort) needs a clean sum, room < need: every other
 *   CPU's word read between two equal, even reads of its sequence word,
 *   which is odd while its owner has an add not yet decided. So a racing add
 *   that will back out never causes a refusal. A give-back racing the read
 *   can (early, never late); that is argued, not tested.
 * - a = max(room / cpus, 4 KiB), at most room and cap (the block's bytes
 *   left), at least need, for kBudgetRounds optimistic rounds, with a
 *   backoff that grows with the round and the CPU's index. Each round
 *   first reads the queue's two words: a take queued or being served
 *   (ticket != serving) sends this one to the queue too, so no optimistic
 *   add starts ahead of the queue.
 * - The queue, after the rounds: a ticket (LOCK XADD), a wait for its turn,
 *   then rounds of a = need until an add sticks or a clean sum refuses,
 *   then serving + 1. While the queue is not empty no optimistic add
 *   starts, so the adds that can still back out a served take are the
 *   optimistic ones already past their read: at most one per other CPU over
 *   the whole time the queue stays non-empty. A queued take so waits for at
 *   most cpus - 1 takes and cpus - 1 extra rounds, each a clean and a raw
 *   sum: about 4 cpus^2 word reads, interrupts masked, and CpuCall, wakes
 *   and the unit's stop wait that long for this CPU. The bound needs no
 *   lock fairness: tickets are served in order and LOCK XADD completes.
 *   A take joins the queue only with its sequence word even (no add of its
 *   own undecided; a PANIC otherwise), so a served take's clean sum never
 *   waits on a queued CPU. The takes served from the queue are counted
 *   (contended), and so are the most rounds and the longest queue wait.
 * - Give-back (HeapBudgetGiveBack): allowance end - cur back to the word,
 *   and lim := cur. Done at a retire or refill, and, in images with rounds
 *   (KRAKEN_SMP_ROUNDS), on every CPU by one round before a heap refusal
 *   (HeapBudgetRound); in images without rounds, at a switch to another
 *   thread (Resume) and before the idle wait instead. Only where no bump is
 *   in flight on the CPU:
 *   - a unit thread is never preempted in kernel text (ThreadPreemptCheck);
 *   - SccRtAlloc and the self-tests mask interrupts around the place and the
 *     bump;
 *   - a kernel-code thread preempted inside SccRtAllocFast is a PANIC there;
 *   - a round's interrupt inside SccRtAllocFast's window [.s, .c) sends the
 *     thread to the window's exit (entry.asm, RSEQ_KWIN), so a bump decided
 *     on the lim the round lowered never commits.
 *   Kernel-code threads sharing a CPU's block unmasked was already a hazard
 *   before the budget (two threads, one cursor).
 * - The early bound: the allowances held. Steady, at most cpus x 4 KiB plus
 *   an object each. In images with rounds a refusal comes only after a
 *   round has given every allowance back (or none was taken since the last
 *   round), so no stranded allowance refuses; a switch or an idle entry
 *   costs the budget nothing. In images without rounds, a CPU that took one
 *   and then stops allocating with no switch holds it: up to about
 *   0.63 HEAP_MB at 256 CPUs (each refill takes room / cpus, so k stranded
 *   refills hold 1 - (1 - 1/cpus)^k of HEAP_MB).
 *   And S's side: block tails and run rounding are not charged, so "no free
 *   group" (an early abort too) can come first, for adversarial sizes at
 *   about HEAP_MB/2 made plus S's float (HeapMappedFor).
 * HEAP_NEG=budget_no_backout (HEAP_SELFTEST): no room test, no back-out. The
 * self-test's storm must then fail its never-late line.
 * HEAP_NEG=budget_no_fifo (HEAP_SELFTEST): the odd CPUs queue at once, and the
 * even CPUs' optimistic rounds go ahead of a non-empty queue (counted,
 * overtakes); the storm must then fail its no-overtake line.
 * HEAP_NEG=budget_odd_queue (HEAP_SELFTEST, HEAP_BUDGET_ROUNDS=0): a take joins
 * the queue with its sequence word odd; the queue's PANIC must end the run.
 */
#ifndef KRAKEN_EFI_HEAP_BUDGET_X64_H_
#define KRAKEN_EFI_HEAP_BUDGET_X64_H_

#include <stdint.h>  // clang's own header

/* This CPU, interrupts masked (a PANIC otherwise): an allowance of at least
   need and at most cap (cap >= need) charged to its word, or 0 (the heap
   abort: room < need on a clean sum). */
uint64_t HeapBudgetTake(uint64_t need, uint64_t cap);
/* This CPU: bytes charged by HeapBudgetTake and not used (a run with no
   group, a block not taken) back to its word. */
void HeapBudgetRefund(uint64_t bytes);
/* This CPU, interrupts masked, no bump in flight: the allowance left
   (allowance end - cur) back, and lim := cur. */
void HeapBudgetGiveBack();
/* This CPU's allowance end (its block's lim as the kernel set it; 0 with no
   block), and its setting at a refill. */
uint64_t HeapBudgetEnd();
void HeapBudgetSetEnd(uint64_t end);
/* Before a heap refusal (SccRtAlloc, HeapCpuLos), interrupts enabled: one
   round in which every CPU gives its allowance back (HeapBudgetGiveBack),
   so that the retry's clean sum counts only bytes bumped. True when the
   caller should retry: after the round, or with no round when no CPU's
   sequence word moved since the read before the last completed round (no
   take since, so nothing is held that that round did not return; the
   caller's refusal may predate it). False, no round and no retry, in an
   image without rounds, where the round's caller rules fail (CallerOk:
   before every CPU joined, interrupts masked, a spin lock held), or on a
   kernel-code thread. Cost: cpus plain loads, and when it runs one round
   (an IPI to every other CPU, each running the give-back: one LOCK XADD and
   the lim store). R30_NEG=heap_no_round (a test build): never runs a round
   and never retries. */
bool HeapBudgetRound();
/* At the unit's end (HaltUnit, the other CPUs stopped), in images with rounds: one line,
   "heap budget: takes T, refusals R, gives G, rounds N, round skips S, round retries Y, charged C, held H,
   CPUs that took K, takes after a switch W (hex)", each summed over the CPUs (K counts the CPUs with a take;
   W the takes, after a CPU's first, with a switch on their CPU since its previous take); C is every CPU's
   word and H the allowances still held (allowance end - cur per CPU), so C - H is the bytes bumped and
   not credited back. Nothing in an image without rounds. Cost: once per unit end, cpus x 3 loads. */
void HeapBudgetReport();

/* The self-test's view. */
struct HeapBudgetCounts {
  uint64_t takes, refusals, backouts, contended, max_rounds, cycles, max_cycles, gives, given;
  uint64_t max_wait;   // the longest queue wait, in TSC ticks
  uint64_t overtakes;  // HEAP_NEG=budget_no_fifo: optimistic rounds ahead of a non-empty queue (0 otherwise)
  uint64_t refusal_rounds;  // the most rounds in a take that ended in a refusal
  uint64_t credits, credited;  // groups this CPU credited back (any owner's), and the bytes
  uint64_t rounds;         // HeapBudgetRound on this CPU: rounds run
  uint64_t round_skips;    // calls that ran none and whose refusal stands (the caller rules, a kernel-code thread)
  uint64_t round_retries;  // calls that ran none and retried once (no take since the last round's read)
  uint64_t switch_takes;   // takes on this CPU with a switch (Resume) on it since its previous take (not its first)
};
HeapBudgetCounts HeapBudgetCountsOf(uint32_t cpu);
uint64_t HeapBudgetSum();  // every CPU's word, plain loads
uint64_t HeapBudgetChargeOf(uint32_t cpu);  // one CPU's word, a plain load

/* The charge of a group about to be retired (a block: its bytes bumped,
   cur - start, every allowance in it given back first) or of a run just
   placed (the bytes HeapBudgetTake charged for it), recorded for the group
   at `base` against this CPU's word, before the group can be released.
   A run is noted just after HeapAllocRun publishes its head: before any
   release only because nothing names the run until Place returns; a
   release in that window finds no record and PANICs in the credit
   (fail-closed). The records are a .bss table, one word per group of
   HeapMappedFor(HEAP_MB, kMaxCpus) (sized for kMaxCpus, not the CPUs
   counted). */
void HeapBudgetNoteGroup(uint64_t base, uint64_t bytes);
/* Any CPU, after HeapReleaseGroup freed the group at `base`: takes its
   record (once: a second credit, or one with no record, is a PANIC) and
   credits the bytes back to the owner's word (LOCK XADD). The bytes. */
uint64_t HeapBudgetCreditGroup(uint64_t base);
uint64_t HeapBudgetGroupsRecorded();  // the groups with a record now (a walk of every record: a test's, O(groups))
/* Any CPU (LOS=1, a large object's release, after HeapLosRelease unmapped it): bytes credited back to
   CPU cpu's word, the one its HeapCpuLos charged (LOCK XADD), as a group's credit is after its release. */
#if defined(KRAKEN_LOS) && KRAKEN_LOS
void HeapBudgetCreditBytes(uint32_t cpu, uint64_t bytes);
#endif

/* HEAP_BUDGET_MIX=1 (HEAP_SELFTEST, a test build): the odd CPUs join the queue
   at once, while the even CPUs keep their optimistic rounds and still stop
   behind a non-empty queue. raced counts an even CPU's optimistic add that
   completed with the queue busy (Queued() true right after it); the
   self-test's budget line shows it as "mixed: raced N". Every hook sits on a
   line heap_budget_x64.cc and heap_selftest_x64.cc already had. */
#if defined(KRAKEN_HEAP_BUDGET_MIX) && KRAKEN_HEAP_BUDGET_MIX
void HeapBudgetNoteRaced(uint32_t me);  // this CPU's raced count, +1
uint64_t HeapBudgetRaced();             // every CPU's raced count, summed
#define KRAKEN_HEAP_BUDGET_MIX_ROUNDS(me) ((me) & 1) != 0 ? 0u :
#define KRAKEN_HEAP_BUDGET_RACED(me, r) \
  if ((r) == 2 && Queued()) HeapBudgetNoteRaced(me);
#define KRAKEN_HEAP_BUDGET_MIX_REPORT() \
  DisplayString(", mixed: raced ");     \
  DisplayUint64(HeapBudgetRaced());
#else
#define KRAKEN_HEAP_BUDGET_MIX_ROUNDS(me)
#define KRAKEN_HEAP_BUDGET_RACED(me, r)
#define KRAKEN_HEAP_BUDGET_MIX_REPORT()
#endif

#endif  // KRAKEN_EFI_HEAP_BUDGET_X64_H_
