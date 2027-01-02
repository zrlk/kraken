/*
 * Kraken EFI stub: one CPU's EEVDF run queue (EEVDF: earliest eligible
 * virtual deadline first). ISA-neutral C with no kernel dependency, so the
 * same file serves AArch64 later and a host-side unit test now
 * (runtime/efi/test/sched_eevdf_test.cc).
 *
 * Each thread has a weight w and a request r (TSC ticks of service). The
 * queue's virtual time V is the weighted mean of its members' virtual
 * eligible times ve; a member is eligible when ve <= V, and the next to
 * run is the eligible member with the earliest virtual deadline vd = ve +
 * r * kRqW0 / w. Running for d ticks advances ve by d * kRqW0 / w. The
 * members are the tree's nodes and the running node (curr), which is in
 * the sums but not in the tree.
 *
 * E-1 (Strategy 3): a node joins at zero lag (ve = V). A node that leaves
 * with positive lag (ve <= V) leaves at once and its lag is dropped; one
 * with negative lag stays, "delayed", with a zero-length request (vd = ve),
 * until a pick takes it out at lag about 0, or a wake clears the flag and
 * it carries its debt on. E-2: a lag found beyond the bound at a leave is
 * clamped and counted (RqQueue::clamps), which E-1 should never need.
 * E-3: an AVL tree ordered by (vd, join order), each node keeping its
 * subtree's least ve, so a pick takes O(log n); the eligibility test
 * multiplies in 128 bits and divides nothing.
 *
 * Every call needs the queue's CPU with interrupts masked (the caller's).
 */
#ifndef KRAKEN_EFI_SCHED_EEVDF_H_
#define KRAKEN_EFI_SCHED_EEVDF_H_

#include <stdint.h>  // clang's own header

// The weight of an ordinary thread, the unit of the virtual clock.
constexpr uint64_t kRqW0 = 1024;

// A thread's queue words: exactly the eight the TCB reserves for them.
struct RqNode {
  RqNode* left;
  RqNode* right;
  uint64_t meta;     // AVL height (bits 0-7), flags (8-15), join order (16-63)
  int64_t ve;        // virtual eligible time
  int64_t vd;        // virtual deadline (the tree's key)
  int64_t min_ve;    // the least ve in this subtree
  uint64_t weight;   // kRqW0 for an ordinary thread
  uint64_t request;  // TSC ticks of service per request
};
static_assert(sizeof(RqNode) == 64, "the TCB reserves eight words");

// RqNode::meta's flags.
constexpr uint64_t kRqInSums = 1ULL << 8;   // a member: counted in V
constexpr uint64_t kRqOnTree = 1ULL << 9;   // in the tree (curr is not)
constexpr uint64_t kRqDelayed = 1ULL << 10; // left with negative lag (E-1)
constexpr uint64_t kRqDriver = 1ULL << 11;  // marked a driver

struct RqQueue {
  RqNode* root;
  RqNode* curr;        // running: a member, not on the tree; or null
  int64_t v0;          // the base of the sums' keys
  uint64_t wsum;       // the members' weights
  uint64_t ksum[2];    // sum of (ve - v0) * w over the members: signed 128-bit, low word first
  uint64_t seq;        // join order
  uint64_t now;        // TSC at curr's last charge
  uint64_t bound;      // E-2's bound on a lag, in TSC ticks of service
  // Counts.
  uint64_t joins, delayed, delayed_woken, delayed_removed, clamps;
  uint64_t max_lag;       // the largest |lag| at a leave, in TSC ticks of service
  uint64_t max_quantum;   // the longest charge of curr while others were queued (Theorem 1's q)
  uint64_t max_quantum_end;     // its end (TSC)
  uint64_t max_quantum_weight;  // and its node's weight
  int64_t clamp_lag;      // the last clamped lag, in TSC ticks of service (+: owed service)
  uint64_t clamp_weight;  // and its node's weight
};

// An empty queue whose E-2 bound is `bound` ticks.
void RqInit(RqQueue* q, uint64_t bound);
// A node that has never been a member: weight w, request r ticks.
void RqNodeInit(RqNode* n, uint64_t w, uint64_t r);
// Sets n's weight and request. n is curr or no member; curr's lag is kept.
void RqSetParams(RqQueue* q, RqNode* n, uint64_t w, uint64_t r);
// Advances curr's virtual time by its service since the last charge (to
// `now`); true when its request was used up (a new one started then).
bool RqCharge(RqQueue* q, uint64_t now);
// n, no member, joins at zero lag (a spawn or a wake); or, if n is delayed
// and still owes service (ve > V), its flag is cleared and it keeps that
// debt (a wake while delayed); a delayed node that is eligible again had
// paid its debt (its zero-length request was due), so it leaves and joins
// afresh at zero lag, never carrying a positive lag over. curr is
// charged to `now` first: V must count all of curr's service, or a thread
// that wakes after a long tickless run would join far behind it.
void RqWake(RqQueue* q, RqNode* n, uint64_t now);
// n, no member, joins at zero lag and runs at once (the first thread).
void RqStartCurr(RqQueue* q, RqNode* n, uint64_t now);
// curr leaves (it parks or exits): at once, or delayed (E-1). curr = null.
void RqLeaveCurr(RqQueue* q);
// curr goes back on the tree, still a member (a preemption or a yield).
void RqPutCurr(RqQueue* q);
// With curr null: takes the next node off the tree (delayed nodes it meets
// leave instead) and makes it curr, charged from `now`; null if none.
RqNode* RqPickNext(RqQueue* q, uint64_t now);
// Whether a pick would run another node than curr (delayed nodes it meets
// leave): an eligible node with an earlier deadline, or curr ineligible.
bool RqWouldSwitch(RqQueue* q);
// TSC ticks left in curr's request (0 without curr).
uint64_t RqTicksLeft(const RqQueue* q);
// Members on the tree (O(n); for tests and reports).
uint64_t RqCount(const RqQueue* q);

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
/* DOMAINS K5 (thread_x64.cc, RunnableOrReap): the running node, a killed
   thread's, leaves for good: dropped, its lag forgotten, never delayed. */
void RqDropCurr(RqQueue* q);
/* n, a node on the tree, becomes the running node (a pick of n itself:
   the dead-pick cap's fallback to the thread that yields, which is on the
   tree). */
void RqTakeNode(RqQueue* q, RqNode* n, uint64_t now);
#endif

/* THREAD_SELFTEST=5 (test only): each charge's TSC ticks added to the
   served count of the node, if it is one of the nodes the self-test listed
   (its workers'), on the charging CPU with interrupts masked: the real
   service, apart from the virtual times the charge moves. Empty in every
   other image. */
#if defined(KRAKEN_THREAD_SELFTEST) && KRAKEN_THREAD_SELFTEST == 5
constexpr unsigned kRqTestNodes = 8;
extern RqNode* gRqTestNode[kRqTestNodes];
extern uint64_t gRqTestServed[kRqTestNodes];
void RqTestServed(const RqNode* c, uint64_t dt);  // thread_selftest_x64.cc
#define KRAKEN_RQ_TEST_SERVED(c, dt) RqTestServed(c, dt);
#else
#define KRAKEN_RQ_TEST_SERVED(c, dt)
#endif

/* DRIVE_TIMING (test only): each charge's ticks, when the node is a unit
   thread's, added to the charging CPU's charged run (the drive share). */
#if defined(KRAKEN_DRIVE_TIMING) && KRAKEN_DRIVE_TIMING
void DtCharge(const RqNode* c, uint64_t dt);  // drive_timing_x64.cc
#define KRAKEN_RQ_DT_CHARGE(c, dt) DtCharge(c, dt);
#else
#define KRAKEN_RQ_DT_CHARGE(c, dt)
#endif

#endif  // KRAKEN_EFI_SCHED_EEVDF_H_
