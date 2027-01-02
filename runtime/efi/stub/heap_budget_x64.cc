/*
 * Kraken EFI stub, x86-64: the heap budget (heap_budget_x64.h). Not trusted.
 */
#include "heap_budget_x64.h"
#include "heap_x64.h"  // HeapMappedFor, kBlockBytes, HeapSBase, HeapMappedBytes: the groups' records

#include "debug.h"    // cpu_relax, DisplayString, DisplayUint64
#include "gc_driver_x64.h"  // GC_RECLAIM: the pace raise and the credited bytes
#include "ord_x64.h"  // OrdLoad64, OrdStore64, Xadd64, Xchg64, Cas64
#include "x64.h"      // kMaxCpus, ThisCpuIndex, rdtsc, Cpu, AllocBlock, readgsqword

extern uint32_t gCpuCount;  // stub_x64.cc: counted before WakeupAPs, then fixed

namespace {

constexpr uint64_t kBudget = uint64_t{KRAKEN_HEAP_MB} << 20;
constexpr uint64_t kFloor = 4096;  // the domains' refill floor (dom_alloc_x64.h, kDomAllowanceFloor)
#if defined(KRAKEN_HEAP_BUDGET_ROUNDS)
constexpr unsigned kBudgetRounds = KRAKEN_HEAP_BUDGET_ROUNDS;  // HEAP_BUDGET_ROUNDS (a test build)
#else
constexpr unsigned kBudgetRounds = 16;
#endif

// The words the refills read: one line per CPU, written by its CPU only.
struct alignas(64) Word {
  uint64_t charge, seq;
  uint64_t spare[6];
};
static_assert(sizeof(Word) == 64, "one line per word");
Word gWord[kMaxCpus];

// The queue a take joins after its optimistic rounds (heap_budget_x64.h): the
// next ticket and the ticket being served, on a line of their own.
struct alignas(64) Fifo {
  uint64_t ticket, serving;
  uint64_t spare[6];
};
static_assert(sizeof(Fifo) == 64, "one line for the queue");
Fifo gFifo;

// The CPU's own state, which no other CPU reads on the refill path.
struct alignas(64) Own {
  uint64_t end;  // the allowance end: the block's lim as set here
  HeapBudgetCounts n;
};
Own gOwn[kMaxCpus];

uint64_t RawSum() {
  uint64_t s = 0;
  for (uint32_t j = 0; j < gCpuCount; ++j) s += OrdLoad64(&gWord[j].charge);
  return s;
}

// Every CPU's committed charge: another CPU's word only between two equal,
// even reads of its sequence word (no add of it undecided in between).
uint64_t CleanSum(uint32_t me) {
  uint64_t s = 0;
  for (uint32_t j = 0; j < gCpuCount; ++j) {
    if (j == me) {
      s += OrdLoad64(&gWord[j].charge);
      continue;
    }
    for (;;) {
      const uint64_t s1 = OrdLoad64(&gWord[j].seq);
      if ((s1 & 1) != 0) {
        cpu_relax();
        continue;
      }
      const uint64_t c = OrdLoad64(&gWord[j].charge);
      if (OrdLoad64(&gWord[j].seq) == s1) {
        s += c;
        break;
      }
    }
  }
  return s;
}

void Backoff(uint32_t me, unsigned round) {
  const uint64_t spins = (uint64_t{round % 8} + 1) * (16 + 8 * uint64_t{me % 16});
  for (uint64_t i = 0; i < spins; ++i) cpu_relax();
}

// Whether a take is queued or being served (an optimistic add then queues too).
bool Queued() { return OrdLoad64(&gFifo.ticket) != OrdLoad64(&gFifo.serving); }

// One round of a take: 1 when a clean sum refuses (room < need), 2 when the
// add of a sticks (*got = a), 0 when it was backed out. a is need, or with
// `share` the proportional allowance, at most room and cap, at least need.
int TakeRound(uint32_t me, uint64_t need, uint64_t cap, bool share, uint64_t* got, uint64_t* sum_after) {
  Word& w = gWord[me];
#if !defined(KRAKEN_HEAP_NEG_budget_no_backout)
  const uint64_t sum = CleanSum(me);
  const uint64_t room = kBudget > sum ? kBudget - sum : 0;
  if (room < need) return 1;
#else
  const uint64_t room = kBudget;  // HEAP_NEG=budget_no_backout: no room test
#endif
  uint64_t a = need;
  if (share) {
    a = room / gCpuCount;
    if (a < kFloor) a = kFloor;
    if (a > room) a = room;
    if (a > cap) a = cap;
    if (a < need) a = need;
  }
  const uint64_t s = w.seq;
  OrdStore64(&w.seq, s + 1);  // odd: an add of this CPU undecided
  Xadd64(&w.charge, a);
  *sum_after = RawSum();  // after the locked add: every earlier add is in it
  const bool over = *sum_after > kBudget;
#if !defined(KRAKEN_HEAP_NEG_budget_no_backout)
  if (over) {
    Xadd64(&w.charge, 0 - a);
    OrdStore64(&w.seq, s + 2);
    ++gOwn[me].n.backouts;
    return 0;
  }
#else
  (void)over;
#endif
  OrdStore64(&w.seq, s + 2);
  *got = a;
  return 2;
}

}  // namespace

uint64_t HeapBudgetTake(uint64_t need, uint64_t cap) {
  if ((readrflags() & kRflagsIf) != 0) PANIC("heap budget: a take with interrupts enabled");
  const uint64_t t0 = rdtsc();
  const uint32_t me = ThisCpuIndex();
  Own& o = gOwn[me];
  uint64_t got = 0, sum_after = 0;
  unsigned round = 0;
  int r = 0;
#if defined(KRAKEN_HEAP_NEG_budget_no_fifo)
  // HEAP_NEG=budget_no_fifo: the odd CPUs queue at once, so that the queue is busy while the
  // even CPUs' optimistic rounds run without looking at it.
  const unsigned rounds = (me & 1) != 0 ? 0 : kBudgetRounds;
#else
  const unsigned rounds = KRAKEN_HEAP_BUDGET_MIX_ROUNDS(me) kBudgetRounds;
#endif
  for (; round < rounds; ++round) {
    if (Queued()) {
#if defined(KRAKEN_HEAP_NEG_budget_no_fifo)
      ++o.n.overtakes;  // HEAP_NEG=budget_no_fifo: an optimistic add ahead of the queue
#else
      break;  // behind the queue, never ahead of it
#endif
    }
    r = TakeRound(me, need, cap, true, &got, &sum_after); KRAKEN_HEAP_BUDGET_RACED(me, r)
    if (r != 0) break;
    if (round + 1 < rounds) Backoff(me, round);  // none before the queue
  }
  if (r == 0) {
#if defined(KRAKEN_HEAP_NEG_budget_odd_queue)
    OrdStore64(&gWord[me].seq, gWord[me].seq + 1);  // HEAP_NEG=budget_odd_queue: queued with an add undecided
#endif
    if ((OrdLoad64(&gWord[me].seq) & 1) != 0) PANIC("heap budget: a queued take holds an undecided add");
    const uint64_t q0 = rdtsc();
    const uint64_t ticket = Xadd64(&gFifo.ticket, 1);
    while (OrdLoad64(&gFifo.serving) != ticket) cpu_relax();
    const uint64_t waited = rdtsc() - q0;
    if (waited > o.n.max_wait) o.n.max_wait = waited;
    ++o.n.contended;
    for (;; ++round) {
      r = TakeRound(me, need, cap, false, &got, &sum_after);
      if (r != 0) break;
    }
    Xadd64(&gFifo.serving, 1);
  }
  if (r == 1) {
    ++o.n.refusals;
    if (round > o.n.refusal_rounds) o.n.refusal_rounds = round;
  }
  KRAKEN_GC_PACE_CHECK(got, sum_after)  // after the seq store: no other CPU's clean sum waits on this one
  ++o.n.takes;
  if (round > o.n.max_rounds) o.n.max_rounds = round;
  const uint64_t dt = rdtsc() - t0;
  o.n.cycles += dt;
  if (dt > o.n.max_cycles) o.n.max_cycles = dt;
  return got;
}

void HeapBudgetRefund(uint64_t bytes) {
  if (bytes != 0) Xadd64(&gWord[ThisCpuIndex()].charge, 0 - bytes);
}

void HeapBudgetGiveBack() {
  const uint32_t me = ThisCpuIndex();
  Own& o = gOwn[me];
  const uint64_t end = o.end;
  if (end == 0) return;  // no block
  AllocBlock* b = reinterpret_cast<AllocBlock*>(readgsqword(offsetof(Cpu, alloc_block)));
  const uint64_t start = readgsqword(offsetof(Cpu, block_start));
  const uint64_t cur = OrdLoad64(&b->cur);
  if (cur < start || cur > end) {
    // Words a unit broke: nothing goes back (early, never late), and the
    // next Place faults on them (HeapBlockOk against this lim).
    AllocLimSet(b, end);
    return;
  }
  if (end > cur) {
    Xadd64(&gWord[me].charge, 0 - (end - cur));
    ++o.n.gives;
    o.n.given += end - cur;
  }
  o.end = cur;
  AllocLimSet(b, cur);
}

void HeapBudgetWarn(uint64_t heap_bytes, uint32_t cpus) {
  constexpr uint64_t kBlock = uint64_t{KRAKEN_BLOCK_KB} << 10;
  if (heap_bytes >= 4 * uint64_t{cpus} * kBlock) return;
  DisplayString("heap: warning: HEAP_MB ");
  DisplayUint64(heap_bytes >> 20);
  DisplayString(" is below 4 blocks of ");
  DisplayUint64(kBlock >> 10);
  DisplayString(" KiB for each of ");
  DisplayUint64(cpus);
  DisplayString(" CPUs (it runs; refills come often)\n");
}

uint64_t HeapBudgetEnd() { return gOwn[ThisCpuIndex()].end; }
void HeapBudgetSetEnd(uint64_t end) { gOwn[ThisCpuIndex()].end = end; }

HeapBudgetCounts HeapBudgetCountsOf(uint32_t cpu) { return gOwn[cpu].n; }
uint64_t HeapBudgetSum() { return RawSum(); }
uint64_t HeapBudgetChargeOf(uint32_t cpu) { return OrdLoad64(&gWord[cpu].charge); }

namespace {
// Each group's record, by group index: (bytes << 16) | (owner CPU + 1), or 0.
// Sized for the most groups S can have at this HEAP_MB (kMaxCpus CPUs).
constexpr uint64_t kRecGroups = HeapMappedFor(kBudget, kMaxCpus) / kBlockBytes;
uint64_t gRec[kRecGroups];

uint64_t RecIndex(uint64_t base) {
  const uint64_t s = HeapSBase();
  if (base < s || base - s >= HeapMappedBytes() || (base - s) % kBlockBytes != 0 || (base - s) / kBlockBytes >= kRecGroups) {
    PANIC("heap budget: a group record for an address that is not a group of S");
  }
  return (base - s) / kBlockBytes;
}
}  // namespace

void HeapBudgetNoteGroup(uint64_t base, uint64_t bytes) {
  const uint64_t i = RecIndex(base);
  // A group just released and taken again here may still have its record until the
  // releaser's credit (masked, a few instructions after the release) takes it.
  for (uint64_t spin = 0; Cas64(&gRec[i], 0, bytes << 16 | (uint64_t{ThisCpuIndex()} + 1)) != 0; ++spin) {
    if (spin == (uint64_t{1} << 32)) PANIC("heap budget: a group recorded twice");
    cpu_relax();
  }
}

uint64_t HeapBudgetCreditGroup(uint64_t base) {
  const uint64_t rec = Xchg64(&gRec[RecIndex(base)], 0);
  if (rec == 0) PANIC("heap budget: a credit for a group with no record (credited twice?)");
  const uint64_t bytes = rec >> 16, owner = (rec & 0xFFFF) - 1;
  Xadd64(&gWord[owner].charge, 0 - bytes);
  KRAKEN_GC_CREDIT(bytes)
  Own& o = gOwn[ThisCpuIndex()];
  ++o.n.credits;
  o.n.credited += bytes;
  return bytes;
}

#if defined(KRAKEN_LOS) && KRAKEN_LOS
void HeapBudgetCreditBytes(uint32_t cpu, uint64_t bytes) {
  if (cpu >= gCpuCount || bytes == 0) PANIC("heap budget: a large object's credit with no charging CPU");
  Xadd64(&gWord[cpu].charge, 0 - bytes);
  KRAKEN_GC_CREDIT(bytes)
  Own& o = gOwn[ThisCpuIndex()];
  ++o.n.credits;
  o.n.credited += bytes;
}
#endif

#if defined(KRAKEN_HEAP_BUDGET_MIX) && KRAKEN_HEAP_BUDGET_MIX
namespace {
uint64_t gRaced[kMaxCpus];  // HEAP_BUDGET_MIX: each CPU's own count, written by its CPU only
}  // namespace

void HeapBudgetNoteRaced(uint32_t me) { ++gRaced[me]; }

uint64_t HeapBudgetRaced() {
  uint64_t s = 0;
  for (uint32_t c = 0; c < kMaxCpus; ++c) s += OrdLoad64(&gRaced[c]);
  return s;
}
#endif
