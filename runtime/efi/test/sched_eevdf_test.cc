// Host-side unit test of the EEVDF run queue (stub/sched_eevdf.cc), built
// by sched_eevdf_test.sh with the host's clang++: random joins, leaves,
// wakes, charges, preemptions and yields on a pool of nodes, every step
// checked against the tree's invariants, the sums recomputed, a
// brute-force pick, Theorem 1's lag bound (the EEVDF lag theorem), E-1's leave
// rule, E-2's clamp count and "a delayed node never runs". Exit status 0
// when every check holds; the mutants (KRAKEN_RQ_MUTANT) must fail.
#include "../stub/sched_eevdf.cc"

#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>

namespace {

constexpr int kNodes = 48;
constexpr uint64_t kChunk = 300;     // the longest charge between interrupts
constexpr uint64_t kRequestMax = 2000;
// The longest quantum q: a run lasts to its request's end (the slice timer)
// or an earlier decision, and the last charge may overshoot by a chunk.
constexpr uint64_t kQuantum = kRequestMax + kChunk;

enum class St { kFree, kRunnable, kCurr, kParked };

struct World {
  RqQueue q;
  RqNode node[kNodes];
  St st[kNodes];
  uint64_t r_max[kNodes];  // each node's longest request so far
  uint64_t now = 1;
  long failures = 0;
  long step = 0;
};

void Fail(World& w, const char* what) {
  if (w.failures++ < 5) std::printf("FAIL step %ld: %s\n", w.step, what);
}

int Index(World& w, const RqNode* n) { return static_cast<int>(n - w.node); }

// The tree's invariants; returns the node count, checks keys, heights, min_ve.
int CheckTree(World& w, const RqNode* n, const RqNode* lo, const RqNode* hi, int* height) {
  if (n == nullptr) {
    *height = 0;
    return 0;
  }
  if ((lo != nullptr && !Before(lo, n)) || (hi != nullptr && !Before(n, hi))) Fail(w, "tree order");
  if ((n->meta & kRqOnTree) == 0 || (n->meta & kRqInSums) == 0) Fail(w, "a tree node not flagged on tree and member");
  int hl, hr;
  int count = 1 + CheckTree(w, n->left, lo, n, &hl) + CheckTree(w, n->right, n, hi, &hr);
  if (hl - hr > 1 || hr - hl > 1) Fail(w, "AVL balance");
  *height = 1 + (hl > hr ? hl : hr);
  if (static_cast<int>(n->meta & 0xff) != *height) Fail(w, "stored height");
  int64_t m = n->ve;
  if (n->left && n->left->min_ve < m) m = n->left->min_ve;
  if (n->right && n->right->min_ve < m) m = n->right->min_ve;
  if (n->min_ve != m) Fail(w, "min_ve augmentation");
  return count;
}

void CheckAll(World& w) {
  int h;
  int on_tree = CheckTree(w, w.q.root, nullptr, nullptr, &h);
  uint64_t wsum = 0;
  i128 ksum = 0;
  int members = 0;
  for (int i = 0; i < kNodes; ++i) {
    const RqNode& n = w.node[i];
    if ((n.meta & kRqInSums) == 0) continue;
    ++members;
    wsum += n.weight;
    ksum += static_cast<i128>(n.ve - w.q.v0) * static_cast<int64_t>(n.weight);
  }
  if (wsum != w.q.wsum || ksum != KsumGet(&w.q)) Fail(w, "sums differ from a recount");
  if (members != on_tree + (w.q.curr != nullptr ? 1 : 0)) Fail(w, "members are the tree and curr");
  if (w.q.clamps != 0) Fail(w, "E-2's clamp fired");
  // The brute-force pick: the eligible tree node with the least (vd, seq).
  const RqNode* best = nullptr;
  for (int i = 0; i < kNodes; ++i) {
    const RqNode& n = w.node[i];
    if ((n.meta & kRqOnTree) == 0) continue;
    bool eligible = static_cast<i128>(n.ve - w.q.v0) * static_cast<int64_t>(wsum) <= ksum;
    if (eligible && (best == nullptr || Before(&n, best))) best = &n;
  }
  if (Best(&w.q) != best) Fail(w, "the pick differs from a brute-force scan");
  // Theorem 1 (steady system): lag in (-r_max, max(r_max, q)), plus a tick
  // per rounding; checked for every runnable member.
  if (wsum == 0) return;
  for (int i = 0; i < kNodes; ++i) {
    const RqNode& n = w.node[i];
    if ((n.meta & kRqInSums) == 0 || (n.meta & kRqDelayed) != 0) continue;
    long double vmean = static_cast<long double>(ksum) / wsum + w.q.v0;
    long double lag = (vmean - n.ve) * n.weight / kRqW0;
    // Theorem 1: lag in (-r_max, max(r_max, q)); the lower end loses the
    // last charge's overshoot, as runs end at the next interrupt.
    long double hi = static_cast<long double>(w.r_max[i] > kQuantum ? w.r_max[i] : kQuantum) + 2;
    long double lo = -static_cast<long double>(w.r_max[i] + kChunk) - 2;
    if (lag <= lo || lag >= hi) {
      if (w.failures == 0) {
        std::printf("node %d: lag %.1Lf, r_max %llu, w %llu, curr %d, members %d\n", i, lag,
                    static_cast<unsigned long long>(w.r_max[i]), static_cast<unsigned long long>(n.weight),
                    w.q.curr == &n, members);
      }
      Fail(w, "Theorem 1's lag bound");
      return;
    }
  }
}

// Wakes node i (no member, or delayed) and checks how it joins: a delayed
// node that still owes service keeps its ve; any other joins at V
// (zero lag), a delayed one that became eligible included.
void WakeChecked(World& w, int i) {
  RqCharge(&w.q, w.now);
  bool delayed = (w.node[i].meta & kRqDelayed) != 0;
  bool owes = delayed && !Eligible(&w.q, w.node[i].ve);
  int64_t ve = w.node[i].ve;
  RqWake(&w.q, &w.node[i], w.now);
  int64_t v = VirtualTime(&w.q);
  // After the join V includes the node; at zero lag its ve is V before and after.
  if (owes ? w.node[i].ve != ve : w.node[i].ve != v) {
    Fail(w, owes ? "a delayed node that owes service had its ve changed (N2)"
                 : "a join not at V (zero lag), or a paid-up delayed node kept its lag");
  }
  w.st[i] = St::kRunnable;
}

// curr's decision after a charge: a preemption when a pick would switch.
void Decide(World& w) {
  if (w.q.curr == nullptr || !RqWouldSwitch(&w.q)) return;
  w.st[Index(w, w.q.curr)] = St::kRunnable;
  RqPutCurr(&w.q);
  RqNode* n = RqPickNext(&w.q, w.now);
  if (n == nullptr || (n->meta & kRqDelayed) != 0) Fail(w, "preemption picked nothing or a delayed node");
  if (n != nullptr) w.st[Index(w, n)] = St::kCurr;
}

void PickIfIdle(World& w) {
  if (w.q.curr != nullptr) return;
  RqNode* n = RqPickNext(&w.q, w.now);
  if (n == nullptr) {
    if (w.q.root != nullptr) Fail(w, "a tree with nodes and no pick");
    return;
  }
  if ((n->meta & kRqDelayed) != 0) Fail(w, "a delayed node ran");
  w.st[Index(w, n)] = St::kCurr;
}

uint64_t Weight(std::mt19937_64& rng) {
  static const uint64_t kW[] = {256, 512, 1024, 1024, 2048, 8192};
  return kW[rng() % 6];
}

int Run(uint64_t seed, long steps, bool params) {
  World w;
  RqInit(&w.q, 1ULL << 40);  // E-2's bound far out: Theorem 1 is checked here instead
  std::mt19937_64 rng(seed);
  for (int i = 0; i < kNodes; ++i) {
    w.st[i] = St::kFree;
    uint64_t r = 100 + rng() % (kRequestMax - 100);
    RqNodeInit(&w.node[i], Weight(rng), r);
    w.r_max[i] = r;
  }
  for (w.step = 0; w.step < steps && w.failures == 0; ++w.step) {
    int i = static_cast<int>(rng() % kNodes);
    switch (rng() % 8) {
      case 0:  // spawn or wake a node that is not running
        if (w.st[i] == St::kFree || w.st[i] == St::kParked) WakeChecked(w, i);
        break;
      case 1: {  // curr parks (or exits: the same leave)
        RqNode* c = w.q.curr;
        if (c == nullptr) break;
        bool negative = !Eligible(&w.q, c->ve);
        RqLeaveCurr(&w.q);
        if (negative && (c->meta & kRqInSums) == 0) Fail(w, "a negative-lag leave left at once (E-1)");
        if (!negative && (c->meta & kRqInSums) != 0) Fail(w, "a non-negative-lag leave stayed (E-1)");
        w.st[Index(w, c)] = St::kParked;
        break;
      }
      case 2:  // a yield at a routine's return
        Decide(w);
        break;
      case 6: {  // a parked node, still delayed, is woken after curr ran on with no decision
                 // (no pick removed it): if it became eligible meanwhile its debt is paid
        int k = static_cast<int>(rng() % kNodes);
        if (w.st[k] != St::kParked || (w.node[k].meta & kRqDelayed) == 0 || w.q.curr == nullptr) break;
        // Within curr's request: the slice ends it, so no run is longer.
        w.now += 1 + rng() % (RqTicksLeft(&w.q) + 1);
        RqCharge(&w.q, w.now);
        WakeChecked(w, k);
        break;
      }
      case 7:  // curr alone runs tickless (no slice: nothing else queued) a long time, uncharged;
               // then a node wakes (and joins at V, which must count that run)
        if (w.q.root == nullptr && w.q.curr != nullptr && rng() % 4 == 0) {
          w.now += 1 + rng() % 200000;
          int k = static_cast<int>(rng() % kNodes);
          if (w.st[k] == St::kFree || w.st[k] == St::kParked) {
            RqWake(&w.q, &w.node[k], w.now);
            w.st[k] = St::kRunnable;
          }
          RqCharge(&w.q, w.now);
        }
        break;
      case 3:
        if (params && w.q.curr != nullptr) {
          int k = Index(w, w.q.curr);
          uint64_t r = 100 + rng() % (kRequestMax - 100);
          RqSetParams(&w.q, w.q.curr, Weight(rng), r);
          if (r > w.r_max[k]) w.r_max[k] = r;
        }
        break;
      default: {  // run curr up to the next interrupt: a decision at a request's end, and at
                  // one interrupt in four (a wake or a line), as the tickless kernel decides
        uint64_t dt = rng() % kChunk + 1;
        RqNode* c = w.q.curr;
        int64_t ve = c != nullptr ? c->ve : 0;
        w.now += dt;
        bool end = RqCharge(&w.q, w.now);
        // Virtual lag alone cannot see a charge left out (V and every ve
        // would stand still); the run's service must move curr's ve.
        if (c != nullptr && c->ve - ve != Virt(dt, c->weight)) Fail(w, "a run not charged to curr's ve");
        if (end || rng() % 4 == 0) Decide(w);
        break;
      }
    }
    PickIfIdle(w);
    // With weight changes too: a reweight keeps the lag in service, so
    // Theorem 1's bound (in service) still holds.
    CheckAll(w);
  }
  std::printf("seed %llu, %ld steps%s: joins %llu, delayed %llu (woken %llu, removed %llu), clamps %llu, "
              "failures %ld\n",
              static_cast<unsigned long long>(seed), w.step, params ? " (weight changes)" : "",
              static_cast<unsigned long long>(w.q.joins), static_cast<unsigned long long>(w.q.delayed),
              static_cast<unsigned long long>(w.q.delayed_woken),
              static_cast<unsigned long long>(w.q.delayed_removed),
              static_cast<unsigned long long>(w.q.clamps), w.failures);
  return w.failures == 0 ? 0 : 1;
}

}  // namespace

int main() {
  int bad = 0;
  for (uint64_t seed = 1; seed <= 4; ++seed) bad |= Run(seed, 250000, false);
  bad |= Run(99, 250000, true);
  std::printf("sched_eevdf_test: %s (mutant %d)\n", bad == 0 ? "PASS" : "FAIL", KRAKEN_RQ_MUTANT);
  return bad;
}
