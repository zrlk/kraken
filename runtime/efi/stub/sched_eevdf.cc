// Kraken EFI stub: one CPU's EEVDF run queue (sched_eevdf.h).

#include "sched_eevdf.h"

// KRAKEN_RQ_MUTANT, for the tests' negative controls only: 1 picks without
// the eligibility test; 2 keeps a node's virtual time across a leave and a
// join (Strategy 1 with no clamp); 3 drops negative lag at a leave; 4 lets a
// wake join without charging curr first (V stale after a tickless run); 5
// lets a delayed node that is eligible again keep its (now positive) lag; 6
// keeps a member's virtual lag across a weight change (its service lag then
// scales with the weight); 7 never charges curr (its virtual time stands
// still while it runs: the lag accounting broken); 8 charges curr twice;
// 9 / 10 charge curr 4 / 2 times when its weight is kRqW0 + 1 (one marked).
// KRAKEN_RQ_PORTABLE_DIV takes Div's portable path on x86 too (the host
// test builds it so, as non-x86 targets do).
#if !defined(KRAKEN_RQ_MUTANT)
#define KRAKEN_RQ_MUTANT 0
#endif

namespace {

using i128 = __int128;

// Set at a node's first leave (the virtual time mutant 2 keeps).
constexpr uint64_t kRqLeft = 1ULL << 12;
constexpr uint64_t kHeightMask = 0xff;
constexpr unsigned kSeqShift = 16;

i128 KsumGet(const RqQueue* q) {
  return static_cast<i128>(static_cast<unsigned __int128>(q->ksum[1]) << 64 | q->ksum[0]);
}

void KsumAdd(RqQueue* q, i128 d) {
  auto u = static_cast<unsigned __int128>(KsumGet(q) + d);
  q->ksum[0] = static_cast<uint64_t>(u);
  q->ksum[1] = static_cast<uint64_t>(u >> 64);
}

// n / d (d > 0) for a 128-bit n whose quotient fits in 64 bits, rounded
// toward zero: one idivq, since the kernel links no 128-bit division.
int64_t Div(i128 n, int64_t d) {
#if defined(__x86_64__) && !defined(KRAKEN_RQ_PORTABLE_DIV)
  int64_t quot, rem;
  __asm__("idivq %4"
          : "=a"(quot), "=d"(rem)
          : "0"(static_cast<int64_t>(n)), "1"(static_cast<int64_t>(n >> 64)), "rm"(d));
  return quot;
#else
  return static_cast<int64_t>(n / d);
#endif
}

// Virtual time for `ticks` of service at weight w, and back.
int64_t Virt(uint64_t ticks, uint64_t w) {
  return Div(static_cast<i128>(ticks) * kRqW0, static_cast<int64_t>(w));
}
uint64_t Service(int64_t v, uint64_t w) {
  return static_cast<uint64_t>(Div(static_cast<i128>(v) * static_cast<int64_t>(w), kRqW0));
}

// The tree: AVL by (vd, join order), each node with its subtree's least ve.
uint64_t Height(const RqNode* n) { return n != nullptr ? n->meta & kHeightMask : 0; }

void Fix(RqNode* n) {
  uint64_t hl = Height(n->left), hr = Height(n->right);
  n->meta = (n->meta & ~kHeightMask) | (1 + (hl > hr ? hl : hr));
  int64_t m = n->ve;
  if (n->left != nullptr && n->left->min_ve < m) m = n->left->min_ve;
  if (n->right != nullptr && n->right->min_ve < m) m = n->right->min_ve;
  n->min_ve = m;
}

RqNode* RotateRight(RqNode* n) {
  RqNode* l = n->left;
  n->left = l->right;
  l->right = n;
  Fix(n);
  Fix(l);
  return l;
}

RqNode* RotateLeft(RqNode* n) {
  RqNode* r = n->right;
  n->right = r->left;
  r->left = n;
  Fix(n);
  Fix(r);
  return r;
}

RqNode* Balance(RqNode* n) {
  Fix(n);
  int64_t b = static_cast<int64_t>(Height(n->left)) - static_cast<int64_t>(Height(n->right));
  if (b > 1) {
    if (Height(n->left->left) < Height(n->left->right)) n->left = RotateLeft(n->left);
    return RotateRight(n);
  }
  if (b < -1) {
    if (Height(n->right->right) < Height(n->right->left)) n->right = RotateRight(n->right);
    return RotateLeft(n);
  }
  return n;
}

bool Before(const RqNode* a, const RqNode* b) {
  return a->vd != b->vd ? a->vd < b->vd : (a->meta >> kSeqShift) < (b->meta >> kSeqShift);
}

RqNode* Insert(RqNode* t, RqNode* n) {
  if (t == nullptr) {
    n->left = n->right = nullptr;
    Fix(n);
    return n;
  }
  if (Before(n, t)) {
    t->left = Insert(t->left, n);
  } else {
    t->right = Insert(t->right, n);
  }
  return Balance(t);
}

RqNode* RemoveMin(RqNode* t, RqNode** min) {
  if (t->left == nullptr) {
    *min = t;
    return t->right;
  }
  t->left = RemoveMin(t->left, min);
  return Balance(t);
}

RqNode* Remove(RqNode* t, RqNode* n) {
  if (t == n) {
    RqNode* l = n->left;
    RqNode* r = n->right;
    n->left = n->right = nullptr;
    if (r == nullptr) return l;
    RqNode* m;
    r = RemoveMin(r, &m);
    m->left = l;
    m->right = r;
    return Balance(m);
  }
  if (Before(n, t)) {
    t->left = Remove(t->left, n);
  } else {
    t->right = Remove(t->right, n);
  }
  return Balance(t);
}

void TreeInsert(RqQueue* q, RqNode* n) {
  n->meta |= kRqOnTree;
  q->root = Insert(q->root, n);
}

void TreeRemove(RqQueue* q, RqNode* n) {
  q->root = Remove(q->root, n);
  n->meta &= ~kRqOnTree;
}

// The sums over the members.
void AddMember(RqQueue* q, RqNode* n) {
  q->wsum += n->weight;
  KsumAdd(q, static_cast<i128>(n->ve - q->v0) * static_cast<int64_t>(n->weight));
  n->meta |= kRqInSums;
}

void DropMember(RqQueue* q, RqNode* n) {
  q->wsum -= n->weight;
  KsumAdd(q, -static_cast<i128>(n->ve - q->v0) * static_cast<int64_t>(n->weight));
  n->meta &= ~kRqInSums;
}

// Moves n's ve by dv, keeping the sums (n is a member).
void ShiftVe(RqQueue* q, RqNode* n, int64_t dv) {
  n->ve += dv;
  KsumAdd(q, static_cast<i128>(dv) * static_cast<int64_t>(n->weight));
}

int64_t VirtualTime(const RqQueue* q) {
  return q->wsum == 0 ? q->v0 : q->v0 + Div(KsumGet(q), static_cast<int64_t>(q->wsum));
}

// ve <= V, without dividing: (ve - v0) * wsum <= sum of (ve_i - v0) * w_i.
bool Eligible(const RqQueue* q, int64_t ve) {
#if KRAKEN_RQ_MUTANT == 1
  (void)q, (void)ve;
  return true;
#else
  return static_cast<i128>(ve - q->v0) * static_cast<int64_t>(q->wsum) <= KsumGet(q);
#endif
}

// Moves v0 to the least member ve, so the sums' keys stay small.
void Rebase(RqQueue* q) {
  if (q->wsum == 0) return;
  int64_t m = q->curr != nullptr ? q->curr->ve : q->root->min_ve;
  if (q->root != nullptr && q->root->min_ve < m) m = q->root->min_ve;
  KsumAdd(q, -static_cast<i128>(m - q->v0) * static_cast<int64_t>(q->wsum));
  q->v0 = m;
}

// The eligible node with the earliest deadline (Linux's pick_eevdf walk):
// left while the left subtree holds an eligible node, else this node if it
// is eligible, else right.
RqNode* Best(const RqQueue* q) {
  RqNode* n = q->root;
  while (n != nullptr) {
    if (n->left != nullptr && Eligible(q, n->left->min_ve)) {
      n = n->left;
    } else if (Eligible(q, n->ve)) {
      return n;
    } else {
      n = n->right;
    }
  }
  return nullptr;
}

// Best, after the delayed nodes that come first leave (E-1: a delayed node
// is taken out when a pick reaches it, at lag about 0).
RqNode* BestRunnable(RqQueue* q) {
  for (;;) {
    RqNode* n = Best(q);
    if (n == nullptr || (n->meta & kRqDelayed) == 0) return n;
    TreeRemove(q, n);
    n->meta &= ~kRqDelayed;
    DropMember(q, n);
    ++q->delayed_removed;
  }
}

void NewRequest(RqNode* n) { n->vd = n->ve + Virt(n->request, n->weight); }

// n, no member, joins at zero lag.
void Join(RqQueue* q, RqNode* n) {
#if KRAKEN_RQ_MUTANT == 2
  if ((n->meta & kRqLeft) == 0) n->ve = VirtualTime(q);
#else
  n->ve = VirtualTime(q);
#endif
  NewRequest(n);
  n->meta = (n->meta & ((1ULL << kSeqShift) - 1)) | ++q->seq << kSeqShift;
  AddMember(q, n);
  ++q->joins;
}

}  // namespace

void RqInit(RqQueue* q, uint64_t bound) {
  *q = RqQueue{};
  q->bound = bound;
}

void RqNodeInit(RqNode* n, uint64_t w, uint64_t r) {
  *n = RqNode{};
  n->weight = w;
  n->request = r;
}

void RqSetParams(RqQueue* q, RqNode* n, uint64_t w, uint64_t r) {
  bool member = (n->meta & kRqInSums) != 0, on_tree = (n->meta & kRqOnTree) != 0;
  if (on_tree) TreeRemove(q, n);
  if (member) {
    // A member keeps its lag in service (Linux's reweight_eevdf): its
    // virtual lag scales by the old weight over the new, so V is unchanged
    // and a heavier thread's lag does not grow with its weight.
    int64_t v = VirtualTime(q);
    int64_t vlag = v - n->ve;
#if KRAKEN_RQ_MUTANT == 6
    vlag = vlag + 0;
#else
    vlag = Div(static_cast<i128>(vlag) * static_cast<int64_t>(n->weight), static_cast<int64_t>(w));
#endif
    DropMember(q, n);
    n->weight = w;
    n->request = r;
    n->ve = v - vlag;
    AddMember(q, n);
    NewRequest(n);
  } else {
    n->weight = w;
    n->request = r;
  }
  if (on_tree) TreeInsert(q, n);
}

bool RqCharge(RqQueue* q, uint64_t now) {
  RqNode* c = q->curr;
  uint64_t dt = now > q->now ? now - q->now : 0;
  q->now = now;
  if (c == nullptr || dt == 0) return false; KRAKEN_RQ_TEST_SERVED(c, dt)
  if (q->root != nullptr && dt > q->max_quantum) {
    q->max_quantum = dt;
    q->max_quantum_end = now;
    q->max_quantum_weight = c->weight;
  }
#if KRAKEN_RQ_MUTANT == 8
  ShiftVe(q, c, 2 * Virt(dt, c->weight));
#elif KRAKEN_RQ_MUTANT == 9 || KRAKEN_RQ_MUTANT == 10
  ShiftVe(q, c, (c->weight == kRqW0 + 1 ? (KRAKEN_RQ_MUTANT == 9 ? 4 : 2) : 1) * Virt(dt, c->weight));
#elif KRAKEN_RQ_MUTANT != 7
  ShiftVe(q, c, Virt(dt, c->weight));
#endif
  if (c->ve < c->vd) return false;
  NewRequest(c);
  return true;
}

void RqWake(RqQueue* q, RqNode* n, uint64_t now) {
#if KRAKEN_RQ_MUTANT != 4
  RqCharge(q, now);
#else
  (void)now;
#endif
#if KRAKEN_RQ_MUTANT == 5
  bool owes = true;
#else
  bool owes = !Eligible(q, n->ve);
#endif
  if ((n->meta & kRqDelayed) != 0 && !owes) {
    // Its debt is paid: the leave completes now (lag about 0, dropped), and
    // the wake is a join at zero lag below.
    TreeRemove(q, n);
    n->meta &= ~kRqDelayed;
    DropMember(q, n);
    ++q->delayed_removed;
  }
  if ((n->meta & kRqDelayed) != 0) {
    // It never left and still owes: it keeps its lag and gets its request back.
    TreeRemove(q, n);
    n->meta &= ~kRqDelayed;
    NewRequest(n);
    TreeInsert(q, n);
    ++q->delayed_woken;
    return;
  }
  Join(q, n);
  TreeInsert(q, n);
}

void RqStartCurr(RqQueue* q, RqNode* n, uint64_t now) {
  Join(q, n);
  q->curr = n;
  q->now = now;
}

void RqLeaveCurr(RqQueue* q) {
  RqNode* n = q->curr;
  if (n == nullptr) return;
  q->curr = nullptr;
  int64_t v = VirtualTime(q);
  int64_t lag = static_cast<int64_t>(Service(v - n->ve, n->weight));
  uint64_t abs_lag = static_cast<uint64_t>(lag < 0 ? -lag : lag);
  if (abs_lag > q->max_lag) q->max_lag = abs_lag;
  // E-2: a lag beyond the bound is clamped to it, and counted.
  int64_t bound = Virt(q->bound, n->weight);
  if (n->ve > v + bound || n->ve < v - bound) {
    q->clamp_lag = static_cast<int64_t>(Service(v - n->ve, n->weight));
    q->clamp_weight = n->weight;
    ShiftVe(q, n, (n->ve > v ? v + bound : v - bound) - n->ve);
    ++q->clamps;
  }
  n->meta |= kRqLeft;
#if KRAKEN_RQ_MUTANT == 3
  if (true) {
#else
  if (n->ve <= v) {
#endif
    DropMember(q, n);  // lag >= 0: dropped
    return;
  }
  // Negative lag: a zero-length request until it is picked (E-1).
  n->meta |= kRqDelayed;
  n->vd = n->ve;
  TreeInsert(q, n);
  ++q->delayed;
}

void RqPutCurr(RqQueue* q) {
  RqNode* n = q->curr;
  if (n == nullptr) return;
  q->curr = nullptr;
  TreeInsert(q, n);
}

RqNode* RqPickNext(RqQueue* q, uint64_t now) {
  RqNode* n = BestRunnable(q);
  if (n == nullptr) return nullptr;
  TreeRemove(q, n);
  q->curr = n;
  q->now = now;
  Rebase(q);
  return n;
}

bool RqWouldSwitch(RqQueue* q) {
  RqNode* n = BestRunnable(q);
  if (n == nullptr) return false;
  RqNode* c = q->curr;
  return c == nullptr || !Eligible(q, c->ve) || n->vd < c->vd;
}

uint64_t RqTicksLeft(const RqQueue* q) {
  const RqNode* c = q->curr;
  return c != nullptr && c->vd > c->ve ? Service(c->vd - c->ve, c->weight) : 0;
}

namespace {
uint64_t CountNodes(const RqNode* n) {
  return n == nullptr ? 0 : 1 + CountNodes(n->left) + CountNodes(n->right);
}
}  // namespace

uint64_t RqCount(const RqQueue* q) { return CountNodes(q->root); }

#if (defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS) || (defined(KRAKEN_PHASE_RESIDUE_FIRST) && KRAKEN_PHASE_RESIDUE_FIRST)
void RqDropCurr(RqQueue* q) {
  RqNode* n = q->curr;
  if (n == nullptr) return;
  q->curr = nullptr;
  n->meta |= kRqLeft;
  DropMember(q, n);
}

void RqTakeNode(RqQueue* q, RqNode* n, uint64_t now) {
  TreeRemove(q, n);
  q->curr = n;
  q->now = now;
  Rebase(q);
}
#endif

#if defined(KRAKEN_THREAD_SELFTEST) && KRAKEN_THREAD_SELFTEST == 5
RqNode* gRqTestNode[kRqTestNodes];
uint64_t gRqTestServed[kRqTestNodes];
#endif
