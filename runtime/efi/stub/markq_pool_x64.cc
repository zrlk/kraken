// Kraken EFI stub, x86-64: the marker's chunk pool (markq_x64.h). Untrusted.
// Compiled in every marker image (KRAKEN_MARKER).
//
// A chunk is 64 KiB: a header {next, n} and kMarkChunkTasks tasks. Two
// Treiber stacks hold chunks: the full list (a deque's spill) and the
// empty list. Each head is a 16-byte word {ptr, tag}, 16-aligned, changed
// only by Cas128 (ord_x64.asm). Every successful change adds 1 to the tag,
// so a pop that read {p, t} and then p->next cannot succeed after another
// CPU popped p, popped more, and pushed p back: the tag moved (ABA).
//
// The reserve (kMarkReserveChunks per CPU) is side-map slot kSmMarkQ, taken
// once by MarkPoolSetup. When the empty list is dry, MarkPoolTakeEmpty takes
// one 2 MiB frame (FrameAlloc) and carves it into 32 chunks; the frame is
// recorded, and MarkPoolCycleEnd gives every recorded frame back
// (FrameFreeChecked; a refusal is a PANIC), once every chunk is empty again.
// There is no maximum but the frame allocator's free frames: FrameAlloc's 0
// is the only "no chunk" (nullptr), which the caller must handle.
//
// A chunk is never unmapped or reused for anything else while the pool can
// reach it, so reading c->next of a chunk another CPU has just popped reads
// a valid word; the tag then refuses the stale CAS.

#include "markq_pool_x64.h"

#if defined(KRAKEN_MARKQ_POOL) && KRAKEN_MARKQ_POOL
#include "debug.h"
#include "frame_alloc_x64.h"  // FrameAlloc, FrameFreeChecked, kFrameBytes
#include "ord_x64.h"          // Cas128
#include "sidemap_x64.h"      // SideMapSlot, kSmMarkQ
#include "smp_ord_x64.h"      // Cas64, OrdLoad64, OrdStore64, Xadd64
#include "x64.h"              // kMaxCpus

extern uint32_t gCpuCount;  // stub_x64.cc: counted before WakeupAPs, then fixed

namespace {

constexpr uint64_t kChunksPerFrame = kFrameBytes / kMarkChunkBytes;  // 32
static_assert(sizeof(MarkChunk) <= kMarkChunkBytes, "a chunk is 64 KiB");
static_assert(kFrameBytes % kMarkChunkBytes == 0, "a frame holds whole chunks");
static_assert(KRAKEN_SIDEMAP_MARKQ_BYTES_PER_CPU == kMarkReserveChunks * kMarkChunkBytes,
              "the side map sizes the slot kSmMarkQ as the reserve MarkPoolSetup takes");

// A list head: {ptr, tag}, written only by Cas128.
struct alignas(16) Head {
  uint64_t ptr, tag;
};
Head gFull, gEmpty;

// The frames the pool grew by this cycle (a frame is the only growth unit).
// Bounded by the frame allocator's frames: a slot per frame it can hand out.
constexpr uint64_t kMaxGrown = 64 * 512;  // kMaxFrameBlocks x 512 frames (1 GiB per block)
uint64_t gGrown[kMaxGrown];
uint64_t gGrownN = 0;      // Xadd64: the next free slot
uint64_t gGrownTotal = 0;  // frames ever taken (the pool line's T is per cycle: gGrownN)
uint64_t gReturnedTotal = 0;
uint64_t gInUse = 0, gInUsePeak = 0;  // chunks out of the empty list (Xadd64; peak by Cas64)
uint64_t gChunks = 0;                 // chunks the pool holds in all (reserve + grown)
uint64_t gSetup = 0;

#if defined(KRAKEN_MARKQ_SELFTEST) && KRAKEN_MARKQ_SELFTEST == 1
// The drill's point, empty outside the self-test: in a pop, after
// it read {head, tag} and head->next and before its Cas128, where another
// CPU's pops and pushes make the read stale.
void (*gPopHook)(void* h, uint64_t ptr, uint64_t tag) = nullptr;
#define KRAKEN_MARKQ_POP_POINT(h, p, t) \
  if (gPopHook != nullptr) gPopHook((h), (p), (t));
#else
#define KRAKEN_MARKQ_POP_POINT(h, p, t)
#endif

// The tag a successful change writes. MARKQ_NEG=list_no_tag keeps it while
// the drill's pop point is armed, so only the drill meets an unmoved tag
// (the churn before it keeps its tags, or its own ABA would corrupt the lists).
uint64_t NextTag(uint64_t t) {
#if defined(KRAKEN_MARKQ_NEG_list_no_tag) && KRAKEN_MARKQ_NEG_list_no_tag
  if (gPopHook != nullptr) return t;
#endif
  return t + 1;
}

void Push(Head* h, MarkChunk* c) {
  for (;;) {
    const uint64_t p = OrdLoad64(&h->ptr), t = OrdLoad64(&h->tag);
    c->next = reinterpret_cast<MarkChunk*>(p);
    const uint64_t nt = NextTag(t);
    const Cas128Old o = Cas128(h, p, t, reinterpret_cast<uint64_t>(c), nt);
    if (o.lo == p && o.hi == t) return;
  }
}

MarkChunk* Pop(Head* h) {
  for (;;) {
    const uint64_t p = OrdLoad64(&h->ptr), t = OrdLoad64(&h->tag);
    if (p == 0) return nullptr;
    const uint64_t n = reinterpret_cast<uint64_t>(reinterpret_cast<MarkChunk*>(p)->next);
    KRAKEN_MARKQ_POP_POINT(h, p, t)
    const uint64_t nt = NextTag(t);
    const Cas128Old o = Cas128(h, p, t, n, nt);
    if (o.lo == p && o.hi == t) return reinterpret_cast<MarkChunk*>(p);
  }
}

void NoteTaken() {
  const uint64_t u = Xadd64(&gInUse, 1) + 1;
  for (uint64_t pk = OrdLoad64(&gInUsePeak); u > pk; pk = OrdLoad64(&gInUsePeak)) {
    if (Cas64(&gInUsePeak, pk, u) == pk) break;
  }
}

// One frame from the frame allocator, carved into chunks: the first is the
// caller's, the rest go on the empty list. nullptr: no frame.
MarkChunk* Grow() {
  const uint64_t pa = FrameAlloc();
  if (pa == 0) return nullptr;
  const uint64_t i = Xadd64(&gGrownN, 1);
  if (i >= kMaxGrown) PANIC("markq: more grown frames than the frame allocator has");
  OrdStore64(&gGrown[i], pa);
  Xadd64(&gGrownTotal, 1);
  Xadd64(&gChunks, kChunksPerFrame);
  for (uint64_t k = 1; k < kChunksPerFrame; ++k) {
    MarkChunk* c = reinterpret_cast<MarkChunk*>(pa + k * kMarkChunkBytes);
    c->n = 0;
    Push(&gEmpty, c);
  }
  MarkChunk* c = reinterpret_cast<MarkChunk*>(pa);
  c->n = 0;
  return c;
}

bool InFrame(uint64_t a, uint64_t frame) { return a >= frame && a < frame + kFrameBytes; }

}  // namespace

uint64_t MarkPoolReservePages(uint32_t cpus) {
  return (uint64_t{cpus} * kMarkReserveChunks * kMarkChunkBytes + 4095) / 4096;
}

void MarkPoolSetup() {
  if (Cas64(&gSetup, 0, 1) != 0) PANIC("markq: MarkPoolSetup twice");
  const uint64_t n = uint64_t{gCpuCount} * kMarkReserveChunks;
  const uint64_t base = SideMapSlot(kSmMarkQ, MarkPoolReservePages(gCpuCount));
  for (uint64_t k = 0; k < n; ++k) {
    MarkChunk* c = reinterpret_cast<MarkChunk*>(base + k * kMarkChunkBytes);
    c->n = 0;
    Push(&gEmpty, c);
  }
  OrdStore64(&gChunks, n);
}

MarkChunk* MarkPoolTakeListed() {
  MarkChunk* c = Pop(&gEmpty);
  if (c == nullptr) return nullptr;
  c->n = 0;
  NoteTaken();
  return c;
}

MarkChunk* MarkPoolTakeEmpty() {
  MarkChunk* c = Pop(&gEmpty);
  if (c == nullptr) c = Grow();
  if (c == nullptr) return nullptr;
  c->n = 0;
  NoteTaken();
  return c;
}

void MarkPoolPutEmpty(MarkChunk* c) {
  c->n = 0;
  Xadd64(&gInUse, ~uint64_t{0});
  Push(&gEmpty, c);
}

void MarkPoolFullPush(MarkChunk* c) { Push(&gFull, c); }
MarkChunk* MarkPoolFullPop() { return Pop(&gFull); }
bool MarkPoolFullEmpty() { return OrdLoad64(&gFull.ptr) == 0; }

void MarkPoolCycleEnd(uint64_t gen) {
  if (OrdLoad64(&gFull.ptr) != 0) PANIC("markq: a full chunk left at the term");
  if (OrdLoad64(&gInUse) != 0) PANIC("markq: a chunk out of the pool at the term");
  const uint64_t grown = OrdLoad64(&gGrownN);
  // Every chunk is on the empty list. Those inside a grown frame are taken
  // off it (the list is rebuilt from the rest), then the frame goes back.
  MarkChunk* keep = nullptr;
  uint64_t kept = 0, dropped = 0;
  for (MarkChunk* c = Pop(&gEmpty); c != nullptr; c = Pop(&gEmpty)) {
    bool grown_chunk = false;
    const uint64_t a = reinterpret_cast<uint64_t>(c);
    for (uint64_t i = 0; i < grown && !grown_chunk; ++i) grown_chunk = InFrame(a, gGrown[i]);
    if (grown_chunk) {
      ++dropped;
    } else {
      c->next = keep;
      keep = c;
      ++kept;
    }
  }
  for (MarkChunk* c = keep; c != nullptr;) {
    MarkChunk* nx = c->next;
    Push(&gEmpty, c);
    c = nx;
  }
  if (dropped != grown * kChunksPerFrame) PANIC("markq: a grown frame's chunk missing at the term");
  uint64_t returned = 0;
  for (uint64_t i = 0; i < grown; ++i) {
#if defined(KRAKEN_MARKQ_NEG_pool_no_return) && KRAKEN_MARKQ_NEG_pool_no_return
    if (i == 0) continue;  // MARKQ_NEG=pool_no_return: the first grown frame is kept
#endif
    if (!FrameFreeChecked(gGrown[i])) PANIC("markq: a grown frame refused by the frame allocator");
    ++returned;
  }
  Xadd64(&gReturnedTotal, returned);
  OrdStore64(&gChunks, kept);
  const uint64_t peak = OrdLoad64(&gInUsePeak);
  OrdStore64(&gInUsePeak, 0);
  OrdStore64(&gGrownN, 0);
  DisplayString("markq pool: gen ");
  DisplayUint64(gen);
  DisplayString(", chunks in use peak ");
  DisplayUint64(peak);
  DisplayString(", frames taken ");
  DisplayUint64(grown);
  DisplayString(", returned ");
  DisplayUint64(returned);
  DisplayString("\n");
}

uint64_t MarkPoolChunks() { return OrdLoad64(&gChunks); }
uint64_t MarkPoolGrownTotal() { return OrdLoad64(&gGrownTotal); }
uint64_t MarkPoolEmptyCount() {
  uint64_t n = 0;
  for (const MarkChunk* c = reinterpret_cast<const MarkChunk*>(OrdLoad64(&gEmpty.ptr)); c != nullptr; c = c->next) ++n;
  return n;
}

#if defined(KRAKEN_MARKQ_SELFTEST) && KRAKEN_MARKQ_SELFTEST == 1
void MarkPoolSetPopHook(void (*hook)(void* head, uint64_t ptr, uint64_t tag)) { gPopHook = hook; }
void* MarkPoolEmptyHead() { return &gEmpty; }
#endif

#endif  // KRAKEN_MARKQ_POOL
