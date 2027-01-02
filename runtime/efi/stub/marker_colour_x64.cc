/*
 * Kraken EFI stub, x86-64: the marker's allocation colour, TAMS and young
 * test (mark_x64.h, "Allocation colour"; built only in the marker's test
 * image, GC_MARKER_TEST=2). Untrusted, test-image code.
 *
 * Words:
 * - gMarkClamp: the generation whose round A ran (the flipper, before the
 *   round); gMarkDone: the generation whose MarkFlipDone started (`h1c`).
 * - per CPU c, written by c only with interrupts masked: tams, tams_block,
 *   tams_gen. c is CLAMPED while tams_gen < gMarkClamp: its block's lim is
 *   held at cur, so SccRtAllocFast's room test sends every object to
 *   SccRtAlloc's Place (alloc_fast_x64.asm unchanged). A CPU that joins late is
 *   clamped by the same test (its first object goes to Place anyway).
 * - Colour, fixed by Place's entry reads (interrupts masked to the push):
 *   clamped and gMarkDone >= gMarkClamp: black (TAMS recorded, clamp
 *   cleared, no push); clamped and gen published (PhaseGenLoad() >=
 *   gMarkClamp): grey (pushed after its header is stored); clamped, not yet
 *   published: white (pre-`h1`). Read order K, P, D: P before D (a stale D
 *   with a new P across a whole cycle is excluded; loads are not reordered
 *   with loads, x86 TSO).
 * - Young (the marker's black, untrusted mirror of O-e): hdr in c's TAMS
 *   block at >= tams with tams_gen = gMarkClamp, or in a group stamped with
 *   gMarkClamp (taken by a CPU after its TAMS record).
 */
#include "mark_x64.h"

#include "debug.h"             // PANIC, DisplayString, DisplayUint64
#include "heap_budget_x64.h"   // HeapBudgetEnd
#include "heap_x64.h"          // HeapSBase, HeapMappedBytes, kBlockBytes
#include "marktrace_x64.h"     // MarkObjectBirth
#include "ord_x64.h"           // OrdLoad64, OrdStore64, Xadd64, Cas64, IrqRestore
#include "thread_x64.h"        // CpuRound (KRAKEN_SMP_ROUNDS: PHASE_HS=1 builds it)
#include "x64.h"               // Cpu, AllocBlock, gCpus, ThisCpuIndex, readgsqword, rdtsc, kMaxCpus
#include "x64_mmu.h"           // AllocatePages
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
#include "marker_dom_x64.h"    // MarkDomSelfRec
#endif

extern Cpu gCpus[kMaxCpus];     // stub_x64.cc
extern "C" uint32_t gCpuCount;  // stub_x64.cc
#if defined(KRAKEN_PHASE_HS) && KRAKEN_PHASE_HS
uint64_t PhaseGenLoad();        // phase_x64.cc (GC_MARKER_TEST=2 only)
#else
// Without the phase layer nothing flips: MarkFlip is never called and no CPU is clamped.
static uint64_t PhaseGenLoad() { return 0; }
#endif

namespace {

struct alignas(64) ColourCpu {
  uint64_t tams, tams_block, tams_gen;
  uint64_t term_seen;   // answered a termination round (MarkRoundFn)
  uint64_t grey_held;   // the last Place's colour was grey: interrupts stay masked to MarkBirth
  uint64_t place_t0;    // rdtsc at that Place's entry
};
ColourCpu gC[kMaxCpus];

uint64_t gMarkClamp, gMarkDone;
uint64_t* gGroupGen = nullptr;  // per group of S: the generation it was taken young in (0: never)
uint64_t gGroups = 0, gSBase = 0;

MarkColourCounts gN;  // shared words, Xadd64 only

void Count(uint64_t MarkColourCounts::*f) { Xadd64(&(gN.*f), 1); }
void Max(uint64_t* p, uint64_t v) {
  for (uint64_t m = OrdLoad64(p); m < v;) {
    const uint64_t was = Cas64(p, m, v);
    if (was == m) break;
    m = was;
  }
}

AllocBlock* Block() { return reinterpret_cast<AllocBlock*>(readgsqword(offsetof(Cpu, alloc_block))); }

bool Clamped(const ColourCpu& c, uint64_t k) { return c.tams_gen < k; }

// Masked, own CPU: the TAMS record once gen k is complete, and the clamp
// cleared. First caller wins (Place's black arm or the termination round).
// No bump is in flight: lim <= cur while clamped, so a fast path started
// after round A goes slow; round A's one in-flight bump ended before `h1c`.
void TamsIfPending(ColourCpu& c, uint64_t k, bool from_round) {
  AllocBlock* b = Block();
  const uint64_t start = readgsqword(offsetof(Cpu, block_start)), end = readgsqword(offsetof(Cpu, block_end));
  const uint64_t cur = OrdLoad64(&b->cur), held = HeapBudgetEnd();
  c.tams = start == 0 ? 0 : cur;
  c.tams_block = start;
  KRAKEN_MARK_NEG19_SKIP(from_round) OrdStore64(&c.tams_gen, k);  // the young test (any CPU) reads it
  Count(from_round ? &MarkColourCounts::tams_round : &MarkColourCounts::tams_place);
  // Clamp cleared: only on words within their bounds (else Place faults on them, as today).
  if (start != 0 && start <= cur && cur <= held && held <= end) AllocLimTams(b, held);
}

void ClampFn(void*) {
  ColourCpu& c = gC[ThisCpuIndex()];
  const uint64_t k = OrdLoad64(&gMarkClamp);
  // A CPU that answered a termination round is past every earlier cycle.
  if (c.term_seen != 0 && c.tams_gen + 1 < k) PANIC("marker: a CPU still clamped from an earlier cycle at round A");
  AllocBlock* b = Block();
  AllocLimSet(b, OrdLoad64(&b->cur));  // lim := cur: this CPU's own word (one writer)
  Count(&MarkColourCounts::clamps);
}

void RoundFn(void*) {
  ColourCpu& c = gC[ThisCpuIndex()];
  c.term_seen = 1;
  const uint64_t k = OrdLoad64(&gMarkClamp); KRAKEN_MARK_CLAMP_LOST(Clamped(c, k))
  if (Clamped(c, k) && OrdLoad64(&gMarkDone) >= k) TamsIfPending(c, k, true);
  KRAKEN_MARK_HEAL_PLACE()  // the heal's own TAMS record (HealMarkPlace); empty here
  KRAKEN_LINE_HEAL_CHAIN_NEG_ROUND()  // LINE_HEAL_CHAIN_NEG=1 only (mark_x64.h); empty here
  Count(&MarkColourCounts::round_calls);
}

void Stamp(uint64_t lo, uint64_t bytes, uint64_t k) {
  if (gGroupGen == nullptr || lo < gSBase) return;
  for (uint64_t g = (lo - gSBase) / kBlockBytes; g < gGroups && gSBase + g * kBlockBytes < lo + bytes; ++g) {
    OrdStore64(&gGroupGen[g], k);
    Count(&MarkColourCounts::young_groups);
  }
}

}  // namespace

void MarkColourInit() {
  gSBase = HeapSBase();
  gGroups = HeapMappedBytes() / kBlockBytes;
  gGroupGen = reinterpret_cast<uint64_t*>(SideMapSlot(kSmGroupGen, (gGroups * 8 + 4095) / 4096));
}

// Only MarkFlip and MarkFlipDone call these, from PhaseFlip, which PHASE_HS=1 builds with its
// rounds (KRAKEN_SMP_ROUNDS); in a =2 image without the phase layer they are never reached.
void MarkColourClamp(uint64_t gen) {
  OrdStore64(&gMarkClamp, gen);
#if KRAKEN_SMP_ROUNDS
  CpuRound(&ClampFn, nullptr);  // round A: every CPU in the scheduler, before the publish
#else
  PANIC("marker: round A without rounds (KRAKEN_SMP_ROUNDS)");
#endif
}

void MarkColourDone(uint64_t gen) { OrdStore64(&gMarkDone, gen); }

void MarkColourRound() {
#if KRAKEN_SMP_ROUNDS
  CpuRound(&RoundFn, nullptr);
#else
  PANIC("marker: a termination round without rounds (KRAKEN_SMP_ROUNDS)");
#endif
}

uint64_t MarkPlaceLim(AllocBlock* b, uint64_t start, uint64_t end, uint64_t cur) {
  ColourCpu& c = gC[ThisCpuIndex()];
  const uint64_t raw = AllocLimHeap(b);
  c.grey_held = 0;
  const uint64_t k = OrdLoad64(&gMarkClamp);
  if (!Clamped(c, k)) return raw;
  const uint64_t p = PhaseGenLoad();  // P before D (the header)
  const uint64_t d = OrdLoad64(&gMarkDone);
  if (d >= k) {  // black: `h1c` seen
    TamsIfPending(c, k, false); KRAKEN_MARK_TAMS_GAP_COUNT()
    return AllocLimHeap(b);  // the held allowance's end (or the raw words, which then fault)
  }
  if (p >= k) {
    c.grey_held = 1;
    c.place_t0 = rdtsc();
  }
  // Grey or white: the tolerance. An interrupted fast path may leave lim < cur <= HeapBudgetEnd().
  const uint64_t held = HeapBudgetEnd();
#if defined(KRAKEN_MARKER_NEG) && KRAKEN_MARKER_NEG == 4  // MARKER_NEG=no_place_tolerance: the raw lim, as today
  (void)start, (void)end, (void)held;
  if (false) {
#else
  if (start != 0 && start <= cur && cur <= held && held <= end && raw <= cur) {
#endif
    if (raw != cur) Count(&MarkColourCounts::tolerated);
    AllocLimSet(b, cur);  // re-clamped
    return held;               // :175's checks pass; :178's room is the held allowance
  }
  return raw;  // no block yet (its refill re-clamps), or broken words (Place returns 2)
}

void MarkReclamp(AllocBlock* b) {
#if defined(KRAKEN_MARKER_NEG) && KRAKEN_MARKER_NEG == 5  // MARKER_NEG=no_reclamp: a refill un-clamps
  (void)b;
  return;
#endif
  const ColourCpu& c = gC[ThisCpuIndex()];
  if (Clamped(c, OrdLoad64(&gMarkClamp))) AllocLimSet(b, OrdLoad64(&b->cur));
}

void MarkNewGroup(uint64_t g, uint64_t bytes) {
  if (g == 0) return;
  const ColourCpu& c = gC[ThisCpuIndex()];
  const uint64_t k = OrdLoad64(&gMarkClamp);
  if (k != 0 && c.tams_gen == k) Stamp(g, bytes, k); KRAKEN_MARK_YOUNG_WINDOW_CHECK(c.tams_gen, c.grey_held, k)  // taken after this CPU's TAMS: young
}

void MarkIrqRestore(uint64_t fl) {
#if defined(KRAKEN_MARKER_NEG) && KRAKEN_MARKER_NEG == 7  // MARKER_NEG=grey_push_unmasked: unmasked before the push
  IrqRestore(fl);
#else
  if (gC[ThisCpuIndex()].grey_held == 0) IrqRestore(fl);
#endif
}

void MarkBirth(uint64_t base, uint64_t fl) {
  ColourCpu& c = gC[ThisCpuIndex()];
  if (c.grey_held == 0) return;
  c.grey_held = 0;
  // The header is stored: MarkObjectBirth accepts it (counted push, O-a). No young test: the colour rule
  // pushes a grey birth (its Place read the clamp before `h1c`) whatever a young table says of it.
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  MarkObjectBirth(base, MarkDomSelfRec());  // charged to the allocating thread's record (marker_dom_x64.h)
#else
  MarkObjectBirth(base, 0);
#endif
  Count(&MarkColourCounts::grey_pushes);
  Max(&gN.max_grey_masked_ticks, rdtsc() - c.place_t0);
  IrqRestore(fl);
}

uint64_t MarkCycleGen() { return OrdLoad64(&gMarkClamp); }

bool MarkYoung(uint64_t hdr) { KRAKEN_MARK_HEAL_YOUNG(hdr)  // the heal's young table once rolled over (marker_heal)
  const uint64_t k = OrdLoad64(&gMarkClamp);
  if (k == 0) return false;
  for (uint32_t j = 0; j < gCpuCount; ++j) {
    const ColourCpu& c = gC[j];
    if (OrdLoad64(&c.tams_gen) != k || c.tams_block == 0) continue;
    if (hdr >= c.tams && hdr < c.tams_block + kBlockBytes && hdr >= c.tams_block) return true;
  }
  if (gGroupGen != nullptr && hdr >= gSBase) {
    const uint64_t g = (hdr - gSBase) / kBlockBytes;
    if (g < gGroups && OrdLoad64(&gGroupGen[g]) == k) return true;
  }
  return false;
}

bool MarkTamsAll(uint64_t gen) {
  const uint32_t self = ThisCpuIndex();
  for (uint32_t j = 0; j < gCpuCount; ++j) {
    if (j != self && OrdLoad64(&gCpus[j].smp_joined) == 0) continue;
    if (OrdLoad64(&gC[j].tams_gen) != gen) return false;
  }
  return true;
}

MarkTams MarkTamsOf(uint32_t cpu) {
  return MarkTams{gC[cpu].tams, gC[cpu].tams_block, OrdLoad64(&gC[cpu].tams_gen)};
}

MarkColourCounts MarkColourCountsOf() {
  MarkColourCounts c;
  const uint64_t* src = reinterpret_cast<const uint64_t*>(&gN);
  uint64_t* dst = reinterpret_cast<uint64_t*>(&c);
  for (uint64_t i = 0; i < sizeof(c) / 8; ++i) dst[i] = OrdLoad64(src + i);
  return c;
}

#if defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK
uint64_t MarkGroupGenOf(uint64_t g) { return gGroupGen != nullptr && g < gGroups ? OrdLoad64(&gGroupGen[g]) : 0; }
#endif

#if defined(KRAKEN_MARKER_CENSUS) && KRAKEN_MARKER_CENSUS
#include "heal_x64.h"  // heal_mark_x64.h: HealMarkSetOfColour (MARKER_CENSUS needs the heal's mark mode)
namespace {
uint64_t gYoungWindowNotGrey;  // Xadd64 only
}  // namespace

// MarkNewGroup, interrupts masked (mark_x64.h, MARKER_CENSUS): the heal armed for this colour, no TAMS
// record of this CPU's for the cycle, and not a grey Place. The arm is read as HealMarkTake reads it.
void MarkYoungWindowCheck(uint64_t tams_gen, uint64_t grey_held, uint64_t k) {
  if (k == 0 || tams_gen == k || grey_held != 0) return;
  const HealMarkSet* const s = HealMarkSetOfColour(HealLoad64(&gGcPhase) & kColourMask);
  if (s != nullptr && HealLoad64(&s->tams) != 0) Xadd64(&gYoungWindowNotGrey, 1);
}

uint64_t MarkYoungWindowNotGrey() { return OrdLoad64(&gYoungWindowNotGrey); }

void MarkYoungWindowReport() {
  DisplayString(", young window not grey ");
  DisplayUint64(OrdLoad64(&gYoungWindowNotGrey));
}
#endif

#if defined(KRAKEN_ALLOC_FAST_COLOURS) && KRAKEN_ALLOC_FAST_COLOURS
/* ALLOC_FAST_COLOURS: while this CPU is clamped every write of lim is followed by lim := cur (round A,
   MarkReclamp after a refill, MarkPlaceLim's re-clamp, the give-back), so at a termination round a
   clamped CPU has lim <= cur. A clamped CPU with lim > cur lets the asm bump past the clamp: counted
   (MARKER_NEG=no_reclamp's detector). */
namespace {
uint64_t gClampLost;
}  // namespace
void MarkClampLost(bool clamped) {
  const AllocBlock* b = Block();
  if (clamped && OrdLoad64(&b->lim) > OrdLoad64(&b->cur)) Xadd64(&gClampLost, 1);
}
void MarkClampLostReport() {
  DisplayString("marker clamp: lost ");
  DisplayUint64(OrdLoad64(&gClampLost));
  DisplayString("\n");
}
#endif
