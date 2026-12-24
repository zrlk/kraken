/*
 * Kraken EFI stub, x86-64: the colour drill on the phase handshake (build.sh PHASE_COLOURS=1;
 * COLOURS=1, HEAL_DRILL=1, PHASE_HS=1, PHASE_SELFTEST=1, DRIVE_POLICY=always, no DOMAINS; a test
 * build): the handshake's flips carry the heap's colour, with the trusted heal leaf (slot 38)
 * unchanged.
 *
 * - The colour of generation g is PhaseColourOf(g): three colours, one good at a time; the two
 *   marking colours alternate per marking cycle, and the third is the relocation colour. Every
 *   4th generation (g mod 4 = 3) is bit 46, a recolour only (nothing moves here). The others are
 *   marking generations, m = g - g / 4 of them before g: bit 44 (every thread's good colour from
 *   birth, kInitialBadMask) at even m, bit 45 at odd m, so the two alternate across a bit-46
 *   generation too (g = 2, 4, 5, 6, 8: bits 44, 45, 44, 45, 44). A thread's bad mask is the
 *   other two colours, as kInitialBadMask.
 * - The flipper (the one PhaseFlip thread, gPhaseFlipper) is the phase word's one publisher
 *   (runtime_x64.h): HealDrillBegin opens one count cycle before it flips (the flipper waits for
 *   the open bit), and at each flip, before the new generation is stored, PhasePublish gives the
 *   phase word the new generation's colour and keeps the cycle open (heal_raw_selftest t19). No
 *   HealCycleEnd: the leaf never finds the cycle closed, so no heal call faults at a flip.
 * - A thread's bad mask changes only at its dispatch (PhaseDispatch, interrupts masked, the
 *   thread not running), to the colours other than its generation's; checked there.
 * - The mutators: kernel threads (not counted live), mutator i homed on CPU i mod the CPU count (the
 *   boot CPU's from PhaseSelfTestStart, each AP's from its test job after HealDrillBegin), that each
 *   wait for the open cycle, then keep one object whose word 0 holds
 *   the object itself, coloured (published in gObj). Every other load is of another mutator's
 *   object, which another CPU may already have healed to a newer colour while this thread still
 *   runs with its older mask. A load whose colour the thread's own mask calls bad takes slot
 *   38's routine word (the barrier's slow path), and the result is checked: the same address,
 *   one colour bit, and, when this call's CAS wrote it (this CPU's lost-CAS count unchanged, with
 *   interrupts masked around the call), the phase word's colour whenever no flip came between the
 *   two reads of it around the call. Every 64 loads a new object comes from the CPU's slab (interrupts masked:
 *   nothing else on the CPU moves it then; a unit's fast path is rewound past it), every 16 the
 *   thread yields (its dispatch flips it). They stop once the flipper is done, and park.
 * - The heal cycle's heap range covers every CPU's slab: HeapCarveApSlabs gives the APs their
 *   slabs from the carved top of the boot CPU's (inside S, mapped and zeroed), and HealDrillBegin
 *   publishes [lowest start, highest limit).
 * - PHASE_COLOURS_NEG (each must fail): colour_end (1: the first flip ends the heal cycle after
 *   its publish, so a mutator's heal faults: "heal: no cycle published"); no_mask_flip (2: the
 *   dispatch does not change the mask: "phase colours: a thread dispatched with a mask other than
 *   its generation's"); narrow_range (3: the APs keep their early slabs and the cycle covers the
 *   boot CPU's slab only, so a mutator's heal on an AP's object faults: "heal: slot outside the
 *   heap"). HEAL_NEG=fs_colour with this knob: the leaf takes the colour from the thread's mask, so
 *   an unflipped mutator's heal takes the old colour: "phase colours: a heal took a colour other
 *   than the phase's".
 * The words: gColourFlips (the flipper's only), MutStat (one block per mutator, written by that
 * mutator only), gObj[i] (mutator i's only), the mutators' objects (each written by its mutator
 * before it is published, then by the leaf's CAS only).
 */
#include "phase_x64.h"

#if defined(KRAKEN_PHASE_COLOURS) && KRAKEN_PHASE_COLOURS
#if !(defined(KRAKEN_PHASE_SELFTEST) && KRAKEN_PHASE_SELFTEST) || !(defined(KRAKEN_COLOURS) && KRAKEN_COLOURS) || \
    !(defined(KRAKEN_HEAL_DRILL) && KRAKEN_HEAL_DRILL) || (defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS)
#error "PHASE_COLOURS needs PHASE_SELFTEST, COLOURS and HEAL_DRILL, without DOMAINS"
#endif
#include <stdint.h>

#include "debug.h"         // PANIC, DisplayString, DisplayUint64
#include "heal_x64.h"      // HealCycleDesc, HealCycleEnd, SccKabiLeaf38
#include "ord_x64.h"       // OrdLoad64, OrdStore64, IrqSaveCli, IrqRestore
#include "runtime_x64.h"   // SccTcb, SccRtPair, gGcPhase, PhasePublish, GoodColourOf
#include "thread_x64.h"    // SccRtPark, TestThreadOn
#include "windows_x64.h"   // kColourMask, kColourShift
#include "x64.h"           // Cpu, ThisCpuIndex

extern Cpu gCpus[kMaxCpus];     // stub_x64.cc
extern "C" uint32_t gCpuCount;  // stub_x64.cc
SccTcb* KernelSpawnDetached(const void* entry, uint64_t arg);  // thread_x64.cc

namespace {
constexpr uint32_t kMutators = 8;
constexpr uint64_t kObjBytes = 32;  // header, word 0, two spare words
constexpr uint64_t kObjHeader = 3 | uint64_t{1} << 8 | uint64_t{1} << 36;  // one scalar word, k = 1
using LeafFn = KRAKEN_SCC_ABI SccRtPair (*)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

struct alignas(64) MutStat {
  uint64_t loads;    // loads of word 0
  uint64_t slow;     // loads the mutator's mask called bad: slot 38 called
  uint64_t objs;     // objects taken from a slab
  uint64_t cpus;     // the CPUs (bit = dense index, below 64) it took an object on
  uint64_t done;     // stopped (the flipper was done)
  uint64_t spare[3];
};
static_assert(sizeof(MutStat) == 64, "one line per mutator");
MutStat gMut[kMutators];
uint64_t gColourFlips;  // flips that published a colour (the flipper's only)
uint64_t gObj[kMutators];  // each mutator's current object (its word 0 is loaded by the others too)

SccTcb* Self() {
  SccTcb* t;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(t));
  return t;
}

// A new object on this CPU's slab, coloured with good, its word 0 holding itself (0: the slab is full).
uint64_t NewObj(uint64_t good, MutStat& s) {
  const uint64_t f = IrqSaveCli();
  Cpu& c = gCpus[ThisCpuIndex()];
  uint64_t obj = 0;
  if (c.small_alloc_slab + kObjBytes <= c.small_alloc_slab_limit) {
    uint64_t* p = reinterpret_cast<uint64_t*>(c.small_alloc_slab);
    c.small_alloc_slab += kObjBytes;
    p[0] = kObjHeader;
    obj = reinterpret_cast<uint64_t>(p + 1) | good;
    OrdStore64(p + 1, obj);
    const uint64_t i = ThisCpuIndex();
    if (i < 64) s.cpus |= uint64_t{1} << i;
  }
  IrqRestore(f);
  return obj;
}

[[noreturn]] KRAKEN_SCC_ABI void PhaseColourMutator(uint64_t i) {
  SccTcb* self = Self();
  MutStat& s = gMut[i];
  PhaseColourWaitOpen();  // HealDrillBegin's cycle (the boot CPU's mutators may run before it)
  const LeafFn leaf = reinterpret_cast<LeafFn>(reinterpret_cast<uint64_t>(&SccKabiLeaf38));  // the routine word
  uint64_t obj = NewObj(GoodColourOf(OrdLoad64(&self->bad_mask)), s);
  if (obj == 0) PANIC("phase colours: no room on the slab for a mutator's first object");
  OrdStore64(&s.objs, 1);
  OrdStore64(&gObj[i], obj);
  for (uint64_t n = 1; OrdLoad64(&gColourFlips) < KRAKEN_PHASE_FLIPS; ++n) {
    // Odd n: another mutator's object, which a CPU already past a flip may have healed to the new
    // colour while this thread still runs with its old mask (a stale mask's slow path).
    const uint64_t other = (n & 1) != 0 ? OrdLoad64(&gObj[(i + n / 2) % kMutators]) : 0;
    uint64_t* word = reinterpret_cast<uint64_t*>((other != 0 ? other : obj) & ~kColourMask);
    const uint64_t w = OrdLoad64(word);
    OrdStore64(&s.loads, s.loads + 1);
    if ((w & OrdLoad64(&self->bad_mask)) != 0) {
      // The barrier's slow path: slot = base - 0, base = the word's own address (any colour).
      // Interrupts masked around it, so no other thread on this CPU heals between the two reads
      // of this CPU's lost-CAS count: an unchanged count means this call's CAS wrote r.a.
      const uint64_t f = IrqSaveCli();
      const uint64_t me = ThisCpuIndex(), lost0 = HealCountsCpu(me).cas_lost;
      const uint64_t p0 = HealLoad64(&gGcPhase);
      const SccRtPair r = leaf(0, reinterpret_cast<uint64_t>(word), 0, w, 0);
      const uint64_t p1 = HealLoad64(&gGcPhase);
      const bool wrote = HealCountsCpu(me).cas_lost == lost0;
      IrqRestore(f);
      const uint64_t col = r.a & kColourMask;
      if ((r.a & ~kColourMask) != (w & ~kColourMask)) PANIC("phase colours: a heal changed the address");
      if (col == 0 || (col & (col - 1)) != 0) PANIC("phase colours: a heal's result has not one colour");
      // A lost CAS returns the word as another heal left it, perhaps under the phase before.
      if (wrote && (p0 & kPhaseCycleMask) == (p1 & kPhaseCycleMask) && col != (p1 & kColourMask)) {
        PANIC("phase colours: a heal took a colour other than the phase's");
      }
      OrdStore64(&s.slow, s.slow + 1);
    }
    if (n % 64 == 0) {
      const uint64_t o = NewObj(GoodColourOf(OrdLoad64(&self->bad_mask)), s);
      if (o != 0) {
        obj = o;
        OrdStore64(&s.objs, s.objs + 1);
        OrdStore64(&gObj[i], obj);
      }
    }
    if (n % 16 == 0) {  // a yield: the dispatch flips this thread (and sets its mask)
      SccRtUnpark(self);
      SccRtPark();
    }
  }
  OrdStore64(&s.done, 1);
  for (;;) SccRtPark();
}
}  // namespace

uint64_t PhaseColourOf(uint64_t gen) { return uint64_t{1} << (kColourShift + (gen % 4 == 3 ? 2 : (gen - gen / 4) % 2)); }

void PhaseColourWaitOpen() {
  while (!PhaseOpen()) __asm__ volatile("pause");
}

void PhaseColourFlip(uint64_t gen) {
  if (!PhaseOpen()) PANIC("phase colours: the heal cycle is not open at a flip");
  PhasePublish(PhaseColourOf(gen));
  OrdStore64(&gColourFlips, gColourFlips + 1);
#if defined(KRAKEN_PHASE_COLOURS_NEG) && KRAKEN_PHASE_COLOURS_NEG == 1  // colour_end: the cycle ends at the first flip
  if (gen == 1) HealCycleEnd();
#endif
}

void PhaseColourDispatch(SccTcb* t, uint64_t gen) {
#if !defined(KRAKEN_PHASE_COLOURS_NEG) || KRAKEN_PHASE_COLOURS_NEG != 2  // no_mask_flip: the mask stays
  t->bad_mask = kColourMask & ~PhaseColourOf(gen);
#endif
  if (gen != 0 && GoodColourOf(t->bad_mask) != PhaseColourOf(gen)) {
    PANIC("phase colours: a thread dispatched with a mask other than its generation's");
  }
}

// The mutators homed on this CPU (KernelSpawn queues a thread where it is spawned).
void PhaseColourSpawnHere() {
  const uint32_t me = ThisCpuIndex(), n = gCpuCount;
  for (uint32_t i = 0; i < kMutators; ++i) {
    if (i % n == me) KernelSpawnDetached(reinterpret_cast<const void*>(&PhaseColourMutator), i);
  }
}

void PhaseColourStart() { PhaseColourSpawnHere(); }

void PhaseColourApJobs() {
  for (uint32_t j = 1; j < gCpuCount && j < kMutators; ++j) TestThreadOn(j, &PhaseColourSpawnHere);
}

void PhaseColourApSlabs(uint64_t ap_bytes) {
#if !defined(KRAKEN_PHASE_COLOURS_NEG) || KRAKEN_PHASE_COLOURS_NEG != 3  // narrow_range: the APs keep their early slabs
  if (gCpuCount < 2) return;
  const uint64_t share = ap_bytes / (gCpuCount - 1);
  uint8_t* p = gCpus[0].small_alloc_slab_limit;  // the carved top of the boot CPU's slab
  for (uint32_t j = 1; j < gCpuCount; ++j) {
    Cpu& c = gCpus[j];
    if (c.small_alloc_slab != c.small_alloc_slab_start) PANIC("phase colours: an AP's early slab was used before the carve");
    c.small_alloc_slab = p;
    c.small_alloc_slab_start = p;
    p += share;
    c.small_alloc_slab_limit = p;
  }
#else
  (void)ap_bytes;
#endif
}

void PhaseColourRange(HealCycleDesc& d) {
#if !defined(KRAKEN_PHASE_COLOURS_NEG) || KRAKEN_PHASE_COLOURS_NEG != 3  // narrow_range: the boot CPU's slab only
  uint64_t lo = d.lo, hi = d.hi;
  for (uint32_t j = 0; j < gCpuCount; ++j) {
    const uint64_t s = reinterpret_cast<uint64_t>(gCpus[j].small_alloc_slab_start);
    const uint64_t e = reinterpret_cast<uint64_t>(gCpus[j].small_alloc_slab_limit);
    lo = s < lo ? s : lo;
    hi = e > hi ? e : hi;
  }
  if (hi - lo > (uint64_t{KRAKEN_HEAP_MB} << 20)) PANIC("phase colours: the CPUs' slabs are not one heap range");
  d.lo = lo;
  d.hi = hi;
#else
  (void)d;
#endif
}

void PhaseColourReport() {
  uint64_t loads = 0, slow = 0, objs = 0, cpus = 0, done = 0;
  for (uint32_t i = 0; i < kMutators; ++i) {
    loads += OrdLoad64(&gMut[i].loads);
    slow += OrdLoad64(&gMut[i].slow);
    objs += OrdLoad64(&gMut[i].objs);
    cpus |= OrdLoad64(&gMut[i].cpus);
    done += OrdLoad64(&gMut[i].done);
  }
  const uint64_t p = HealLoad64(&gGcPhase);
  DisplayString("phase colours: colour flips ");
  DisplayUint64(OrdLoad64(&gColourFlips));
  DisplayString(", phase cycle ");
  DisplayUint64(p & kPhaseCycleMask);
  DisplayString(", good colour ");
  DisplayUint64(p & kColourMask);
  DisplayString(", open ");
  DisplayUint64((p & kPhaseOpen) != 0 ? 1 : 0);
  DisplayString("\n");
  DisplayString("phase colours: mutators ");
  DisplayUint64(kMutators);
  DisplayString(", done ");
  DisplayUint64(done);
  DisplayString(", loads ");
  DisplayUint64(loads);
  DisplayString(", slow paths ");
  DisplayUint64(slow);
  DisplayString(", objects ");
  DisplayUint64(objs);
  DisplayString(", CPUs ");
  DisplayUint64(cpus);
  DisplayString("\n");
}
#endif  // KRAKEN_PHASE_COLOURS
