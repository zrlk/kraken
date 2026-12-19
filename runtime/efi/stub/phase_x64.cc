/*
 * Kraken EFI stub, x86-64: the phase handshake's first slice (PHASE_HS=1, build.sh): the
 * generation word, the CPUs' and the threads' acknowledgements of it, and
 * the flip at dispatch (phase_x64.h says what it is and is not).
 *
 * The words and who writes them (no C++ ordering: ord_x64.h's routines):
 * - gPhaseGen, the target generation: one writer at a time (the flipping
 *   thread, PHASE_SELFTEST), a plain store (OrdStore64); read by OrdLoad64.
 *   It only grows.
 * - Cpu::phase_ack: written only by its own CPU, interrupts masked
 *   (PhaseAckLocal), OrdStore64; read by OrdLoad64 (the report). It only grows:
 *   each write is a later read of gPhaseGen on the same CPU.
 * - SccTcb::ckpt (the thread's generation): changed only by one
 *   compare-exchange (Cas64) from the value read to the target, so that two
 *   flippers of one thread cannot both win. Today the only flipper is the
 *   dispatch on the thread's own CPU; the queue walk of a later slice is the
 *   second.
 */
#include "phase_x64.h"

#if defined(KRAKEN_PHASE_HS) && KRAKEN_PHASE_HS
#include <stdint.h>

#include "debug.h"         // PANIC, DisplayString, DisplayUint64
#include "ord_x64.h"       // OrdLoad64, OrdStore64, Cas64, Xadd64
#include "runtime_x64.h"   // SccTcb, kSavedPreempted
#include "x64.h"           // Cpu, ThisCpuIndex, rdtsc

extern Cpu gCpus[kMaxCpus];       // stub_x64.cc
extern "C" uint32_t gCpuCount;    // stub_x64.cc

static_assert(offsetof(SccTcb, ckpt) == 88, "the thread's generation: the platform-owned ckpt word");

namespace {
uint64_t gPhaseGen;            // the target generation (0: none flipped yet)
uint64_t gPhaseFlipped;        // threads flipped at their dispatch
uint64_t gPhaseDispatchAcks;   // CPU acknowledgements taken at a dispatch
uint64_t gPhaseLost;           // compare-exchanges lost to another flipper

// The CPU's acknowledgement of generation gen, if it has not given it yet
// (interrupts masked, on c). Under BD5 (c) a CPU keeps no mask of its own
// and, colourless, owns no closure to heal: the acknowledgement is the word.
bool PhaseAckLocal(Cpu& c, uint64_t gen) {
  if (OrdLoad64(&c.phase_ack) >= gen) return false;
  OrdStore64(&c.phase_ack, gen);
  return true;
}

// The thread's stack frontier is open (a watchpoint still armed on it). No frontier exists
// in this build; PHASE_NEG=frontier_open reports the first one asked as open.
bool PhaseFrontierOpen(const SccTcb* t) {
  (void)t;
#if defined(KRAKEN_PHASE_NEG) && KRAKEN_PHASE_NEG == 3
  static uint64_t asked;
  return Xadd64(&asked, 1) == 0;
#else
  return false;
#endif
}
}  // namespace

void PhaseDispatch(Cpu& c, SccTcb* t) {
  const uint64_t gen = OrdLoad64(&gPhaseGen);
  const uint64_t seen = OrdLoad64(&t->ckpt);
#if !defined(KRAKEN_PHASE_NEG) || KRAKEN_PHASE_NEG != 1  // PHASE_NEG=no_lazy: no flip at all
  if (seen < gen) {
    if (PhaseFrontierOpen(t)) PANIC("phase: an unflipped thread dispatched while its frontier is open");
    if (t->kernel_code == 0 && t->saved == kSavedPreempted && (t->drive_flags & 1) == 0) {
      PANIC("phase: a thread switched out in the middle of a block on the lazy path");
    }
#if !defined(KRAKEN_PHASE_NEG) || KRAKEN_PHASE_NEG != 2  // PHASE_NEG=ack_skip: the thread passes its CPU
    if (PhaseAckLocal(c, gen)) Xadd64(&gPhaseDispatchAcks, 1);
#endif
    if (Cas64(&t->ckpt, seen, gen) == seen) {
      Xadd64(&gPhaseFlipped, 1);
    } else {
      Xadd64(&gPhaseLost, 1);
    }
  }
#else
  (void)gen;
  (void)seen;
#endif
  const uint64_t ack = OrdLoad64(&c.phase_ack), now = OrdLoad64(&t->ckpt);
  if (now < gen) PANIC("phase: a thread dispatched with a generation older than the target");
  if (now < ack) PANIC("phase: a thread dispatched with a generation older than its CPU's");
  if (now > ack) PANIC("phase: a thread dispatched with a generation newer than its CPU's");
}

#if defined(KRAKEN_PHASE_SELFTEST) && KRAKEN_PHASE_SELFTEST
extern uint64_t gTicksPerSecond;                            // stub_x64.cc
SccTcb* KernelSpawnDetached(const void* entry, uint64_t arg);  // thread_x64.cc

namespace {
uint64_t gPhaseFlips;  // flips done by the flipping thread

// The flipping thread (a kernel thread on the boot CPU, not counted live):
// KRAKEN_PHASE_FLIPS flips, KRAKEN_PHASE_FLIP_US apart: each publishes the
// next generation and nothing else, so that every CPU's acknowledgement is
// taken at a dispatch (the round that would ask every CPU is a later slice).
// Then it spins.
[[noreturn]] KRAKEN_SCC_ABI void PhaseFlipper(uint64_t) {
  const uint64_t gap = gTicksPerSecond / 1000000 * KRAKEN_PHASE_FLIP_US;
  for (uint64_t i = 0; i < KRAKEN_PHASE_FLIPS; ++i) {
    const uint64_t until = rdtsc() + gap;
    while (rdtsc() < until) __asm__ volatile("pause");
    OrdStore64(&gPhaseGen, OrdLoad64(&gPhaseGen) + 1);
    OrdStore64(&gPhaseFlips, i + 1);
  }
  for (;;) __asm__ volatile("pause");
}
}  // namespace

void PhaseSelfTestStart() { KernelSpawnDetached(reinterpret_cast<const void*>(&PhaseFlipper), 0); }

void PhaseReport() {
  const uint64_t gen = OrdLoad64(&gPhaseGen);
  uint64_t at = 0;
  for (uint32_t j = 0; j < gCpuCount; ++j) at += OrdLoad64(&gCpus[j].phase_ack) == gen ? 1 : 0;
  DisplayString("phase: flips ");
  DisplayUint64(OrdLoad64(&gPhaseFlips));
  DisplayString(" of ");
  DisplayUint64(KRAKEN_PHASE_FLIPS);
  DisplayString(", generation ");
  DisplayUint64(gen);
  DisplayString(", CPUs at it ");
  DisplayUint64(at);
  DisplayString(" of ");
  DisplayUint64(gCpuCount);
  DisplayString(" (acked, not complete: no round, no running-thread checkpoint)\n");
  DisplayString("phase: threads flipped at dispatch ");
  DisplayUint64(OrdLoad64(&gPhaseFlipped));
  DisplayString(", CPU acknowledgements at dispatch ");
  DisplayUint64(OrdLoad64(&gPhaseDispatchAcks));
  DisplayString(", lost flips ");
  DisplayUint64(OrdLoad64(&gPhaseLost));
  DisplayString("\n");
}
#endif  // KRAKEN_PHASE_SELFTEST
#endif  // KRAKEN_PHASE_HS
