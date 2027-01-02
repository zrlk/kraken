/*
 * Kraken EFI stub, x86-64: reference colours (build.sh COLOURS=1,
 * KRAKEN_COLOURS; runtime_x64.h). The fault a full slot entry takes when an
 * argument its slot lists as a device address (KRAKEN_KABI_DC_<n>)
 * carries a colour. A device address is never a heap reference, so it never
 * has one; the kernel refuses it rather than strip it and go on.
 */
#include "runtime_x64.h"

#if defined(KRAKEN_COLOURS) && KRAKEN_COLOURS
// Called from the entry on the kernel stack, after the unit's registers and
// rsp are in its TCB, so UnitReturnAddress names the unit's call.
extern "C" [[noreturn]] KRAKEN_SCC_ABI void SccKabiColouredDevice(uint64_t slot) {
  UnitFault(slot, UnitReturnAddress(), "coloured device address");
}
// KernelSpawn's thread, before anything can see it (runtime_x64.h, KRAKEN_COLOUR_INIT_MASK).
void ColourInitMask(SccTcb* t) { ThreadMaskSet(t, kInitialBadMask); }
#endif

#if defined(KRAKEN_COLOURS) && KRAKEN_COLOURS
#include "debug.h"        // PANIC, DisplayString, DisplayUint64
#include "windows_x64.h"  // kSlotWindowBase, kSlotStride, kTcbPrefix
#include "x64.h"          // rdmsr, kFsBaseMSR

uint64_t gGcPhase = kPhaseBoot;
#if defined(KRAKEN_PHASE_THREAD_NEG) && KRAKEN_PHASE_THREAD_NEG == 1
#include "ord_x64.h"  // OrdLoad64, IrqSaveCli, IrqRestore
#endif

#if defined(KRAKEN_GC_VERIFY) && KRAKEN_GC_VERIFY
extern "C" uint64_t gSlotWindowBounds[2];  // runtime_x64.cc
#if defined(KRAKEN_PHASE_COLOURS) && KRAKEN_PHASE_COLOURS
#include "ord_x64.h"    // OrdLoad64
#include "phase_x64.h"  // PhaseColourOf
extern Cpu gCpus[kMaxCpus];     // stub_x64.cc
extern "C" uint32_t gCpuCount;  // stub_x64.cc
uint64_t PhaseGenNow();         // phase_x64.cc: gPhaseGen
/* PHASE_COLOURS (B2r-6b P2b, c4): the colours follow each thread's generation, flipped at its
   dispatch, and the flipper publishes gen's colour before it stores gen; so BD5's one global
   phase does not hold. At a dispatch (t flipped, its mask set: PhaseColourDispatch): t's colour
   is its generation's, the phase's current or previous one, and t's generation is at most one
   flip behind gPhaseGen (a second publish needs this CPU's acknowledgement, and the dispatch
   runs with interrupts masked). */
static void C4Dispatch(SccTcb* t) {
#if defined(KRAKEN_PHASE_COLOURS_NEG) && KRAKEN_PHASE_COLOURS_NEG == 5
  // PHASE_COLOURS_NEG=ack_late (a test build): the first dispatch at gPhaseGen >= 2 is taken back
  // to gen - 2, two flips behind, its mask with it: (ii) must PANIC.
  static bool ack_late_done;
  if (!ack_late_done && PhaseGenNow() >= 2) {
    ack_late_done = true;
    const uint64_t back = PhaseGenNow() - 2;
    OrdStore64(&t->ckpt, back);
    ThreadMaskSet(t, kColourMask & ~PhaseColourOf(back));
  }
#elif defined(KRAKEN_PHASE_COLOURS_NEG) && KRAKEN_PHASE_COLOURS_NEG == 6
  // PHASE_COLOURS_NEG=mask_gen (a test build): a flipped thread gets its next generation's mask: (i) must PANIC.
  if (OrdLoad64(&t->ckpt) >= 1) ThreadMaskSet(t, kColourMask & ~PhaseColourOf(OrdLoad64(&t->ckpt) + 1));
#endif
  const uint64_t ck = OrdLoad64(&t->ckpt), g = GoodColourOf(t->bad_mask);
  if (g != PhaseColourOf(ck)) PANIC("phase colours: c4: a thread's colour is not its generation's");
  if (ck + 1 < PhaseGenNow()) PANIC("phase colours: c4: a dispatch more than one flip behind the phase");
  if (g != PhaseGood() && g != PhasePrevGood()) PANIC("a thread's colour is not its CPU's phase");
}
/* At a collection: every live thread already dispatched (not kSavedFull) has its generation's
   colour; a running unit thread is at its CPU's acknowledgement, or armed one behind it (the
   round acknowledged the CPU and armed the thread: ckpt_pending); a queued or parked one may lag
   any number of flips (lazy: flipped at its dispatch), counted. One line per collection. */
static void C4Count(uint64_t* checked_out, uint64_t* bad_out) {
  uint64_t checked = 0, mm = 0, behind = 0, armed = 0, lag = 0;
  const uint64_t good = PhaseGood(), hi = HealLoad64(&gSlotWindowBounds[1]);
  for (uint64_t s = gSlotWindowBounds[0]; s < hi; s += kSlotStride) {
    const SccTcb* t = reinterpret_cast<const SccTcb*>(s + kTcbPrefix);
    if (t->state < kThreadInit || t->state > kThreadBlocked) continue;
    ++checked;
    const uint64_t ck = OrdLoad64(&t->ckpt), g = GoodColourOf(OrdLoad64(&t->bad_mask));
    if (t->saved != kSavedFull && t->state != kThreadInit && g != PhaseColourOf(ck)) ++mm;
    if (t->state == kThreadRunning && t->kernel_code == 0) {
      for (uint32_t j = 0; j < gCpuCount; ++j) {
        if (gCpus[j].current != t) continue;
        const uint64_t ack = OrdLoad64(&gCpus[j].phase_ack);
        if (ck == ack) break;
        if (ck + 1 == ack && OrdLoad64(&gCpus[j].ckpt_pending) == ack) { ++armed; break; }
        if (++behind <= 8) {
          DisplayString("\ngcverify: c4 FAIL: a running thread behind its CPU: ckpt ");
          DisplayUint64(ck);
          DisplayString(", acknowledged ");
          DisplayUint64(ack);
        }
        break;
      }
    } else if (g != good) {
      ++lag;
    }
  }
  DisplayString("\ngcverify: c4: running behind ");
  DisplayUint64(behind);
  DisplayString(", running armed ");
  DisplayUint64(armed);
  DisplayString(", mask-gen mismatches ");
  DisplayUint64(mm);
  DisplayString(", lagging ");
  DisplayUint64(lag);
  *checked_out = checked;
  *bad_out = mm + behind;
}
#endif

static uint64_t gBd5Checked;
// BD5_NEG=stale (a test build): the first thread dispatched gets a third
// colour, neither the current nor the previous one: the check must PANIC.
void PhaseCheckDispatch(SccTcb* t) {
#if defined(KRAKEN_BD5_NEG) && KRAKEN_BD5_NEG == 1
  if (gBd5Checked == 0) ThreadMaskSet(t, KRAKEN_BD5_NEG_MASK(t));  // good colour 4 (under the heal's mark mode: the third colour, debug.h)
#endif
  ++gBd5Checked;
#if defined(KRAKEN_PHASE_COLOURS) && KRAKEN_PHASE_COLOURS
  C4Dispatch(t);
#else
  if (KRAKEN_BD5_BAD(t)) PANIC("a thread's colour is not its CPU's phase");  // debug.h: the heal's mark mode has its own rule
#endif
}

// The phase self-test, at each collection: every live thread's good colour
// is the phase's (gcmark_x64.cc prints the counts after colour1's).
void PhaseThreadsCount(uint64_t* checked_out, uint64_t* bad_out, uint64_t* dispatches_out) {
#if defined(KRAKEN_PHASE_COLOURS) && KRAKEN_PHASE_COLOURS
  C4Count(checked_out, bad_out);
  *dispatches_out = gBd5Checked;
  return;
#endif
  uint64_t checked = 0, bad = 0, good = PhaseGood();
#if defined(KRAKEN_PHASE_THREAD_NEG) && KRAKEN_PHASE_THREAD_NEG == 1
  // PHASE_THREAD_NEG=running_mask (a test build): at the second count, the collecting thread (running
  // on this CPU) carries another generation's mask while the count runs, masked, then its own again.
  static uint64_t neg_counts;
  SccTcb* self;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(self));  // SccTcb::self: the thread running this count
  const uint64_t neg_fl = IrqSaveCli(), neg_keep = self->bad_mask;
  if (++neg_counts == 2) ThreadMaskSet(self, kColourMask & ~MarkHealColourOf(OrdLoad64(&self->ckpt) + 1));
#endif
  uint64_t hi = HealLoad64(&gSlotWindowBounds[1]);
  for (uint64_t s = gSlotWindowBounds[0]; s < hi; s += kSlotStride) {
    const SccTcb* t = reinterpret_cast<const SccTcb*>(s + kTcbPrefix);
    if (t->state < kThreadInit || t->state > kThreadBlocked) continue;
    ++checked;
    if (KRAKEN_PHASE_THREAD_BAD(t, good)) ++bad;  // debug.h: the heal's mark mode has its own rule
  }
#if defined(KRAKEN_PHASE_THREAD_NEG) && KRAKEN_PHASE_THREAD_NEG == 1
  ThreadMaskSet(self, neg_keep);
  IrqRestore(neg_fl);
#endif
  *checked_out = checked;
  *bad_out = bad;
  *dispatches_out = gBd5Checked;
}

static uint64_t gIdleChecked;
uint64_t IdleFsBefore() {
  uint64_t fs = rdmsr(kFsBaseMSR);
#if defined(KRAKEN_IDLE_NEG) && KRAKEN_IDLE_NEG == 1
  // IDLE_NEG=fs (a test build): fs moves once during an idle wait.
  if (gIdleChecked == 0) wrmsr(kFsBaseMSR, fs + kSlotStride);
#endif
  return fs;
}
void IdleFsAfter(uint64_t before) {
  ++gIdleChecked;
  if (rdmsr(kFsBaseMSR) != before) PANIC("idle: fs base moved while idle");
}
void IdleFsReport() {
  DisplayString("colour idle: waits checked ");
  DisplayUint64(gIdleChecked);
  DisplayString(", dispatches checked ");
  DisplayUint64(gBd5Checked);
  DisplayString("\n");
}
#endif
#endif
