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
void ColourInitMask(SccTcb* t) { t->bad_mask = kInitialBadMask; }
#endif

#if defined(KRAKEN_COLOURS) && KRAKEN_COLOURS
#include "debug.h"        // PANIC, DisplayString, DisplayUint64
#include "windows_x64.h"  // kSlotWindowBase, kSlotStride, kTcbPrefix
#include "x64.h"          // rdmsr, kFsBaseMSR

uint64_t gGcPhase = kPhaseBoot;

#if defined(KRAKEN_GC_VERIFY) && KRAKEN_GC_VERIFY
extern "C" uint64_t gSlotWindowBounds[2];  // runtime_x64.cc

static uint64_t gBd5Checked;
// BD5_NEG=stale (a test build): the first thread dispatched gets a third
// colour, neither the current nor the previous one: the check must PANIC.
void PhaseCheckDispatch(SccTcb* t) {
#if defined(KRAKEN_BD5_NEG) && KRAKEN_BD5_NEG == 1
  if (gBd5Checked == 0) t->bad_mask = uint64_t{3} << kColourShift;  // good colour 4
#endif
  ++gBd5Checked;
  if (GoodColourOf(t->bad_mask) != PhaseGood()) PANIC("a thread's colour is not its CPU's phase");
}

// The phase self-test, at each collection: every live thread's good colour
// is the phase's (gcmark_x64.cc prints the counts after colour1's).
void PhaseThreadsCount(uint64_t* checked_out, uint64_t* bad_out, uint64_t* dispatches_out) {
  uint64_t checked = 0, bad = 0, good = PhaseGood();
  uint64_t hi = HealLoad64(&gSlotWindowBounds[1]);
  for (uint64_t s = gSlotWindowBounds[0]; s < hi; s += kSlotStride) {
    const SccTcb* t = reinterpret_cast<const SccTcb*>(s + kTcbPrefix);
    if (t->state < kThreadInit || t->state > kThreadBlocked) continue;
    ++checked;
    if (GoodColourOf(t->bad_mask) != good) ++bad;
  }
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
