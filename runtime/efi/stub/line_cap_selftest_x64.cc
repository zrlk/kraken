// Kraken EFI stub, x86-64: the line cap self-test (line_cap_selftest_x64.h).
// Test-only: the test's words between the two threads go through
// OrdLoad64/OrdStore64.

#include "line_cap_selftest_x64.h"

#include <stddef.h>  // clang's own header: offsetof

#include "debug.h"
#include "irq_x64.h"
#include "line_x64.h"
#include "ord_x64.h"      // OrdLoad64, IrqSaveCli, IrqRestore
#include "smp_ord_x64.h"  // OrdStore64
#include "thread_x64.h"   // TestThreadOn
#include "x64.h"

#if !defined(KRAKEN_LINE_CAP_NEG)
#define KRAKEN_LINE_CAP_NEG 0
#endif

extern Cpu gCpus[kMaxCpus];     // stub_x64.cc
extern "C" uint32_t gCpuCount;  // stub_x64.cc: the CPUs of the census
extern uint64_t gTicksPerSecond;  // stub_x64.cc (CalibrateTicks)

namespace {
LineSlot* gCap[kLineCapLines];
uint64_t gCapMade = 0;
LineSlot* gKeyed = nullptr;
// The keyed line's function: a bus number no PCI walk gives (a test key).
constexpr PciFunctionId kCapFn = {0, 0xFE, 0x1F, 7};
uint64_t gStep = 0;   // the leak row's moves done; even: CPU 1's turn
uint64_t gMoved = 0;  // the leak row's moves that changed the owner (one CPU at a time)
uint64_t gGo = 0;     // 1: the resetup row may start on CPU 1
uint64_t gApDone = 0;
uint64_t gFailures = 0;
uint64_t gUsedAtSetup = 0;  // every CPU's used device vectors before the test's lines
uint64_t gResetSame = 0, gResetRefusedBound = 0, gResetCountAfter = 0, gResetUsedAfter = 0;

void Row(bool ok, const char* what) {
  DisplayString("line cap: ");
  DisplayString(what);
  DisplayString(ok ? ": ok\n" : ": BAD\n");
  if (!ok) ++gFailures;
}

uint64_t UsedTotal() {
  uint64_t n = 0;
  for (uint32_t c = 0; c < gCpuCount; ++c) n += IrqUsed(c);
  return n;
}

uint64_t KeptTotal() {
  uint64_t n = 0;
  for (uint32_t c = 0; c < gCpuCount; ++c) n += OrdLoad64(&gCpus[c].line_moves_full);
  return n;
}

// A rebind from this CPU; counted in gMoved when it took the line here.
void Move(LineSlot* s) {
  const uint64_t was = OrdLoad64(&s->owner);
  (void)SccRtRebind(reinterpret_cast<uint64_t>(s), s->line, 0, 0);
  if (was != ThisCpuIndex() && OrdLoad64(&s->owner) == ThisCpuIndex()) OrdStore64(&gMoved, OrdLoad64(&gMoved) + 1);
}

// CPU 1's side (a test thread: TestThreadEntry masks interrupts; rebind and
// CpuCall want them enabled).
void CapAp() {
  IrqRestore(IrqSaveCli() | kRflagsIf);
  LineSlot* s = gCap[0];
  for (;;) {
    const uint64_t step = OrdLoad64(&gStep);
    if (step >= kLineCapMoves) break;
    if (step % 2 == 0) {
      Move(s);
      OrdStore64(&gStep, step + 1);
    } else {
      __asm__ volatile("pause");
    }
  }
  while (OrdLoad64(&gGo) == 0) __asm__ volatile("pause");
  // The resetup row: a teardown's unbind, then the function set up again.
  uint64_t same = 0, refused_bound = 0;
  for (uint64_t k = 0; k < kLineCapResetups; ++k) {
    LineSlot* again = LineCreateFor("cap keyed", kLineAnyCpu, kCapFn, 0);
    if (again != nullptr && again == gKeyed) ++same;
    if (again == nullptr) break;
    uint64_t was[2];
    LineXchg(again->closure, 0x1111, 0x2222, was);  // as if bound (nothing raises it)
    if (k == 0 && LineCreateFor("cap keyed", kLineAnyCpu, kCapFn, 0) == nullptr) ++refused_bound;
    LineUnbind(again);
  }
  gResetSame = same;
  gResetRefusedBound = refused_bound;
  gResetCountAfter = LineSlotsMade();
  gResetUsedAfter = UsedTotal();
  OrdStore64(&gApDone, 1);
}

// On the line's owner, by CpuCall (interrupts masked): a self-IPI on the
// line's vector, taken there once the call returns.
void SelfIpiFn(const uint64_t in[3], uint64_t[3]) {
  auto lapic = reinterpret_cast<volatile uint32_t*>(readgsqword(offsetof(Cpu, lapic)));
  gApic.ipi(lapic, gCpus[ThisCpuIndex()].lapic_id, static_cast<uint32_t>(in[0]) | (1u << 14));  // fixed, physical
}

KRAKEN_SCC_ABI void SpareHandler(uint64_t, uint64_t) {}

bool WaitCount(uint32_t cpu, uint32_t vector, uint64_t above) {
  const uint64_t until = rdtsc() + gTicksPerSecond / 100;  // 10 ms
  while (OrdLoad64(&IrqEntry(cpu, vector).count) <= above) {
    if (rdtsc() > until) return false;
    __asm__ volatile("pause");
  }
  return true;
}
}  // namespace

void LineCapSetup() {
  for (uint32_t c = 0; c < gCpuCount; ++c) gUsedAtSetup += IrqUsed(c);
  gKeyed = LineCreateFor("cap keyed", kLineAnyCpu, kCapFn, 0);
  // LINE_CAP_NEG=one_cpu: every line on CPU 0 until LineCreate refuses (it
  // names the line); a vector held back here is then freed, for the line
  // self-test's own line on CPU 0.
  const uint32_t spare = KRAKEN_LINE_CAP_NEG == 1 ? IrqAllocate(0, &SpareHandler, 0) : 0;
  for (uint64_t i = 0; i < kLineCapLines; ++i) {
    LineSlot* s = LineCreate("cap", KRAKEN_LINE_CAP_NEG == 1 ? 0 : kLineAnyCpuHeld);
    if (s == nullptr) break;
    LineSetNoDevice(s);
    gCap[gCapMade++] = s;
  }
  if (spare != 0) IrqFree(0, spare);
}

void LineCapRun() {
  if (gCpuCount < 2) PANIC("line cap: LINE_CAP_TEST needs 2 CPUs or more");
  // many.
  uint64_t delivered = 0, over = 0;  // over: reported (the allocator refuses past 176)
  for (uint64_t i = 0; i < gCapMade; ++i) {
    LineSlot* s = gCap[i];
    const uint32_t owner = static_cast<uint32_t>(s->owner), vector = static_cast<uint32_t>(s->vector);
    const uint64_t before = OrdLoad64(&IrqEntry(owner, vector).count);
    uint64_t out[3];
    CpuCall(owner, &SelfIpiFn, vector, 0, 0, out);
    if (WaitCount(owner, vector, before)) ++delivered;
  }
  // The other users: the vectors used before the test's lines, and the line
  // self-test's own line (made after them).
  const uint64_t others = gUsedAtSetup + 1, keyed = gKeyed != nullptr ? 1 : 0;
  for (uint32_t c = 0; c < gCpuCount; ++c) {
    DisplayString("line cap: CPU ");
    DisplayUint64(c);
    DisplayString(": device vectors used ");
    DisplayUint64(IrqUsed(c));
    DisplayString("\n");
    if (IrqUsed(c) > kIrqDeviceVectors) ++over;
  }
  DisplayString("line cap: many: lines ");
  DisplayUint64(kLineCapLines);
  DisplayString(", made ");
  DisplayUint64(gCapMade);
  DisplayString(", delivered on their owners ");
  DisplayUint64(delivered);
  DisplayString("\n");
  DisplayString("line cap: many: vectors used ");
  DisplayUint64(UsedTotal());
  DisplayString(", want made + keyed + other users ");
  DisplayUint64(gCapMade + keyed + others);
  DisplayString(" (other users ");
  DisplayUint64(others);
  DisplayString("), CPUs past their device vectors ");
  DisplayUint64(over);
  DisplayString(" (reported)\n");
  Row(gCapMade == kLineCapLines && delivered == gCapMade && UsedTotal() == gCapMade + keyed + others,
      "many: every line made, each taken on its owner by a self-IPI, the used counts add up");
  if (gCapMade == 0) {
    Row(false, "leak: no line to move");
    Row(false, "resetup: not run");
  } else {
    // leak.
    LineSlot* s = gCap[0];
    const uint64_t used0 = UsedTotal(), kept0 = KeptTotal();
    // CPU 1 moves first: from CPU 1 that first move changes nothing.
    const uint64_t want_moved = kLineCapMoves - (s->owner == 1 ? 1 : 0);
    TestThreadOn(1, &CapAp);
    for (;;) {
      const uint64_t step = OrdLoad64(&gStep);
      if (step >= kLineCapMoves) break;
      if (step % 2 == 1) {
        Move(s);
        OrdStore64(&gStep, step + 1);
      } else {
        __asm__ volatile("pause");
      }
    }
    const uint64_t used1 = UsedTotal(), kept1 = KeptTotal();
    const bool registered = s->owner == 0 &&
        IrqEntry(0, static_cast<uint32_t>(s->vector)).handler != nullptr;
    DisplayString("line cap: leak: moves ");
    DisplayUint64(kLineCapMoves);
    DisplayString(", owner changes ");
    DisplayUint64(OrdLoad64(&gMoved));
    DisplayString(" (want ");
    DisplayUint64(want_moved);
    DisplayString("), vectors used before ");
    DisplayUint64(used0);
    DisplayString(" after ");
    DisplayUint64(used1);
    DisplayString(", kept on the owner ");
    DisplayUint64(kept1 - kept0);
    DisplayString("\n");
    Row(OrdLoad64(&gMoved) == want_moved && used1 == used0 && kept1 == kept0 && registered,
        "leak: every move made, vectors used unchanged, none kept, the line registered on its owner");
    // resetup.
    const uint64_t count0 = LineSlotsMade(), usedr0 = UsedTotal();
    OrdStore64(&gGo, 1);
    while (OrdLoad64(&gApDone) == 0) __asm__ volatile("pause");
    DisplayString("line cap: resetup: set-ups ");
    DisplayUint64(kLineCapResetups);
    DisplayString(", same slot ");
    DisplayUint64(gResetSame);
    DisplayString(" (slot ");
    DisplayUint64(reinterpret_cast<uint64_t>(gKeyed));
    DisplayString("), slots before ");
    DisplayUint64(count0);
    DisplayString(" after ");
    DisplayUint64(gResetCountAfter);
    DisplayString(", vectors used before ");
    DisplayUint64(usedr0);
    DisplayString(" after ");
    DisplayUint64(gResetUsedAfter);
    DisplayString(", refused while bound ");
    DisplayUint64(gResetRefusedBound);
    DisplayString("\n");
    Row(gKeyed != nullptr && gResetSame == kLineCapResetups && gResetCountAfter == count0 &&
            gResetUsedAfter == usedr0 && gResetRefusedBound == 1,
        "resetup: the same slot each time, slots and vectors unchanged, refused while bound");
  }
  DisplayString("line cap: done, failures ");
  DisplayUint64(gFailures);
  DisplayString("\n");
}
