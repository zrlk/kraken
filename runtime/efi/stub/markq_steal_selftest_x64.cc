// Kraken EFI stub, x86-64: the deques' steal drill (markq_x64.cc; build.sh MARKQ_SELFTEST=2; qemu_smoke.py
// --markq sr). Untrusted, test builds only.
//
// On the BSP after the APs are up, with CPU 1 in MarkqStealSelfTestAp (the other APs return at once), on the BSP's
// own ring through the real MarkDequePush, MarkDequePop and MarkDequeSteal, each order once:
//   owner first: the BSP pushes A and B and pops; its pop is held right after its load of top (the pop point,
//       empty outside this test) while CPU 1 steals twice. B is the task the pop goes for: it must be taken once.
//   thief first: the BSP pushes A; CPU 1 steals and is held after it read the task, before its CAS (the steal
//       point); the BSP pops meanwhile. A must be taken once.
// Each order prints `markq selftest: steal race <order>: held H, taken T: ok` (T = 1) or `: FAILED`; H counts
// the holds (0: the drill did not hold, and smoke reads it VOID). The drill's tasks are never run: after each order the
// BSP's ring is emptied (bottom := top) and its done count raised by the tasks it pushed, so the termination
// count is balanced before the first flip. The steal counters keep the drill's steals.

#include "markq_x64.h"

#if defined(KRAKEN_MARKQ_SELFTEST) && KRAKEN_MARKQ_SELFTEST == 2
#include "debug.h"
#include "smp_ord_x64.h"  // OrdLoad32, OrdLoad64, OrdStore32, OrdStore64, Xadd64
#include "x64.h"          // ThisCpuIndex

namespace {

constexpr uint64_t kA = 0xa00, kB = 0xb00;  // the tasks' words: 8-aligned, kind 0, never scanned

uint32_t gGo = 0;      // 1: owner first; 2: thief first; 9: done (CPU 1 returns)
uint32_t gStep = 0;    // the two CPUs' hand-offs within an order
uint32_t gArm = 0;     // 1: the pop point holds; 2: the steal point holds (once each, then 0)
uint64_t gHeld = 0;
uint64_t gThief[2];    // the tasks CPU 1 took in this order (0: none)

void Hold(uint32_t arm, uint32_t cpu, uint32_t held_step, uint32_t go_step) {
  if (ThisCpuIndex() != cpu || OrdLoad32(&gArm) != arm) return;
  OrdStore32(&gArm, 0);
  Xadd64(&gHeld, 1);
  OrdStore32(&gStep, held_step);
  while (OrdLoad32(&gStep) != go_step) cpu_relax();
}

void Push(uint64_t w0) {
  MarkTask t{};
  t.w0 = w0;
  if (MarkDequePush(t) != kMarkPushed) PANIC("markq selftest: a drill task not pushed");
}

uint64_t Steal() {
  MarkTask t{};
  return MarkDequeSteal(0, &t) ? t.w0 : 0;
}

void Line(const char* order, uint64_t held, uint64_t taken) {
  DisplayString("markq selftest: steal race ");
  DisplayString(order);
  DisplayString(": held ");
  DisplayUint64(held);
  DisplayString(", taken ");
  DisplayUint64(taken);
  DisplayString(taken == 1 ? ": ok\n" : ": FAILED\n");
}

// After an order: the ring empty, and the pushed tasks counted done (none of them is run).
void Settle(uint64_t pushed) {
  MarkqStealTestReset();
  MarkStatAdd(kMsDone, pushed);
}

}  // namespace

void MarkqStealTestPopPoint() { Hold(1, 0, 1, 2); }
void MarkqStealTestStealPoint() { Hold(2, 1, 3, 4); }

void MarkqStealSelfTestAp() {
  if (ThisCpuIndex() != 1) return;
  uint32_t go;
  while ((go = OrdLoad32(&gGo)) == 0) cpu_relax();
  if (go == 9) return;
  // Owner first: the BSP is held in its pop; two steals, then let it go on.
  while (OrdLoad32(&gStep) != 1) cpu_relax();
  OrdStore64(&gThief[0], Steal());
  OrdStore64(&gThief[1], Steal());
  OrdStore32(&gStep, 2);
  while ((go = OrdLoad32(&gGo)) == 1) cpu_relax();
  if (go == 9) return;
  // Thief first: one steal, held at its point (step 3) until the BSP's pop is done (step 4).
  while (OrdLoad32(&gStep) != 2) cpu_relax();
  OrdStore64(&gThief[0], Steal());
  OrdStore64(&gThief[1], 0);
  OrdStore32(&gStep, 5);
  while (OrdLoad32(&gGo) != 9) cpu_relax();
}

void MarkqStealSelfTest(uint32_t aps) {
  if (aps < 1) {
    DisplayString("markq selftest: steal race owner first: VOID (needs 2 CPUs)\n");
    DisplayString("markq selftest: steal race thief first: VOID (needs 2 CPUs)\n");
    OrdStore32(&gGo, 9);
    return;
  }
  MarkTask t{};
  // Owner first.
  Push(kA);
  Push(kB);
  OrdStore32(&gArm, 1);
  OrdStore32(&gGo, 1);
  const uint64_t own1 = MarkDequePop(&t) ? t.w0 : 0;  // held at the pop point until CPU 1 has stolen twice
  const uint64_t held1 = OrdLoad64(&gHeld);
  const uint64_t taken1 = uint64_t{own1 == kB} + uint64_t{OrdLoad64(&gThief[0]) == kB} +
                          uint64_t{OrdLoad64(&gThief[1]) == kB};
  OrdStore32(&gArm, 0);
  Settle(2);
  Line("owner first", held1, taken1);
  // Thief first.
  Push(kA);
  OrdStore32(&gArm, 2);
  OrdStore32(&gGo, 2);
  while (OrdLoad32(&gStep) != 3) cpu_relax();  // CPU 1 read A and is held before its CAS
  const uint64_t own2 = MarkDequePop(&t) ? t.w0 : 0;
  OrdStore32(&gStep, 4);
  while (OrdLoad32(&gStep) != 5) cpu_relax();
  const uint64_t held2 = OrdLoad64(&gHeld) - held1;
  const uint64_t taken2 = uint64_t{own2 == kA} + uint64_t{OrdLoad64(&gThief[0]) == kA};
  OrdStore32(&gArm, 0);
  Settle(1);
  Line("thief first", held2, taken2);
  OrdStore32(&gGo, 9);
}

#endif  // KRAKEN_MARKQ_SELFTEST == 2
