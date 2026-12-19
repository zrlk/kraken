/*
 * Kraken EFI stub, x86-64: the hedge self-test (HEDGE_SELFTEST=1 to 4, which
 * sets UNIT_CHECKS; build.sh), in place of the raw unit (which is loaded all
 * the same), for qemu_smoke.py --hedge-test N. It calls the routines' slot
 * entries as a raw as/ld fixture could, which certified code never does
 * (BACKLOG 18 h1: the checks are test-only), and each of UNIT_CHECKS'
 * thread checks must refuse:
 * 1 alloc_tcb with k = 2 (C5): slot 1's fault "a TCB is one object (k = 1)".
 * 2 alloc_tcb with a header of more scalar words than the TCB's fields
 *   (C5): slot 1's fault "the TCB object does not fit its slot".
 * 3 thread_init twice on one TCB (C3): the second, slot 12's fault "not a
 *   fresh TCB".
 * 4 spawn (C4) of a heap address, of a fresh TCB with a wrong stack top,
 *   and of a TCB already spawned: each returns -1 (the good spawn between
 *   them returns its index); one line per check, then exit status 0 (the
 *   failures).
 * 1-3 print the line "hedge selftest: <what>" before the refused call and
 * "hedge selftest: the refused call returned" only if it did. Slot 4's
 * test (C1) has its own self-test (UNPARK_SELFTEST).
 */
#include <stddef.h>  // clang's own header: offsetof

#include "debug.h"
#include "ord_x64.h"
#include "runtime_x64.h"
#include "thread_x64.h"
#include "x64.h"  // readgsqword

#if !defined(KRAKEN_HEDGE_SELFTEST) || !defined(KRAKEN_UNIT_CHECKS) || !KRAKEN_UNIT_CHECKS
#error "build with runtime/efi/build.sh HEDGE_SELFTEST=N"
#endif

namespace {
using ReserveFn = KRAKEN_SCC_ABI uint64_t (*)();
using AllocTcbFn = KRAKEN_SCC_ABI uint64_t (*)(uint64_t, uint64_t);
using InitFn = KRAKEN_SCC_ABI uint64_t (*)(uint64_t);
using SpawnFn = KRAKEN_SCC_ABI int64_t (*)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
using ExitThreadFn = KRAKEN_SCC_ABI void (*)();
using ExitFn = KRAKEN_SCC_ABI void (*)(uint64_t);
template <typename F>
F Routine(uint64_t n) {
  return reinterpret_cast<F>(const_cast<void*>(gKabi.routine[n]));
}
// scc's TCB object: Tcb.size / 8 + 1 scalar words, no trace word (kind 3).
constexpr unsigned kHdrNShift = 8;
[[maybe_unused]] constexpr uint64_t kHeader = 3 | (kSccTcbFieldBytes / 8 + 1) << kHdrNShift;
// More scalar words than the TCB's fields leave room for (C5's fit test).
[[maybe_unused]] constexpr uint64_t kBigHeader = 3 | (uint64_t{0x400}) << kHdrNShift;

// The one good spawn's child: exits at once.
[[maybe_unused]] [[noreturn]] KRAKEN_SCC_ABI void Child(uint64_t) {
  SccTcb* self;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(self));
  OrdStore64(&self->exited, 1);
  Routine<ExitThreadFn>(kSccRtExitThread)();
  for (;;) {
  }
}

[[maybe_unused]] uint64_t gFailures = 0;
[[maybe_unused]] void Check(bool ok, const char* what) {
  DisplayString("hedge selftest: ");
  DisplayString(what);
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
  if (!ok) ++gFailures;
}
[[maybe_unused]] void Say(const char* what) {
  DisplayString("hedge selftest: ");
  DisplayString(what);
  DisplayString("\n");
}
}  // namespace

KRAKEN_SCC_ABI void HedgeSelfTestMain(SccTcb*, const SccStartBlock*) {
  [[maybe_unused]] auto reserve = Routine<ReserveFn>(kSccRtThreadReserve);
  [[maybe_unused]] auto alloc_tcb = Routine<AllocTcbFn>(kSccRtAllocTcb);
  [[maybe_unused]] auto init = Routine<InitFn>(kSccRtThreadInit);
  [[maybe_unused]] auto spawn = Routine<SpawnFn>(kSccRtSpawn);
#if KRAKEN_HEDGE_SELFTEST == 1
  Say("alloc_tcb with k = 2");
  alloc_tcb(kHeader, 2);
#elif KRAKEN_HEDGE_SELFTEST == 2
  Say("alloc_tcb with a header too big for the slot");
  alloc_tcb(kBigHeader, 1);
#elif KRAKEN_HEDGE_SELFTEST == 3
  uint64_t tcb = alloc_tcb(kHeader, 1);
  init(tcb);
  Say("thread_init on a TCB already initialised");
  init(tcb);
#else
  const uint64_t entry = reinterpret_cast<uint64_t>(&Child);
  // A heap address (this CPU's small-object slab): not a slot's TCB.
  uint64_t heap = readgsqword(offsetof(Cpu, small_alloc_slab));
  Check(spawn(heap, heap + 0x4000, entry, 0, 0, 0) == -1, "spawn of a heap address returns -1");
  reserve();
  uint64_t tcb = alloc_tcb(kHeader, 1);
  uint64_t top = init(tcb);
  Check(spawn(tcb, top - 16, entry, 0, 0, 0) == -1, "spawn with a wrong stack top returns -1");
  Check(spawn(tcb, top, entry, 1, 0, 0) > 0, "spawn with its own stack top succeeds");
  Check(spawn(tcb, top, entry, 2, 0, 0) == -1, "spawn of a TCB already spawned returns -1");
  DisplayString(gFailures == 0 ? "hedge selftest: done, failures 0\n" : "hedge selftest: FAILED\n");
  Routine<ExitFn>(kSccRtExitProcess)(gFailures);
#endif
  Say("the refused call returned");
  Routine<ExitFn>(kSccRtExitProcess)(99);
}
