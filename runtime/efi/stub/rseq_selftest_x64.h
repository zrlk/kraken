/*
 * Kraken EFI stub, x86-64: the restartable sequences' self-test
 * (RSEQ_SELFTEST=1, build.sh; the rewind's rows), in place of the raw unit
 * (which is loaded all the same); rseq_selftest_x64.cc, with its windows in
 * rseq_selftest.asm. For qemu_smoke.py --rseq-test. One line per check
 * ("rseq: selftest: ...: ok" or FAILED), then "rseq: selftest done,
 * failures N" and the exit, status 0.
 *
 * The hooks below are the self-test's eyes in the trusted paths; every
 * other build expands them to nothing:
 * - KRAKEN_RSEQ_TEST_PREEMPTED(t), in ThreadPreempted (thread_x64.cc): t was
 *   saved kSavedPreempted at t->rip; check (b) counts a save inside a
 *   window's [S, C).
 * - KRAKEN_RSEQ_TEST_IRQ(vector), first in InterruptStub (stub_x64.cc):
 *   check (c) counts a handler that runs while the interrupted rip
 *   (published by entry.asm just before the call, RSEQ_SELFTEST only) is
 *   inside a window's [S, C); and the test vector (kRseqTestIntVector,
 *   the INT rows) ends there, without an EOI (an INT sets no in-service
 *   bit).
 */
#ifndef KRAKEN_EFI_RSEQ_SELFTEST_X64_H_
#define KRAKEN_EFI_RSEQ_SELFTEST_X64_H_

#include <stdint.h>  // clang's own header

#if defined(KRAKEN_RSEQ_SELFTEST) && KRAKEN_RSEQ_SELFTEST
#include "runtime_x64.h"  // KRAKEN_SCC_ABI, SccTcb, SccStartBlock

// rseq_selftest.asm's software interrupt (RSEQ_TEST_INT_VECTOR there): a
// device vector (irq_x64.h) that nothing allocates in the test image.
constexpr uint32_t kRseqTestIntVector = 0xE0;

// The test's main thread, in place of the raw unit's (TCB, start block).
KRAKEN_SCC_ABI void RseqSelfTestMain(SccTcb* me, const SccStartBlock* start);

// The hooks (above). Interrupts masked, on the CPU that took the event.
void RseqTestPreempted(uint64_t rip);
bool RseqTestIrq(uint64_t vector);  // true: the test's vector, ended here

#define KRAKEN_RSEQ_TEST_PREEMPTED(t) RseqTestPreempted((t)->rip);
#define KRAKEN_RSEQ_TEST_IRQ(vector) \
  if (RseqTestIrq(vector)) return false;
// stub_x64.cc's main thread (CpuEntryPoint): the test's, not the unit's.
#define KRAKEN_RSEQ_MAIN_ENTRY(e) reinterpret_cast<const void*>(&RseqSelfTestMain)
#else
#define KRAKEN_RSEQ_TEST_PREEMPTED(t)
#define KRAKEN_RSEQ_TEST_IRQ(vector)
#define KRAKEN_RSEQ_MAIN_ENTRY(e) e
#endif

#endif  // KRAKEN_EFI_RSEQ_SELFTEST_X64_H_
