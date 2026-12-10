/*
 * Kraken EFI stub, x86-64: the debug-trap timing self-test (DB_SELFTEST=1,
 * build.sh). On the boot CPU, after the raw unit is loaded and before its
 * thread runs: times an instruction breakpoint armed in DR0/DR7 and taken
 * as #DB, by part, over many rounds, together with the costs it is compared
 * with (a DR7 write alone, an `int` round trip, a self-IPI round trip),
 * prints one screen of results and halts; the unit does not run. For the
 * board: the measurement behind the decision on a debug-trap drive to a safe
 * point at a preemption. Under an emulator only the checks mean anything
 * (qemu_smoke.py --db-test), not the times.
 */
#ifndef KRAKEN_EFI_DB_SELFTEST_X64_H_
#define KRAKEN_EFI_DB_SELFTEST_X64_H_

#include <stdint.h>  // clang's own header

// Runs the self-test with interrupts off, the boot CPU's LAPIC timer masked
// and `lapic` the boot CPU's LAPIC, shows the results and halts.
[[noreturn]] void DbSelfTest(volatile uint32_t* lapic);

#endif  // KRAKEN_EFI_DB_SELFTEST_X64_H_
