/*
 * Kraken EFI stub, x86-64, only with DEVMEM_SELFTEST=1 (build.sh): the
 * device-memory self-test. Implementation in devmem_selftest_x64.cc.
 */
#ifndef KRAKEN_EFI_DEVMEM_SELFTEST_X64_H_
#define KRAKEN_EFI_DEVMEM_SELFTEST_X64_H_

#include <stdint.h>  // clang's own header

#include "pci_x64.h"  // VirtioNetFn

// Drives the virtio-net function fn, whose device object is `dev` (already
// accepted by DevMemAddDevice), through device memory it creates and maps
// with the kernel routines of slots 14-16, called through a routine table
// filled as a unit's is: makes the device send frames from mapped memory,
// tries the refusals, and checks that after an unmap the device's access
// faults. Prints one line per check ("devmem selftest: ... ok" or
// "... FAILED") and a last line with the number of failures, which
// qemu_smoke.py --devmem reads, with the frames QEMU captured. Leaves the
// device broken (its last request faulted). Call it once, on the BSP, after
// SetupPciFunctions and before the APs start.
void DevMemSelfTest(const VirtioNetFn& fn, uint64_t dev);

// The cost of the lend routines, with rdtsc (lfence; rdtsc): rows of
// `iters` iterations, 5 runs each, printed as the least and the median
// cycles per iteration ("devmem timing: E0 ..."). The device `dev` must be
// accepted (DevMemAddDevice) with a translation domain; a second,
// test-only handle with its domain is added in the other lend mode, so
// that both modes are measured. Rows: E0 the empty loop; E1 and E2 an
// empty call through a leaf and through a full entry; V1 and N1 lend +
// take_back, vouched and enforced, through the routine table's words (as a
// unit calls them); V2 and N2 devmap_o + unmap, the same; V3 the vouched
// pair through the full entries; I1 and I2 the candidate inline sequences
// (plain stores, lock cmpxchg); with `capacity`, C1: 8192 buffers of 256
// cells made for one device (the pool and the heap budget must hold 64 MiB
// more), then the vouched pair on the last. Returns the failures. Call it
// on the BSP before the APs start and before DevMemSeal; it uses its own
// TCB and kernel stack, with interrupts off, and puts %fs and %gs back.
uint64_t DevMemTiming(uint64_t dev, uint64_t iters, bool capacity);

// DEVMEM_TIMING=1 (build.sh): DevMemTiming(dev, 100000, true), then one static
// screen of the rows (decimal, large, with check values) ending in PASS or
// the first failing row, and halts. dev 0 (no function handed out) fails.
[[noreturn]] void DevMemTimingScreen(uint64_t dev);
#if defined(KRAKEN_DOMAINS_K6) && KRAKEN_DOMAINS_K6
// The DOMAINS K6a self-test (build.sh DOMAINS_K6=1 DEVMEM_SELFTEST=1), on the
// virtio-net function, after DomainInit and DevMemStartOwners; each check
// prints 'devmem k6: <check>: ok' or ': FAILED', then 'devmem k6: done,
// failures N'; a K6_END build then runs its one boot-ending step.
void DevMemK6SelfTest(const VirtioNetFn& fn, uint64_t dev);
#endif

/* PASS_SWEEP_RACE (build.sh, with DOMAINS_OPASS=1 and DEVMEM_SELFTEST=1):
   the boot CPU's part of the pass sweep's race test, in the K6 self-test on
   its Free buffer q (devmem_selftest_x64.cc; the AP part is in devmem_x64.h). */
#if defined(KRAKEN_PASS_SWEEP_RACE) && KRAKEN_PASS_SWEEP_RACE
void DevMemSweepRaceTest(uint64_t dev, uint64_t q, uint64_t nb);
#define KRAKEN_PASS_SWEEP_RACE_TEST(dev, q, nb) DevMemSweepRaceTest(dev, q, nb);
#else
#define KRAKEN_PASS_SWEEP_RACE_TEST(dev, q, nb)
#endif

#endif  // KRAKEN_EFI_DEVMEM_SELFTEST_X64_H_
