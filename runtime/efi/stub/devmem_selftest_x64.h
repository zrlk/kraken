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

#endif  // KRAKEN_EFI_DEVMEM_SELFTEST_X64_H_
