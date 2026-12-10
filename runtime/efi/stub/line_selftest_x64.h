/*
 * Kraken EFI stub, x86-64: the line self-test (LINE_SELFTEST=1-5, build.sh),
 * in place of the raw unit: a thread on the boot CPU that binds a handler
 * written in the unit's convention (line_selftest.asm) to a test line
 * through slot 17 and calls the routines through their slot entries, as a
 * unit would. One line per check, for qemu_smoke.py --line-test N.
 *   1: rebind returns {0, 0}, its run at bind; the handler interrupting
 *      thread code (every general register, rsp and a ymm upper half
 *      kept); the handler unparking the thread while it is parked in
 *      scc_rt_park (rbx, rbp, r12-r15, rsp and a ymm upper half kept);
 *      the second rebind returning the first closure; IST 1's high-water
 *      mark over all of it (painted first), at most half of
 *      kLineEntryReserve (line_x64.h). Exit status: the failures (0).
 *   2: the handler calls print (slot 2): the unit ends with a fault frame
 *      naming slot 2.
 *   3: the handler loads from the page under IST 1: the unit ends with a
 *      trap frame (vector 14).
 *   4: rebind with a wrong line word: the unit ends with a fault frame
 *      naming slot 17.
 *   5: rebind with rebind's IST 1 size set one byte short of
 *      kLineEntryReserve + kLineHandlerStackBytes (line_x64.cc, a test
 *      build only): the unit ends with a fault frame naming slot 17.
 */
#ifndef KRAKEN_EFI_LINE_SELFTEST_X64_H_
#define KRAKEN_EFI_LINE_SELFTEST_X64_H_

#include <stdint.h>  // clang's own header

#include "line_x64.h"
#include "runtime_x64.h"

// Makes the test line (at boot, on the BSP, before the thread starts).
void LineSelfTestSetup(uint32_t bsp_apic_id);

// The test thread's entry (a unit's scc_rt_main: TCB, start block).
KRAKEN_SCC_ABI void LineSelfTestMain(SccTcb* self, const SccStartBlock* start);

// The BSP's timer interrupt, once per tick: sends the test line a self-IPI
// when a kick is due (the parked case).
void LineSelfTestTick(volatile uint32_t* lapic);

#endif  // KRAKEN_EFI_LINE_SELFTEST_X64_H_
