/*
 * Kraken EFI stub, x86-64: the line self-test (LINE_SELFTEST=1-4, build.sh),
 * in place of the raw unit: a thread on the boot CPU that binds a handler
 * written in the unit's convention (line_selftest.asm) to a test line
 * through slot 17 and calls the routines through their slot entries, as a
 * unit would. One line per check, for qemu_smoke.py --line-test N.
 *   1: rebind returns {0, 0}, its run at bind; the handler interrupting
 *      thread code (every general register, rsp and a ymm upper half
 *      kept); the handler unparking the thread while it is parked in
 *      scc_rt_park (rbx, rbp, r12-r15, rsp and a ymm upper half kept);
 *      the second rebind returning the first closure. Exit status: the
 *      failures (0).
 *   2: the handler calls print (slot 2): the unit ends with a fault frame
 *      naming slot 2.
 *   3: the handler loads from the page under IST 1: the unit ends with a
 *      trap frame (vector 14).
 *   4: rebind with a wrong line word: the unit ends with a fault frame
 *      naming slot 17.
 */
#ifndef KRAKEN_EFI_LINE_SELFTEST_X64_H_
#define KRAKEN_EFI_LINE_SELFTEST_X64_H_

#include <stdint.h>  // clang's own header

#include "line_x64.h"
#include "ord_x64.h"
#include "runtime_x64.h"

// Makes the test line (at boot, on the BSP, before the thread starts).
void LineSelfTestSetup(uint32_t bsp_index);

// The test thread's entry (a unit's scc_rt_main: TCB, start block).
KRAKEN_SCC_ABI void LineSelfTestMain(SccTcb* self, const SccStartBlock* start);

// The BSP's timer interrupt, once per tick: sends the test line a self-IPI
// when a kick is due (the parked case).
void LineSelfTestTick(volatile uint32_t* lapic);

/* LINE_PLACE_TEST (build.sh; THREADS_SMP=1, LINE_SELFTEST=1): the line
   self-test's line has no device (LineSetNoDevice), so it moves with its
   binder. After the self-test's checks, LinePlaceRun (line_selftest_x64.cc,
   at its end), from the main thread on the BSP, with a test thread on CPU 1
   (TestThreadOn): (1) CPU 1 binds: the line moves there and the new
   closure runs there once; (2) the BSP binds: it moves back; (3) both bind
   in a race, each with its own envs: every closure bound comes back from
   exactly one rebind or is the last one, each ran exactly once, never off
   its owner; (4) CPU 1 binds LineTestHandler and runs LineTestBusy there:
   CPU 1's save area keeps the registers. "line place: ...: ok" per check,
   then "line place: done, failures N". Empty in every other build. */
#if defined(KRAKEN_LINE_PLACE_TEST) && KRAKEN_LINE_PLACE_TEST
void LinePlaceSetup(LineSlot* s);
void LinePlaceRun(LineSlot* s, const void* old_env);
#define KRAKEN_LINE_PLACE_SETUP(s) LinePlaceSetup(s);
#define KRAKEN_LINE_PLACE_RUN(s, old_env) LinePlaceRun((s), (old_env));
#else
#define KRAKEN_LINE_PLACE_SETUP(s)
#define KRAKEN_LINE_PLACE_RUN(s, old_env)
#endif

#endif  // KRAKEN_EFI_LINE_SELFTEST_X64_H_
