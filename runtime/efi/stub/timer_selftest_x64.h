/*
 * Kraken EFI stub, x86-64: the deadline queue's self-test (TIMER_SELFTEST=1,
 * build.sh); timer_selftest_x64.cc.
 */
#ifndef KRAKEN_EFI_TIMER_SELFTEST_X64_H_
#define KRAKEN_EFI_TIMER_SELFTEST_X64_H_

#include "runtime_x64.h"
#include "ord_x64.h"

// The test's main thread, in place of the raw unit's (TCB, start block).
KRAKEN_SCC_ABI void TimerSelfTestMain(SccTcb* me, const SccStartBlock* start);

#endif  // KRAKEN_EFI_TIMER_SELFTEST_X64_H_
