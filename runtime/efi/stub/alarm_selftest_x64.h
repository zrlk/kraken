/*
 * Kraken EFI stub, x86-64: the alarm self-test (ALARM_SELFTEST=1,
 * build.sh); alarm_selftest_x64.cc.
 */
#ifndef KRAKEN_EFI_ALARM_SELFTEST_X64_H_
#define KRAKEN_EFI_ALARM_SELFTEST_X64_H_

#include "runtime_x64.h"

// The test's main thread, in place of the raw unit's (TCB, start block).
KRAKEN_SCC_ABI void AlarmSelfTestMain(SccTcb* me, const SccStartBlock* start);
// An AP's side (THREADS_SMP: a test thread homed there, TestThreadOn).
void AlarmSelfTestAp();

#endif  // KRAKEN_EFI_ALARM_SELFTEST_X64_H_
