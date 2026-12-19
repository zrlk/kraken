/*
 * Kraken EFI stub, x86-64: the thread self-tests (THREAD_SELFTEST=2 to 7) and
 * the compute thread (THREAD_COMPUTE=1), build.sh; thread_selftest_x64.cc.
 */
#ifndef KRAKEN_EFI_THREAD_SELFTEST_X64_H_
#define KRAKEN_EFI_THREAD_SELFTEST_X64_H_

#include "runtime_x64.h"

// The tests' main threads (a unit's scc_rt_main: TCB, start block).
KRAKEN_SCC_ABI void ThreadSelfTestMain(SccTcb* me, const SccStartBlock* start);
KRAKEN_SCC_ABI void ThreadSelfTest3Main(SccTcb* me, const SccStartBlock* start);
KRAKEN_SCC_ABI void ThreadSelfTest4Main(SccTcb* me, const SccStartBlock* start);
KRAKEN_SCC_ABI void ThreadSelfTest5Main(SccTcb* me, const SccStartBlock* start);
KRAKEN_SCC_ABI void ThreadSelfTest6Main(SccTcb* me, const SccStartBlock* start);
KRAKEN_SCC_ABI void ThreadSelfTest7Main(SccTcb* me, const SccStartBlock* start);
// stub_x64.cc's main thread for THREAD_SELFTEST=6 or 7.
#if defined(KRAKEN_THREAD_SELFTEST) && KRAKEN_THREAD_SELFTEST == 7
#define KRAKEN_THREAD_TEST67_MAIN ThreadSelfTest7Main
#else
#define KRAKEN_THREAD_TEST67_MAIN ThreadSelfTest6Main
#endif
// THREAD_COMPUTE=1: the kernel's compute thread, before the unit runs.
void StartComputeThread();

#endif  // KRAKEN_EFI_THREAD_SELFTEST_X64_H_
