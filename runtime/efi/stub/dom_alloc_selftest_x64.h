/*
 * Kraken EFI stub, x86-64: the domain allocation self-test (DOM_SELFTEST=4,
 * build.sh); dom_alloc_selftest_x64.cc.
 */
#ifndef KRAKEN_EFI_DOM_ALLOC_SELFTEST_X64_H_
#define KRAKEN_EFI_DOM_ALLOC_SELFTEST_X64_H_

#include "runtime_x64.h"

// The test's main thread (a unit's scc_rt_main: TCB, start block).
KRAKEN_SCC_ABI void DomAllocSelfTestMain(SccTcb* me, const SccStartBlock* start);

#endif  // KRAKEN_EFI_DOM_ALLOC_SELFTEST_X64_H_
