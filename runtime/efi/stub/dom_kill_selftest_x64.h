/*
 * Kraken EFI stub, x86-64: the domain kill self-test (DOM_SELFTEST=3,
 * build.sh); dom_kill_selftest_x64.cc.
 */
#ifndef KRAKEN_EFI_DOM_KILL_SELFTEST_X64_H_
#define KRAKEN_EFI_DOM_KILL_SELFTEST_X64_H_

#include "runtime_x64.h"

// The test's main thread (a unit's scc_rt_main: TCB, start block).
KRAKEN_SCC_ABI void DomKillSelfTestMain(SccTcb* me, const SccStartBlock* start);
// On every AP, from its entry: the AP side of the k1 concurrent kill.
void DomKillSelfTestAp();

#endif  // KRAKEN_EFI_DOM_KILL_SELFTEST_X64_H_
