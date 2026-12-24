/*
 * Kraken EFI stub, x86-64: the DOMAINS K5 self-test (DOM_SELFTEST=3,
 * build.sh); dom_kill_selftest_x64.cc.
 */
#ifndef KRAKEN_EFI_DOM_KILL_SELFTEST_X64_H_
#define KRAKEN_EFI_DOM_KILL_SELFTEST_X64_H_

#include "runtime_x64.h"

// The test's main thread (a unit's scc_rt_main: TCB, start block).
KRAKEN_SCC_ABI void DomKillSelfTestMain(SccTcb* me, const SccStartBlock* start);
// On every AP, from its entry: the AP side of the k1 concurrent kill.
void DomKillSelfTestAp();

/* K6b c2 (DOMAINS_K6=1 and DEVMEM_SELFTEST=1): the SMP device tests (pk1
   park-if-doomed at the TORN gate, "P2" an overlapping ancestor kill on the
   AP, "P3" the publish-last observer), run by the main thread after k1, on
   the same AP loop (an AP job in place of k1's kill). */
#if defined(KRAKEN_DOMAINS_K6) && KRAKEN_DOMAINS_K6 && defined(KRAKEN_DEVMEM_SELFTEST) && KRAKEN_DEVMEM_SELFTEST
struct DomRecord;
extern void (*gK6ApJob)();
void DomK6SmpTests(SccTcb* me, DomRecord* t);
#define KRAKEN_K6_AP_JOB(e) (gK6ApJob != nullptr ? gK6ApJob() : (void)(e))
#define KRAKEN_K6_SMP_TESTS(me, t) DomK6SmpTests(me, t);
#else
#define KRAKEN_K6_AP_JOB(e) (void)(e)
#define KRAKEN_K6_SMP_TESTS(me, t)
#endif

/* The remote kill's kick cases (at dom_kill_selftest_x64.cc's
   end), run by the main thread after k1, once the AP loop has ended. */
struct DomRecord;
void DomKickTests(SccTcb* me, DomRecord* t);
// The AP side, once k1's loop has ended there: parks, and runs the case's
// job asked of this CPU at each wake. Never returns.
[[noreturn]] void DomKickAp();
#define KRAKEN_KICK_TESTS(me, t) DomKickTests(me, t);
#define KRAKEN_KICK_AP() DomKickAp();

/* GLIVE_ROW (build.sh, with DOM_SELFTEST=3; test-only): the unit's-end-after-a-kill
   rows in place of the K5 self-test, from DomKillSelfTestMain's first line (at
   dom_kill_selftest_x64.cc's end). Never returns: main leaves by exit_thread. */
#if defined(KRAKEN_GLIVE_ROW) && KRAKEN_GLIVE_ROW
[[noreturn]] void DomGliveRow(SccTcb* me);
#define KRAKEN_GLIVE_ROW_RUN(me) DomGliveRow(me);
#else
#define KRAKEN_GLIVE_ROW_RUN(me)
#endif

#endif  // KRAKEN_EFI_DOM_KILL_SELFTEST_X64_H_
