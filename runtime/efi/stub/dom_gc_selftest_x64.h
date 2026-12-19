/*
 * Kraken EFI stub, x86-64: the DOMAINS K7a self-test (dom_gc_selftest_x64.cc).
 */
#ifndef KRAKEN_EFI_DOM_GC_SELFTEST_X64_H_
#define KRAKEN_EFI_DOM_GC_SELFTEST_X64_H_

/* Runs the K7a checks over C-built heaps (build.sh DOM_SELFTEST=6), once, on the BSP, from
   DomainInit after the K1 self-test. */
void DomGcSelfTest();

#endif  // KRAKEN_EFI_DOM_GC_SELFTEST_X64_H_
