/*
 * Kraken EFI stub, x86-64, only with IR_SELFTEST=1 or 3 (build.sh): the
 * interrupt remapping self-test, under QEMU with an `edu` device next to
 * the virtio-net function (1), or alone (3). Implementation in
 * ir_selftest_x64.cc.
 *
 * The edu device is the forger: its MSI registers are written with
 * messages it was not given, and it is made to send them (BAR 0 + 60h,
 * raise interrupt). Each forged message must be blocked and recorded as a
 * fault with the reason the VT-d specification gives (7.1.3, table 26),
 * and no interrupt may arrive for it:
 *   - the virtio-net function's entry (present, but for another source
 *     id): 26h;
 *   - entry 255 (not present): 22h;
 *   - entry 256 (beyond the table's 256 entries): 21h;
 *   - entry 0 with a subhandle and data bits 31:16 set (reserved): 20h.
 *     MSI data is 16 bits, so this one is a 4-byte DMA write from edu to
 *     the interrupt address; QEMU tags no source id on edu's DMA, so the
 *     fault's source is ff:1f.7 and the source-id check does not apply.
 * Before and after them edu's own entry must deliver its interrupt.
 * Compatibility-format messages are not tested here: QEMU does not model
 * CFIS and lets them through with remapping on.
 *
 * IR_SELFTEST=3 (with DMAR_ALL_UNITS=1): no function is handed out, so
 * the unit covering edu is a blocking unit, which lists no function and
 * has its own remapping table. edu gets no context entry, only entry 0 of
 * that table. Interrupt requests are not translated as DMA (VT-d 3.15),
 * so an interrupt through the entry must arrive while edu's DMA is
 * blocked:
 *   - edu through its entry: delivered, no fault;
 *   - entry 255 (not present): blocked, 22h;
 *   - a DMA write by edu to a page holding a pattern: the page unchanged,
 *     and at least one fault (no context entry; the reason and source are
 *     QEMU's, printed on the fault lines, not checked);
 *   - edu through its entry again: delivered, no fault.
 */
#ifndef KRAKEN_EFI_IR_SELFTEST_X64_H_
#define KRAKEN_EFI_IR_SELFTEST_X64_H_

#include "pci_x64.h"  // PciFunctionId

// At boot, after SetupPciFunctions handed out `owner` (have: it did): finds
// edu (1234:11e8) on bus 0, gives it a context entry with one page mapped
// read-only (the 20h case's data), turns its memory decoding and bus
// mastering on, and gives remapping entries to `owner` (entry 0) and to
// edu (entry 1), each on a device vector of its own. Says what it found.
// IR_SELFTEST=3: whatever `have` says, and without `owner`: edu with no
// context entry, its memory decoding and bus mastering on, entry 0 for it.
void IrRemapSelfTestSetup(bool have, const PciFunctionId& owner);

// On the BSP before the unit's thread runs, with its local APIC set up:
// the cases above, one line each ("irq remap selftest: ... ok" or
// "... BAD"), then "irq remap selftest: done, failures N".
void IrRemapSelfTestRun();

#endif  // KRAKEN_EFI_IR_SELFTEST_X64_H_
