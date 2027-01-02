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
 * IR_TO_AP=1 (with IR_SELFTEST=1): last, edu gets entry 2, aimed at the
 * last CPU started (its APIC id; 256 under QEMU's x2APIC topology), which
 * waits in the idle loop with interrupts enabled. The interrupt must be
 * taken on that CPU, once, with no fault: the entry's destination field
 * (9.9: 47:40 with EIME 0, 63:32 with EIME 1) reaches it.
 *
 * IR_TABLE_TEST=1 (with IR_SELFTEST=1, not IR_TO_AP): after those rows,
 * between "irq remap table test: start" and "irq remap table test: done,
 * failures N", the remapping table's rows on edu, each printing the
 * entries present in edu's unit before it; every take and clear under the
 * IOMMU's lock (DevMemRemapInterrupt, DmarClearIrtesAtEnd):
 *   - churn: 300 cycles of an entry taken, edu's MSI aimed at it, raised,
 *     delivered, and the entry returned: all given and delivered, none
 *     refused, no fault ("churn 300: given 300, delivered 300, refused 0");
 *   - full: entries taken without returning until one is refused: each
 *     free one given once, then exactly one refusal ("full: given <n>,
 *     refused 1"), and the boot goes on;
 *   - stale: edu's entry h returned and taken again by the handed-out
 *     function, which must get h; edu's re-target of h is refused, the
 *     entry reads back unchanged, and h is not present for edu. Then edu
 *     raised through h: the fault count is printed, not checked.
 * Then edu gets an entry again and its MSI back. The rows' failures count
 * in the done line's too.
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

/* IR_TO_AP=1: the APs wait for the join with interrupts
   masked, so entry 2's row runs after it, as a test job on CPU 1
   (thread_x64.h, TestThreadOn; ir_selftest_x64.cc, at its end): entry 2 to
   the last CPU, then re-targeted as a line's move does it
   (DevMemRetargetIrte, line_x64.h) to CPU 1 and back to the last CPU; each
   must be taken there once, with no fault. Then "irq remap selftest: entry
   2 rows done, failures N". The boot CPU waits for it (IrToApSmpWait). 3
   CPUs or more.
   IR_LINE_MOVE=1 (with IR_TO_AP=1): a line made at set-up on the last
   CPU (the boot CPU waits masked and answers no call meanwhile; CPU 1's
   next vector made different) gets a remapping entry for edu in the job
   and is taken there once. The row "line full: ..." fills CPU 1's space,
   binds the line from CPU 1 and wants it kept on the last CPU, CPU 1's
   kept moves (target full) 1, edu's next interrupt taken there, and the
   fill returned (CPU 1's and all CPUs' used counts as before). Then the
   line is bound from CPU 1 again (SccRtRebind),
   with edu raised inside MoveOutFn on the last CPU (masked: pending in its
   IRR on the old vector). The row "line move: ..." wants the line on CPU 1 on
   its new vector, the entry's vector and destination CPU 1's, a delivery
   taken on CPU 1, the old vector freed after the drain's answer (sequence
   numbers printed), and no stray interrupt; VOID unless the interrupt
   was pending and the vectors differ. IR_LINE_MOVE_NEG=free_before_drain:
   the old vector freed in MoveOutFn, so the pending interrupt is a stray
   one, and the row must FAIL. Then the row "line race: ...": binders on
   CPU 2 and the last CPU bind the line (on CPU 1) 1,000 times each at
   once, the first collision forced (the last CPU's first move-out finds
   CPU 2's move in flight); wanted at least one retried move and one spin
   waiting on another binder's move (VOID otherwise: the forced path did
   not run), the CPUs' used counts one vector for the line, none kept. 4
   CPUs or more.
   IR_LINE_TORN=1 (with IR_LINE_MOVE=1): the unit's main thread is
   IrTornMain, on the boot CPU after the job. It binds the line (on a
   binder's CPU after the race) from there, and the move-out on the owner
   clears edu's remapping entries (DmarClearIrtesAtEnd), so the retarget
   finds none and the bind is refused as torn. The row "line torn: ...",
   printed in the torn path before the refusal, wants at least one entry
   cleared, the boot CPU's used count as before the bind (its vector for
   the move returned), and the line on its owner, not moving. The unit
   then ends with slot 11h's fault ("the device was torn down during the
   rebind"). IR_LINE_TORN=keep_vector: the torn path keeps the binder's
   vector, so the used count is one more, and the row must FAIL. */
#if defined(KRAKEN_IR_TO_AP) && KRAKEN_IR_TO_AP
void IrToApSmpStart();
void IrToApSmpWait();
#endif
#if defined(KRAKEN_IR_LINE_TORN) && KRAKEN_IR_LINE_TORN
#include "runtime_x64.h"  // KRAKEN_SCC_ABI, SccTcb, SccStartBlock
// The unit's main thread instead of the unit's (stack_x64.h,
// KRAKEN_LOS_MAIN_ENTRY: IR_LINE_TORN goes without LOS_SELFTEST).
KRAKEN_SCC_ABI void IrTornMain(SccTcb* self, const SccStartBlock* start);
#endif

#endif  // KRAKEN_EFI_IR_SELFTEST_X64_H_
