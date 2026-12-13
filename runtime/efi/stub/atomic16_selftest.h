/*
 * Kraken EFI stub: the 16-byte atomicity self-test (ATOMIC16_SELFTEST=1,
 * build.sh; both ISAs), the regression test of the platform requirement
 * that aligned 16-byte loads and stores are single-copy atomic (x86-64 with
 * AVX: MOVDQA, SDM Vol. 3A 11.1.1; AArch64 with FEAT_LSE2: LDP/STP of X
 * registers), and the probe of an emulator's (QEMU TCG's) honouring of it.
 *
 * Before ExitBootServices, after InitPlatform's CheckAtomic16, a set of
 * participants runs one test. How they start:
 *   x64: the firmware's MP services start every enabled AP at once
 *     (EFI_MP_SERVICES_PROTOCOL.StartupAllAPs, 60 s timeout); the BSP waits
 *     and does not take part.
 *   A64: ArmVirtQemu has no MP services, so the BSP starts every enabled
 *     MADT GICC CPU itself with PSCI CPU_ON (conduit from the FADT); each AP
 *     takes the BSP's translation regime before its first test access (the
 *     LDP/STP atomicity needs Normal Write-Back memory, Arm ARM B2.2.1.1),
 *     and the BSP takes part too.
 * Every participant takes a ticket and waits at a start barrier until all
 * have arrived. The first ticket(s) write, the others read:
 *   ATOMIC16_SELFTEST=1: one writer stores (A, A) and (B, B) in turn into
 *     one 16-byte aligned cell, each with ONE aligned store (x64: movdqa from
 *     xmm0; A64: stp of two X registers, never a Q register),
 *     kAtomic16Stores times.
 *   ATOMIC16_SELFTEST=cas: two writers flip the cell between (A, A) and
 *     (B, B) with ONE 16-byte compare-and-swap each (x64: lock cmpxchg16b;
 *     A64: caspal), against each other, counting wins and losses.
 *   ATOMIC16_SELFTEST=split: the negative control; one writer stores each
 *     (v, v) as two 8-byte stores. It must report TORN.
 * Readers load the cell with ONE aligned load (x64: movdqa into xmm0, then
 * its two lanes out; A64: ldp) until every writer is done; a load whose two
 * words differ, or are neither A nor B, is torn; a load whose low word
 * differs from the reader's previous load is a change. Then, on the
 * firmware console (hex counts):
 *   atomic16: ok <loads> loads, <min> min changes, 0 torn, <r> readers
 *   atomic16: cas ok <loads> loads, <min> min changes, 0 torn, <r> readers,
 *     <wins> wins, <losses> losses                    (one line)
 * PASS needs 0 torn, every reader present, and every reader seeing at least
 * kMinChanges changes (its loads overlapped the stores); with cas also the
 * final cell matching the parity of the wins, wins + losses = all attempts,
 * and at least kMinCasLosses losses (the writers contended). Otherwise:
 *   atomic16: TORN <torn> of <loads> loads, first <lo> <hi>, readers <r>
 *   atomic16: wrong reader count, <r> of <expected>
 *   atomic16: too little overlap, min changes <min>
 *   atomic16: cas WRONG final value <lo> <hi> after <wins> wins
 *   atomic16: cas too little contention, <wins> wins, <losses> losses
 *   atomic16: refused: ...   (too few CPUs, no MP services or PSCI, a CPU
 *     that did not start, finish or turn off; nothing tested)
 * The stub then halts without exiting boot services (qemu_smoke.py
 * --atomic16, --atomic16-cas, --atomic16-split check the line).
 */
#ifndef KRAKEN_EFI_ATOMIC16_SELFTEST_H_
#define KRAKEN_EFI_ATOMIC16_SELFTEST_H_

#include <efi.h>

// Runs the test and prints its line; returns whether it passed.
bool Atomic16SelfTest(EFI_SYSTEM_TABLE* st);

#endif  // KRAKEN_EFI_ATOMIC16_SELFTEST_H_
