/*
 * Kraken EFI stub, x86-64, only with IR_SELFTEST=2 (build.sh): the
 * interrupt remapping forge, for a board with two RTL8168s. The function
 * handed out (RAW_UNIT_START=rtl8168) is the victim; another function under
 * the same remapping unit, never handed out, is the forger: the first
 * 10ec:8168 other than the victim, or (under QEMU) an edu device
 * (1234:11e8). Implementation in ir_forge_x64.cc.
 *
 * The forger's MSI is written with messages it was not given and it is made
 * to send them: an RTL8168 by a forced software interrupt (TxPoll FSWInt)
 * and its timer (TimerInt), with IntrMask set for both; edu by its
 * raise-interrupt register. Cases, in order, one line each:
 *   - control: through an entry of its own: delivered, no fault (else the
 *     trigger does not work on this machine and the forge lines below
 *     prove nothing, which the line says);
 *   - the victim's own message (its entry's handle): blocked, fault 26h
 *     (source id), the victim's vector not raised;
 *   - a compatibility-format message to the BSP on a vector of its own:
 *     blocked, fault 25h (CFIS 0), that vector not raised. QEMU does not
 *     model CFIS: there it is delivered;
 *   - control again.
 * Then a summary screen: the units (DmarSummary: version and interrupt
 * remapping line each), the entries' handles, the case lines each with
 * its faults (how many; the first one's reason, source and index), "FORGE
 * PASS" or "FORGE FAIL", and a countdown before the unit runs.
 */
#ifndef KRAKEN_EFI_IR_FORGE_X64_H_
#define KRAKEN_EFI_IR_FORGE_X64_H_

#include "dmar_x64.h"  // DmarMsiMessage
#include "pci_x64.h"   // PciFunctionId

// At boot, after the victim's MSI or MSI-X is on with `message` for
// `vector` (StartRtl8168Msi(x)): finds the forger, maps its registers,
// turns its memory decoding and bus mastering on (it has no context entry:
// its DMA is blocked) and gives it an entry of its own. Says what it found.
void IrForgeSetup(const PciFunctionId& victim, const DmarMsiMessage& message, uint32_t vector);

// On the BSP before the unit's thread runs: the cases, the summary screen,
// the countdown. The forger's MSI and bus mastering are off afterwards.
void IrForgeRun();

#endif  // KRAKEN_EFI_IR_FORGE_X64_H_
