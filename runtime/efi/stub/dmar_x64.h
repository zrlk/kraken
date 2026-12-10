/*
 * Kraken EFI stub, x86-64: DMA remapping (Intel VT-d) for the PCI function
 * the stub hands to a raw unit. Each such function gets a context entry in
 * the remapping unit that covers it, with a second-stage table of its own;
 * a function handed out to nobody gets none, and once its unit translates,
 * its DMA faults and is blocked. Implementation in dmar_x64.cc.
 */
#ifndef KRAKEN_EFI_DMAR_X64_H_
#define KRAKEN_EFI_DMAR_X64_H_

#include <stdint.h>  // clang's own header

#include "pci_x64.h"  // PciFunctionId

// Reads the ACPI DMAR table (gDmar) and says what it lists. If f is not
// null, sets up the remapping unit that covers f: f gets a context entry
// whose second-stage table maps nothing yet (so any DMA it issues faults),
// and the unit translates from then on. Units that cover no function handed
// out are left as the firmware left them. Returns false, after saying why,
// if f cannot be handed out (no unit covers it, a reserved memory region
// names it, or the unit lacks what this code needs); true otherwise. Call it
// once, on the BSP, after FindVirtioNet (which maps the ECAM ranges and
// stops bus mastering everywhere) and before f's bus mastering is turned on.
// keep_off, if not null, names a function whose remapping unit must not
// change (the display controller, in the board check): f is refused if the
// same unit covers both.
bool SetupDMAR(const PciFunctionId* f, const PciFunctionId* keep_off = nullptr);

// What SetupDMAR and PollDmarFaults saw, for a summary.
struct DmarReport {
  uint64_t units;            // remapping units listed
  uint64_t unit_base[4];     // the first four, and whether each covers
  bool unit_all[4];          // every function no other unit lists
  uint64_t target_unit;      // the unit covering f, or 0
  uint64_t keep_off_unit;    // the unit covering keep_off, or 0
  uint64_t rmrrs;            // reserved memory regions listed
  bool rmrr_names_target;
  uint64_t cap, ecap;        // of the unit set up
  bool installed;            // root table and f's context entry installed
  bool irq_remap;            // interrupt remapping on in that unit
  uint32_t gsts;             // its global status afterwards
  uint32_t fsts;             // its fault status at the last poll
  uint64_t faults;           // faults recorded, all polls
  uint64_t ir_faults;        // of them, interrupt remapping faults (reasons 20h-28h)
  uint64_t first_fault_hi, first_fault_lo;  // the first fault record
  uint64_t records[8][2];  // the first 8 fault records (hi, lo), all polls
  uint64_t last[8][2];     // the first 8 of the last poll's (PollDmarFaults' n)
  uint64_t rmrr_faults;    // DMA faults inside a reserved memory region, all polls
  uint64_t rmrr_fault[4];  // the first: its record (hi, lo), the region's base, limit
  // IOTLB invalidations by DmarMapIdentity and DmarUnmap, by granularity:
  // page-selective, or coarser (domain or global). Through the registers,
  // the one the unit reports it used; through the queue, which reports none,
  // the one asked for.
  uint64_t iotlb_page_selective, iotlb_coarser;
  // Second-stage table changes: calls of DmarMapIdentity and DmarUnmap.
  uint64_t table_writes;
};
const DmarReport& DmarResults();

// For the board check's DMA test: gives g a context entry too, in the unit
// SetupDMAR set up, in a domain of its own whose second-stage table maps
// nothing, then invalidates the context cache and the IOTLB. False, after
// saying why, if no unit was set up or g is not covered by that unit.
bool AddDmarFunction(const PciFunctionId& g);

// A translation domain SetupDMAR or AddDmarFunction made: its unit, its
// domain id and its second-stage table (dmar_x64.cc).
struct DmarDomain;

// The domain of f, if SetupDMAR or AddDmarFunction gave f one; else null.
DmarDomain* DmarDomainOf(const PciFunctionId& f);

// Whether [lo, hi) overlaps a reserved memory region (RMRR) of the DMAR.
bool DmarReservedOverlaps(uint64_t lo, uint64_t hi);

// Builds d's second-stage tables down to the leaf tables for [lo, hi)
// (whole pages), once per domain, at boot (they come from AllocatePages):
// every table on the way present, every leaf entry not present, so that
// DmarMapIdentity and DmarUnmap only write leaf entries and never allocate.
// Returns false, after saying why, if the range is not below the domain's
// address width and the unit's MGAW.
bool DmarPrepareRange(DmarDomain* d, uint64_t lo, uint64_t hi);

// Maps [lo, hi) (whole pages, inside the prepared range) for d's device at
// the same addresses (bus address = physical address), readable, and
// writable if `writable`: writes the leaf entries (R, or R and W; the
// tables above them stay readable and writable, so the leaf alone decides,
// VT-d 3.7.1), writes them back to memory if the unit does not snoop,
// flushes its write buffers if it has to, then invalidates the IOTLB for
// the range as DmarUnmap does, with draining, and waits:
// - always, if any page of the range was mapped already with the other
//   permission. Taking W away needs it to take effect (VT-d 11.4.2, CAP.CM:
//   decreasing the effective permissions requires an invalidation); with
//   draining, a write the unit had already translated has landed when this
//   returns. Giving W back needs it too, or a stale read-only translation
//   may block a write. VT-d 6.5.3.4 (Optional Invalidation) lets software
//   skip that one where every request using the entry can recover from the
//   fault; it is written for first-level entries and applies here only by
//   analogy, and the devices here cannot recover, so it is not skipped;
// - with caching mode, always: the unit may cache not-present entries
//   (VT-d 6.1);
// - else (not present to present without caching mode) never.
// A device write to a page mapped without W is blocked and recorded as a
// fault with reason 5h (VT-d 7.1.3, LGN.2); PollDmarFaults prints it.
// Returns false, changing nothing, if the range is not inside the prepared
// range.
bool DmarMapIdentity(DmarDomain* d, uint64_t lo, uint64_t hi, bool writable);

// Ends d's device's access to [lo, hi): clears the leaf entries, writes them
// back, flushes write buffers, then invalidates the IOTLB with draining and
// waits for it: page-selective within the domain over the smallest
// size-aligned block of pages holding the range if the unit supports it
// (CAP.PSI) for a block that size (CAP.MAMV), else the whole domain. On
// return the device can no longer reach the range. Halts the stub if the
// unit does not invalidate.
void DmarUnmap(DmarDomain* d, uint64_t lo, uint64_t hi);

// Interrupt remapping (VT-d chapter 5). SetupDMAR turns it on in the unit
// it sets up, and says so in one line, "irq remap: on: ..." (an interrupt
// remapping table of 256 entries, none present; compatibility-format
// interrupts blocked, GSTS.CFIS 0; xAPIC destinations, IRTA.EIME 0), or
// "irq remap: OFF (<reason>): interrupts NOT confined" when it cannot: the
// DMAR table's INTR_REMAP flag clear, the unit without interrupt remapping
// or queued invalidation (ECAP.IR, ECAP.QI), x2APIC on at hand-over, or the
// function behind a conventional or PCI Express-to-PCI bridge (its
// requester id is not its own, 5.1.1). With it on, the function can raise
// only the interrupts DmarRemapInterrupt gave it entries for, as itself:
// any other message from it, or one in compatibility format, is blocked
// and recorded as a fault (5.1.4.1). It stays on to the end, after the
// unit's end clears the function's bus mastering, so that a late message
// still faults.

// The message f is to send for one interrupt (EnableMsi, EnableMsix).
struct DmarMsiMessage {
  uint32_t address;  // in the lower 4 GiB: the upper half is 0
  uint32_t data;
  bool remapped;     // remappable format, through entry `handle`
  uint32_t handle;
};

// Before f sends message interrupts (f is the function SetupDMAR set up):
// with interrupt remapping on, gives f's interrupt `vector`, fixed and
// edge, for the local APIC `apic_id` in physical destination mode, the next
// free interrupt remapping table entry (9.9), present, with source-id
// verification of f's own requester id (SVT 01b, SQ 00b); invalidates the
// interrupt entry cache for it and waits; returns the remappable-format
// message for it (5.1.5.2: address 0xFEE00000 with the handle, IF and SHV,
// data 0). Says so: "dmar: IRTE <handle>: vector <v>, fixed, edge,
// physical, to APIC id <a>, source <bb:dd.f> verified (SVT 01b, SQ 00b)".
// With it off, returns the compatibility-format message (the vector, fixed,
// edge, to apic_id), and if the firmware left remapping on, turns it off
// (interrupt requests are then not remapped, 5.1.4) and says so. Either
// way first prints the unit's global status: interrupt remapping (IRES)
// and compatibility-format interrupts (CFIS) (11.4.4.2). Stops the stub if
// no unit was set up or the table is full.
DmarMsiMessage DmarRemapInterrupt(const PciFunctionId& f, uint8_t vector, uint8_t apic_id);

// Prints the faults the unit SetupDMAR set up has recorded since the last
// call, with `where` (a short phrase: when the check is made), and clears
// them. There is no fault interrupt: this is called at fixed points.
// Returns the number of faults; 0 if no unit was set up.
uint64_t PollDmarFaults(const char* where);

// At the unit's end, after its last PollDmarFaults (HaltUnit), if a unit
// was set up: "dmar: faults since boot N, interrupt remapping M" (hex), all
// polls' fault records and how many of them had an interrupt remapping
// reason (20h-28h, Table 13) (R-5's remapping faults). Faults past an
// overflow are lost and not counted.
void DmarPrintFaultTotals();

// For a summary screen: two lines per unit set up, the one covering the
// function handed out first: "dmar: unit at B, version M.m, reserved
// memory identity maps N, hand-over status S" (S: the global status the
// firmware left) and its interrupt remapping line, "irq remap: on"
// or "irq remap: OFF (<reason>): interrupts NOT confined"; then, if a DMA
// fault fell inside a reserved memory region, how many did and the first
// one's "dmar: fault in RMRR ..." line again.
void DmarSummary();

// The base address of the unit that covers f (DMAR Device Scope, else the
// INCLUDE_PCI_ALL unit of its segment), or 0 if none does.
uint64_t DmarCoveringUnitBase(const PciFunctionId& f);

#endif  // KRAKEN_EFI_DMAR_X64_H_
