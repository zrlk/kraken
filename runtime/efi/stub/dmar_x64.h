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
  uint32_t gsts;             // its global status afterwards
  uint32_t fsts;             // its fault status at the last poll
  uint64_t faults;           // faults recorded, all polls
  uint64_t first_fault_hi, first_fault_lo;  // the first fault record
  uint64_t records[8][2];  // the first 8 fault records (hi, lo), all polls
};
const DmarReport& DmarResults();

// For the board check's DMA test: gives g a context entry too, in the unit
// SetupDMAR set up, in a domain of its own whose second-stage table maps
// nothing, then invalidates the context cache and the IOTLB. False, after
// saying why, if no unit was set up or g is not covered by that unit.
bool AddDmarFunction(const PciFunctionId& g);

// Prints the faults the unit SetupDMAR set up has recorded since the last
// call, with `where` (a short phrase: when the check is made), and clears
// them. There is no fault interrupt: this is called at fixed points.
// Returns the number of faults; 0 if no unit was set up.
uint64_t PollDmarFaults(const char* where);

#endif  // KRAKEN_EFI_DMAR_X64_H_
