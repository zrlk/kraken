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
// set up that covers it, in a domain of its own whose second-stage table
// maps nothing, then invalidates the context cache and the IOTLB. False,
// after saying why, if no unit covers g or the one that does is not set up.
bool AddDmarFunction(const PciFunctionId& g);

// With KRAKEN_D2=1 (RAW_UNIT_START=fnpkg2 or D2_SELFTEST=1): up to kDmarDomains
// translation domains per unit, ids 1..kDmarDomains (each unit's own) in order of
// creation. DmarAddDomain gives g a context entry in the next free domain of the
// unit set up that covers it (empty second-stage table, then the global
// invalidations) and returns it; null, after saying why, if no unit covers g,
// the one that does is not set up, g already has a domain, or all domains are
// taken. Without KRAKEN_D2 there are two domains (SetupDMAR's, id 1, and
// AddDmarFunction's, id 2) and nothing here is compiled.
#ifndef KRAKEN_D2
#define KRAKEN_D2 0
#endif
#if KRAKEN_D2
constexpr int kDmarDomains = 4;
struct DmarDomain;
DmarDomain* DmarAddDomain(const PciFunctionId& g);
// The domain id of d (1..kDmarDomains, in its unit), and how many domains
// exist, in every unit.
uint64_t DmarDomainId(const DmarDomain* d);
int DmarDomainCount();
// Prints d's id (0 for none). Ids are per unit, so when more than one unit
// covers a function handed out, " of the unit at <base>" follows.
void DmarDisplayDomain(const DmarDomain* d);
// Under KRAKEN_D2, AddDmarFunction (the board check, the devmem self-test's
// xHCI, the IR self-test) takes the next free domain too, so that it never
// overwrites a domain DmarAddDomain made.
#define KRAKEN_D2_ADD_HOOK(g) return DmarAddDomain(g) != nullptr;
#else
constexpr int kDmarDomains = 2;
#define KRAKEN_D2_ADD_HOOK(g)
#endif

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
#if (defined(KRAKEN_DOMAINS_K6) && KRAKEN_DOMAINS_K6) || (defined(KRAKEN_IR_TABLE_TEST) && KRAKEN_IR_TABLE_TEST)
/* Whether IRTE `handle` of f's unit is present and f's (its source id f's
   requester id); false without remapping there. */
bool DmarIrtePresent(const PciFunctionId& f, uint32_t handle);
#endif
#if defined(KRAKEN_DOMAINS_K6) && KRAKEN_DOMAINS_K6
// DOMAINS K6a teardown: invalidates the IOTLB over d's whole prepared range
// and waits for it (InvalidateIotlb waits, or PANICs); nothing if d has no
// unit or no range yet. Under the caller's gDmarLock (devmem_x64.cc).
void DmarFlushDomain(DmarDomain* d);
/* ATC refusal: stage 1 never grants translation to a device. Whether the
   DMAR table t marks f ATC_REQUIRED (a DRHD Device Scope naming f with flag
   bit 4) or lists f in a SATC record: such a function is refused a context
   entry (admission). DmarAtcRefused(f) asks it of the firmware's table. */
struct DMAR;
bool DmarAtcRefusedIn(const DMAR* t, const PciFunctionId& f);
bool DmarAtcRefused(const PciFunctionId& f);
/* The translation type (bits 3:2) of f's present context entry, or 4 if it
   has none. */
uint64_t DmarContextTT(const PciFunctionId& f);
#define KRAKEN_K6_TT_ASSERT(lo) \
  (((lo) >> 2 & 3) != 0 ? PANIC("dmar: a context entry with translation type != 00b (F1)") : (void)0)
#define KRAKEN_K6_ATC_REFUSED(f) DmarAtcRefused(f)
#define KRAKEN_K6_DRAIN_REQUIRED(u) DmarDrainRequired((u).base, (u).cap, Read32((u), kVerReg))
#define KRAKEN_K6_ACS_REFUSED(f) PciAcsRefused(f)
#else
#define KRAKEN_K6_TT_ASSERT(lo) ((void)0)
#define KRAKEN_K6_ATC_REFUSED(f) false
#define KRAKEN_K6_DRAIN_REQUIRED(u)
#define KRAKEN_K6_ACS_REFUSED(f) false
#endif
/* Once f can no longer send a message (its bus mastering off at a device's
   teardown, or its MSI and MSI-X off at the unit's end): every present IRTE
   whose source id is f's is made not present (the low quadword, P, first),
   flushed, and its interrupt entry cache entry invalidated and waited for.
   Returns how many it cleared: 0 without interrupt remapping in f's unit,
   and 0, saying nothing, if no unit set up covers f (one left as found).
   Under the caller's gDmarLock (devmem_x64.cc); DmarClearIrtesAtEnd takes
   it. */
uint64_t DmarClearIrtes(const PciFunctionId& f);
/* At the unit's end, interrupts masked: DmarClearIrtes(f) under gDmarLock
   (devmem_x64.cc, beside the lock), its count in *cleared, and true. The
   caller holds no lock (gDmarLock is the innermost). A hold by another CPU
   is waited for. A hold by this CPU is not: an ending at interrupt time (a
   line handler's abort, a routine it may not call, a fault) can interrupt
   a thread inside a gDmarLock section on the same CPU, and that hold is
   never released while this CPU waits masked. Then nothing is cleared and
   the result is false. gDmarLock's word is its holder's CPU, set by the
   acquire itself, so there is no window where it is held unnamed. */
bool DmarClearIrtesAtEnd(const PciFunctionId& f, uint64_t* cleared);

// Interrupt remapping (VT-d chapter 5). SetupDMAR turns it on in the unit
// it sets up, and says so in one line, "irq remap: on: ..." (an interrupt
// remapping table of N entries, N in hex as DmarIrtSize chose, none
// present; compatibility-format
// interrupts blocked, GSTS.CFIS 0; xAPIC destinations, IRTA.EIME 0, or
// in x2APIC mode x2APIC destinations, IRTA.EIME 1), or
// "irq remap: OFF (<reason>): interrupts NOT confined" when it cannot: the
// DMAR table's INTR_REMAP flag clear, the unit without interrupt remapping
// or queued invalidation (ECAP.IR, ECAP.QI), x2APIC on at hand-over with
// no extended interrupt mode (ECAP.EIM 0), or the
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
  bool refused;      // no entry was free: no message, the setup refused
};

// Before f sends message interrupts (f a function handed out, in its unit):
// with interrupt remapping on, gives f's interrupt `vector`, fixed and
// edge, for the local APIC `apic_id` in physical destination mode, the
// lowest interrupt remapping table entry not present (one a teardown
// cleared is taken again; 9.9), present, with source-id
// verification of f's own requester id (SVT 01b, SQ 00b); invalidates the
// interrupt entry cache for it and waits; returns the remappable-format
// message for it (5.1.5.2: address 0xFEE00000 with the handle, IF and SHV,
// data 0). Says so: "dmar: IRTE <handle>: vector <v>, fixed, edge,
// physical, to APIC id <a>, source <bb:dd.f> verified (SVT 01b, SQ 00b)".
// With it off in the first unit while no other unit covers a function
// handed out, returns the compatibility-format message (the vector, fixed,
// edge, to apic_id), and if the firmware left remapping on, turns it off
// (interrupt requests are then not remapped, 5.1.4) and says so. Either
// way first prints the unit's global status: interrupt remapping (IRES)
// and compatibility-format interrupts (CFIS) (11.4.4.2). With every entry
// present, refuses the setup: "dmar: refused: the interrupt remapping
// table of the unit covering <bb:dd.f> is full (N entries present): no
// interrupt given", and returns `refused` set, with no entry written; the
// caller leaves f without the interrupt. Stops the stub if no unit set up
// covers f, or remapping is off in f's
// unit when that unit is not the first or is one of several handed units
// ("dmar: refused: interrupt remapping is off in the unit covering ..."),
// or when it is off in x2APIC mode (the compatibility format's destination
// is 8 bits). Under gDmarLock (devmem_x64.cc, DevMemRemapInterrupt), or at
// boot before the APs are released (SmpApsReleased, x64.h); else a PANIC.
DmarMsiMessage DmarRemapInterrupt(const PciFunctionId& f, uint8_t vector, uint32_t apic_id);
// At boot, once, before SetupDMAR: each unit's interrupt remapping table
// is sized for `need` entries, the census of what the boot can remap (a
// device's lines, each test's entries in its image): 2^(S+1) entries, the
// smallest with S in 7..15 (256 to 65,536; VT-d 11.4.10), contiguous and
// never grown. A need above 65,536 refuses remapping on every unit, named
// on the "irq remap: OFF" line (a confined image then stops).
void DmarIrtSize(uint64_t need);
// The size of f's unit's table once remapping is on there, else 0.
uint64_t DmarIrtEntries(const PciFunctionId& f);
// The entries this image's test code takes at most at once (each test's
// constants, by its knob), for DmarIrtSize's census.
uint64_t DmarTestIrtes();
// IR_TABLE_TEST=2 (build.sh): the entries DmarTestIrtes adds, above 256,
// so the table is sized at 512 (IRTA.S 8).
constexpr uint64_t kIrTableBigNeed = 300;
// DmarRemapInterrupt under gDmarLock (devmem_x64.cc, at its end): for a
// caller that may run after the APs are released. The caller holds no
// lock of devmem_x64.cc (gDmarLock is the innermost).
DmarMsiMessage DevMemRemapInterrupt(const PciFunctionId& f, uint8_t vector, uint32_t apic_id);
// Whether this CPU holds gDmarLock (devmem_x64.cc, at its end: the word is
// its holder's CPU index + 1).
bool DmarLockHeldHere();
// A line's move (line_x64.h): f's present remapping entry
// `handle` gets the destination apic_id and the vector, as
// DmarRemapInterrupt would write them, in one store, with its interrupt
// entry cache invalidation and wait. False, nothing written, if the entry
// is not present (cleared by a teardown), not f's (its source id another
// function's: cleared and taken again), or not there. Under the caller's
// gDmarLock (devmem_x64.cc, DevMemRetargetIrte).
bool DmarRetargetInterrupt(const PciFunctionId& f, uint32_t handle, uint32_t apic_id, uint8_t vector);
#if (defined(KRAKEN_IR_TABLE_TEST) && KRAKEN_IR_TABLE_TEST) || (defined(KRAKEN_IR_LINE_MOVE) && KRAKEN_IR_LINE_MOVE)
/* IR_TABLE_TEST and IR_LINE_MOVE (ir_selftest_x64.h): how many entries of f's unit's table
   are present (0 without remapping there); entry `handle` of it as it
   reads, false if there is no table or handle >= 256. */
uint64_t DmarIrtesPresent(const PciFunctionId& f);
bool DmarIrteRead(const PciFunctionId& f, uint32_t handle, uint64_t* lo, uint64_t* hi);
#endif

// Prints the faults the unit SetupDMAR set up has recorded since the last
// call, with `where` (a short phrase: when the check is made), and clears
// them. There is no fault interrupt: this is called at fixed points.
// Returns the number of faults; 0 if no unit was set up.
uint64_t PollDmarFaults(const char* where);

// For a summary screen: two lines per unit set up, the one covering the
// function handed out first: "dmar: unit at B, version M.m, reserved
// memory identity maps N" and its interrupt remapping line, "irq remap: on"
// or "irq remap: OFF (<reason>): interrupts NOT confined"; then, if a DMA
// fault fell inside a reserved memory region, how many did and the first
// one's "dmar: fault in RMRR ..." line again.
void DmarSummary();

// The base address of the unit that covers f (DMAR Device Scope, else the
// INCLUDE_PCI_ALL unit of its segment), or 0 if none does.
uint64_t DmarCoveringUnitBase(const PciFunctionId& f);

#if defined(KRAKEN_BOARD_GFX_FLIP) && KRAKEN_BOARD_GFX_FLIP
// BOARD_GFX_FLIP=1 only (a test image, gfx_flip_x64.cc): maps the page at
// physical address `page` one to one, read and write, in f's context entry
// in the unit covering f (made if f has none), then invalidates that page
// in the unit's IOTLB. False, after saying why, if no unit set up covers f.
bool DmarTestMapPage(const PciFunctionId& f, uint64_t page);
#if defined(KRAKEN_BOARD_GFX_GUC) && KRAKEN_BOARD_GFX_GUC
// BOARD_GFX_GUC=1 only (a test image, gfx_guc_x64.inc): whether one RMRR
// holds [lo, hi) whole (its limit inclusive, 8.4) and has a Device Scope
// entry naming f; its base and limit in *base and *limit if so.
bool DmarReservedContains(const PciFunctionId& f, uint64_t lo, uint64_t hi, uint64_t* base, uint64_t* limit);
#endif
#endif

/* K6_NEG=tt_nonzero (K6b, n1): the context entry write sets TT = 01b, so
   KRAKEN_K6_TT_ASSERT must PANIC at the first one. */
#if defined(KRAKEN_K6_NEG_TT_NONZERO) && KRAKEN_K6_NEG_TT_NONZERO
#define KRAKEN_K6_TT_BITS 4
#else
#define KRAKEN_K6_TT_BITS 0
#endif

// DMAR_FW_QI_TEST (build.sh, a test build): dmar_x64.cc's QuiesceUnit first
// turns the unit's queue on as a firmware would and leaves one wait in it
// (FwQiTestSetup); 2, the negative control, also turns it off again the old
// way (head = tail only), so the drain under test never runs; 3 puts the
// queue in memory the drain must not write, 4 is 3 without that check. Here, not in
// dmar_x64.cc, so that a build without it keeps that file's line numbers.
#if defined(KRAKEN_DMAR_FW_QI_TEST) && KRAKEN_DMAR_FW_QI_TEST
#define KRAKEN_DMAR_FW_QI_DECL void FwQiTestSetup(Unit& u);
#define KRAKEN_DMAR_FW_QI_SETUP(u) FwQiTestSetup(u);
#else
#define KRAKEN_DMAR_FW_QI_DECL
#define KRAKEN_DMAR_FW_QI_SETUP(u)
#endif

#if defined(KRAKEN_DOMAINS_K6) && KRAKEN_DOMAINS_K6
// A DOMAINS K6 image's unit setup (KRAKEN_K6_DRAIN_REQUIRED): stops the
// stub ("dmar: refused: ...", naming the unit, VER and CAP) unless the unit
// drains reads and writes on an IOTLB invalidation: CAP.DRD and CAP.DWD
// (11.4.2), or major version 2 or later, which always drains (6.5.2.3,
// 6.5.3). A kill's safety rests on its return's waited invalidation leaving
// nothing of the device in flight (devmem_x64.cc, the return's unmap).
void DmarDrainRequired(uint64_t base, uint64_t cap, uint32_t version);
// As PollDmarFaults, but it prints its line only when a fault (or an
// overflow) was recorded: the DOMAINS K6 teardown's and return's extra
// polls, so that a run without faults prints nothing new.
uint64_t PollDmarFaultsIfAny(const char* where);
// Whether d's unit has interrupt remapping on (GSTS.IRES) and
// compatibility-format interrupts blocked (GSTS.CFIS 0, 11.4.4.2); true
// with no unit. The teardown's kernel assertion.
struct DmarDomain;
bool DmarIrBlocking(const DmarDomain* d);
#endif

// BOARD_INV_TIME=1 only (the board check's timing of IOTLB invalidations,
// board_check_x64.cc): n invalidations of the domain of f, each timed from
// before the request to after the unit has completed it. page: one page
// (page-selective where the unit can), else a block wider than CAP.MAMV
// allows (domain-selective). Fills ticks[0..n) and *unit; false if f has
// no domain. Takes no gDmarLock: BoardIommuCheck, its only caller, runs alone
// on the boot CPU, called from stub_x64.cc before the APs start (the
// kBoardIommuCheck line); a call after the APs start would need the lock.
#if defined(KRAKEN_BOARD_INV_TIME) && KRAKEN_BOARD_INV_TIME
struct DmarInvUnit {
  uint64_t base, cap, ecap, did;
  bool queue;          // through the invalidation queue, else the registers
  bool invariant_tsc;  // CPUID 80000007h EDX bit 8
};
bool DmarTimeInvalidate(const PciFunctionId& f, bool page, uint64_t n, uint64_t* ticks, DmarInvUnit* unit);
#endif

#endif  // KRAKEN_EFI_DMAR_X64_H_
