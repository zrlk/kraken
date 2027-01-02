/*
 * Kraken EFI stub, x86-64: the PCI functions the stub sets up for raw units
 * (their uncached mappings rely on IA32_PAT, kKrakenPat in x64.h). Two kinds
 * of function: a modern virtio-net device (FindVirtioNet) and a Realtek
 * RTL8168 NIC (FindRtl8168), whose registers the stub maps uncached and
 * describes to the unit. Implementation in pci_x64.cc.
 */
#ifndef KRAKEN_EFI_PCI_X64_H_
#define KRAKEN_EFI_PCI_X64_H_

#include <stdint.h>  // clang's own header

#include "start.h"  // kSccVirtioNetNotifyStride

// A PCI function: its segment group and its bus, device and function
// numbers.
struct PciFunctionId {
  uint16_t segment;
  uint8_t bus, dev, fn;
};

// What WalkPci saw.
struct PciWalk {
  uint64_t functions;  // functions found
  uint64_t mastering;  // of them, with bus mastering on (now off, but for stays)
  uint64_t stays;      // of those, the ones whose bit stays 1 (hardwired)
  uint64_t found;      // functions with the vendor and device asked for
  PciFunctionId target;  // the first of them, or the selected function
  bool have_target;      // target is a function the walk found
  bool target_matches;   // target has the vendor and device asked for
  bool have_display;
  PciFunctionId display;  // the first display controller (class 03h)
  bool have_xhci;
  PciFunctionId xhci;  // the first xHCI USB controller (class 0C0330h)
#if KRAKEN_D2
  bool have_second;      // a second function with the vendor and device asked for
  PciFunctionId second;  // (D2_SELFTEST: the second virtio-net)
#endif
};

// Maps the ECAM ranges of the MCFG table uncached, then walks every
// function, turning its bus mastering off (no DMA before the IOMMU is set
// up), and records the first function with the vendor and device asked for
// and the first display controller. Says how many functions it found and
// how many had bus mastering on. With `select`, target is that address
// instead, whatever is there (have_target and target_matches say what);
// without, have_target and target_matches are both found != 0.
void WalkPci(uint16_t vendor, uint16_t device, PciWalk* w,
             const PciFunctionId* select = nullptr);

// The function the build names for the RTL8168 (build.sh, RTL_FUNCTION),
// or nullptr if it names none (then the first 10ec:8168 is taken).
const PciFunctionId* RtlFunctionSelector();

// A PCI Express function's Device Control register before and after
// KeepRequestsOrderedAndSnooped; present is false without the capability.
struct PcieDeviceControl {
  bool present;
  uint16_t before, after;
};

// Clears Enable Relaxed Ordering and Enable No Snoop in f's Device Control
// register, if f has a PCI Express capability, and says what it did.
PcieDeviceControl KeepRequestsOrderedAndSnooped(const PciFunctionId& f);

// One virtio structure the device's capability list names (virtio 1.2,
// 4.1.4): where it lies in the BAR.
struct VirtioPciRegion {
  uint64_t offset;  // within the BAR
  uint64_t length;  // bytes
};

// A modern virtio-net function (vendor 0x1af4, device 0x1041; virtio 1.2,
// 4.1.2.1) as FindVirtioNet found and set it up. Its four structures lie in
// BAR 4, which QEMU's virtio-pci gives them (hw/virtio/virtio-pci.c:
// modern_mem_bar_idx = 4, a 64-bit prefetchable memory BAR), and which the
// stub maps uncached at its own address: virtual address = physical
// address, for the whole BAR.
struct VirtioNetFn {
  uint16_t segment;  // its PCI segment group
  uint8_t bus, dev, fn;
  uint64_t cfg;       // its configuration space (its ECAM page), uncached
  uint64_t bar;       // BAR 4's address
  uint64_t bar_size;  // BAR 4's size in bytes, a power of two >= 4096
  VirtioPciRegion common, notify, isr, device;
  uint32_t notify_off_multiplier;
  uint8_t mac[6];  // from device configuration (virtio 1.2, 5.1.4)
};

// The queue notify stride the stub accepts, the stride of the carved
// package's notify block (start.h): a function whose notify_off_multiplier
// differs is refused. It is QEMU's default (4; 0x1000 with page-per-vq=on).
constexpr uint32_t kVirtioNetNotifyStride = kSccVirtioNetNotifyStride;

// Walks PCI configuration space through ECAM (the ACPI MCFG table, gMcfg)
// for the first modern virtio-net function, and sets it up: BAR 4 sized and
// mapped uncached, memory decoding on, bus mastering off (StartBusMastering
// turns it on later), its virtio
// structures found and checked, its MAC address read. Says on the display
// what it found, or why it refused the function. Returns whether *out
// describes a usable function. The ECAM ranges are remapped uncached on the
// way, and every function the walk finds, chosen or not, has its bus
// mastering turned off (so no DMA before the IOMMU is set up). Call it once, on the BSP, after ProgramPat (stub_x64.cc) and before the APs start, so
// that nothing else changes the page tables meanwhile.
bool FindVirtioNet(VirtioNetFn* out);

// A Realtek RTL8168 function (10ec:8168) as FindRtl8168 found and set it
// up: its registers lie in BAR 2, a 64-bit memory BAR (BAR 0 is its port
// I/O BAR, BAR 4 its MSI-X table), which the stub maps uncached at its own
// address.
struct Rtl8168Fn {
  uint16_t segment;  // its PCI segment group
  uint8_t bus, dev, fn;
  uint64_t cfg;       // its configuration space (its ECAM page), uncached
  uint64_t bar;       // BAR 2's address
  uint64_t bar_size;  // BAR 2's size in bytes, a power of two >= 4096
};

// Walks PCI configuration space as FindVirtioNet does, for the function
// `select` (RtlFunctionSelector), or for the first 10ec:8168 without one,
// and sets it up: BAR 2 sized and mapped uncached, memory decoding on, I/O
// decoding and bus mastering off (StartBusMastering turns that on later),
// relaxed ordering and no snoop off. Writes no device register. Says on the
// display which function it chose, and refuses it (returns false) if it is
// not a 10ec:8168, has no MSI capability (with RTL_IRQ=msix: no MSI-X
// capability), or its BAR 2 is not usable. Same rules for calling it as
// FindVirtioNet; call one of the two, once.
bool FindRtl8168(const PciFunctionId* select, Rtl8168Fn* out);

// A memory BAR of a function handed out as a window package: its address
// and size, or {0, 0} for an empty slot.
struct FnPkgBar {
  uint64_t bar;
  uint64_t size;
};

// A function as FindFnPkgFunction found and set it up for a window package
// (start.h, SccFnPkg; build.sh, RAW_UNIT_START=fnpkg): every usable memory
// BAR, mapped uncached at its own address (the kernel's mapping; the unit
// gets upper-half aliases), and where its MSI-X table and PBA lie, by exact
// byte ranges within their BARs, which the unit's pieces leave out.
struct FnPkgFn {
  uint16_t segment;  // its PCI segment group
  uint8_t bus, dev, fn;
  uint64_t cfg;  // its configuration space (its ECAM page), uncached
  FnPkgBar bars[kSccPciBars];  // a 64-bit BAR in its lower slot; the upper one empty
  bool have_msix;              // it has an MSI-X capability (whatever RTL_IRQ says)
  uint8_t table_bir, pba_bir;
  uint64_t table_lo, table_hi;  // [lo, hi) within BAR table_bir
  uint64_t pba_lo, pba_hi;      // [lo, hi) within BAR pba_bir
};

// Walks PCI as FindRtl8168 does, for the same function (RTL_CHIP,
// RTL_FUNCTION), and sets it up for a window package: every BAR sized
// (port I/O, unassigned, smaller than a page, larger than 16 MiB or
// misaligned BARs are empty slots, each said on one line), the memory BARs
// mapped uncached, memory decoding on, I/O decoding and bus mastering off,
// relaxed ordering and no snoop off, its MSI-X table and PBA located.
// Writes no device register. Refuses it (false, after saying why) if it is
// not a type 0 header, lacks the MSI (RTL_IRQ=msix: MSI-X) capability, or
// has no usable memory BAR. Same rules for calling it as FindRtl8168; call
// one of FindVirtioNet, FindRtl8168 and FindFnPkgFunction, once.
bool FindFnPkgFunction(const PciFunctionId* select, FnPkgFn* out);

#ifndef KRAKEN_D2
#define KRAKEN_D2 0
#endif
#if KRAKEN_D2
// KRAKEN_D2 (RAW_UNIT_START=fnpkg2): the second function handed out
// as a window package, RTL_FUNCTION2 (required, build.sh). Walks PCI again
// (idempotent: the ECAM maps, and bus mastering is still off everywhere)
// and sets the function up as FindFnPkgFunction does; refuses it, after
// saying why, if it is `first` ("refused: same function") or fails there.
const PciFunctionId* RtlFunction2Selector();
bool FindFnPkgFunction2(const FnPkgFn& first, FnPkgFn* out);
// D2_SELFTEST=1: the SECOND modern virtio-net function in walk order, set up
// as FindVirtioNet sets up the first; false, after saying why, if there is
// none or it is unusable.
bool FindVirtioNetSecond(VirtioNetFn* out);
// PANICs, after saying which, if a function StartBusMastering granted has lost Bus Master
// Enable (a later WalkPci clears it on every function); else says all are still on.
void AssertGrantedBusMastering(const char* where);
#endif

// Clears Bus Master Enable on f alone (no bridge) and returns the command
// register read back, which completes the write (7.2.2); 0xFFFF if f has no
// configuration space. BusMasteringOn (K6) reads it. Prints "pci: bus
// mastering to be turned off for BB:DD.F" before the write and "pci: bus
// mastering off for BB:DD.F (command XXXX)" after it.
uint16_t StopBusMastering(const PciFunctionId& f);
#if defined(KRAKEN_DOMAINS_K6) && KRAKEN_DOMAINS_K6
bool BusMasteringOn(const PciFunctionId& f);
// Teardown: f's MSI-X Function Mask set (Message Control, config space)
// and, with t (FindMsixTable's, or null), every table entry's Mask Bit set.
// Returns whether all of them read back masked; true if f has no MSI-X.
// With MSI-X, prints "quiesce: masking messages for BB:DD.F" before the
// Function Mask write and "quiesce: messages masked for BB:DD.F at teardown
// (control XXXX)" after it.
struct MsixTable;
bool MaskMsix(const PciFunctionId& f, const MsixTable* t);
bool MsixMasked(const PciFunctionId& f, const MsixTable* t);
#endif

// The pieces of a BAR of `size` bytes outside up to two holes [lo, hi)
// (the MSI-X table and PBA; empty or out-of-range holes are ignored): at
// most three, in address order, each [lo[i], hi[i]) non-empty.
struct BarPieces {
  uint64_t n;
  uint64_t lo[kSccPiecesPerBar], hi[kSccPiecesPerBar];
};
BarPieces CutBar(uint64_t size, uint64_t nholes, const uint64_t* hole_lo,
                 const uint64_t* hole_hi);

// The configuration space (ECAM page) of the function at segment, bus,
// device and function, as FindVirtioNet mapped it, or 0 if no MCFG range
// covers it. Valid after WalkPci (FindVirtioNet, FindRtl8168).
uint64_t EcamFunction(uint16_t segment, uint8_t bus, uint8_t dev, uint8_t fn);

// Turns bus mastering on for the function at segment, bus, device and
// function, and for every bridge between it and the root of its ECAM range.
// Call it only once the IOMMU translates the function's DMA (SetupDMAR):
// before that its DMA would reach memory untranslated.
struct BusMastering {
  uint16_t command;  // the function's command register afterwards
  uint64_t bridges;  // bridges turned on above it
};
BusMastering StartBusMastering(uint16_t segment, uint8_t bus, uint8_t dev, uint8_t fn);

// At the unit's end (every ending: exit, abort, fault, trap): clears Bus
// Master Enable on every function StartBusMastering turned it on for, reads
// the command register back once (which completes the write, 7.2.2) and
// prints "pci: bus mastering off for BB:DD.F at the unit's end (command
// XXXX)", or "stays on" for a function that did not take the write (stuck,
// or gone and reading all ones), and goes on with the next.
// With the bit clear the function issues no new memory request: no DMA into
// lent or mapped buffers, and no MSI (an MSI is a memory write). Requests it
// issued before may still complete (PCIe gives no completion guarantee for
// them), so a path that reuses its buffers must still wait for its pending
// transactions (Transactions Pending, Device Status) as well as unmap them
// with invalidation. The bridges above it are left as they are. Prints
// nothing when no function was handed out.
void StopHandedOutBusMastering();

// At the unit's end, before the counts (QuiesceHandedOutInterrupts): for
// every function StartBusMastering turned Bus Master Enable on for (the
// functions that can send a message: an MSI is a memory write, PCI Express
// 6.0, Command register, Bus Master Enable), masks its messages through
// configuration space: the MSI-X Function Mask if MSI-X is on, else MSI
// Enable := 0. Reads the register back once (which completes the write,
// 7.2.2) and prints "quiesce: messages masked for BB:DD.F (MSI-X function
// mask|MSI off, control XXXX)", or "messages NOT masked" for a function that
// did not take the write. No device register is touched. Returns whether it
// wrote any.
bool MaskHandedOutMessages();

// At the unit's end, after QuiesceHandedOutInterrupts' window (interrupts
// masked): for every function StartBusMastering turned Bus Master Enable on
// for whose MSI-X is on with its Function Mask set, the messages the mask
// holds: the vectors' Pending bits (PCI Express 6.0, 6.1.4.5: a masked
// vector's message is not sent, its Pending bit is set instead). Prints
// "quiesce: messages held for BB:DD.F: N of E pending (entries i ...)", or
// "quiesce: messages held for BB:DD.F: not read (...)" when the Pending Bit
// Array is not in the table's mapped BAR (nothing is mapped). A report only:
// the exit counts (IrqPrintCounts) omit these messages, which are never
// delivered. MSI has no such bits once its Enable is clear: a message
// raised then is dropped by the function, and not reported.
void ReportHeldMessages();
// f's MSI Enable and MSI-X Enable cleared (Message Control, through the
// capabilities) and read back: each capability's offset (0 if f has none)
// and its Message Control afterwards.
struct MsiControls {
  uint8_t msi_cap, msix_cap;
  uint16_t msi_control, msix_control;
};
MsiControls DisableMsiAndMsix(const PciFunctionId& f);

// At the unit's end, with interrupts masked: for every function
// StartBusMastering turned bus mastering on for, in this order, its MSI
// and MSI-X off (DisableMsiAndMsix, verified) and its interrupt remapping
// table entries cleared (DmarClearIrtesAtEnd); every caller then turns bus
// mastering off (StopHandedOutBusMastering). Two lines each: "stop:
// turning messages off for BB:DD.F" before the writes, then "stop: BB:DD.F
// MSI off, MSI-X off, IRTEs cleared N", with "no MSI" / "no MSI-X" for a
// missing capability. Device registers are not touched. Prints nothing
// when no function was handed out.
// Every ending runs it: the exit path first (QuiesceHandedOutInterrupts),
// then HaltUnit for exit, abort and fault, where only the first call acts.
// TrapStub calls it with clear_irtes false: an exception can come while the
// trapping CPU holds the IOMMU's lock or is inside its invalidation queue,
// so a trap takes only the configuration-space steps and the line says
// "IRTEs not cleared (trap)"; with MSI, MSI-X and bus mastering off the
// function sends nothing that would use the entries. An ending whose own
// CPU holds the IOMMU's lock (dmar_x64.h, DmarClearIrtesAtEnd) takes the
// same steps and says "IRTEs not cleared (IOMMU lock held here)".
void StopHandedOutInterrupts(bool clear_irtes = true);

// Whether a bridge between f and the root of its ECAM range is a
// conventional PCI-to-PCI bridge or a PCI Express-to-PCI/PCI-X bridge:
// then f's requests may carry the bridge's requester id instead of f's
// (VT-d 5.1.1), so an interrupt-remapping entry cannot check f's own.
bool BehindConventionalBridge(const PciFunctionId& f);

// The offset of the capability `id` in f's capability list, or 0 if f has
// none. Valid after WalkPci.
uint8_t FindCapability(const PciFunctionId& f, uint8_t id);

// f's MSI as EnableMsi left it (PCI Express Base Specification 6.0, 7.7.1).
struct MsiState {
  uint8_t cap;       // the MSI capability's offset; 0: f has none (nothing done)
  uint16_t control;  // Message Control afterwards
  uint64_t address;  // Message Address (the upper half 0)
  uint16_t data;     // Message Data
  uint16_t command;  // f's command register afterwards
  bool msix_was_on;  // MSI-X was enabled, and was turned off
};

// Makes f signal its interrupts as one MSI message: a write of `data` to
// `address`, as DmarRemapInterrupt (dmar_x64.h) made them: in remappable
// format (VT-d 5.1.5.2), or in compatibility format (the vector, fixed
// delivery, edge, to one local APIC in physical destination mode; SDM Vol.
// 3A 13.11.1-13.11.2, p. 13-35) when interrupt remapping is off. In
// order: MSI-X off (a function must not have both on, 6.1.4.3), INTx off
// (Interrupt Disable, 7.5.1.1.3), MSI off while its address and data are
// written, then MSI on with one message (Multiple Message Enable 0). A
// function with per-vector masking keeps its mask bits as they are (0
// after reset: unmasked). Call it once f's bus mastering is on (an MSI is
// a memory write). Returns what it read back.
MsiState EnableMsi(const PciFunctionId& f, uint32_t address, uint16_t data);

// Where f's MSI-X table lies (FindMsixTable).
struct MsixTable {
  uint8_t cap;            // the MSI-X capability's offset
  uint32_t entries;       // Table Size + 1
  uint8_t bir;            // the table's BAR
  uint32_t offset;        // the table's offset in it
  uint8_t pba_bir;        // the Pending Bit Array's BAR and offset
  uint32_t pba_offset;
  uint64_t bar, bar_size;  // that BAR, mapped uncached at its own address
};

// Finds f's MSI-X capability and its table: the table's BAR must be a
// 64-bit memory BAR the firmware assigned (sized as FindRtl8168 sizes BAR
// 2, with memory decoding off for the moment) and hold the whole table.
// Maps that BAR uncached at its own address. Returns false, after saying
// why, if any of that fails. Call it before f's bus mastering is on, as
// FindRtl8168.
bool FindMsixTable(const PciFunctionId& f, const char* name, MsixTable* t);

// f's MSI-X as EnableMsix left it (PCI Express 6.0, 7.7.2).
struct MsixState {
  uint16_t control;                  // Message Control afterwards
  uint64_t address;                  // entry 0's Message Address (both halves)
  uint32_t data, vector_control;     // entry 0's Message Data and Vector Control
  uint32_t masked;                   // of the other entries, how many read masked
  uint16_t command;                  // f's command register afterwards
  bool msi_was_on;                   // MSI was enabled, and was turned off
};

// Makes f signal its interrupts through MSI-X table entry 0: a write of
// `data` to `address`, as EnableMsi does for MSI. In order: MSI off (6.1.4.3), INTx off,
// MSI-X on with Function Mask set (every vector masked, 6.1.4.5), every
// other entry's Mask Bit set, entry 0 written and then unmasked, Function
// Mask cleared. Call it once f's bus mastering is on. With hold, entry 0
// is masked again before the Function Mask's clear, so the function sends
// nothing until LineUnmaskHeld (line_x64.h): its events wait in the PBA.
MsixState EnableMsix(const PciFunctionId& f, const MsixTable& t, uint32_t address,
                     uint32_t data, bool hold = false);

// Maps device registers [lo, hi) uncached at their own addresses, as
// FindVirtioNet maps a BAR, and flushes the TLBs and caches.
void MapDeviceRegisters(uint64_t lo, uint64_t hi);

// K-MSI (build.sh FNPKG_FUNCTION=BB:DD.F): the window package's function
// chosen by its address alone. A test-image address knob: the runtime
// compares no vendor or device ID and reads no device register; production
// selection comes from the hand-out description, not from this knob.
// Without the knob the window package is chosen as before
// (FindFnPkgFunction, RtlFunctionSelector) and nothing here is built.
#if defined(KRAKEN_FNPKG_FUNCTION) && KRAKEN_FNPKG_FUNCTION
// The function at `select`, whatever its IDs, set up as FindFnPkgFunction
// sets up its own (a type 0 header, an MSI capability, memory BARs; the
// MSI-X table and PBA left out), or refused: says why and returns false.
bool FindFnPkgFunctionAt(const PciFunctionId* select, FnPkgFn* out);
// The build's address (FNPKG_FUNCTION).
const PciFunctionId* FnPkgFunctionSelector();
#define KRAKEN_FNPKG_FIND(out) FindFnPkgFunctionAt(FnPkgFunctionSelector(), (out))
// stub_x64.cc: the function's MSI, as for the Realtek function, under the
// device-neutral name "fn MSI"; false if the function was refused (no
// interrupt remapping entry left).
bool StartFnMsi(const PciFunctionId& id);
#define KRAKEN_FN_START_MSI(id) StartFnMsi(id)
#else
#define KRAKEN_FNPKG_FIND(out) FindFnPkgFunction(RtlFunctionSelector(), (out))
#define KRAKEN_FN_START_MSI(id) StartRtl8168Msi(id)
#endif

// K-MSI storm bound (build.sh LINE_STORM_LIMIT=N, N != 0; line_x64.h).
#if defined(KRAKEN_LINE_STORM_LIMIT) && KRAKEN_LINE_STORM_LIMIT
// Masks (on = false) or unmasks (on = true) the one MSI message of f, whose
// MSI capability is at cap, through configuration space only, and reads it
// back: with Per-vector Masking Capable (Message Control bit 8), the Mask
// Bits register's bit 0 (cap + 0x10 for a 64-bit capability, cap + 0x0C
// else); without it, MSI Enable. *by_mask_bit says which. Returns whether
// the read-back shows the state asked for. PCI Express Base Specification
// 6.0, 7.7.1.2 and 7.7.1.7.
bool MsiGate(const PciFunctionId& f, uint8_t cap, bool on, bool* by_mask_bit);
// MsiGate's start line (control null) and result line around its verified
// MSI Enable write; the Mask Bits path prints neither.
void SayMsiGate(const PciFunctionId& f, bool on, const uint16_t* control);
// A 16-bit configuration-space read of f at `at` (0xFFFF without ECAM).
uint16_t PciRead16(const PciFunctionId& f, uint32_t at);
// The undo of a re-arm that read TORN (line_storm_x64.cc, LineAfterSwap):
// MSI Enable of f's MSI capability at cap cleared and read back, then its
// vector's mask bit cleared and read back (msi_mask_x64.h,
// MsiOffAndUnmasked), so that the function ends as teardown's step 2b
// leaves it whichever of the two runs last. Returns whether both read 0.
bool MsiOffUnmasked(const PciFunctionId& f, uint8_t cap);
#endif

#if defined(KRAKEN_DOMAINS_K6) && KRAKEN_DOMAINS_K6
// Teardown (devmem_x64.cc, steps 2a and 2b), after DisableMsiAndMsix: bit 0
// of the Mask Bits of f's MSI capability at cap cleared and read back, so
// that a storm mask (MsiGate) does not pass to the next owner. `control`
// is the Message Control DisableMsiAndMsix read back. True when f has no
// per-vector masking or the bit reads back 0; false while MSI Enable reads
// 1 (msi_mask_x64.h, MsiVectorUnmasked).
bool UnmaskMsiVector(const PciFunctionId& f, uint8_t cap, uint16_t control);
// The teardown's function writes for a function that may have stopped
// answering (devmem_x64.cc, DevMemTeardown): each through
// CfgUpdate16OrGone (one write, one read back), so a read of FFFFh sets
// *gone and prints "devmem: teardown: function BB:DD.F not answering (...
// FFFF)" (the Function Mask: "quiesce: BB:DD.F not answering: messages not
// masked at the function"; a vector's control read FFFFFFFFh after it: "...
// its vectors not masked at the function"), and a read back that is neither
// FFFFh nor as written (stuck) sets *gone and prints "devmem: teardown:
// function BB:DD.F stuck (... XXXX): marked gone". A value is never built
// from an all-ones read: CfgUpdate16OrGone makes the read itself and then
// writes nothing. They use the capability offsets recorded at setup, never a
// walk.
// StopBusMasteringOrGone: as StopBusMastering. MaskMsixAt: as
// MaskMsix with the MSI-X capability at cap (0: none), and nothing of f read
// once it is gone. DisableMsiAndMsixAt: as DisableMsiAndMsix with the
// recorded offsets; stops at the first FFFFh or stuck write.
uint16_t StopBusMasteringOrGone(const PciFunctionId& f, bool* gone);
bool MaskMsixAt(const PciFunctionId& f, uint8_t cap, const MsixTable* t, bool* gone);
MsiControls DisableMsiAndMsixAt(const PciFunctionId& f, uint8_t msi_cap, uint8_t msix_cap, bool* gone);
// As UnmaskMsiVector; if the mask bit does not read back 0, MSI Message
// Control is read: FFFFh (bits 15:11 are RsvdP) is the function gone since
// step 2a, which sets *gone and prints the not-answering line instead of a
// false result. The write only clears a mask bit, or, from an all-ones read,
// sets others: it turns nothing on.
bool UnmaskMsiVectorOrGone(const PciFunctionId& f, uint8_t cap, uint16_t control, bool* gone);
// Whether f is refused as a DOMAINS K6 function because peer-to-peer
// requests from it might not reach the IOMMU (acs_rule.h, verify only);
// prints "devmem: BB:DD.F refused: peer-to-peer not blocked above it (...)".
bool PciAcsRefused(const PciFunctionId& f);
#endif

// EnableMsi's and EnableMsix's start line (pci_x64.cc).
void SaySettingUp(const PciFunctionId& f, const char* what);

// The PCI walk's line for a function whose Bus Master Enable stays 1 after
// its one clearing write (pci_x64.cc, StopBusMastering).
void SayBusMasteringStays(const PciFunctionId& f);

// Whether a PCI walk found f's Bus Master Enable stuck at 1 (its line:
// SayBusMasteringStays), or found more such functions than it can record
// (then every function reads as stuck). Such a function is not handed out:
// its bus mastering could not be turned off at the unit's end.
bool PciBusMasteringStuck(const PciFunctionId& f);

// PCI_NEG=ro_bme (a test image, build.sh): the PCI walk's bus-mastering stop
// treats the first function of the first bus (the host bridge on q35) as one
// whose Bus Master Enable is hardwired to 1, as some boards' host bridges are
// (one datasheet's PCICMD: "hardwired to a 1. Writes to this bit position have
// no effect"): its Command register is read and written at its Vendor ID
// instead, which QEMU keeps read-only and whose bit 2 is set (8086h), so the
// write has no effect and the bit reads back 1.
#if defined(KRAKEN_PCI_NEG_RO_BME) && KRAKEN_PCI_NEG_RO_BME
#define KRAKEN_PCI_RO_BME_AT(first) ((first) ? kCfgVendor : kCfgCommand)
#else
#define KRAKEN_PCI_RO_BME_AT(first) kCfgCommand
#endif

// Which function the PCI_NEG=ro_bme fake applies to (pci_x64.cc, WalkPci):
// the first function of the first bus (ro_bme), the walk's target, its
// first match or the selected function (KRAKEN_PCI_STUCK_WHO 1: ro_bme_nic,
// nic_no_refuse, nic_no_record), or every function (2: ro_bme_all). The
// second argument is evaluated only in those test images.
#if defined(KRAKEN_PCI_STUCK_WHO) && KRAKEN_PCI_STUCK_WHO == 1
#define KRAKEN_PCI_RO_BME_WHO(bridge, target) (target)
#elif defined(KRAKEN_PCI_STUCK_WHO) && KRAKEN_PCI_STUCK_WHO == 2
#define KRAKEN_PCI_RO_BME_WHO(bridge, target) true
#else
#define KRAKEN_PCI_RO_BME_WHO(bridge, target) (bridge)
#endif

// PCI_NEG=ro_bme_end (a test image, build.sh): the stops of a handed-out
// function's bus mastering (at the unit's end, StopHandedOutBusMastering,
// and at a DOMAINS K6 teardown, StopBusMasteringOrGone) read and write its
// Command register at its Vendor ID instead, which QEMU keeps read-only and
// whose bit 2 is set (1AF4h, 10ECh): Bus Master Enable reads back 1, a
// function that became stuck after the PCI walk.
#if defined(KRAKEN_PCI_STUCK_END) && KRAKEN_PCI_STUCK_END
#define KRAKEN_PCI_STOP_AT(command) kCfgVendor
#else
#define KRAKEN_PCI_STOP_AT(command) (command)
#endif

#endif  // KRAKEN_EFI_PCI_X64_H_
