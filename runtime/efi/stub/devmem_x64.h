/*
 * Kraken EFI stub, x86-64: device memory, the memory a raw unit creates for
 * a device it holds and hands to that device by DMA, and the mapping that
 * lets a device reach it through the IOMMU. Implementation in
 * devmem_x64.cc; the three routines are kernel routine slots 14-16
 * (runtime_x64.h), and the six of the lendable buffers slots 18-23.
 *
 * Where device memory comes from: one pool, physically contiguous, reserved
 * at boot (DevMemReservePool) from the block AllocatePages takes pages from,
 * before the IOMMU is set up and before any function masters the bus. Its
 * pages are at their identity addresses (virtual = physical), in the lower
 * half below 2^39, write-back: ordinary shared memory (start.h,
 * "Placement"), which the device reads and writes coherently (PCIe DMA
 * snoops; No Snoop is turned off on the functions handed out).
 *
 * What a creation is: whole pages (one IOMMU range each, no packing),
 * physically contiguous, aligned to at least 4096 bytes, zeroed, never moved,
 * never freed and never reused, also after an unmap. Its bookkeeping lives
 * out of line, in a fixed table here: nothing is stored in the memory itself.
 * Creation can fail (null); it never aborts. (A lendable buffer, slots
 * 18-23, keeps its bookkeeping on its own header page instead; below.)
 *
 * What a bus word is: the address of the memory it maps (bus address =
 * virtual address = physical address), so a device's second-stage table maps
 * device memory at the same addresses. One allocation may be mapped for up
 * to kDevMemMapsPerAlloc devices at a time, at most once for each and once
 * per translation domain, each mapping writable by its device or read-only.
 *
 * The heap budget (R6.8): a creation is charged to the heap counter
 * scc_rt_alloc uses (runtime_x64.h, HeapCharge), its bytes as 16-byte
 * cells, and fails, charging nothing, if that would cross the budget.
 */
#ifndef KRAKEN_EFI_DEVMEM_X64_H_
#define KRAKEN_EFI_DEVMEM_X64_H_

#include <stdint.h>  // clang's own header

#include "dmar_x64.h"     // DmarDomain
#include "runtime_x64.h"  // KRAKEN_SCC_ABI

// The first word of every device object (the word a device handle points
// to): create, map and unmap check it after finding the handle in the
// kernel's list of device objects. "SCCDEVOB" in memory order.
constexpr uint64_t kDeviceObjectMagic = 0x424f564544434353ull;

// The largest alignment a creation may ask for (a power of two).
constexpr uint64_t kDevMemMaxAlign = uint64_t{1} << 21;
// Creations (slot 14) the out-of-line table records; one more fails.
// Lendable buffers are not in it: they have no limit but the pool's.
constexpr uint64_t kDevMemRecords = 256;
// Devices one allocation may be mapped for at a time.
constexpr uint64_t kDevMemMapsPerAlloc = 4;
// Device objects the routines accept.
constexpr uint64_t kDevMemDevices = 4;

// Reserves the pool: `bytes` (whole pages) from AllocatePages, zeroed. Checks
// that every page is identity-mapped, writable and write-back, lies below
// 2^39 and outside the interrupt range 0xFEE00000-0xFEEFFFFF and every
// reserved memory region of the DMAR (RMRR). Says what it reserved, or why
// there is no pool; without one every creation fails. Call it once, on the
// BSP, before SetupDMAR.
void DevMemReservePool(uint64_t bytes);

// The pool's range [*lo, *hi); *lo == *hi if there is none.
void DevMemPoolRange(uint64_t* lo, uint64_t* hi);

// How the lend routines (slots 18-23) treat a device's lendable buffers.
// Enforced: lend maps the cells for the device, take_back unmaps them and
// waits for the IOTLB, devmap_o maps them read-only. Vouched: each buffer
// is mapped writable for the device it was made for once, at ln_new, and
// stays mapped while the unit runs, lent or not; lend, take_back and
// devmap_o only check and record state, with no IOMMU work. That the
// device writes only buffers lent to it, and only reads one devmap_o
// handed it, is then the device's contract, not the IOMMU's. In vouched
// mode a buffer serves only the device it was made for (lend to another
// device ends the unit, devmap_o for another returns 0).
enum class LendMode : uint8_t { kEnforced, kVouched };

// Accepts `handle`, the address of a device object whose first word is
// kDeviceObjectMagic, as a device handle for the routines, with lend mode
// `mode`, and says so ("devmem: device H: lend mode M"). `domain` is the
// device's translation domain, with the pool's range prepared
// (DmarPrepareRange), or null if it has none: then map fails for it. The
// mode is kept in the kernel's own table, never in the device object (a
// unit holds the handle). Call it at boot, before the unit runs: after
// DevMemSeal it refuses, changing nothing, and returns false.
bool DevMemAddDevice(uint64_t handle, DmarDomain* domain, LendMode mode = LendMode::kEnforced);

// Fixes the device table and every device's lend mode: called by the stub
// before the unit's first instruction. Idempotent.
void DevMemSeal();

// The lend mode of the accepted handle h (enforced if h is none).
LendMode DevMemLendMode(uint64_t h);

// The translation domain DevMemAddDevice was given for the accepted handle
// h, or null.
DmarDomain* DevMemDeviceDomain(uint64_t h);

/* scc_rt_devmem_create (slot 14): `bytes` of zeroed device memory, aligned
   to `align`, created for the device `dev`. Returns the memory's address, or
   0, creating nothing, if dev is not a device handle, bytes is 0, align is
   not a power of two of at most kDevMemMaxAlign, the pool cannot serve it,
   the record table is full, or the charge would cross the heap budget. */
KRAKEN_SCC_ABI uint64_t SccRtDevmemCreate(uint64_t dev, uint64_t bytes, uint64_t align);

/* scc_rt_devmem_map (slot 15): maps the whole allocation that starts at
   `base` for the device `dev` and returns its bus word (= base). Returns 0,
   mapping nothing, if dev is not a device handle or has no translation
   domain, base is not exactly the start of an allocation, the allocation is
   mapped for dev already, for kDevMemMapsPerAlloc devices, or through
   another device handle with the same translation domain. Any device may
   map any allocation, whichever device it was created for. The device may
   read and write it: DevMemMapFor(dev, base, true). */
KRAKEN_SCC_ABI uint64_t SccRtDevmemMap(uint64_t dev, uint64_t base);

// What slot 15 does, with the direction given: the device may read the
// allocation, and write it only if `writable`. A device write to an
// allocation mapped without it is blocked by the IOMMU and recorded as a
// DMA fault (dmar_x64.h, DmarMapIdentity); reads work either way. The
// direction belongs to this mapping: unmap ends it whatever it is, and a
// later map chooses again. Two handles with one translation domain share
// its entries, so an allocation live in a domain through one handle is
// refused through another.
uint64_t DevMemMapFor(uint64_t dev, uint64_t base, bool writable);

/* scc_rt_devmem_unmap (slot 16): ends the mapping of bus word `bus` for the
   device `dev`. On return the device can no longer reach the memory (the
   entries are cleared and the IOTLB invalidated, with draining, and waited
   for); its mappings for other devices stay. If (dev, bus) names no live
   mapping (a word map did not hand out for dev, an unmap repeated, a handle
   that is not a device's), it changes nothing: it says so in one line and
   counts it (DevMemRefusedUnmaps). It also ends a lendable buffer's
   read-only mapping (devmap_o), but not a lend (take_back ends that). */
KRAKEN_SCC_ABI void SccRtDevmemUnmap(uint64_t dev, uint64_t bus);

/* Lendable buffers (WeakCore's lend routines), slots 18-23. k is a count
   of 8-byte cells. A buffer is device memory from the pool: a page whose
   last word is left for scc's array header, then the cells, page-aligned
   and zeroed; only the cells' pages are ever mapped for a device. Its bus
   word, and the token of a lend, is the cells' address.
   - scc_rt_ln_try (18): 1, having reserved a buffer of k cells for dev
     (the pool taken and the heap budget charged now, so ln_new cannot
     fail), or 0, reserving nothing: dev is not a device handle with a
     translation domain, k is 0 or too large, or the pool or the budget
     cannot take it (a buffer takes no entry in the creations' table).
   - scc_rt_ln_new (19): the cells of a buffer ln_try reserved for (dev, k);
     without one the unit ends with a fault frame (WeakCore: a program
     reaches lnNew only after lnTry said nonzero). Vouched: maps the cells
     writable for dev, once.
   - scc_rt_lend_try (21): 1 if a lend of k cells to dev can be made (dev
     has a translation domain, k is not 0), else 0.
   - scc_rt_lend (20): maps the buffer whose cells start at q writable for
     dev and returns its bus word; a read-only mapping of it for dev
     (devmap_o) becomes this one. The unit ends with a fault frame unless q
     starts a buffer ln_new made, not lent, with no mapping for another
     device (WeakCore's lend never fails). Vouched: no mapping; the unit ends
     with a fault frame unless dev is the device the buffer was made for.
   - scc_rt_take_back (22): ends the lend whose token is `token` (the device
     can no longer reach the cells on return, as unmap) and returns the
     same cells, with what the device wrote. Not charged to the heap budget
     (the buffer was charged once, at ln_try). The unit ends with a fault frame unless token is a lent
     buffer's and k its cell count. Vouched: no unmap; the device keeps its
     mapping (it may no longer write by contract).
   - scc_rt_devmap_o (23): maps the buffer at q read-only for dev and
     returns its bus word, or 0 (nothing mapped) unless q starts a buffer
     ln_new made that is not lent (a taken-back one included) and not
     mapped for dev or its domain. Unmap is slot 16's. Vouched: the bus word
     of the existing mapping, for the device the buffer was made for only;
     slot 16 then ends the read-only use as bookkeeping. */
/* A lendable buffer's header page (the page below its cells, which no
   device is ever given) holds its whole record, so that finding it from the
   cells' address q takes no search: the kernel's part from q - 4096 on, and
   the words right below the cells, in the cells' last cache line below:
     q - 8   scc's array header (the unit's; the kernel never writes it)
     q - 16  the state word (below)
     q - 24  the owner: the device handle ln_try made the buffer for
     q - 32  k, the buffer's cell count
     q - 40  the collector's word: 0 until a collector exists; neither the
             unit nor the lend routines ever write it, so the collector's
             marks can live here and never in the state word
     q - 48  the next buffer (its cells' address) the owner made, or 0
   The kernel's checks first find q - 4096 among the header pages it made
   (a bitmap over the pool's pages), so that no other memory is read as a
   record.
   The state word: bits 0-1 the state (kLendReserved: ln_try made it, ln_new
   has not handed it out; kLendFree: the unit's; kLendLent; kLendHandedOut:
   devmap_o handed out its bus word), bit 2 set if the owner's lend mode is
   vouched, bits 3-5 the owner's index in the kernel's device table, bits
   8-15 kLendTag, bits 32-63 the number of the last collector cycle in which
   the buffer was created, lent, taken back or mapped (gLendCycle's).
   The routines of slots 16, 20, 22 and 23 change a vouched buffer's state
   in a leaf entry with no TCB access and no stack switch (runtime_x64.cc):
   one load of the state word decides; an enforced buffer's word never
   matches what the leaf looks for, so it goes on to the full entry, as do
   every refusal and every broken contract. */
constexpr uint64_t kLendStateMask = 3;
constexpr uint64_t kLendReserved = 0, kLendFree = 1, kLendLent = 2, kLendHandedOut = 3;
constexpr uint64_t kLendVouched = 4;
constexpr uint64_t kLendDeviceShift = 3, kLendDeviceMask = uint64_t{7} << kLendDeviceShift;
constexpr uint64_t kLendTag = uint64_t{0xB5} << 8;
constexpr uint64_t kLendCycleShift = 32;
// Byte offsets below the cells.
constexpr uint64_t kLendStateBelow = 16, kLendOwnerBelow = 24, kLendCellsBelow = 32,
                   kLendCollectorBelow = 40, kLendNextBelow = 48;

// The current collector cycle's number, shifted by kLendCycleShift: what
// each change of a lendable buffer's state writes into its state word's
// high half. 0 while there is no collector.
extern "C" uint64_t gLendCycle;

KRAKEN_SCC_ABI uint64_t SccRtLnTry(uint64_t dev, uint64_t k);
KRAKEN_SCC_ABI uint64_t SccRtLnNew(uint64_t dev, uint64_t k);
KRAKEN_SCC_ABI uint64_t SccRtLend(uint64_t dev, uint64_t q);
KRAKEN_SCC_ABI uint64_t SccRtLendTry(uint64_t dev, uint64_t k);
KRAKEN_SCC_ABI uint64_t SccRtTakeBack(uint64_t token, uint64_t k);
KRAKEN_SCC_ABI uint64_t SccRtDevmapO(uint64_t dev, uint64_t q);

// For the self-test: makes the record table hold only n records (at least
// the records made, at most kDevMemRecords), so that it can be filled
// without the pool; and the records made so far.
void DevMemSetRecordLimit(uint64_t n);
uint64_t DevMemRecordCount();

// The unmaps that changed nothing so far.
uint64_t DevMemRefusedUnmaps();

// At the unit's end (runtime_x64.cc, HaltUnit; interrupts masked, bus
// mastering already off): if the unit made any lendable buffer, prints one
// line with how many are lent to a device, handed out read-only (devmap_o)
// and back with the unit (free), and how many of the lent ones are vouched
// (still mapped for their device by design). The rest of the N, if any,
// are reserved (made by ln_try, not yet handed out by ln_new). All numbers
// are hex. A buffer still lent at the end is one the unit never took back
// (a leak, or an end in the middle of a send). Reads only the buffers'
// state words, with no lock: interrupts are masked on this CPU, and the
// unit's threads all run on this CPU (the stub runs units on the boot CPU
// only), so nothing changes a state word meanwhile. Before it, if take_back
// returned at least once: "devmem: take-backs N, max M cycles, total T
// cycles" (hex; TSC cycles of take_back, enforced ones including the
// unmap and its IOTLB invalidation; R-5's take-back count and time).
void DevMemReportAtEnd();

#endif  // KRAKEN_EFI_DEVMEM_X64_H_
