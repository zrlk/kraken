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
 * The heap budget: a creation is charged to the heap counter
 * scc_rt_alloc uses (runtime_x64.h, HeapCharge), its bytes as 16-byte
 * cells, and fails, charging nothing, if that would cross the budget.
 */
#ifndef KRAKEN_EFI_DEVMEM_X64_H_
#define KRAKEN_EFI_DEVMEM_X64_H_

#include <stdint.h>  // clang's own header

#include "dmar_x64.h"     // DmarDomain
#include "runtime_x64.h"  // KRAKEN_SCC_ABI

// The KRAKEN_D2 switch, as in dmar_x64.h; PoolTake's callers go
// through KRAKEN_D2_POOLTAKE so that without it they are unchanged.
#ifndef KRAKEN_D2
#define KRAKEN_D2 0
#endif
#if KRAKEN_D2
#define KRAKEN_D2_POOLTAKE(dev, ...) D2PoolTake(dev, __VA_ARGS__)
#else
#define KRAKEN_D2_POOLTAKE(dev, ...) PoolTake(__VA_ARGS__)
#endif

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
constexpr uint64_t kDevMemMapsPerAlloc = KRAKEN_D2 ? 5 : 4;  // two functions: B is a fifth handle
// Device objects the routines accept.
constexpr uint64_t kDevMemDevices = KRAKEN_D2 ? 5 : 4;

// Reserves the pool: `bytes` (whole pages) from AllocatePages, zeroed. Checks
// that every page is identity-mapped, writable and write-back, lies below
// 2^39 and outside the interrupt range 0xFEE00000-0xFEEFFFFF and every
// reserved memory region of the DMAR (RMRR). Says what it reserved, or why
// there is no pool; without one every creation fails. Call it once, on the
// BSP, before SetupDMAR.
void DevMemReservePool(uint64_t bytes);

#if KRAKEN_D2
// Per-maker pool ranges. Splits the pool, before
// any creation and before DevMemSeal, at lo + a_units × 2 MiB (a_units 0:
// half the pool, rounded down to 2 MiB): creations (slot 14) and lendable
// buffers (slot 18) for the device handle `b` come from [split, hi), those
// for every other device from [lo, split). Mapping is unchanged: any device
// may still be mapped any allocation (devmap_o), so each domain's tables are
// prepared over the whole pool, as STRUCTURE only (DmarPrepareRange writes
// no leaf entry); isolation rests on the mappings. False, after saying
// why, if the pool is under 4 MiB, the split leaves a part empty, or
// something was already taken.
bool DevMemSplitPool(uint64_t b, uint64_t a_units);
// The range device handle h creates from: the whole pool before a split.
void DevMemMakerRange(uint64_t h, uint64_t* lo, uint64_t* hi);
#endif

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

#if defined(KRAKEN_END_HOLD_TEST) && KRAKEN_END_HOLD_TEST
// END_HOLD_TEST (build.sh), from the unit's exit, in its thread. 1 and 2:
// takes the IOMMU's lock and sends this CPU a vector whose handler aborts,
// so the unit ends at interrupt time with its own CPU holding the lock;
// returns only if the handler did not run (and says so). 3 and 4: asks CPU 1
// (DevMemEndHoldTestAp) to take the lock and hold it across the unit's end,
// waits until it has, says so and returns: the exit goes on to its stop.
void DevMemEndHoldTest();
#endif
#if defined(KRAKEN_END_HOLD_TEST) && KRAKEN_END_HOLD_TEST >= 3
// On CPU 1, on a test thread homed there (TestThreadOn):
// waits for DevMemEndHoldTest's request, then holds the IOMMU's lock for a
// fixed time and releases it. Other CPUs return at once.
void DevMemEndHoldTestAp();
#define KRAKEN_END_HOLD_TEST_AP()  // a test thread on CPU 1 runs it (TestThreadOn)
#endif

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
   vouched, the owner's index in the kernel's device table (bits 3-5; under
   KRAKEN_DOMAINS bits 16-23: 8 bits, below), bits 8-15 kLendTag,
   bits 16-31 zero (KRAKEN_DOMAINS: bits 24-31), bits 32-63 the number of the last collector cycle in which
   the buffer was created, lent, taken back or mapped (gLendCycle's).
   The routines of slots 16, 20, 22 and 23 change a vouched buffer's state
   in a leaf entry with no TCB access and no stack switch (runtime_x64.cc):
   one load of the state word decides; an enforced buffer's word never
   matches what the leaf looks for, so it goes on to the full entry, as do
   every refusal and every broken contract. */
constexpr uint64_t kLendStateMask = 3;
constexpr uint64_t kLendReserved = 0, kLendFree = 1, kLendLent = 2, kLendHandedOut = 3;
constexpr uint64_t kLendVouched = 4;
// The owner's index: bits 3-5 (3 bits), or under KRAKEN_DOMAINS bits 16-23
// (8 bits; DOMAINS K6a's precondition). The
// leaf entries (devmem_x64.cc) keep it with KRAKEN_LEND_OWNER_KEEP and drop it
// for their compare with KRAKEN_LEND_OWNER_DROP, the 32-bit immediates of the
// same mask; knob off, both are the old 56 and -57, so no image changes.
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
constexpr uint64_t kLendDeviceShift = 16, kLendDeviceMask = uint64_t{0xFF} << kLendDeviceShift;
#define KRAKEN_LEND_OWNER_KEEP 16711680
#define KRAKEN_LEND_OWNER_DROP -16711681
// The owner index, refused (a kernel panic, devmem_x64.cc's end) unless it
// names a device of the table: an 8-bit field can name 255 past it.
uint64_t LendOwnerIndexChecked(uint64_t word);
#define KRAKEN_LEND_OWNER_INDEX(word) LendOwnerIndexChecked(word)
#else
constexpr uint64_t kLendDeviceShift = 3, kLendDeviceMask = uint64_t{7} << kLendDeviceShift;
#define KRAKEN_LEND_OWNER_KEEP 56
#define KRAKEN_LEND_OWNER_DROP -57
#define KRAKEN_LEND_OWNER_INDEX(word) (((word) & kLendDeviceMask) >> kLendDeviceShift)
#endif
constexpr uint64_t kLendTag = uint64_t{0xB5} << 8;
constexpr uint64_t kLendCycleShift = 32;
// The state word's fields, pairwise disjoint: state 0-1,
// vouched 2, owner (above), tag 8-15, cycle 32-63; the rest is zero.
constexpr uint64_t kLendCycleMask = ~uint64_t{0} << kLendCycleShift;
static_assert((kLendStateMask & kLendVouched) == 0 && (kLendStateMask & kLendDeviceMask) == 0 &&
                  (kLendStateMask & kLendTag) == 0 && (kLendStateMask & kLendCycleMask) == 0 &&
                  (kLendVouched & kLendDeviceMask) == 0 && (kLendVouched & kLendTag) == 0 &&
                  (kLendVouched & kLendCycleMask) == 0 && (kLendDeviceMask & (uint64_t{0xFF} << 8)) == 0 &&
                  (kLendDeviceMask & kLendCycleMask) == 0 && (kLendTag & kLendCycleMask) == 0,
              "the state word's fields overlap");
static_assert(kLendDeviceMask == uint64_t{KRAKEN_LEND_OWNER_KEEP} &&
                  static_cast<int32_t>(~static_cast<uint32_t>(kLendDeviceMask)) == KRAKEN_LEND_OWNER_DROP,
              "the leaf immediates are the owner mask");
// The state word's layout, tested on words the writer (SccRtLnTry) would
// make: every owner index the table can hold round-trips, with every other
// field set, and the leaves' compare word drops exactly the owner.
constexpr uint64_t LendWordFor(uint64_t state, uint64_t owner, uint64_t cycle) {
  return kLendTag | kLendVouched | state | owner << kLendDeviceShift | cycle << kLendCycleShift;
}
constexpr bool LendLayoutOk(uint64_t owner) {
  return ((LendWordFor(kLendLent, owner, 0xFFFFFFFF) & kLendDeviceMask) >> kLendDeviceShift) == owner &&
         (static_cast<uint32_t>(LendWordFor(kLendFree, owner, 7)) &
          static_cast<uint32_t>(KRAKEN_LEND_OWNER_DROP)) == 0xB505;
}
static_assert(LendLayoutOk(0) && LendLayoutOk(1) && LendLayoutOk(2) && LendLayoutOk(3) &&
                  LendLayoutOk(4) && LendLayoutOk(kLendDeviceMask >> kLendDeviceShift),
              "the state word's owner field");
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
// only), so nothing changes a state word meanwhile.
void DevMemReportAtEnd();

/* ---- DOMAINS K6a (build.sh DOMAINS_K6=1; owners and teardown;
   device bundle parts 1 and 4, the same under either policy; no devQuiesce) ----
   Each device gets an owner (a domain record's name word, gDevOwner; 0 until
   DevMemStartOwners: the start package, read as the root), a grantor (0 for
   the start package), a 16-bit generation (gDevGen) and a state (OWNED or
   TORN). The owner-only routines (slots 14, 15, 16, 18, 19, 20, 21 and 23;
   rebind, 17, names no device and waits for K6b) compare the device's owner
   with the caller's HOME (part 4, E3) and end the unit otherwise; the leaves
   of 16, 20 and 23 compare gDevOwner[index] with the TCB's HOME word and go
   to the full entry on a mismatch. A token is q | gen << 48: take_back (22)
   masks q and ends the unit unless gen is its lending device's generation;
   its leaf takes a token only while that generation is 0 (a token with a
   generation fails the leaf's range test). Nothing mints generation tokens
   yet (lend returns q; a later stage), and no kill path calls DevMemTeardown or
   DevMemReturn yet (K6b): only the self-test does. */
#ifndef KRAKEN_DOMAINS_K6
#define KRAKEN_DOMAINS_K6 0
#endif
#if KRAKEN_DOMAINS_K6
#if !(defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS)
#error "DOMAINS_K6 needs KRAKEN_DOMAINS (build.sh DOMAINS=1)"
#endif
constexpr uint64_t kTokenGenShift = 48;
constexpr uint64_t kTokenQMask = (uint64_t{1} << kTokenGenShift) - 1;
extern "C" uint16_t gDevGen[kDevMemDevices];    // the take_back leaf reads it
extern "C" uint64_t gDevOwner[kDevMemDevices];  // the leaves of 16, 20, 23 read it
/* Once the root exists (after DomainInit; the devices are added before it):
   every device's owner := the root, the start package. */
void DevMemStartOwners();
/* The PCI function behind handle, for teardown's bus mastering. Kernel
   only; false if handle is not a device. */
bool DevMemSetFunction(uint64_t handle, const PciFunctionId& f, const MsixTable* msix = nullptr);
/* Kill step 2 for one device (K6b calls it from kill): bus mastering off and
   read back, DMA faults polled, the IOTLB of the device's translation domain
   invalidated and waited for; then TORN, and no TORN device may have bus
   mastering on (PANIC otherwise). False, changing nothing, unless handle is
   an OWNED device with a function. */
bool DevMemTeardown(uint64_t handle);
/* The return (after DEAD, K6b), part 1's order and no other: (1) unmap every
   mapping of the device's buffers and creations, and every mapping for the
   device (each unmap waits for its invalidation), (2) bump the generation,
   (3) reclaim the device's lent and handed-out buffers to free, writing the
   current cycle, (4) publish owner := target (release) and OWNED, LAST.
   Reservations (ln_try's, not yet handed out) stay with the device: they are
   unmapped and charged already. There is no vouched free list to empty
   (reclaim is not built: devmem_x64.cc, "Reclaim by reachability").
   False, changing nothing, unless handle is a TORN device whose bus
   mastering reads back off and target is not 0. */
bool DevMemReturn(uint64_t handle, uint64_t target);
/* An owner-only routine (slot `slot`) called for an accepted device by a
   HOME that is not its owner: the owner gate's unit fault (part 4). */
void DevMemOwnerGate(uint64_t slot, uint64_t dev);
/* K6b c2b: the gate, returning the caller's HOME (the gated routines keep it
   for the commit re-check, DevMemCommitCheck). */
uint64_t DevMemOwnerGateHome(uint64_t slot, uint64_t dev);
/* K6b c2b: under *held (the lock the routine commits under), just before
   the commit: device i's owner (and device j's, unless j is kK6NoDev) is
   still `home`, else *held is released and the unit faults as at the gate. */
constexpr uint64_t kK6NoDev = ~uint64_t{0};
void DevMemCommitCheck(uint64_t slot, uint32_t* held, uint64_t home, uint64_t i, uint64_t j);
/* Create's check (gives back the pending record slot on a mismatch). */
void DevMemCommitCheckCreate(uint64_t home, uint64_t i);
/* DevMemMapFor for a gated caller (slot 15): with the commit re-check
   against `home`; DevMemMapFor (the kernel's callers) checks nothing. */
uint64_t DevMemMapForHome(uint64_t dev, uint64_t base, bool writable, uint64_t home);
/* DevMemAddDevice's: device i is the start package's. */
void DevMemK6Added(uint64_t i);
/* take_back: whether token's generation `gen` is not device i's. */
bool DevMemStaleGen(uint64_t i, uint64_t gen);
#define KRAKEN_K6_OWNER_GATE(slot, dev) [[maybe_unused]] const uint64_t k6_home = DevMemOwnerGateHome(slot, dev)
#define KRAKEN_K6_COMMIT_CHECK(slot, held, i, j) DevMemCommitCheck(slot, held, k6_home, i, j)
#define KRAKEN_K6_COMMIT_CHECK_CREATE(i) DevMemCommitCheckCreate(k6_home, i);
/* ln_try takes the device's lock and re-checks before it publishes
   the header page's bit, so a refused ln_try leaves no orphan record. */
/* The zero fill comes first, outside the lock (LendZeroAcquire: REP STOSQ,
   then the acquire), so the hold does not grow with the buffer's size. */
#define KRAKEN_K6_LNTRY_EARLY(d, base, bytes)         \
  LendZeroAcquire((base), (bytes), &(d)->lock);       \
  Held hold(&(d)->lock);                              \
  DevMemCommitCheck(kSccRtLnTry, &(d)->lock, k6_home, (d) - gDevices, kK6NoDev);
#define KRAKEN_K6_LNTRY_PUBLISH LendPublish
#define KRAKEN_K6_LNTRY_HOLD(d)
/* c2c: an enforced devmap_o whose state CAS fails (another thread changed
   the word between its map and its CAS) takes its mapping back, so no live
   IOMMU mapping is left on a buffer it did not hand out (the c2a :742-750
   leak; reachable only once a lock-free path changes the word, O-pass). */
#define KRAKEN_K6_DEVMAPO_UNDO(d, q, r, slot) \
  UnmapRange((d)->domain, (q), (r)->base + (r)->bytes); \
  (slot)->live = false;
#define KRAKEN_K6_COMMIT_CHECK_MAP(i) \
  if (k6_home != kK6NoDev) DevMemCommitCheck(kSccRtDevmemMap, &gLock, k6_home, i, kK6NoDev);
#define KRAKEN_K6_MAPFOR_HEAD                                                                   \
  uint64_t DevMemMapFor(uint64_t dev, uint64_t base, bool writable) {                          \
    return DevMemMapForHome(dev, base, writable, kK6NoDev);                                    \
  }                                                                                             \
  uint64_t DevMemMapForHome(uint64_t dev, uint64_t base, bool writable, uint64_t k6_home)
#define KRAKEN_K6_MAPFOR(dev, base, writable) DevMemMapForHome(dev, base, writable, k6_home)
#define KRAKEN_K6_ADDED(i) DevMemK6Added(i)
#define KRAKEN_K6_TOKEN_GEN(token) ((token) >> kTokenGenShift)
#define KRAKEN_K6_TOKEN_Q(token) ((token) & kTokenQMask)
#define KRAKEN_K6_STALE(i, gen) DevMemStaleGen(i, gen)
/* The leaves (K6a): LEND_OWNER(full): the owner of the buffer whose state
   word is in rax (its index, bits 16-23) is the caller's HOME (TCB 448),
   else to the full entry, which decides (part 4); LEND_GEN(full): the
   lending device's generation is 0, else to the full entry (a token that
   passed LEND_CHECK has generation 0). Both use only rcx and r11. */
#if defined(KRAKEN_K6_NEG_NO_OWNER_CHECK) && KRAKEN_K6_NEG_NO_OWNER_CHECK
#define LEND_OWNER(full) ""
#else
#define LEND_OWNER(full)                                                                    \
  "  movq %rax, %rcx\n  andl $" KRAKEN_STR(KRAKEN_LEND_OWNER_KEEP) ", %ecx\n  shrl $16, %ecx\n" \
  "  leaq gDevOwner(%rip), %r11\n  movq (%r11,%rcx,8), %rcx\n  cmpq %fs:448, %rcx\n  jne " full "\n"
#endif
#if defined(KRAKEN_K6_NEG_NO_LEAF_GEN) && KRAKEN_K6_NEG_NO_LEAF_GEN
#define LEND_GEN(full) ""
#else
#define LEND_GEN(full)                                                                      \
  "  movq %rax, %rcx\n  andl $" KRAKEN_STR(KRAKEN_LEND_OWNER_KEEP) ", %ecx\n  shrl $16, %ecx\n" \
  "  leaq gDevGen(%rip), %r11\n  cmpw $0, (%r11,%rcx,2)\n  jne " full "\n"
#endif
uint16_t DevMemGen(uint64_t handle);
uint64_t DevMemOwner(uint64_t handle);  // its name word, the start package as the root's
bool DevMemIsTorn(uint64_t handle);
#if defined(KRAKEN_DEVMEM_SELFTEST) && KRAKEN_DEVMEM_SELFTEST
void DevMemSetGen(uint64_t handle, uint16_t gen);
void DevMemSetOwner(uint64_t handle, uint64_t name);
uint64_t DevMemLendState(uint64_t q);  // q's state bits (kLendStateMask)
/* The self-test's stand-in TCB (FS base) while it runs: the routines read
   HOME from it as from a slot TCB. */
extern uint64_t gDevMemK6TestTcb;
/* Called by DevMemReturn after each step (1 to 4) with the owner word then. */
extern void (*gDevMemReturnProbe)(int step, uint64_t owner);
#endif
#else
#define KRAKEN_K6_OWNER_GATE(slot, dev) ((void)0)
#define KRAKEN_K6_COMMIT_CHECK(slot, held, i, j)
#define KRAKEN_K6_COMMIT_CHECK_CREATE(i)
#define KRAKEN_K6_LNTRY_EARLY(d, base, bytes)
#define KRAKEN_K6_LNTRY_PUBLISH LendPublishZero
#define KRAKEN_K6_LNTRY_HOLD(d) Hold hold(&(d)->lock);
#define KRAKEN_K6_DEVMAPO_UNDO(d, q, r, slot)
#define KRAKEN_K6_COMMIT_CHECK_MAP(i)
#define KRAKEN_K6_MAPFOR_HEAD uint64_t DevMemMapFor(uint64_t dev, uint64_t base, bool writable)
#define KRAKEN_K6_MAPFOR(dev, base, writable) DevMemMapFor(dev, base, writable)
#define KRAKEN_K6_ADDED(i) ((void)0)
#define KRAKEN_K6_TOKEN_GEN(token) 0
#define KRAKEN_K6_TOKEN_Q(token) (token)
#define KRAKEN_K6_STALE(i, gen) false
#define LEND_OWNER(full) ""
#define LEND_GEN(full) ""
#endif  // KRAKEN_DOMAINS_K6

#if KRAKEN_DOMAINS_K6
/* ---- DOMAINS K6b ----
 * DevMemSetLine: handle's line slot (one per device), unbound by its
 * teardown and gated in rebind (line_x64.h). DevMemLineDevice: the device
 * whose line slot is `slot`, or 0. Kill wiring: domain_x64.h, "K6b".
 *
 * No context detach: a TORN device keeps its context entry and its
 * mappings until its return. The TORN -> Return window is blocked ONLY by
 * bus mastering off (read back at teardown, re-read by the return, which
 * refuses with it on). Invariant: mapped is a subset of not-yet-reclaimed;
 * the return unmaps before it reclaims. A future collector must therefore
 * never reclaim a TORN device's lent buffers before its Return. */
bool DevMemSetLine(uint64_t handle, uint64_t slot);
uint64_t DevMemLineDevice(uint64_t slot);
/* K6b c2: the owner (name word) of the device whose
   line slot is `slot`; 0 for a line with no device (the timer line, the
   self-tests' lines: root-bound in stage 1, so it names the root). */
uint64_t DevMemLineOwner(uint64_t slot);
/* K6b c2a-2 R-c: the kernel-internal grant (no ABI slot,
   no production caller yet; a later grant slot will call it). Refused (false)
   unless the device is OWNED by `from` (not TORN, with a function), `from`
   is ALIVE, `to` is an ALIVE strict descendant of `from` (any descendant,
   not only a child: grants go down), and no buffer the device made is Lent
   or HandedOut (no live buffer); checked under the give mutex and
   the device's lock, the owner published LAST with a CAS on the word read.
   PRECONDITION (until a later exclusion): no other thread whose HOME is `from`
   runs a leaf entry (slot 20 lend, slot 23 devmap_o, slots 22/48 take_back)
   on the device's buffers during the call. The leaves take no lock, so the
   device's lock does not exclude them: a leaf that read the owner before
   the publish may store Lent or HandedOut after the scan, and a take_back
   leaf, which checks no owner (DOMAINS I-TB: only a thread whose HOME is
   the owner holds the token), may store Free over the scan's view (I-TB
   C2); the exclusion must cover all four. The full entries are covered (the
   commit re-check, DevMemCommitCheck). Buffers of other devices mapped for
   this one, and creations mapped for it, are not scanned (a later stage). */
bool DevMemGrant(uint64_t handle, uint64_t from, uint64_t to);
/* K6b c2a-2 R-d: a buffer is mapped (devmap_o) or lent for a
   device only if the device that made it has the same owner. */
bool DevMemMakerSameOwner(uint64_t dev, uint64_t q);
/* K6b c2: production registration, beside DevMemAddDevice (stub_x64.cc):
   the device's PCI function and MSI-X table (for a kill's teardown) and its
   line slot (for rebind's slot-17 gate, and the line owner). */
#define KRAKEN_K6_REGISTER(obj, id, msix, line)                                         \
  (void)DevMemSetFunction(reinterpret_cast<uint64_t>(obj), (id), (msix));                 \
  if ((line) != nullptr) (void)DevMemSetLine(reinterpret_cast<uint64_t>(obj), reinterpret_cast<uint64_t>(line));
#if defined(KRAKEN_DEVMEM_SELFTEST) && KRAKEN_DEVMEM_SELFTEST
struct DomRecord;
/* Called at the start of each kill's return (before its lock) with the
   killed domain: the self-test's overlapping kill. */
extern void (*gDevMemKillProbe)(DomRecord* d);
/* K6b c2: called by park-if-doomed just before the park. */
extern void (*gDevMemParkProbe)();
/* Called by the owner gate after its compares, before the routine
   commits (the self-test's owner change between the two). */
extern void (*gDevMemGateProbe)(uint64_t dev);
/* K6b c2: the first device with a PCI function, not TORN (the SMP tests'). */
uint64_t DevMemK6TestDevice();
/* Device failure (K6_END=quarantine): marks the device as seen not answering,
   as the teardown's all-ones read does. */
void DevMemK6TestMarkGone(uint64_t handle);
#endif
#define KRAKEN_K6_MAKER_GATE_DEVMAPO(dev, q)                                             \
  if (!DevMemMakerSameOwner((dev), (q))) {                                                \
    Say("devmap_o", "R-d: the buffer's maker device has another owner");                  \
    return 0;                                                                             \
  }
#define KRAKEN_K6_MAKER_GATE_LEND(dev, q) \
  if (!DevMemMakerSameOwner((dev), (q))) LendFault(kSccRtLend, "R-d: the buffer's maker device has another owner");
#else
#define KRAKEN_K6_REGISTER(obj, id, msix, line)
#define KRAKEN_K6_MAKER_GATE_DEVMAPO(dev, q)
#define KRAKEN_K6_MAKER_GATE_LEND(dev, q)
#endif

// Hold (devmem_x64.cc) counts itself for CpuCall's and CpuRound's lock
// check (the counted lock routines, smp_ord_x64.asm).
#include "thread_x64.h"

/* K-MSI: whether the device whose line slot is `slot` (DevMemSetLine) is
   TORN, read sequentially consistent, for rebind's re-read after its swap
   (line_x64.h, LineAfterSwap); false for a line with no device. Takes no
   lock. With KMSI_SELFTEST, the probe teardown calls between its step 2a
   and its TORN store (the self-test's re-arm in that window). */
#if KRAKEN_DOMAINS_K6
bool DevMemLineTornNow(uint64_t slot);
#if defined(KRAKEN_KMSI_SELFTEST) && KRAKEN_KMSI_SELFTEST
extern void (*gDevMemTeardownProbe)(uint64_t dev);
extern void (*gDevMemGateProbe)(uint64_t dev);  // the owner gate's, after its compares
#endif
#endif
/* KMSI_SELFTEST=1 (build.sh; kmsi_selftest_x64.cc): run once the devices
   have their start owners (stub_x64.cc), in place of the unit. */
#if defined(KRAKEN_KMSI_SELFTEST) && KRAKEN_KMSI_SELFTEST
void KmsiSelfTest();
#define KRAKEN_KMSI_SELFTEST_RUN() KmsiSelfTest();
#else
#define KRAKEN_KMSI_SELFTEST_RUN()
#endif

/* The pass routines (build.sh DOMAINS_OPASS=1, slots 39-48 of runtime_x64.h)
   move a lendable buffer from its owner's driver to a consumer domain and
   back. They widen the state word's state field by bit 3, for two states:
     kLendPassed  the owner passed the buffer to a consumer; not yet taken
     kLendHeld    the consumer took it (accept)
   While a buffer is Passed or Held, bits 32-63 of its state word hold the
   holder's 32-bit slab slot instead of the cycle. kLendReturned (bit 24, an
   enforced buffer only) marks a buffer a holder handed back (or its owner
   unpassed) whose own the owner may reclaim once: every path that wants a
   Free buffer tests the state field together with it, so a returned buffer
   is not Free until the reclaim clears the bit (SetStateClear, the only
   writer that clears a non-state bit). The word at q - 56 (kLendPassKBelow)
   is the pass's record: bits 0-39 the frame length in cells (below
   kLendMaxCells), bits 40-55 the maker device's generation at the pass, 0
   while the buffer is not passed. The leaves (devmem_x64.cc) compare the
   low word exactly, so a Passed, Held or returned buffer always goes to the
   full entry, which refuses it. Knob off, the field stays bits 0-1 and the
   macros below are the old expressions, so no object changes. */
#ifndef KRAKEN_DOMAINS_OPASS
#define KRAKEN_DOMAINS_OPASS 0
#endif
#if KRAKEN_DOMAINS_OPASS
#if !KRAKEN_DOMAINS_K6
#error "DOMAINS_OPASS needs KRAKEN_DOMAINS_K6 (build.sh DOMAINS_K6=1)"
#endif
// A device's generation word, read by one 16-bit MOVZX (pass_x64.asm); its
// premise, a word aligned on a 16-bit boundary, pinned here.
extern "C" KRAKEN_SCC_ABI uint64_t DevGenLoad(const uint16_t* p);
static_assert(alignof(decltype(gDevGen)) == 2, "gDevGen's words are 16-bit aligned");
#define KRAKEN_DEV_GEN_LOAD(i) DevGenLoad(&gDevGen[i])
constexpr uint64_t kLendPassBit = 8;
constexpr uint64_t kLendStateField = kLendStateMask | kLendPassBit;
constexpr uint64_t kLendPassed = kLendPassBit | 0, kLendHeld = kLendPassBit | 1;
constexpr uint64_t kLendReturned = uint64_t{1} << 24;
constexpr uint64_t kLendPassKBelow = 56;
constexpr uint64_t kLendPassGenShift = 40;
constexpr uint64_t kLendPassKMask = (uint64_t{1} << kLendPassGenShift) - 1;
constexpr uint64_t kLendPassGenMask = uint64_t{0xFFFF} << kLendPassGenShift;
// The widened word's fields, pairwise disjoint, and none in bits 32-63 (the
// cycle, or the holder's slot): state 0-1 and 3, vouched 2, tag 8-15, owner
// 16-23, returned 24.
static_assert((kLendStateField & kLendVouched) == 0 && (kLendStateField & kLendTag) == 0 &&
                  (kLendStateField & kLendDeviceMask) == 0 && (kLendStateField & kLendReturned) == 0 &&
                  (kLendVouched & kLendReturned) == 0 && (kLendTag & kLendReturned) == 0 &&
                  (kLendDeviceMask & kLendReturned) == 0 &&
                  ((kLendStateField | kLendVouched | kLendTag | kLendDeviceMask | kLendReturned) & kLendCycleMask) == 0,
              "the widened state word's fields overlap");
static_assert(kLendPassed != kLendReserved && kLendPassed != kLendFree && kLendPassed != kLendLent &&
                  kLendPassed != kLendHandedOut && kLendHeld != kLendReserved && kLendHeld != kLendFree &&
                  kLendHeld != kLendLent && kLendHeld != kLendHandedOut && kLendPassed != kLendHeld &&
                  (kLendPassed & ~kLendStateField) == 0 && (kLendHeld & ~kLendStateField) == 0,
              "the pass states are new codes of the widened field");
// Under the old two-bit mask Passed and Held read as Reserved and Free,
// never Lent or HandedOut, so the routines that still test that mask
// (unmap, take_back, the return's reclaim) refuse or skip them. Held reads
// as Free there: a test for Free must use the widened field.
static_assert((kLendPassed & kLendStateMask) != kLendLent && (kLendPassed & kLendStateMask) != kLendHandedOut &&
                  (kLendHeld & kLendStateMask) != kLendLent && (kLendHeld & kLendStateMask) != kLendHandedOut,
              "the pass states never alias lent or handed out");
static_assert((kLendPassKMask & kLendPassGenMask) == 0 && kLendPassGenMask >> 56 == 0,
              "the pass record's length and generation");
// The state field (SetState keeps every other bit of the low word).
#define KRAKEN_LEND_STATE_FIELD kLendStateField
// The bits a Free test reads: a returned buffer is not Free.
#define KRAKEN_LEND_FREE_FIELD (kLendStateField | kLendReturned)
// lend's refusal before any mapping: lent, passed, held or returned.
#define KRAKEN_LEND_NOT_LENDABLE(was)                                                   \
  (((was) & kLendStateField) == kLendLent || ((was) & kLendPassBit) != 0 ||             \
   ((was) & kLendReturned) != 0)
#define KRAKEN_LEND_NOT_LENDABLE_WHY "the buffer is lent, passed, held or handed back already"
// devmap_o's refusal, on the state read with KRAKEN_LEND_FREE_FIELD: only a
// Free or handed-out buffer may be handed out.
#define KRAKEN_LEND_DEVMAPO_REFUSED(state) ((state) != kLendFree && (state) != kLendHandedOut)
// Teardown's lent_to := 0 skips a Passed or Held buffer (its holder's word
// stays as it is); the teardown's unmap still runs on every buffer.
#define KRAKEN_LEND_TEARDOWN_ZERO(q) && (StateWord(q) & kLendPassBit) == 0
// The grant's live buffers: a passed or held buffer is live too.
#define KRAKEN_LEND_LIVE_PASS(st) || (st) == kLendPassed || (st) == kLendHeld
// The end report's pass counts (DevMemReportAtEnd): a line of their own.
#define KRAKEN_LEND_REPORT_VARS , passed = 0, held = 0, returned = 0
#define KRAKEN_LEND_REPORT_CASES(was)                         \
  case kLendPassed: ++passed; break;                          \
  case kLendHeld: ++held; break;                              \
  case kLendFree: ++free; returned += ((was) & kLendReturned) != 0; break;
#define KRAKEN_LEND_REPORT_FREE_CASE
#define KRAKEN_LEND_REPORT_PASS_LINE DevMemReportPass(passed, held, returned);
void DevMemReportPass(uint64_t passed, uint64_t held, uint64_t returned);
struct DomRecord;
/* A kill's sweep (DevMemKillReturn, after the subtree's threads stopped and
   its records are DEAD, before any device return): every Passed or Held
   buffer whose holder is in d's subtree goes to its maker's reservations,
   zeroed (Reserved, relinked, the credit returned), and every declaration
   for a holder in the subtree lapses. One walk of every buffer; no wait. */
void DevMemPassSweep(const DomRecord* d);
/* Whether a Passed or Held buffer, or a declaration, names the record with
   this index (DomRecordIndex): such a record's slot may not be freed. */
bool DevMemPassNames(uint64_t index);
#if defined(KRAKEN_DEVMEM_SELFTEST) && KRAKEN_DEVMEM_SELFTEST
/* The self-test's interleavings: 9 in pass_n right before its publishing
   swap, 1 after that swap and its ALIVE re-test, 6 between its credit's
   take and its state read, 2 in the take and 3 in the return between the
   entry's read and its swap, 4 in kdecl before the lock, 5 | tries << 8 in
   the sweep before its swap, 7 | tries << 8 after a loss, 8 in a lapse
   between its exchange and its orphan add (under the device's lock). */
extern void (*gDevMemPassProbe)(uint64_t where);
/* The credits holder_name holds of dev under the current generation's
   entry, or ~0 if there is none; with holder_name 0, the sum of every
   entry's held count, lapsed entries included. */
uint64_t DevMemPassDeclHeld(uint64_t dev, uint64_t holder_name);
/* q's lent_to (~0 unless q is a buffer's cells), and whether q has a live
   mapping for dev. */
uint64_t DevMemLentTo(uint64_t q);
bool DevMemLendMappedFor(uint64_t q, uint64_t dev);
/* dev's orphan count (the credits of live passes whose entry lapsed), read
   without the device's lock, or ~0; and whether dev's lock is held. */
uint64_t DevMemPassOrphan(uint64_t dev);
bool DevMemDeviceLocked(uint64_t dev);
#endif
/* The lend-mode split of ln_new and take_back (devmem_x64.cc): slots 19 and
   22 serve enforced devices and buffers, 47 and 48 vouched ones; each refuses
   the other mode with a fault frame before any change (ln_new before it
   takes the reservation, take_back before it changes the record). One body
   each, named by these heads; the slot entry of 22 is its full entry only
   (a vouched buffer must not take its leaf), 48 has the leaf. */
#define KRAKEN_LNNEW_HEAD static uint64_t LnNewImpl(uint64_t lslot, uint64_t dev, uint64_t k, bool want_v)
#define KRAKEN_LNNEW_SLOT lslot
#define KRAKEN_LNNEW_MODE(d)                                                                   \
  if (((d)->mode == LendMode::kVouched) != want_v)                                             \
    why = want_v ? "ln_new_v: the device's lend mode is enforced (ln_new is slot 19)"          \
                 : "ln_new: the device's lend mode is vouched (ln_new_v is slot 47)";          \
  else
#define KRAKEN_TAKEBACK_HEAD static uint64_t TakeBackImpl(uint64_t lslot, uint64_t token, uint64_t k, bool want_v)
#define KRAKEN_TAKEBACK_SLOT lslot
#define KRAKEN_TAKEBACK_MODE(was)                                                              \
  else if ((((was) & kLendVouched) != 0) != want_v) {                                          \
    why = want_v ? "take_back_v: an enforced buffer (take_back is slot 22)"                    \
                 : "take_back: a vouched buffer (take_back_v is slot 48)";                     \
  }
extern "C" KRAKEN_SCC_ABI uint64_t SccKabiFull22(uint64_t, uint64_t);
extern "C" KRAKEN_SCC_ABI uint64_t SccKabiLeaf48(uint64_t, uint64_t);
extern "C" KRAKEN_SCC_ABI uint64_t SccKabiFull48(uint64_t, uint64_t);
#define KRAKEN_KABI_SLOT22 SccKabiFull22
/* Leaf 48 (take_back_v): leaf 22's code under slot 48's guard, going on to
   slot 48's full entry. Appended to the leaves' assembler text. */
#if defined(KRAKEN_LEAF_RACE_TEST) && KRAKEN_LEAF_RACE_TEST
/* LEAF_RACE_TEST=1 (build.sh; a test build, DOMAINS I-TB C3, the (f) entry
   gate; leafrace_selftest_x64.cc): between LEND_GEN and LEND_STORE, leaf 48
   stores gLeafAt := 1 and then spins while gLeafHold is nonzero, at most
   kLeafRaceSpins pauses (then gLeafTimedOut := 1 and it goes on), so that a
   test can hold a thread between the leaf's one load of the state word and
   its plain store. rcx only (free after LEND_GEN); interrupts as they were
   (no cli). */
extern "C" uint64_t gLeafAt, gLeafHold, gLeafTimedOut;
#define KRAKEN_LEAF_RACE_HOOK                                                                  \
  "  movq $1, gLeafAt(%rip)\n  movl $0x40000000, %ecx\n"                                       \
  "7:\n  cmpq $0, gLeafHold(%rip)\n  je 8f\n  pause\n  decl %ecx\n  jnz 7b\n"                  \
  "  movq $1, gLeafTimedOut(%rip)\n8:\n"
#else
#define KRAKEN_LEAF_RACE_HOOK ""
#endif
#define KRAKEN_LEAF48                                                                          \
  ".globl SccKabiLeaf48\nSccKabiLeaf48:\n" KRAKEN_KABI_GUARD(48)                               \
  LEND_CHECK("di", "SccKabiFull48") LEND_SWAP("di", "0xB506", "SccKabiFull48")                 \
  "  cmpq -32(%rdi), %rsi\n  jne SccKabiFull48\n" LEND_GEN("SccKabiFull48") KRAKEN_LEAF_RACE_HOOK \
  LEND_STORE("di", "0xB505")                                                                   \
  "  movq %rdi, %rax\n  ret\n"
/* The self-tests' choice of slot (or entry) by lend mode: the enforced
   one for an enforced device, the vouched one for a vouched device; with
   the knob off, always the enforced one (one slot serves both). */
#define KRAKEN_OPASS_ONLY(...) __VA_ARGS__
#define KRAKEN_OPASS_OR(off, on) (on)
#define KRAKEN_BY_LEND_MODE(dev, enforced, vouched) \
  (DevMemLendMode(dev) == LendMode::kVouched ? (vouched) : (enforced))
#if defined(KRAKEN_DEVMEM_SELFTEST) && KRAKEN_DEVMEM_SELFTEST
/* q's whole state word (~0 unless q is a buffer's cells), and a store of
   one: the self-test's way to put a buffer in a pass state before the pass
   routines exist. A pass state stored this way takes no credit, so
   the kill's sweep and DevMemPassNames may skip it:
   a test that stores one must not rely on either seeing it, and must
   restore the word (or end the unit) before anything else reads it. */
uint64_t DevMemLendWord(uint64_t q);
void DevMemSetLendWord(uint64_t q, uint64_t word);
#endif
#else
#define KRAKEN_LEND_STATE_FIELD kLendStateMask
#define KRAKEN_LEND_FREE_FIELD kLendStateMask
#define KRAKEN_LEND_NOT_LENDABLE(was) (((was) & kLendStateMask) == kLendLent)
#define KRAKEN_LEND_NOT_LENDABLE_WHY "the buffer is lent already"
#define KRAKEN_LEND_DEVMAPO_REFUSED(state) ((state) == kLendReserved || (state) == kLendLent)
#define KRAKEN_LEND_TEARDOWN_ZERO(q)
#define KRAKEN_LEND_LIVE_PASS(st)
#define KRAKEN_LEND_REPORT_VARS
#define KRAKEN_LEND_REPORT_CASES(was)
#define KRAKEN_LEND_REPORT_FREE_CASE case kLendFree: ++free; break;
#define KRAKEN_LEND_REPORT_PASS_LINE
#define KRAKEN_LNNEW_HEAD KRAKEN_SCC_ABI uint64_t SccRtLnNew(uint64_t dev, uint64_t k)
#define KRAKEN_LNNEW_SLOT kSccRtLnNew
#define KRAKEN_LNNEW_MODE(d)
#define KRAKEN_TAKEBACK_HEAD KRAKEN_SCC_ABI uint64_t SccRtTakeBack(uint64_t token, uint64_t k)
#define KRAKEN_TAKEBACK_SLOT kSccRtTakeBack
#define KRAKEN_TAKEBACK_MODE(was)
#define KRAKEN_KABI_SLOT22 SccKabiLeaf22
#define KRAKEN_LEAF48
#define KRAKEN_OPASS_ONLY(...)
#define KRAKEN_OPASS_OR(off, on) (off)
#define KRAKEN_BY_LEND_MODE(dev, enforced, vouched) (enforced)
// A device's generation word: one 16-bit MOVZX load and one 16-bit MOV
// store (dom_ord_x64.asm, in every DOMAINS image).
extern "C" KRAKEN_SCC_ABI uint64_t DomLoad16(const uint16_t* p);
extern "C" KRAKEN_SCC_ABI void DomStore16(uint16_t* p, uint16_t v);
#define KRAKEN_DEV_GEN_LOAD(i) DomLoad16(&gDevGen[i])  // dom_ord_x64.asm
#endif  // KRAKEN_DOMAINS_OPASS

/* PASS_SWEEP_RACE (build.sh): the pass sweep's race test
   (devmem_selftest_x64.cc). Its AP part runs on each AP's way up
   (CpuEntryPoint); the first AP stays for the test. */
#if defined(KRAKEN_PASS_SWEEP_RACE) && KRAKEN_PASS_SWEEP_RACE
/* How many times q is on dev's reservation list (~0 if dev is not a
   device). */
uint64_t DevMemReservedCount(uint64_t dev, uint64_t q);
void DevMemSweepRaceAp();
#define KRAKEN_PASS_SWEEP_RACE_AP() DevMemSweepRaceAp()
#else
#define KRAKEN_PASS_SWEEP_RACE_AP() ((void)0)
#endif

#endif  // KRAKEN_EFI_DEVMEM_X64_H_
