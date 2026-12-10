/*
 * Kraken EFI stub, x86-64: device memory and its mapping (devmem_x64.h).
 */
#include "devmem_x64.h"

#include "debug.h"
#include "dmar_x64.h"
#include "runtime_x64.h"  // HeapCharge
#include "stub.h"  // memset
#include "x64.h"
#include "x64_mmu.h"  // AllocatePages, IdentityMappedWriteBack

namespace {

constexpr uint64_t kPage = 4096;
// Bus words must lie below 2^39: the board's MGAW (DmarPrepareRange checks
// the unit's own).
constexpr uint64_t kBusWordLimit = uint64_t{1} << 39;
// Interrupt requests: never DMA-remapped, so no bus word may lie here.
constexpr uint64_t kInterruptLo = 0xFEE00000, kInterruptHi = 0xFEF00000;

struct Mapping {
  uint64_t dev;  // the device handle
  bool live;
  bool writable;  // the direction it was mapped with (DevMemMapFor); recorded,
                  // not read yet
};

// One creation (slot 14): [base, base + bytes), whole pages. Never removed.
struct Record {
  uint64_t base, bytes;
  uint64_t created_for;  // the device handle create was given
  Mapping map[kDevMemMapsPerAlloc];
};

// A lendable buffer (scc_rt_ln_try / scc_rt_ln_new): [base, base + bytes),
// its cells a page into it, at q = base + 4096 (page-aligned), so that the
// words below them, scc's array header and the buffer's own words
// (devmem_x64.h), lie on a page the device is never given; only the cells'
// pages [q, base + bytes) are ever mapped. This part of its record is at
// base, the start of that header page.
struct LendRecord {
  uint64_t base, bytes;
  uint64_t lent_to;        // the device it is lent to (lend), 0 while it is the unit's
  uint64_t reserved_next;  // the owner's next reservation ln_new has not handed out
  Mapping map[kDevMemMapsPerAlloc];  // enforced: its live mappings
};
static_assert(sizeof(LendRecord) <= 4096 - kLendNextBelow);

// Every device may map an allocation at once: the "mapped for 4 devices"
// refusal in map is a guard that a larger kDevMemDevices would reach.
static_assert(kDevMemDevices <= kDevMemMapsPerAlloc);
// The state word has 3 bits for the owner's index.
static_assert(kDevMemDevices <= 8);

struct Device {
  uint64_t handle;
  DmarDomain* domain;
  LendMode mode;  // set at DevMemAddDevice only; no routine a unit calls changes it
  uint32_t lock;  // over the records of the lendable buffers made for it
  uint64_t buffers;   // the last buffer made for it (its cells), the list
                      // going on through each buffer's q - 48 word, or 0
  uint64_t reserved;  // its last reservation ln_new has not handed out, the
                      // list going on through LendRecord::reserved_next, or 0
};

uint64_t gPoolLo = 0, gPoolHi = 0;  // the pool, [lo, hi)
uint64_t gPoolNext = 0;             // its first page not handed out
Record gRecords[kDevMemRecords];
uint64_t gRecordCount = 0;
// Creations taken from the pool and being zeroed outside gLock, not yet in
// gRecords: they hold a place in the table (PoolTake's room check).
uint64_t gRecordPending = 0;
uint64_t gRecordLimit = kDevMemRecords;  // lowered only by the self-test
Device gDevices[kDevMemDevices];
uint64_t gDeviceCount = 0;
uint64_t gRefusedUnmaps = 0;  // atomic: counted under different locks
bool gSealed = false;  // DevMemSeal: the device table is fixed

// What devmem_unmap, take_back and the collector must leave alone, in
// both modes: a lent buffer (state lent) and a buffer with a live mapping
// or handed out read-only are roots for the collector, never reclaimed
// while lent. Reclaim by reachability (not built): the collector's sweep
// walks each device's list of buffers (Device::buffers) and may reclaim a
// buffer only if its state is free, the collector did not mark it, and
// its state word's cycle is older than the cycle being swept (a take-back
// after marking ended writes the current one). A reclaimed vouched buffer
// stays mapped for its device and goes on that device's own free list,
// from which ln_try takes first (zeroing the cells again); it is unmapped
// only if it leaves that device. An enforced buffer the sweep may reclaim
// has no mapping. Reclaiming credits the buffer's charge back to the heap
// budget, and an ln_try the pool or the budget refuses will start a cycle
// and return 0 at once, without waiting for it. A lent buffer whose token
// is unreachable cannot be reclaimed until its device is quiesced.

// The locks. gLock is over the pool, the creations' records, the device
// table and the header-page bitmap; each device's lock (Device::lock) is
// over the records of its lendable buffers; gDmarLock is over the IOMMU
// changes (the invalidation registers are the unit's, shared by every
// domain). Order: a device's lock, then gLock, then gDmarLock. Threads on
// any CPU may call the routines; interrupt handlers never do. A vouched
// lend, take_back, devmap_o and the end of a devmap_o take no lock at all
// (the leaf entries); their slow paths take the owner's lock, which no
// IOMMU wait of another device ever holds.
uint32_t gLock = 0;
uint32_t gDmarLock = 0;
struct Hold {
  explicit Hold(uint32_t* l) : l_(l) {
    while (__atomic_exchange_n(l_, 1, __ATOMIC_ACQUIRE) != 0) cpu_relax();
  }
  ~Hold() { __atomic_store_n(l_, 0, __ATOMIC_RELEASE); }
  uint32_t* l_;
};
struct Locked : Hold {
  Locked() : Hold(&gLock) {}
};

bool MapRange(DmarDomain* d, uint64_t lo, uint64_t hi, bool writable) {
  Hold dmar(&gDmarLock);
  return DmarMapIdentity(d, lo, hi, writable);
}

void UnmapRange(DmarDomain* d, uint64_t lo, uint64_t hi) {
  Hold dmar(&gDmarLock);
  DmarUnmap(d, lo, hi);
}

void Say(const char* what, const char* why) {
  DisplayString("devmem: ");
  DisplayString(what);
  DisplayString(" refused: ");
  DisplayString(why);
  DisplayString("\n");
}

// The device whose handle is h, after checking its object's magic, or null.
// h is compared with the handles DevMemAddDevice accepted before anything is
// read through it.
Device* FindDevice(uint64_t h) {
  for (uint64_t i = 0; i < gDeviceCount; ++i) {
    if (gDevices[i].handle == h) {
      return *reinterpret_cast<const uint64_t*>(h) == kDeviceObjectMagic ? &gDevices[i] : nullptr;
    }
  }
  return nullptr;
}

// The translation domain of the accepted handle h (a live mapping's), or
// null.
DmarDomain* DomainOf(uint64_t h) {
  for (uint64_t i = 0; i < gDeviceCount; ++i) {
    if (gDevices[i].handle == h) return gDevices[i].domain;
  }
  return nullptr;
}

// The lend mode of the accepted handle h, enforced if h is none.
LendMode ModeOf(uint64_t h) {
  for (uint64_t i = 0; i < gDeviceCount; ++i) {
    if (gDevices[i].handle == h) return gDevices[i].mode;
  }
  return LendMode::kEnforced;
}

// The creation that starts exactly at base, or null.
Record* FindRecord(uint64_t base) {
  for (uint64_t i = 0; i < gRecordCount; ++i) {
    if (gRecords[i].base == base) return &gRecords[i];
  }
  return nullptr;
}

// The live mapping for the device dev among map[0 .. kDevMemMapsPerAlloc),
// or null.
Mapping* LiveMapping(Mapping* map, uint64_t dev) {
  for (uint64_t i = 0; i < kDevMemMapsPerAlloc; ++i) {
    if (map[i].live && map[i].dev == dev) return &map[i];
  }
  return nullptr;
}

// Takes [base, base + size) from the pool at alignment a (a power of two of
// at least a page) and charges it to the heap budget as 16-byte cells; with
// `record`, only if the creations' table has room, and then holds a place
// in it (gRecordPending) until PublishRecord. Returns base, or 0 (saying
// why as `what`'s refusal) with nothing taken or charged. Under gLock. The
// range is not zeroed here: the caller zeroes it with ZeroTaken after
// releasing gLock and before anything else can see it (K-6: the lock is
// not held for O(size) work).
uint64_t PoolTake(const char* what, uint64_t size, uint64_t a, bool record) {
  uint64_t base = (gPoolNext + a - 1) & ~(a - 1);
  if (base > gPoolHi || size > gPoolHi - base) {
    Say(what, "the pool is exhausted");
    return 0;
  }
  if (record && gRecordCount + gRecordPending == gRecordLimit) {
    Say(what, "the record table is full");
    return 0;
  }
  // Charged last, when nothing else can refuse, so a refused creation
  // charges nothing (R6.8): the allocation's bytes as 16-byte cells.
  if (!HeapCharge(size / 16)) {
    Say(what, "the heap budget would be crossed");
    return 0;
  }
  if (record) ++gRecordPending;
  gPoolNext = base + size;
  return base;
}

// Zeroes a range PoolTake handed out, without gLock: the range is the
// caller's alone until it publishes it. The pool was zeroed when it was
// reserved and nothing reuses it; zero again so that the guarantee does not
// rest on that.
void ZeroTaken(uint64_t base, uint64_t size) {
  memset(reinterpret_cast<void*>(base), 0, size);
}

// Enters a zeroed creation that PoolTake took with `record` into the table,
// in the place it held. Under gLock.
void PublishRecord(uint64_t base, uint64_t size, uint64_t dev) {
  --gRecordPending;
  Record& r = gRecords[gRecordCount++];
  r = {};
  r.base = base;
  r.bytes = size;
  r.created_for = dev;
}

}  // namespace

// For the leaf entries (below) and the lend routines: the pool's start and
// size, and a bitmap over its pages, bit i set once page i is the header
// page of a lendable buffer (set by ln_try, never cleared, never written by
// a unit).
extern "C" {
uint64_t gLendCycle = 0;
uint64_t gLendPoolLo = 0, gLendPoolBytes = 0;
uint64_t* gLendHeads = nullptr;
}

void DevMemReservePool(uint64_t bytes) {
  bytes = (bytes + kPage - 1) & ~(kPage - 1);
  uint64_t lo = AllocatePages(bytes / kPage), hi = lo + bytes;
  const char* why = nullptr;
  if (hi > kBusWordLimit) {
    why = "it lies above 2^39";
  } else if (lo < kInterruptHi && kInterruptLo < hi) {
    why = "it overlaps the interrupt range";
  } else if (DmarReservedOverlaps(lo, hi)) {
    why = "it overlaps a reserved memory region (RMRR)";
  } else if (!IdentityMappedWriteBack(lo, hi)) {
    why = "a page of it is not identity-mapped, writable and write-back";
  }
  if (why != nullptr) {
    Say("pool", why);
    return;
  }
  // One bit per page, in whole pages.
  uint64_t map_bytes = ((bytes / kPage + 63) / 64 * 8 + kPage - 1) & ~(kPage - 1);
  gLendHeads = reinterpret_cast<uint64_t*>(AllocatePages(map_bytes / kPage));
  memset(gLendHeads, 0, map_bytes);
  gPoolLo = gPoolNext = lo;
  gPoolHi = hi;
  gLendPoolLo = lo;
  gLendPoolBytes = bytes;
  DisplayString("devmem: pool ");
  DisplayUint64(lo);
  DisplayString(" - ");
  DisplayUint64(hi);
  DisplayString(", identity-mapped write-back\n");
}

void DevMemPoolRange(uint64_t* lo, uint64_t* hi) {
  *lo = gPoolLo;
  *hi = gPoolHi;
}

bool DevMemAddDevice(uint64_t handle, DmarDomain* domain, LendMode mode) {
  Locked lock;
  if (gSealed) {
    Say("add device", "the device table is sealed (the unit runs)");
    return false;
  }
  if (gDeviceCount == kDevMemDevices) PANIC("DevMemAddDevice: too many devices");
  if (handle == 0 || *reinterpret_cast<const uint64_t*>(handle) != kDeviceObjectMagic) {
    PANIC("DevMemAddDevice: not a device object");
  }
  Device& d = gDevices[gDeviceCount++];
  d = {};
  d.handle = handle;
  d.domain = domain;
  d.mode = mode;
  DisplayString("devmem: device ");
  DisplayUint64(handle);
  DisplayString(mode == LendMode::kVouched ? ": lend mode vouched\n" : ": lend mode enforced\n");
  return true;
}

void DevMemSeal() {
  Locked lock;
  gSealed = true;
}

LendMode DevMemLendMode(uint64_t h) {
  Locked lock;
  return ModeOf(h);
}

DmarDomain* DevMemDeviceDomain(uint64_t h) {
  Locked lock;
  return DomainOf(h);
}

// Takes a creation of `bytes` at `align` for dev from the pool (PoolTake,
// holding a place in the table), or 0 with a refusal said. Under gLock.
uint64_t TakeCreation(uint64_t dev, uint64_t bytes, uint64_t align, uint64_t* size) {
  if (FindDevice(dev) == nullptr) {
    Say("create", "not a device handle");
    return 0;
  }
  if (bytes == 0 || align == 0 || (align & (align - 1)) != 0 || align > kDevMemMaxAlign) {
    Say("create", "size 0, or an alignment that is not a power of two up to 2 MiB");
    return 0;
  }
  // Compared before the size is rounded up, so the rounding cannot wrap.
  if (bytes > gPoolHi - gPoolLo) {
    Say("create", "larger than the pool");
    return 0;
  }
  *size = (bytes + kPage - 1) & ~(kPage - 1);
  return PoolTake("create", *size, align < kPage ? kPage : align, true);
}

// Take under gLock, zero without it, then publish the record under gLock:
// until then no other routine can find the creation (FindRecord), and the
// unit gets its base only on return.
KRAKEN_SCC_ABI uint64_t SccRtDevmemCreate(uint64_t dev, uint64_t bytes, uint64_t align) {
  uint64_t size = 0, base;
  {
    Locked lock;
    base = TakeCreation(dev, bytes, align, &size);
  }
  if (base == 0) return 0;
  ZeroTaken(base, size);
  Locked lock;
  PublishRecord(base, size, dev);
  return base;
}

uint64_t DevMemMapFor(uint64_t dev, uint64_t base, bool writable) {
  Locked lock;
  const Device* d = FindDevice(dev);
  if (d == nullptr) {
    Say("map", "not a device handle");
    return 0;
  }
  Record* r = FindRecord(base);
  if (r == nullptr) {
    Say("map", "not the start of a device-memory allocation");
    return 0;
  }
  Mapping* free_slot = nullptr;
  for (Mapping& m : r->map) {
    if (m.live && m.dev == dev) {
      Say("map", "mapped for this device already");
      return 0;
    }
    if (!m.live && free_slot == nullptr) free_slot = &m;
  }
  if (free_slot == nullptr) {
    Say("map", "mapped for 4 devices already");
    return 0;
  }
  // Two handles with one domain share its leaf entries: a second map would
  // rewrite the first's (and its permissions), and either unmap would end
  // both. A handle with no domain is refused below.
  for (const Mapping& m : r->map) {
    if (m.live && d->domain != nullptr && DomainOf(m.dev) == d->domain) {
      Say("map", "mapped in this device's translation domain through another handle");
      return 0;
    }
  }
  if (d->domain == nullptr || !MapRange(d->domain, r->base, r->base + r->bytes, writable)) {
    Say("map", "the device has no translation domain for device memory");
    return 0;
  }
  *free_slot = {dev, true, writable};
  return r->base;
}

KRAKEN_SCC_ABI uint64_t SccRtDevmemMap(uint64_t dev, uint64_t base) {
  return DevMemMapFor(dev, base, true);
}

namespace {
bool UnmapLendable(Device* d, uint64_t q);
}  // namespace

KRAKEN_SCC_ABI void SccRtDevmemUnmap(uint64_t dev, uint64_t bus) {
  Device* d = FindDevice(dev);
  if (d != nullptr) {
    // A lendable buffer's read-only use (devmap_o) ends here too, but not a
    // lend: that ends with take_back.
    if (UnmapLendable(d, bus)) return;
    Locked lock;
    Record* r = FindRecord(bus);
    Mapping* live = r == nullptr ? nullptr : LiveMapping(r->map, dev);
    if (live != nullptr) {
      UnmapRange(d->domain, r->base, r->base + r->bytes);
      live->live = false;
      return;
    }
  }
  __atomic_fetch_add(&gRefusedUnmaps, 1, __ATOMIC_RELAXED);
  Say("unmap", d == nullptr ? "not a device handle; nothing changed"
                            : "no live mapping of that word for the device; nothing changed");
}

void DevMemSetRecordLimit(uint64_t n) {
  Locked lock;
  if (n < gRecordCount + gRecordPending || n > kDevMemRecords) PANIC("DevMemSetRecordLimit: out of range");
  gRecordLimit = n;
}

uint64_t DevMemRecordCount() {
  Locked lock;
  return gRecordCount;
}

uint64_t DevMemRefusedUnmaps() { return __atomic_load_n(&gRefusedUnmaps, __ATOMIC_RELAXED); }

/* ----------------------------------------------------------------------
 * Lendable buffers, slots 18-23 (devmem_x64.h)
 * -------------------------------------------------------------------- */

namespace {

// The largest buffer, in cells: the pool's size bounds it anyway; this
// keeps 8 * k from wrapping.
constexpr uint64_t kLendMaxCells = uint64_t{1} << 40;

// The pool taken by a buffer of k cells: a page for the header word, then
// the cells' pages.
uint64_t LendBytes(uint64_t k) { return kPage + ((8 * k + kPage - 1) & ~(kPage - 1)); }

// A broken contract of a lend routine (slot n): a fault frame, the unit
// ends.
[[noreturn]] void LendFault(uint64_t slot, const char* why) {
  UnitFault(slot, UnitReturnAddress(), why);
}

uint64_t* Below(uint64_t q, uint64_t bytes) { return reinterpret_cast<uint64_t*>(q - bytes); }
LendRecord* RecordAt(uint64_t q) { return reinterpret_cast<LendRecord*>(q - kPage); }
uint64_t StateWord(uint64_t q) {
  return __atomic_load_n(Below(q, kLendStateBelow), __ATOMIC_RELAXED);
}

// The record of the buffer whose cells start exactly at q (one ln_try
// made, whatever its state), or null. Reads nothing at q unless its header
// page is in the bitmap.
LendRecord* FindLendable(uint64_t q) {
  if (q % kPage != 0 || q <= gLendPoolLo || q - gLendPoolLo >= gLendPoolBytes) return nullptr;
  uint64_t i = (q - gLendPoolLo) / kPage - 1;
  return (__atomic_load_n(&gLendHeads[i / 64], __ATOMIC_ACQUIRE) >> (i % 64) & 1) != 0
             ? RecordAt(q)
             : nullptr;
}

// The device q's buffer was made for (its owner), by the index ln_try
// wrote into the state word (the table never loses a device, and no store
// of the unit's reaches the index: the leaves keep it).
Device* OwnerOf(uint64_t q) {
  return &gDevices[(StateWord(q) & kLendDeviceMask) >> kLendDeviceShift];
}

// Changes q's state from what the word `was` says to `state`, writing the
// current cycle: with a compare-and-swap, under the owner's lock. The
// leaf entries store with no lock, but only for the thread that holds the
// buffer, so the swap fails only if two threads used one buffer at once.
bool SetState(uint64_t q, uint64_t was, uint64_t state) {
  uint64_t now = (was & 0xFFFFFFFF & ~kLendStateMask) | state |
                 __atomic_load_n(&gLendCycle, __ATOMIC_RELAXED);
  return __atomic_compare_exchange_n(Below(q, kLendStateBelow), &was, now, false,
                                     __ATOMIC_ACQ_REL, __ATOMIC_RELAXED);
}
constexpr const char* kTwoThreads = "the buffer's state changed during the call (used by two "
                                    "threads at once)";

// Slot 16 for a lendable buffer (SccRtDevmemUnmap): ends the read-only use
// devmap_o gave d (vouched: bookkeeping only; enforced: unmaps it). False,
// changing nothing, if q is not the cells of a buffer handed out to d.
bool UnmapLendable(Device* d, uint64_t q) {
  LendRecord* r = FindLendable(q);
  if (r == nullptr) return false;
  Device* o = OwnerOf(q);
  Hold hold(&o->lock);
  uint64_t was = StateWord(q);
  if ((was & kLendStateMask) != kLendHandedOut) return false;
  if ((was & kLendVouched) != 0) return o == d && SetState(q, was, kLendFree);
  Mapping* live = LiveMapping(r->map, d->handle);
  if (live == nullptr) return false;
  UnmapRange(d->domain, q, r->base + r->bytes);
  live->live = false;
  bool more = false;
  for (const Mapping& m : r->map) more = more || m.live;
  return more || SetState(q, was, kLendFree);
}

}  // namespace

// lfence; rdtsc: the read is not done before the instructions ahead of it
// (SDM Vol. 2B RDTSC).
static inline uint64_t FencedTsc() {
  uint32_t lo, hi;
  __asm__ volatile("lfence\n\trdtsc" : "=a"(lo), "=d"(hi)::"memory");
  return (uint64_t{hi} << 32) | lo;
}

// take_back's runs that returned, and their time in TSC cycles (the
// longest and the sum), for DevMemReportAtEnd.
static uint64_t gTakeBacks = 0, gTakeBackCyclesMax = 0, gTakeBackCyclesSum = 0;

void DevMemReportAtEnd() {
  const uint64_t takes = __atomic_load_n(&gTakeBacks, __ATOMIC_RELAXED);
  if (takes != 0) {
    DisplayString("devmem: take-backs ");
    DisplayUint64(takes);
    DisplayString(", max ");
    DisplayUint64(__atomic_load_n(&gTakeBackCyclesMax, __ATOMIC_RELAXED));
    DisplayString(" cycles, total ");
    DisplayUint64(__atomic_load_n(&gTakeBackCyclesSum, __ATOMIC_RELAXED));
    DisplayString(" cycles\n");
  }
  if (gLendHeads == nullptr) return;
  uint64_t pages = gLendPoolBytes / kPage, made = 0, lent = 0, vouched = 0, out = 0, free = 0;
  for (uint64_t i = 0; i < pages; ++i) {
    if ((__atomic_load_n(&gLendHeads[i / 64], __ATOMIC_ACQUIRE) >> (i % 64) & 1) == 0) continue;
    uint64_t was = StateWord(gLendPoolLo + (i + 1) * kPage);
    ++made;
    switch (was & kLendStateMask) {
      case kLendLent:
        ++lent;
        if ((was & kLendVouched) != 0) ++vouched;
        break;
      case kLendHandedOut: ++out; break;
      case kLendFree: ++free; break;
      default: break;  // reserved: ln_new has not handed it out
    }
  }
  if (made == 0) return;
  DisplayString("devmem: lendable buffers at the unit's end: ");
  DisplayUint64(made);
  DisplayString(", lent ");
  DisplayUint64(lent);
  DisplayString(" (vouched ");
  DisplayUint64(vouched);
  DisplayString("), handed out ");
  DisplayUint64(out);
  DisplayString(", free ");
  DisplayUint64(free);
  DisplayString("\n");
}

KRAKEN_SCC_ABI uint64_t SccRtLnTry(uint64_t dev, uint64_t k) {
  Device* d = FindDevice(dev);
  if (d == nullptr || d->domain == nullptr) {
    Say("ln_try", "not a device handle with a translation domain");
    return 0;
  }
  if (k == 0 || k > kLendMaxCells || LendBytes(k) > gPoolHi - gPoolLo) {
    Say("ln_try", "0 cells, or more than the pool holds");
    return 0;
  }
  // The reservation is the buffer itself, made and charged now, so that
  // ln_new cannot fail.
  uint64_t base;
  {
    Locked lock;
    base = PoolTake("ln_try", LendBytes(k), kPage, false);
  }
  if (base == 0) return 0;
  // Without gLock: the buffer is unknown to everyone else until its header
  // page's bit is set below.
  ZeroTaken(base, LendBytes(k));
  uint64_t q = base + kPage;
  LendRecord* r = RecordAt(q);
  r->base = base;
  r->bytes = LendBytes(k);
  *Below(q, kLendOwnerBelow) = dev;
  *Below(q, kLendCellsBelow) = k;
  *Below(q, kLendStateBelow) = kLendTag | kLendReserved |
                               static_cast<uint64_t>(d - gDevices) << kLendDeviceShift |
                               (d->mode == LendMode::kVouched ? kLendVouched : 0) |
                               __atomic_load_n(&gLendCycle, __ATOMIC_RELAXED);
  // Its header page is a record from here on (FindLendable).
  uint64_t i = (q - gLendPoolLo) / kPage - 1;
  __atomic_fetch_or(&gLendHeads[i / 64], uint64_t{1} << (i % 64), __ATOMIC_RELEASE);
  Hold hold(&d->lock);
  *Below(q, kLendNextBelow) = d->buffers;
  d->buffers = q;
  r->reserved_next = d->reserved;
  d->reserved = q;
  return 1;
}

KRAKEN_SCC_ABI uint64_t SccRtLnNew(uint64_t dev, uint64_t k) {
  Device* d = FindDevice(dev);
  const char* why = "no reservation by ln_try for this device and cell count";
  uint64_t q = 0;
  if (d != nullptr) {
    Hold hold(&d->lock);
    for (uint64_t* link = &d->reserved; *link != 0; link = &RecordAt(*link)->reserved_next) {
      if (*Below(*link, kLendCellsBelow) != k) continue;
      q = *link;
      LendRecord* r = RecordAt(q);
      *link = r->reserved_next;
      r->reserved_next = 0;
      uint64_t was = StateWord(q);
      why = nullptr;
      if (d->mode == LendMode::kVouched) {
        // Mapped writable once, for good: device-writable from here on, lent
        // or not (the device's contract keeps it to what it is lent).
        if (!MapRange(d->domain, q, r->base + r->bytes, true)) {
          why = "the buffer is outside the device's prepared range";
          break;
        }
        r->map[0] = {dev, true, true};
      }
      if (!SetState(q, was, kLendFree)) why = kTwoThreads;
      break;
    }
  }
  if (why != nullptr) LendFault(kSccRtLnNew, why);
  return q;
}

KRAKEN_SCC_ABI uint64_t SccRtLendTry(uint64_t dev, uint64_t k) {
  Locked lock;
  const Device* d = FindDevice(dev);
  // A lend maps a buffer the tables are prepared for (the pool's range):
  // with a domain it cannot fail.
  if (d == nullptr || d->domain == nullptr || k == 0 || k > kLendMaxCells) {
    Say("lend_try", "not a device handle with a translation domain, or 0 cells");
    return 0;
  }
  return 1;
}

KRAKEN_SCC_ABI uint64_t SccRtLend(uint64_t dev, uint64_t q) {
  Device* d = FindDevice(dev);
  if (d == nullptr || d->domain == nullptr) {
    LendFault(kSccRtLend, "not a device handle with a translation domain");
  }
  LendRecord* r = FindLendable(q);
  if (r == nullptr || (StateWord(q) & kLendStateMask) == kLendReserved) {
    LendFault(kSccRtLend, "not the cells of a buffer ln_new made");
  }
  Device* o = OwnerOf(q);
  const char* why = nullptr;
  {
    Hold hold(&o->lock);
    uint64_t was = StateWord(q);
    if ((was & kLendStateMask) == kLendLent) {
      why = "the buffer is lent already";
    } else if ((was & kLendVouched) != 0) {
      // A vouched buffer (its maker's mode decides) is mapped since ln_new,
      // for its maker alone: state only.
      if (o != d) {
        why = "vouched: not the device the buffer was made for";
      } else {
        r->lent_to = dev;
        if (!SetState(q, was, kLendLent)) why = kTwoThreads;
      }
    } else {
      // A read-only mapping (devmap_o) for this device becomes the lend's
      // writable one; one for another device would outlive the lend.
      Mapping* m = LiveMapping(r->map, dev);
      for (const Mapping& other : r->map) {
        if (other.live && other.dev != dev) why = "mapped read-only for another device";
      }
      if (m == nullptr) {
        for (Mapping& f : r->map) {
          if (!f.live && m == nullptr) m = &f;
        }
      }
      if (why == nullptr && !MapRange(d->domain, q, r->base + r->bytes, true)) {
        why = "the buffer is outside the device's prepared range";
      }
      if (why == nullptr) {
        *m = {dev, true, true};
        r->lent_to = dev;
        if (!SetState(q, was, kLendLent)) why = kTwoThreads;
      }
    }
  }
  if (why != nullptr) LendFault(kSccRtLend, why);
  return q;
}

KRAKEN_SCC_ABI uint64_t SccRtTakeBack(uint64_t token, uint64_t k) {
  const uint64_t t0 = FencedTsc();
  LendRecord* r = FindLendable(token);
  if (r == nullptr) LendFault(kSccRtTakeBack, "not a lent buffer's token");
  Device* o = OwnerOf(token);
  const char* why = nullptr;
  {
    Hold hold(&o->lock);
    uint64_t was = StateWord(token);
    if ((was & kLendStateMask) != kLendLent) {
      why = "not a lent buffer's token";
    } else if (*Below(token, kLendCellsBelow) != k) {
      why = "not the buffer's cell count";
    } else if ((was & kLendVouched) != 0) {
      // The mapping stays: state only, nothing charged.
      r->lent_to = 0;
      if (!SetState(token, was, kLendFree)) why = kTwoThreads;
    } else {
      Mapping* m = LiveMapping(r->map, r->lent_to);
      UnmapRange(DomainOf(r->lent_to), token, r->base + r->bytes);
      m->live = false;
      r->lent_to = 0;
      if (!SetState(token, was, kLendFree)) why = kTwoThreads;
    }
  }
  if (why != nullptr) LendFault(kSccRtTakeBack, why);
  const uint64_t t = FencedTsc() - t0;
  __atomic_fetch_add(&gTakeBacks, 1, __ATOMIC_RELAXED);
  __atomic_fetch_add(&gTakeBackCyclesSum, t, __ATOMIC_RELAXED);
  uint64_t m = __atomic_load_n(&gTakeBackCyclesMax, __ATOMIC_RELAXED);
  while (t > m && !__atomic_compare_exchange_n(&gTakeBackCyclesMax, &m, t, true,
                                               __ATOMIC_RELAXED, __ATOMIC_RELAXED)) {
  }
  // The same cells, with what the device wrote: nothing charged (the
  // buffer was charged once, at ln_try).
  return token;
}

KRAKEN_SCC_ABI uint64_t SccRtDevmapO(uint64_t dev, uint64_t q) {
  Device* d = FindDevice(dev);
  LendRecord* r = d == nullptr ? nullptr : FindLendable(q);
  const char* why = nullptr;
  if (d == nullptr || d->domain == nullptr || r == nullptr) {
    why = "not a device handle, or not the cells of a buffer of the unit's";
  } else {
    Device* o = OwnerOf(q);
    Hold hold(&o->lock);
    uint64_t was = StateWord(q);
    uint64_t state = was & kLendStateMask;
    if (state == kLendReserved || state == kLendLent) {
      why = "not a device handle, or not the cells of a buffer of the unit's";
    } else if ((was & kLendVouched) != 0) {
      // The existing (writable) mapping's bus word, for its maker: state only.
      if (o != d || state == kLendHandedOut) {
        why = "vouched: another device than the buffer's, or handed out already";
      } else if (!SetState(q, was, kLendHandedOut)) {
        why = kTwoThreads;
      }
    } else {
      Mapping* free_slot = nullptr;
      for (Mapping& m : r->map) {
        if (m.live && (m.dev == dev || DomainOf(m.dev) == d->domain)) {
          why = "mapped for this device (or its domain) already";
        }
        if (!m.live && free_slot == nullptr) free_slot = &m;
      }
      if (why == nullptr &&
          (free_slot == nullptr || !MapRange(d->domain, q, r->base + r->bytes, false))) {
        why = "no mapping left, or outside the device's prepared range";
      }
      if (why == nullptr) {
        *free_slot = {dev, true, false};
        if (!SetState(q, was, kLendHandedOut)) why = kTwoThreads;
      }
    }
  }
  if (why != nullptr) {
    Say("devmap_o", why);
    return 0;
  }
  return q;
}

/* The leaf entries of slots 16, 20, 22 and 23 (the routine table's words
   for them, runtime_x64.cc): for a vouched buffer in the state the call
   expects, the whole call, with nothing stored but the buffer's state word
   (a plain store: only the thread that holds the buffer changes it), no
   access to %fs, no stack switch and nothing on any stack but the
   caller's return address; for anything else (an enforced buffer, a
   refusal, a broken contract, memory that is not a buffer's cells) a tail
   jump, with the argument registers as they were, to the slot's full
   entry, which calls the routine above. Handlers may not lend or take back
   yet, so the leaves keep the handler check of the full entries
   (KRAKEN_KABI_GUARD). They use only rax, rcx and r11.
   LEND_CHECK(r, full): the word in register r is page-aligned, lies in the
   pool past its first page, and its header page is one ln_try made
   (gLendHeads). LEND_SWAP(r, from, to): r's state word, its owner's index
   aside, is `from`; the caller compares its own words, then LEND_STORE
   writes `to` with the owner's index kept and the current cycle. */
static_assert((kLendTag | kLendVouched | kLendFree) == 0xB505 &&
              (kLendTag | kLendVouched | kLendLent) == 0xB506 &&
              (kLendTag | kLendVouched | kLendHandedOut) == 0xB507 &&
              kLendDeviceMask == 56 && kLendStateBelow == 16 && kLendOwnerBelow == 24 &&
              kLendCellsBelow == 32,
              "the leaf entries' constants");
#define LEND_CHECK(r, full)                                                \
  "  testl $4095, %e" r "\n  jnz " full "\n"                               \
  "  movq %r" r ", %rax\n  subq gLendPoolLo(%rip), %rax\n  jbe " full "\n" \
  "  cmpq gLendPoolBytes(%rip), %rax\n  jae " full "\n"                    \
  "  shrq $12, %rax\n  decq %rax\n  movq %rax, %rcx\n  shrq $6, %rax\n"    \
  "  movq gLendHeads(%rip), %r11\n  movq (%r11,%rax,8), %rax\n"            \
  "  btq %rcx, %rax\n  jnc " full "\n"
#define LEND_SWAP(r, from, full)                                           \
  "  movq -16(%r" r "), %rax\n  movl %eax, %ecx\n  andl $-57, %ecx\n"      \
  "  cmpl $" from ", %ecx\n  jne " full "\n"
#define LEND_STORE(r, to)                                                  \
  "  andl $56, %eax\n  orl $" to ", %eax\n  orq gLendCycle(%rip), %rax\n"  \
  "  movq %rax, -16(%r" r ")\n"
__asm__(".text\n"
        // lend(dev = rdi, q = rsi): free and made for dev -> lent; q.
        ".globl SccKabiLeaf20\nSccKabiLeaf20:\n" KRAKEN_KABI_GUARD(20)
        LEND_CHECK("si", "SccKabiFull20") LEND_SWAP("si", "0xB505", "SccKabiFull20")
        "  cmpq -24(%rsi), %rdi\n  jne SccKabiFull20\n" LEND_STORE("si", "0xB506")
        "  movq %rsi, %rax\n  ret\n"
        // take_back(token = rdi, k = rsi): lent, k cells -> free; token.
        ".globl SccKabiLeaf22\nSccKabiLeaf22:\n" KRAKEN_KABI_GUARD(22)
        LEND_CHECK("di", "SccKabiFull22") LEND_SWAP("di", "0xB506", "SccKabiFull22")
        "  cmpq -32(%rdi), %rsi\n  jne SccKabiFull22\n" LEND_STORE("di", "0xB505")
        "  movq %rdi, %rax\n  ret\n"
        // devmap_o(dev = rdi, q = rsi): free and made for dev -> handed out; q.
        ".globl SccKabiLeaf23\nSccKabiLeaf23:\n" KRAKEN_KABI_GUARD(23)
        LEND_CHECK("si", "SccKabiFull23") LEND_SWAP("si", "0xB505", "SccKabiFull23")
        "  cmpq -24(%rsi), %rdi\n  jne SccKabiFull23\n" LEND_STORE("si", "0xB507")
        "  movq %rsi, %rax\n  ret\n"
        // devmem_unmap(dev = rdi, bus = rsi): handed out, made for dev -> free.
        ".globl SccKabiLeaf16\nSccKabiLeaf16:\n" KRAKEN_KABI_GUARD(16)
        LEND_CHECK("si", "SccKabiFull16") LEND_SWAP("si", "0xB507", "SccKabiFull16")
        "  cmpq -24(%rsi), %rdi\n  jne SccKabiFull16\n" LEND_STORE("si", "0xB505")
        "  ret\n");
#undef LEND_CHECK
#undef LEND_SWAP
#undef LEND_STORE
