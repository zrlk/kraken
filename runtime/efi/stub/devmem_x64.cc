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

// One creation: [base, base + bytes), whole pages. Never removed.
// A lendable buffer (scc_rt_ln_try / scc_rt_ln_new) is a record too: its
// cells start a page into it, at `cells` (page-aligned), so that the word
// below them, scc's array header, lies on a page the device is never given;
// only the cells' pages [cells, base + bytes) are ever mapped.
struct Record {
  uint64_t base, bytes;
  uint64_t created_for;  // the device handle create was given
  Mapping map[kDevMemMapsPerAlloc];
  bool lendable;     // made by ln_try; then the fields below
  bool reserved;     // ln_try reserved it; ln_new has not handed it out yet
  uint64_t cells;    // the cells' address (ln_new's result, the token, the bus word)
  uint64_t k;        // its cells (8 bytes each)
  uint64_t lent_to;  // the device it is lent to (lend), 0 while it is the unit's
  bool peeked;       // vouched: devmap_o handed out its bus word (slot 16 ends it)
};

// Every device may map an allocation at once: the "mapped for 4 devices"
// refusal in map is a guard that a larger kDevMemDevices would reach.
static_assert(kDevMemDevices <= kDevMemMapsPerAlloc);

struct Device {
  uint64_t handle;
  DmarDomain* domain;
  LendMode mode;  // set at DevMemAddDevice only; no routine a unit calls changes it
};

uint64_t gPoolLo = 0, gPoolHi = 0;  // the pool, [lo, hi)
uint64_t gPoolNext = 0;             // its first page not handed out
Record gRecords[kDevMemRecords];
uint64_t gRecordCount = 0;
uint64_t gRecordLimit = kDevMemRecords;  // lowered only by the self-test
Device gDevices[kDevMemDevices];
uint64_t gDeviceCount = 0;
uint64_t gRefusedUnmaps = 0;
bool gSealed = false;  // DevMemSeal: the device table is fixed

// What devmem_unmap, take_back and the collector must leave alone, in
// both modes: a lent buffer (lent_to != 0) and a buffer with a live
// mapping are roots for the collector, never reclaimed while lent.
// Reclaim by reachability (not built): DevMemReclaimLendable(cells), called
// from the collector's sweep of device-pool memory when a lendable
// buffer's cells are unreachable and it is not lent, before its pages go
// back on any free list (the pool is a bump allocator today): in vouched
// mode it must first DmarUnmap the cells for the device they were made for
// (leaf entries cleared, IOTLB invalidated with draining, waited for), in
// enforced mode only a live devmap_o mapping; then the record is freed. A
// lent buffer whose token is unreachable cannot be reclaimed until its
// device is quiesced.

// One lock over the pool, the records and the IOMMU changes map and unmap
// make (the invalidation registers are the unit's, shared by all callers).
// Threads on any CPU may call the routines; interrupt handlers never do.
// Note for the threads work: a vouched lend, take_back or devmap_o does no
// IOMMU work, but takes this lock, so on another CPU it can wait as long as
// an enforced map or unmap holds it through its IOTLB invalidation wait.
// With one unit thread nothing waits. A vouched path that needs a bound
// then wants per-record state taken with cas, or a lock per domain.
uint32_t gLock = 0;
struct Locked {
  Locked() {
    while (__atomic_exchange_n(&gLock, 1, __ATOMIC_ACQUIRE) != 0) cpu_relax();
  }
  ~Locked() { __atomic_store_n(&gLock, 0, __ATOMIC_RELEASE); }
};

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
const Device* FindDevice(uint64_t h) {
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

// The creation (not a lendable buffer) that starts exactly at base, or null.
Record* FindRecord(uint64_t base) {
  for (uint64_t i = 0; i < gRecordCount; ++i) {
    if (gRecords[i].base == base && !gRecords[i].lendable) return &gRecords[i];
  }
  return nullptr;
}

// The lendable buffer ln_new handed out whose cells start exactly at q, or
// null.
Record* FindLendable(uint64_t q) {
  for (uint64_t i = 0; i < gRecordCount; ++i) {
    Record& r = gRecords[i];
    if (r.lendable && !r.reserved && r.cells == q) return &r;
  }
  return nullptr;
}

// r's live mapping for the device dev, or null.
Mapping* LiveMapping(Record* r, uint64_t dev) {
  for (Mapping& m : r->map) {
    if (m.live && m.dev == dev) return &m;
  }
  return nullptr;
}

// Takes [base, base + size) from the pool at alignment a (a power of two of
// at least a page) for a new record, and charges it to the heap budget as
// 16-byte cells. Returns the record, zeroed and recorded, or null (saying
// why as `what`'s refusal) with nothing taken or charged.
Record* NewRecord(const char* what, uint64_t size, uint64_t a, uint64_t dev) {
  uint64_t base = (gPoolNext + a - 1) & ~(a - 1);
  if (base > gPoolHi || size > gPoolHi - base) {
    Say(what, "the pool is exhausted");
    return nullptr;
  }
  if (gRecordCount == gRecordLimit) {
    Say(what, "the record table is full");
    return nullptr;
  }
  // Charged last, when nothing else can refuse, so a refused creation
  // charges nothing (R6.8): the allocation's bytes as 16-byte cells.
  if (!HeapCharge(size / 16)) {
    Say(what, "the heap budget would be crossed");
    return nullptr;
  }
  // The pool was zeroed when it was reserved and nothing reuses it; zero
  // again so that the guarantee does not rest on that.
  memset(reinterpret_cast<void*>(base), 0, size);
  gPoolNext = base + size;
  Record& r = gRecords[gRecordCount++];
  r = {};
  r.base = base;
  r.bytes = size;
  r.created_for = dev;
  return &r;
}

}  // namespace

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
  gPoolLo = gPoolNext = lo;
  gPoolHi = hi;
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
  gDevices[gDeviceCount++] = {handle, domain, mode};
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

KRAKEN_SCC_ABI uint64_t SccRtDevmemCreate(uint64_t dev, uint64_t bytes, uint64_t align) {
  Locked lock;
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
  uint64_t size = (bytes + kPage - 1) & ~(kPage - 1);
  Record* r = NewRecord("create", size, align < kPage ? kPage : align, dev);
  return r != nullptr ? r->base : 0;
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
  if (d->domain == nullptr || !DmarMapIdentity(d->domain, r->base, r->base + r->bytes, writable)) {
    Say("map", "the device has no translation domain for device memory");
    return 0;
  }
  *free_slot = {dev, true, writable};
  return r->base;
}

KRAKEN_SCC_ABI uint64_t SccRtDevmemMap(uint64_t dev, uint64_t base) {
  return DevMemMapFor(dev, base, true);
}

KRAKEN_SCC_ABI void SccRtDevmemUnmap(uint64_t dev, uint64_t bus) {
  Locked lock;
  const Device* d = FindDevice(dev);
  Record* r = d == nullptr ? nullptr : FindRecord(bus);
  // A lendable buffer's read-only mapping (devmap_o) ends here too, but not
  // a lend: that ends with take_back.
  Record* lendable = d == nullptr || r != nullptr ? nullptr : FindLendable(bus);
  if (lendable != nullptr && lendable->lent_to == 0 &&
      ModeOf(lendable->created_for) == LendMode::kVouched) {
    // Vouched: the buffer stays mapped; this ends devmap_o's read-only use.
    if (lendable->peeked && lendable->created_for == dev) {
      lendable->peeked = false;
      return;
    }
    lendable = nullptr;
  }
  if (lendable != nullptr && lendable->lent_to == 0) r = lendable;
  Mapping* live = r == nullptr ? nullptr : LiveMapping(r, dev);
  if (live == nullptr) {
    ++gRefusedUnmaps;
    Say("unmap", d == nullptr ? "not a device handle; nothing changed"
                              : "no live mapping of that word for the device; nothing changed");
    return;
  }
  uint64_t lo = r->lendable ? r->cells : r->base;
  DmarUnmap(d->domain, lo, r->base + r->bytes);
  live->live = false;
}

void DevMemSetRecordLimit(uint64_t n) {
  Locked lock;
  if (n < gRecordCount || n > kDevMemRecords) PANIC("DevMemSetRecordLimit: out of range");
  gRecordLimit = n;
}

uint64_t DevMemRecordCount() {
  Locked lock;
  return gRecordCount;
}

uint64_t DevMemRefusedUnmaps() {
  Locked lock;
  return gRefusedUnmaps;
}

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

}  // namespace

KRAKEN_SCC_ABI uint64_t SccRtLnTry(uint64_t dev, uint64_t k) {
  Locked lock;
  const Device* d = FindDevice(dev);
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
  Record* r = NewRecord("ln_try", LendBytes(k), kPage, dev);
  if (r == nullptr) return 0;
  r->lendable = true;
  r->reserved = true;
  r->cells = r->base + kPage;
  r->k = k;
  return 1;
}

KRAKEN_SCC_ABI uint64_t SccRtLnNew(uint64_t dev, uint64_t k) {
  Locked lock;
  for (uint64_t i = 0; i < gRecordCount; ++i) {
    Record& r = gRecords[i];
    if (r.lendable && r.reserved && r.created_for == dev && r.k == k) {
      const Device* d = FindDevice(dev);
      if (d != nullptr && d->mode == LendMode::kVouched) {
        // Mapped writable once, for good: device-writable from here on, lent
        // or not (the device's contract keeps it to what it is lent).
        if (!DmarMapIdentity(d->domain, r.cells, r.base + r.bytes, true)) {
          LendFault(kSccRtLnNew, "the buffer is outside the device's prepared range");
        }
        r.map[0] = {dev, true, true};
      }
      r.reserved = false;
      return r.cells;
    }
  }
  LendFault(kSccRtLnNew, "no reservation by ln_try for this device and cell count");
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
  Locked lock;
  const Device* d = FindDevice(dev);
  if (d == nullptr || d->domain == nullptr) {
    LendFault(kSccRtLend, "not a device handle with a translation domain");
  }
  Record* r = FindLendable(q);
  if (r == nullptr) LendFault(kSccRtLend, "not the cells of a buffer ln_new made");
  if (r->lent_to != 0) LendFault(kSccRtLend, "the buffer is lent already");
  // A vouched buffer (its maker's mode decides) is mapped since ln_new, for
  // its maker alone: state only.
  if (ModeOf(r->created_for) == LendMode::kVouched) {
    if (r->created_for != dev) LendFault(kSccRtLend, "vouched: not the device the buffer was made for");
    r->peeked = false;
    r->lent_to = dev;
    return r->cells;
  }
  // A read-only mapping (devmap_o) for this device becomes the lend's
  // writable one; one for another device would outlive the lend.
  Mapping* m = LiveMapping(r, dev);
  for (const Mapping& o : r->map) {
    if (o.live && o.dev != dev) LendFault(kSccRtLend, "mapped read-only for another device");
  }
  if (m == nullptr) {
    for (Mapping& f : r->map) {
      if (!f.live && m == nullptr) m = &f;
    }
  }
  if (!DmarMapIdentity(d->domain, r->cells, r->base + r->bytes, true)) {
    LendFault(kSccRtLend, "the buffer is outside the device's prepared range");
  }
  *m = {dev, true, true};
  r->lent_to = dev;
  return r->cells;
}

KRAKEN_SCC_ABI uint64_t SccRtTakeBack(uint64_t token, uint64_t k) {
  Locked lock;
  Record* r = FindLendable(token);
  if (r == nullptr || r->lent_to == 0) LendFault(kSccRtTakeBack, "not a lent buffer's token");
  if (r->k != k) LendFault(kSccRtTakeBack, "not the buffer's cell count");
  if (ModeOf(r->lent_to) == LendMode::kVouched) {
    // The mapping stays: state only, nothing charged.
    r->lent_to = 0;
    return r->cells;
  }
  Mapping* m = LiveMapping(r, r->lent_to);
  DmarUnmap(DomainOf(r->lent_to), r->cells, r->base + r->bytes);
  m->live = false;
  r->lent_to = 0;
  // The same cells, with what the device wrote: nothing charged (the
  // buffer was charged once, at ln_try).
  return r->cells;
}

KRAKEN_SCC_ABI uint64_t SccRtDevmapO(uint64_t dev, uint64_t q) {
  Locked lock;
  const Device* d = FindDevice(dev);
  Record* r = FindLendable(q);
  if (d == nullptr || d->domain == nullptr || r == nullptr || r->lent_to != 0) {
    Say("devmap_o", "not a device handle, or not the cells of a buffer of the unit's");
    return 0;
  }
  if (ModeOf(r->created_for) == LendMode::kVouched) {
    // The existing (writable) mapping's bus word, for its maker: state only.
    if (r->created_for != dev || r->peeked) {
      Say("devmap_o", "vouched: another device than the buffer's, or handed out already");
      return 0;
    }
    r->peeked = true;
    return r->cells;
  }
  Mapping* free_slot = nullptr;
  for (Mapping& m : r->map) {
    if (m.live && (m.dev == dev || DomainOf(m.dev) == d->domain)) {
      Say("devmap_o", "mapped for this device (or its domain) already");
      return 0;
    }
    if (!m.live && free_slot == nullptr) free_slot = &m;
  }
  if (free_slot == nullptr || !DmarMapIdentity(d->domain, r->cells, r->base + r->bytes, false)) {
    Say("devmap_o", "no mapping left, or outside the device's prepared range");
    return 0;
  }
  *free_slot = {dev, true, false};
  return r->cells;
}
