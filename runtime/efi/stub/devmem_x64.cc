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
struct Record {
  uint64_t base, bytes;
  uint64_t created_for;  // the device handle create was given
  Mapping map[kDevMemMapsPerAlloc];
};

// Every device may map an allocation at once: the "mapped for 4 devices"
// refusal in map is a guard that a larger kDevMemDevices would reach.
static_assert(kDevMemDevices <= kDevMemMapsPerAlloc);

struct Device {
  uint64_t handle;
  DmarDomain* domain;
};

uint64_t gPoolLo = 0, gPoolHi = 0;  // the pool, [lo, hi)
uint64_t gPoolNext = 0;             // its first page not handed out
Record gRecords[kDevMemRecords];
uint64_t gRecordCount = 0;
uint64_t gRecordLimit = kDevMemRecords;  // lowered only by the self-test
Device gDevices[kDevMemDevices];
uint64_t gDeviceCount = 0;
uint64_t gRefusedUnmaps = 0;

// One lock over the pool, the records and the IOMMU changes map and unmap
// make (the invalidation registers are the unit's, shared by all callers).
// Threads on any CPU may call the routines; interrupt handlers never do.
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

// The creation that starts exactly at base, or null.
Record* FindRecord(uint64_t base) {
  for (uint64_t i = 0; i < gRecordCount; ++i) {
    if (gRecords[i].base == base) return &gRecords[i];
  }
  return nullptr;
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

void DevMemAddDevice(uint64_t handle, DmarDomain* domain) {
  if (gDeviceCount == kDevMemDevices) PANIC("DevMemAddDevice: too many devices");
  if (handle == 0 || *reinterpret_cast<const uint64_t*>(handle) != kDeviceObjectMagic) {
    PANIC("DevMemAddDevice: not a device object");
  }
  gDevices[gDeviceCount++] = {handle, domain};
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
  uint64_t a = align < kPage ? kPage : align;
  uint64_t base = (gPoolNext + a - 1) & ~(a - 1);
  if (base > gPoolHi || size > gPoolHi - base) {
    Say("create", "the pool is exhausted");
    return 0;
  }
  if (gRecordCount == gRecordLimit) {
    Say("create", "the record table is full");
    return 0;
  }
  // Charged last, when nothing else can refuse, so a refused creation
  // charges nothing (R6.8): the allocation's bytes as 16-byte cells.
  if (!HeapCharge(size / 16)) {
    Say("create", "the heap budget would be crossed");
    return 0;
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
  Mapping* live = nullptr;
  if (r != nullptr) {
    for (Mapping& m : r->map) {
      if (m.live && m.dev == dev) live = &m;
    }
  }
  if (live == nullptr) {
    ++gRefusedUnmaps;
    Say("unmap", d == nullptr ? "not a device handle; nothing changed"
                              : "no live mapping of that word for the device; nothing changed");
    return;
  }
  DmarUnmap(d->domain, r->base, r->base + r->bytes);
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
