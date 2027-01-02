/*
 * Kraken EFI stub, x86-64: device memory and its mapping (devmem_x64.h).
 */
#include "devmem_x64.h"

#include "debug.h"
#include "dmar_x64.h"
#include "irq_x64.h"  // IrqAllocate, for END_HOLD_TEST
#include "runtime_x64.h"
#include "stub.h"  // memset
#include "x64.h"
#include "x64_mmu.h"  // AllocatePages, IdentityMappedWriteBack
#include "ord_x64.h"  // SpinAcquire32, SpinRelease32: the locks' instructions; IrqSaveCli, IrqRestore; ZeroPages
#include "smp_ord_x64.h"  // the counted locks' instructions
#include "stat_x64.h"  // StatCpu, StatSum: the refused unmaps, per CPU
namespace { uint64_t D2PoolTake(uint64_t dev, const char* what, uint64_t size, uint64_t a, bool record);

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
struct alignas(64) RefusedStat { uint64_t n, spare[7]; }; RefusedStat gRefused[kMaxCpus];  // unmaps refused, per CPU (stat_x64.h; Xadd64 on the caller's CPU's block: counted under different locks)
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
// The lock's take and give are the NASM routines (ord_x64.asm: XCHG, MOV).
struct Hold {
  explicit Hold(uint32_t* l) : l_(l) { SpinAcquireCounted32(l_); }
  ~Hold() { SpinReleaseCounted32(l_); }
  uint32_t* l_;
};
// A lock already taken by a NASM routine (LendZeroAcquire), released at scope end.
struct Held {
  explicit Held(uint32_t* l) : l_(l) {}
  ~Held() { SpinReleaseCounted32(l_); }
  uint32_t* l_;
};
struct Locked : Hold {
  Locked() : Hold(&gLock) {}
};
// gDmarLock's word names its holder: 0 when free, else the holding CPU's
// dense index plus 1 (ThisCpuIndex, x64.h), written by the acquiring
// compare-exchange itself, so the lock is never held with the word 0. The
// unit's end reads it (DmarClearIrtesAtEnd): with interrupts masked there,
// a hold by the ending's own CPU (a thread an ending at interrupt time
// interrupted) can never be released while that CPU waits.
//
// The name relies on a holder never leaving its CPU between reading its
// index and releasing the lock. A unit thread takes the lock only inside a
// routine, where it is never preempted (thread_x64.cc, ThreadPreemptCheck).
// A kernel-code thread (SccTcb::kernel_code) may be preempted anywhere on
// its own stack, so it masks interrupts from before it reads its index
// until it has released the lock, and then puts IF back as it was, as the
// stack pool's lock does (stack_x64.cc). That also means such a holder is
// never preempted while it holds the lock: a
// unit thread on its CPU that waits here, inside a routine, would never
// let it run again, and an ending on its CPU would find the lock held by
// a thread that is not running. The counted depth also
// defers preemption (the counted lock, smp_ord_x64.asm). Code with no thread (an AP
// outside the scheduler, current null) runs with interrupts as they are.
// The cost: a kernel-code holder keeps interrupts masked on its CPU for
// the whole section, an IOMMU wait included (dmar_x64.cc Await, at most
// kAwaitSeconds).
struct DmarHold {
  bool masked = false;  // a kernel-code holder masked interrupts
  uint64_t rflags = 0;  // and its RFLAGS before
  DmarHold() {
    const SccTcb* t = reinterpret_cast<const SccTcb*>(readgsqword(offsetof(Cpu, current)));
    if (t != nullptr && t->kernel_code != 0) {
      rflags = IrqSaveCli();
      masked = true;
    }
    OwnerAcquireCounted32(&gDmarLock);  // the word := this CPU's index + 1
  }
  ~DmarHold() {
    SpinReleaseCounted32(&gDmarLock);
    if (masked) IrqRestore(rflags);
  }
};

bool MapRange(DmarDomain* d, uint64_t lo, uint64_t hi, bool writable) {
  DmarHold dmar;
  return DmarMapIdentity(d, lo, hi, writable);
}

void UnmapRange(DmarDomain* d, uint64_t lo, uint64_t hi) {
  DmarHold dmar;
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
// at least a page); the pool is device memory's budget, apart from the heap
// (HEAP_MB, runtime_x64.h). With `record`, only if the creations' table has
// room, and then holds a place in it (gRecordPending) until PublishRecord.
// Returns base, or 0 (saying why as `what`'s refusal) with nothing taken.
// Under gLock. The
// range is not zeroed here: the caller zeroes it with ZeroTaken after
// releasing gLock and before anything else can see it (the bound: the lock is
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
  // K4_NEG=pool_charge (dom_alloc_x64.h): the negative control charges the
  // running thread's domain, last, so a refused take charges nothing.
  if (!KRAKEN_DOM_POOL_CHARGE(size)) {
    Say(what, "the domain's budget would be crossed");
    return 0;
  }
  if (record) ++gRecordPending;
  gPoolNext = base + size;
  return base;
}

// Zeroes a range PoolTake handed out, without gLock: the range is the
// caller's alone until it publishes it. The pool was zeroed when it was
// reserved and nothing reuses it; zero again so that the guarantee does not
// rest on that. The range is whole pages (TakeCreation rounds the size up to
// kPage and aligns the base to at least kPage): ZeroPages (ord_x64.asm).
void ZeroTaken(uint64_t base, uint64_t size) {
  ZeroPages(reinterpret_cast<void*>(base), size / kPage);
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

#if defined(KRAKEN_END_HOLD_TEST) && KRAKEN_END_HOLD_TEST >= 3
// END_HOLD_TEST=3 and 4: CPU 1, outside the scheduler, holds the lock across
// the unit's end. gEndHoldGo: the unit's exit asks for the hold; Held and
// Released: the TSC when CPU 1 took the lock and just before it released it
// (0 until then). The hold lasts kEndHoldTicks, far longer than the exit
// takes to reach its stop. "After its release" is TSC order across the two
// CPUs: it assumes the CPUs' counters agree (as the firmware leaves them
// after reset), and each stamp is read after an lfence, so it is not taken
// early.
uint64_t gEndHoldGo = 0, gEndHoldHeld = 0, gEndHoldReleased = 0;
constexpr uint64_t kEndHoldTicks = uint64_t{1} << 32;

// The end found the lock held (seen, the word) and took it at TSC took.
void EndHoldReport(uint32_t seen, uint64_t took) {
  if (seen == 0) return;
  const uint64_t released = OrdLoad64(&gEndHoldReleased);
  DisplayString("end hold test: the end found the IOMMU's lock held by CPU ");
  DisplayUint64(seen - 1);
  DisplayString(released != 0 && took >= released ? " and took it after its release: ok\n"
                                                  : " and took it before its release: BAD\n");
}
#endif

bool DmarClearIrtesAtEnd(const PciFunctionId& f, uint64_t* cleared) {
  const uint32_t seen = OrdLoad32(&gDmarLock);  // the holder's tag, value only
#if defined(KRAKEN_END_HOLD_TEST) && KRAKEN_END_HOLD_TEST == 4
  if (seen != 0) return false;  // 4: the mutant takes any hold for this CPU's
#elif defined(KRAKEN_END_HOLD_TEST) && KRAKEN_END_HOLD_TEST == 2
  (void)seen;  // 2: the mutant, no check
#else
  if (seen == ThisCpuIndex() + 1) return false;
#endif
#if defined(KRAKEN_END_HOLD_TEST) && KRAKEN_END_HOLD_TEST >= 3
  uint64_t took = 0;
  {
    DmarHold dmar;
    took = LfenceRdtsc();  // the stamp after the acquire
    *cleared = DmarClearIrtes(f);
  }
  EndHoldReport(seen, took);
#else
  DmarHold dmar;
  *cleared = DmarClearIrtes(f);
#endif
  return true;
}

#if defined(KRAKEN_END_HOLD_TEST) && (KRAKEN_END_HOLD_TEST == 1 || KRAKEN_END_HOLD_TEST == 2)
// The handler of the end-hold test's vector: an abort, at interrupt time.
static KRAKEN_SCC_ABI void EndHoldHandler(uint64_t, uint64_t) { UnitAbort(1, 0); }

void DevMemEndHoldTest() {
  const uint32_t vector = IrqAllocate(ThisCpuIndex(), &EndHoldHandler, 0, "end hold test");
  volatile uint32_t* lapic =
      reinterpret_cast<volatile uint32_t*>(readgsqword(offsetof(Cpu, lapic)));
  DisplayString("end hold test: the IOMMU's lock held, vector ");
  DisplayUint64(vector);
  DisplayString(" sent to this CPU\n");
  DmarHold dmar;
  gApic.ipi(lapic, 0, vector | (1u << 14) | (1u << 18));  // shorthand Self
  IrqEnable();
  for (uint64_t spin = 0; spin < 100000000; ++spin) cpu_relax();
  disable_interrupts();
  DisplayString("end hold test: the handler did not end the unit: BAD\n");
}
#elif defined(KRAKEN_END_HOLD_TEST) && KRAKEN_END_HOLD_TEST >= 3
void DevMemEndHoldTestAp() {
  if (ThisCpuIndex() != 1) return;
  while (OrdLoad64(&gEndHoldGo) == 0) cpu_relax();
  DmarHold dmar;
  const uint64_t t0 = rdtsc();
  OrdStore64(&gEndHoldHeld, t0);
  while (rdtsc() - t0 < kEndHoldTicks) cpu_relax();
  OrdStore64(&gEndHoldReleased, LfenceRdtsc());  // the stamp after the hold
}

void DevMemEndHoldTest() {
  OrdStore64(&gEndHoldGo, 1);
  const uint64_t t0 = rdtsc();
  while (OrdLoad64(&gEndHoldHeld) == 0 && rdtsc() - t0 < kEndHoldTicks) cpu_relax();
  DisplayString(OrdLoad64(&gEndHoldHeld) != 0
                    ? "end hold test: the IOMMU's lock held by CPU 1 across the unit's end\n"
                    : "end hold test: CPU 1 did not take the IOMMU's lock: BAD\n");
}
#endif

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
  d.mode = mode; KRAKEN_K6_ADDED(&d - gDevices);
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
  return KRAKEN_D2_POOLTAKE(dev, "create", *size, align < kPage ? kPage : align, true);
}

// Take under gLock, zero without it, then publish the record under gLock:
// until then no other routine can find the creation (FindRecord), and the
// unit gets its base only on return.
KRAKEN_SCC_ABI uint64_t SccRtDevmemCreate(uint64_t dev, uint64_t bytes, uint64_t align) { KRAKEN_K6_OWNER_GATE(kSccRtDevmemCreate, dev);
  uint64_t size = 0, base;
  {
    Locked lock;
    base = TakeCreation(dev, bytes, align, &size);
  }
  if (base == 0) return 0;
  ZeroTaken(base, size);
  Locked lock;
  KRAKEN_K6_COMMIT_CHECK_CREATE(FindDevice(dev) - gDevices) PublishRecord(base, size, dev);
  return base;
}

KRAKEN_K6_MAPFOR_HEAD {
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
  KRAKEN_K6_COMMIT_CHECK_MAP(d - gDevices) if (d->domain == nullptr || !MapRange(d->domain, r->base, r->base + r->bytes, writable)) {
    Say("map", "the device has no translation domain for device memory");
    return 0;
  }
  *free_slot = {dev, true, writable};
  return r->base;
}

KRAKEN_SCC_ABI uint64_t SccRtDevmemMap(uint64_t dev, uint64_t base) { KRAKEN_K6_OWNER_GATE(kSccRtDevmemMap, dev);
  return KRAKEN_K6_MAPFOR(dev, base, true);
}

namespace {
bool UnmapLendable(Device* d, uint64_t q);
}  // namespace

KRAKEN_SCC_ABI void SccRtDevmemUnmap(uint64_t dev, uint64_t bus) { KRAKEN_K6_OWNER_GATE(kSccRtDevmemUnmap, dev);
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
  Xadd64(&gRefused[StatCpu()].n, 1);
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

uint64_t DevMemRefusedUnmaps() { return StatSum(gRefused, &RefusedStat::n); }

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
  return OrdLoad64(Below(q, kLendStateBelow));
}

// The record of the buffer whose cells start exactly at q (one ln_try
// made, whatever its state), or null. Reads nothing at q unless its header
// page is in the bitmap.
LendRecord* FindLendable(uint64_t q) { return LendFind(q) != 0 ? RecordAt(q) : nullptr; }

// The device q's buffer was made for (its owner), by the index ln_try
// wrote into the state word (the table never loses a device, and no store
// of the unit's reaches the index: the leaves keep it).
Device* OwnerOf(uint64_t q) {
  return &gDevices[KRAKEN_LEND_OWNER_INDEX(StateWord(q))];
}

// Changes q's state from what the word `was` says to `state`, writing the
// current cycle: with a compare-and-swap, under the owner's lock. The
// leaf entries store with no lock, but only for the thread that holds the
// buffer, so the swap fails only if two threads used one buffer at once.
bool SetState(uint64_t q, uint64_t was, uint64_t state) {
  // LendStateSwap (ord_x64.asm): ORs in gLendCycle, then one LOCK CMPXCHG;
  // the swap fails if the word is no longer `was`.
  return LendStateSwap(Below(q, kLendStateBelow), was, (was & 0xFFFFFFFF & ~KRAKEN_LEND_STATE_FIELD) | state);
}
constexpr const char* kTwoThreads = "the buffer's state changed during the call (used by two "
                                    "threads at once)"; [[maybe_unused]] constexpr const char* kStaleToken = "a stale token: its generation is not its device's (fail-stop until the fallible take_back)";

// Slot 16 for a lendable buffer (SccRtDevmemUnmap): ends the read-only use
// devmap_o gave d (vouched: bookkeeping only; enforced: unmaps it). False,
// changing nothing, if q is not the cells of a buffer handed out to d.
bool UnmapLendable(Device* d, uint64_t q) {
  LendRecord* r = FindLendable(q);
  if (r == nullptr) return false;
  Device* o = OwnerOf(q);
  Hold hold(&o->lock);
  uint64_t was = StateWord(q);
  if ((was & KRAKEN_LEND_STATE_FIELD) != kLendHandedOut) return false;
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

void DevMemReportAtEnd() {
  if (gLendHeads == nullptr) return;
  uint64_t pages = gLendPoolBytes / kPage, made = 0, lent = 0, vouched = 0, out = 0, free = 0 KRAKEN_LEND_REPORT_VARS;
  for (uint64_t i = 0; i < pages; ++i) {
    if ((OrdLoad64(&gLendHeads[i / 64]) >> (i % 64) & 1) == 0) continue;
    uint64_t was = StateWord(gLendPoolLo + (i + 1) * kPage);
    ++made;
    switch (was & KRAKEN_LEND_STATE_FIELD) {
      case kLendLent:
        ++lent;
        if ((was & kLendVouched) != 0) ++vouched;
        break;
      case kLendHandedOut: ++out; break;
      KRAKEN_LEND_REPORT_FREE_CASE KRAKEN_LEND_REPORT_CASES(was)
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
  DisplayString("\n"); KRAKEN_LEND_REPORT_PASS_LINE
}

KRAKEN_SCC_ABI uint64_t SccRtLnTry(uint64_t dev, uint64_t k) { KRAKEN_K6_OWNER_GATE(kSccRtLnTry, dev);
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
    base = KRAKEN_D2_POOLTAKE(dev, "ln_try", LendBytes(k), kPage, false);
  }
  if (base == 0) return 0;
  // Without gLock: the buffer is unknown to everyone else until its header
  // page's bit is set. NASM makes every store a lock-free reader relies on:
  // the zero fill (LendPublishZero, or K6's LendZeroAcquire before the
  // device's lock), then LendPublish's record base and bytes, owner, cell
  // and state words and the bit; C++ writes none of them.
  uint64_t q = base + kPage;
  LendRecord* r = RecordAt(q);
  KRAKEN_K6_LNTRY_EARLY(d, base, LendBytes(k))  // K6: zero fill, the device's lock, the commit check
  uint64_t i = (q - gLendPoolLo) / kPage - 1;
  const LendPublishArgs pub = {base, LendBytes(k), dev, k,
                               kLendTag | kLendReserved | static_cast<uint64_t>(d - gDevices) << kLendDeviceShift |
                                   (d->mode == LendMode::kVouched ? kLendVouched : 0),
                               &gLendHeads[i / 64], uint64_t{1} << (i % 64)};
  KRAKEN_K6_LNTRY_PUBLISH(&pub);
  KRAKEN_K6_LNTRY_HOLD(d)  // the lists below: under the device's lock (A-LOCK)
  *Below(q, kLendNextBelow) = d->buffers;
  d->buffers = q;
  r->reserved_next = d->reserved;
  d->reserved = q;
  return 1;
}

KRAKEN_LNNEW_HEAD { KRAKEN_K6_OWNER_GATE(KRAKEN_LNNEW_SLOT, dev);
  Device* d = FindDevice(dev);
  const char* why = "no reservation by ln_try for this device and cell count";
  uint64_t q = 0;
  if (d != nullptr) {
    Hold hold(&d->lock); KRAKEN_K6_COMMIT_CHECK(KRAKEN_LNNEW_SLOT, &d->lock, d - gDevices, kK6NoDev); KRAKEN_LNNEW_MODE(d)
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
  if (why != nullptr) LendFault(KRAKEN_LNNEW_SLOT, why);
  return q;
}

KRAKEN_SCC_ABI uint64_t SccRtLendTry(uint64_t dev, uint64_t k) { KRAKEN_K6_OWNER_GATE(kSccRtLendTry, dev);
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

KRAKEN_SCC_ABI uint64_t SccRtLend(uint64_t dev, uint64_t q) { KRAKEN_K6_OWNER_GATE(kSccRtLend, dev); KRAKEN_K6_MAKER_GATE_LEND(dev, q)
  Device* d = FindDevice(dev);
  if (d == nullptr || d->domain == nullptr) {
    LendFault(kSccRtLend, "not a device handle with a translation domain");
  }
  // One LendFind: the bitmap test and the state word; the owner's index in
  // that word is never stored by the unit (OwnerOf), so it is read once.
  const uint64_t w0 = LendFind(q);
  LendRecord* r = w0 != 0 ? RecordAt(q) : nullptr;
  if (r == nullptr || (w0 & KRAKEN_LEND_STATE_FIELD) == kLendReserved) {
    LendFault(kSccRtLend, "not the cells of a buffer ln_new made");
  }
  Device* o = &gDevices[KRAKEN_LEND_OWNER_INDEX(w0)];
  const char* why = nullptr;
  {
    Hold hold(&o->lock); KRAKEN_K6_COMMIT_CHECK(kSccRtLend, &o->lock, o - gDevices, d - gDevices);
    uint64_t was = StateWord(q);
    if (KRAKEN_LEND_NOT_LENDABLE(was)) {
      why = KRAKEN_LEND_NOT_LENDABLE_WHY;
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

KRAKEN_TAKEBACK_HEAD {  // K6: the token is q, its generation in the top bits
  [[maybe_unused]] const uint64_t gen = KRAKEN_K6_TOKEN_GEN(token); token = KRAKEN_K6_TOKEN_Q(token);
  const uint64_t w0 = LendFind(token);  // the bitmap test and the state word (owner index: OwnerOf)
  LendRecord* r = w0 != 0 ? RecordAt(token) : nullptr;
  if (r == nullptr) LendFault(KRAKEN_TAKEBACK_SLOT, "not a lent buffer's token");
  Device* o = &gDevices[KRAKEN_LEND_OWNER_INDEX(w0)];
  const char* why = nullptr;
  {
    Hold hold(&o->lock);
    uint64_t was = StateWord(token);
    if ((was & KRAKEN_LEND_STATE_FIELD) != kLendLent) {
      why = "not a lent buffer's token"; } else if (KRAKEN_K6_STALE(o - gDevices, gen)) { why = kStaleToken;
    } KRAKEN_TAKEBACK_MODE(was) else if (*Below(token, kLendCellsBelow) != k) {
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
  if (why != nullptr) LendFault(KRAKEN_TAKEBACK_SLOT, why);
  // The same cells, with what the device wrote: nothing charged (the
  // buffer was charged once, at ln_try).
  return token;
}

KRAKEN_SCC_ABI uint64_t SccRtDevmapO(uint64_t dev, uint64_t q) { KRAKEN_K6_OWNER_GATE(kSccRtDevmapO, dev); KRAKEN_K6_MAKER_GATE_DEVMAPO(dev, q)
  Device* d = FindDevice(dev);
  const uint64_t w0 = d == nullptr ? 0 : LendFind(q);  // the bitmap test and the state word
  LendRecord* r = w0 != 0 ? RecordAt(q) : nullptr;
  const char* why = nullptr;
  if (d == nullptr || d->domain == nullptr || r == nullptr) {
    why = "not a device handle, or not the cells of a buffer of the unit's";
  } else {
    Device* o = &gDevices[KRAKEN_LEND_OWNER_INDEX(w0)];
    Hold hold(&o->lock); KRAKEN_K6_COMMIT_CHECK(kSccRtDevmapO, &o->lock, o - gDevices, d - gDevices);
    uint64_t was = StateWord(q);
    uint64_t state = was & KRAKEN_LEND_FREE_FIELD;
    if (KRAKEN_LEND_DEVMAPO_REFUSED(state)) {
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
        if (!SetState(q, was, kLendHandedOut)) { why = kTwoThreads; KRAKEN_K6_DEVMAPO_UNDO(d, q, r, free_slot) }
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
   %fs access but K6's LEND_OWNER read, no stack switch, nothing on any stack but the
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
              kLendDeviceMask == KRAKEN_LEND_OWNER_KEEP && kLendStateBelow == 16 && kLendOwnerBelow == 24 &&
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
  "  movq -16(%r" r "), %rax\n  movl %eax, %ecx\n  andl $" KRAKEN_STR(KRAKEN_LEND_OWNER_DROP) ", %ecx\n" \
  "  cmpl $" from ", %ecx\n  jne " full "\n"
#define LEND_STORE(r, to)                                                  \
  "  andl $" KRAKEN_STR(KRAKEN_LEND_OWNER_KEEP) ", %eax\n  orl $" to ", %eax\n  orq gLendCycle(%rip), %rax\n"  \
  "  movq %rax, -16(%r" r ")\n"
__asm__(".text\n"
        // lend(dev = rdi, q = rsi): free and made for dev -> lent; q.
        ".globl SccKabiLeaf20\nSccKabiLeaf20:\n" KRAKEN_KABI_GUARD(20)
        LEND_CHECK("si", "SccKabiFull20") LEND_SWAP("si", "0xB505", "SccKabiFull20")
        "  cmpq -24(%rsi), %rdi\n  jne SccKabiFull20\n" LEND_OWNER("SccKabiFull20") LEND_STORE("si", "0xB506")
        "  movq %rsi, %rax\n  ret\n"
        // take_back(token = rdi, k = rsi): lent, k cells -> free; token.
        ".globl SccKabiLeaf22\nSccKabiLeaf22:\n" KRAKEN_KABI_GUARD(22)
        LEND_CHECK("di", "SccKabiFull22") LEND_SWAP("di", "0xB506", "SccKabiFull22")
        "  cmpq -32(%rdi), %rsi\n  jne SccKabiFull22\n" LEND_GEN("SccKabiFull22") LEND_STORE("di", "0xB505")
        "  movq %rdi, %rax\n  ret\n"
        // devmap_o(dev = rdi, q = rsi): free and made for dev -> handed out; q.
        ".globl SccKabiLeaf23\nSccKabiLeaf23:\n" KRAKEN_KABI_GUARD(23)
        LEND_CHECK("si", "SccKabiFull23") LEND_SWAP("si", "0xB505", "SccKabiFull23")
        "  cmpq -24(%rsi), %rdi\n  jne SccKabiFull23\n" LEND_OWNER("SccKabiFull23") LEND_STORE("si", "0xB507")
        "  movq %rsi, %rax\n  ret\n"
        // devmem_unmap(dev = rdi, bus = rsi): handed out, made for dev -> free.
        ".globl SccKabiLeaf16\nSccKabiLeaf16:\n" KRAKEN_KABI_GUARD(16)
        LEND_CHECK("si", "SccKabiFull16") LEND_SWAP("si", "0xB507", "SccKabiFull16")
        "  cmpq -24(%rsi), %rdi\n  jne SccKabiFull16\n" LEND_OWNER("SccKabiFull16") LEND_STORE("si", "0xB505")
        "  ret\n" KRAKEN_LEAF48);
#undef LEND_CHECK
#undef LEND_SWAP
#undef LEND_STORE

#if defined(KRAKEN_DOM_SELFTEST) && KRAKEN_DOM_SELFTEST == 4
// DOMAINS K4 self-test: the pool take behind create and ln_try, with no device (the take charges no domain).
uint64_t DomTestPoolTake(uint64_t size) {
  Locked lock;
  return PoolTake("domtest", size, kPage, false);
}
#endif

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
// The 8-bit owner field could name a device past the table; no store
// of a unit's reaches it (the leaves keep it), so a bad index is a kernel bug.
uint64_t LendOwnerIndexChecked(uint64_t word) {
  uint64_t i = (word & kLendDeviceMask) >> kLendDeviceShift;
  if (i >= gDeviceCount) PANIC("lend record: owner index past the device table");
  return i;
}
#endif

#if KRAKEN_D2
// Per-maker ranges (DevMemSplitPool). gPoolNext/gPoolHi are the bump of
// the range in use; with a split, D2PoolTake swaps the maker's range in
// around PoolTake (under gLock, as every PoolTake caller holds it).
namespace {
struct MakerRange {
  uint64_t next, hi;
};
bool gSplit = false;
uint64_t gSplitB = 0;  // the device handle that takes range 1
MakerRange gMaker[2];

uint64_t D2PoolTake(uint64_t dev, const char* what, uint64_t size, uint64_t a, bool record) {
  if (!gSplit) return PoolTake(what, size, a, record);
  MakerRange& m = gMaker[dev == gSplitB ? 1 : 0];
  uint64_t next = gPoolNext, hi = gPoolHi;
  gPoolNext = m.next;
  gPoolHi = m.hi;
  uint64_t base = PoolTake(what, size, a, record);
  m.next = gPoolNext;
  gPoolNext = next;
  gPoolHi = hi;
  return base;
}
}  // namespace

bool DevMemSplitPool(uint64_t b, uint64_t a_units) {
  Locked lock;
  constexpr uint64_t kUnit = uint64_t{2} << 20;
  const char* why = nullptr;
  uint64_t split = 0;
  if (gSealed) {
    why = "the device table is sealed";
  } else if (gSplit || gPoolNext != gPoolLo) {
    why = "already split, or something was taken";
  } else if (gPoolHi - gPoolLo < 2 * kUnit) {
    why = "the pool is under 4 MiB";
  } else {
    uint64_t units = a_units != 0 ? a_units : (gPoolHi - gPoolLo) / 2 / kUnit;
    split = gPoolLo + units * kUnit;
    if (units == 0 || split >= gPoolHi) why = "DEVMEM_SPLIT_A leaves a part empty";
  }
  if (why != nullptr) {
    Say("split", why);
    return false;
  }
  gMaker[0] = {gPoolLo, split};
  gMaker[1] = {split, gPoolHi};
  gSplitB = b;
  gSplit = true;
  DisplayString("devmem: pool split at ");
  DisplayUint64(split);
  DisplayString(": device ");
  DisplayUint64(b);
  DisplayString(" creates from the upper part, the others from the lower\n");
  return true;
}

void DevMemMakerRange(uint64_t h, uint64_t* lo, uint64_t* hi) {
  Locked lock;
  if (!gSplit) {
    *lo = gPoolLo;
    *hi = gPoolHi;
    return;
  }
  bool upper = h == gSplitB;
  *lo = upper ? gMaker[0].hi : gPoolLo;
  *hi = upper ? gPoolHi : gMaker[0].hi;
}
#endif  // KRAKEN_D2

#if KRAKEN_DOMAINS_K6
/* ----------------------------------------------------------------------
 * DOMAINS K6a: owners, teardown, the return (devmem_x64.h). Everything
 * here is below the file's existing lines, so that none of them moves (objects stay byte-equal).
 * -------------------------------------------------------------------- */
#include "domain_x64.h"  // DomRoot, DomNameOf
#include "pci_x64.h"     // StopBusMastering, BusMasteringOn
#include "line_x64.h"    // K6b: LineUnbind
#include "pci.h"         // K-MSI: kPCIMSIEnable, kPCIMSIXEnable

extern "C" {
uint16_t gDevGen[kDevMemDevices]; extern "C" KRAKEN_SCC_ABI void DomStore16(uint16_t* p, uint16_t v);  // dom_ord_x64.asm
uint64_t gDevOwner[kDevMemDevices];
}

#if defined(KRAKEN_DEVMEM_SELFTEST) && KRAKEN_DEVMEM_SELFTEST
uint64_t gDevMemK6TestTcb = 0;
void (*gDevMemReturnProbe)(int step, uint64_t owner) = nullptr;
#define KRAKEN_K6_PROBE(step, i) \
  (gDevMemReturnProbe != nullptr ? gDevMemReturnProbe(step, OrdLoad64(&gDevOwner[i])) : (void)0)
#else
#define KRAKEN_K6_PROBE(step, i) ((void)0)
#endif

namespace {

// Device i's K6 words beside gDevices[i] (gDevOwner and gDevGen are apart
// for the leaves): under gLock.
struct DeviceK6 {
  uint64_t grantor;  // the domain that granted it (name word), 0 for the start package
  bool torn;         // TORN (teardown done, awaiting the return), else OWNED
  bool have_f;       // DevMemSetFunction gave f
  PciFunctionId f;   // its function, for bus mastering
  const MsixTable* msix;  // its MSI-X table (FindMsixTable's), or null: Function Mask only
  uint64_t line;          // K6b: its line slot (DevMemSetLine), or 0
  uint64_t tearer;        // K6b: the domain whose kill tore it down (that kill returns it), or 0
  uint64_t stale_target;  // K6_NEG=stale_target only: a target chosen at teardown
  uint8_t msi_cap;        // its MSI capability's offset (0: none), recorded at DevMemSetFunction
  uint8_t msix_cap;       // its MSI-X capability's offset (0: none), recorded likewise
  bool gone;              // seen not answering at teardown: quarantined for the rest of the boot
};
DeviceK6 gDevK6[kDevMemDevices];

// A function seen not answering at teardown: the quarantine's words and lines.
void DisplayBdf(const PciFunctionId& f) {
  DisplayHex(f.bus, 2);
  DisplayString(":");
  DisplayHex(f.dev, 2);
  DisplayString(".");
  DisplayHex(f.fn, 1);
}
bool SayQuarantined(const PciFunctionId& f) {  // true, for use inside a condition
  DisplayString("devmem: ");
  DisplayBdf(f);
  DisplayString(" was not answering at teardown: quarantined\n");
  return true;
}
// gone := 1 under gLock; never cleared this boot (PublishOwner leaves it).
void MarkGone(DeviceK6* k);
// Device i's gone byte (Load8: the quarantine's edge, MarkGone).
bool GoneAt(uint64_t i) { return Load8(reinterpret_cast<const uint8_t*>(&gDevK6[i].gone)) != 0; }
// After the return's unmap, for a gone device: no live mapping of its
// buffers or for it is left (a kernel assertion; the return only).
void AssertGoneUnmapped(uint64_t handle);

uint64_t Index(const Device* d) { return static_cast<uint64_t>(d - gDevices); }
uint64_t RootName() { return DomNameOf(DomRoot()); }

// The caller's HOME (its name word): the TCB's, at the FS base. On the boot
// path, before any thread (FS base 0 or the firmware's), the kernel itself
// calls, as the root.
uint64_t CallerHome(uint64_t fs) {
  // fs: the owner gate's one FS-base read, ParkIfDoomed's (K6b n1 P-a).
  bool tcb = fs != 0 && IsSlotTcb(fs);
#if defined(KRAKEN_DEVMEM_SELFTEST) && KRAKEN_DEVMEM_SELFTEST
  tcb = tcb || (fs != 0 && fs == gDevMemK6TestTcb);
#endif
  return tcb ? OrdLoad64(&reinterpret_cast<const SccTcb*>(fs)->home)
             : RootName();
}

// Device i's owner (name word); 0 until DevMemStartOwners reads as the root.
uint64_t OwnerName(uint64_t i) {
  uint64_t o = OrdLoad64(&gDevOwner[i]);
  return o != 0 ? o : RootName();
}

// K6b c2: park-if-doomed, the owner
// gate's FIRST action. A slot thread whose HOME is no longer ALIVE (a kill
// has passed its step 1; not a thread running a kill itself: kDomInKill)
// parks as killed here (DomParkKilled, the spawn guard's park) instead of
// reaching either compare: on another CPU it may otherwise meet its own
// device TORN (step 2 done, step 3 not yet) and end the unit (UnitFault).
// No lock is held at the gate (every gated routine calls it first; rebind's
// gate is before its bind lock and cli). A caller whose HOME is ALIVE, the
// boot path (FS 0, the root) and the self-test's stand-in TCB never park.
uint64_t ParkIfDoomed() {  // returns the FS base it read (K6b n1 P-a)
#if !(defined(KRAKEN_K6_NEG_NO_PARK) && KRAKEN_K6_NEG_NO_PARK)
  uint64_t fs = rdmsr(kFsBaseMSR);
  if (fs == 0 || !IsSlotTcb(fs)) return fs;
  SccTcb* t = reinterpret_cast<SccTcb*>(fs);
  if (!DomDoomedRunnable(t)) return fs;
#if defined(KRAKEN_DEVMEM_SELFTEST) && KRAKEN_DEVMEM_SELFTEST
  if (gDevMemParkProbe != nullptr) gDevMemParkProbe();
#endif
  DomParkKilled(t);
#endif
  return rdmsr(kFsBaseMSR); }  // DomParkKilled never returns: the one read of the NEG_NO_PARK build only

}  // namespace

#if defined(KRAKEN_DEVMEM_SELFTEST) && KRAKEN_DEVMEM_SELFTEST
void (*gDevMemParkProbe)() = nullptr;
void (*gDevMemGateProbe)(uint64_t dev) = nullptr;

void DevMemK6TestMarkGone(uint64_t handle) {
  Device* d = FindDevice(handle);
  if (d != nullptr) MarkGone(&gDevK6[Index(d)]);
}

uint64_t DevMemK6TestDevice() {
  for (uint64_t i = 0; i < gDeviceCount; ++i) {
    if (gDevK6[i].have_f && Load8(reinterpret_cast<const uint8_t*>(&gDevK6[i].torn)) == 0) return gDevices[i].handle;
  }
  return 0;
}
#endif

uint64_t DevMemOwnerGateHome(uint64_t slot, uint64_t dev) {
  const uint64_t fs = ParkIfDoomed();  // K6b c2: first (its FS read serves the compare)
  const Device* d = FindDevice(dev);
  const uint64_t home = CallerHome(fs);  // K6b c2b: returned, for the commit re-check
#if defined(KRAKEN_K6_NEG_NO_OWNER_CHECK) && KRAKEN_K6_NEG_NO_OWNER_CHECK
  (void)d;
  (void)slot;  // the negative control: no compare
#else
  // Part 4 (E3): device authority is the owner's HOME, never ACTING.
  if (d != nullptr && OwnerName(Index(d)) != home) {
    UnitFault(slot, UnitReturnAddress(), "not the device's owner (its HOME)");
  }
  // A TORN device (kill step 2 done, its return pending) takes
  // no owner-only call through a full entry. The leaves (16/20/23 vouched)
  // do not test it: on a TORN device they change only state words, the
  // device masters no bus, and the return, which reclaims those words, runs
  // after DEAD, when kill step 3 has observed every HOME=D thread stopped
  // (so no device word is reclaimed while a HOME=D thread runs).
  if (d != nullptr && Load8(reinterpret_cast<const uint8_t*>(&gDevK6[Index(d)].torn)) != 0) {
    UnitFault(slot, UnitReturnAddress(), "the device is torn down (its return is pending)");
  }
  // Quarantine: a function seen not answering at a teardown takes no
  // owner-only call again this boot (no mapping, no lend, no re-arm).
  if (d != nullptr && GoneAt(Index(d))) {
    SayQuarantined(gDevK6[Index(d)].f);
    UnitFault(slot, UnitReturnAddress(), "the device was not answering at teardown: quarantined");
  }
#endif
#if (defined(KRAKEN_DEVMEM_SELFTEST) && KRAKEN_DEVMEM_SELFTEST) || (defined(KRAKEN_KMSI_SELFTEST) && KRAKEN_KMSI_SELFTEST)
  if (gDevMemGateProbe != nullptr) gDevMemGateProbe(dev);  // the owner race: an owner change between gate and commit
#endif
  return home;
}

void DevMemOwnerGate(uint64_t slot, uint64_t dev) { (void)DevMemOwnerGateHome(slot, dev); }

// K6b c2b (for the full entries): the commit re-check.
// The gate's compare holds no lock, so a grant may move the device between
// it and the routine's commit. Every gated routine that commits re-reads the
// owner word under the lock it commits under, just before the commit:
// create and map under gLock, ln_try and ln_new under the device's lock,
// lend and devmap_o under the maker's lock (the maker's owner and the
// target's). DevMemGrant scans under the device's lock and publishes under
// it and gLock, so such a commit comes before the grant's scan (which sees
// it) or after its publish (refused here). Not covered: lend or devmap_o FOR
// a target whose grant runs meanwhile under the target's own lock (a later stage, with
// the live-mapping scan), and the leaves (DevMemGrant's precondition). On a
// mismatch: the lock released, then the gate's unit fault. i, j: device
// indices (j = kK6NoDev for one device).
static bool DevMemCommitOk(uint64_t home, uint64_t i, uint64_t j) {
#if defined(KRAKEN_K6_NEG_NO_OWNER_CHECK) && KRAKEN_K6_NEG_NO_OWNER_CHECK
  (void)home; (void)i; (void)j;  // the negative control: no compare
  return true;
#else
  return OwnerName(i) == home && (j == kK6NoDev || OwnerName(j) == home);
#endif
}

[[noreturn]] static void DevMemCommitFault(uint64_t slot, uint32_t* held) {
  SpinRelease32(held);
  UnitFault(slot, UnitReturnAddress(), "not the device's owner (its HOME) at the commit");
}

void DevMemCommitCheck(uint64_t slot, uint32_t* held, uint64_t home, uint64_t i, uint64_t j) {
  if (!DevMemCommitOk(home, i, j)) DevMemCommitFault(slot, held);
}

// Create's commit check, under gLock: a refused creation gives back
// its pending record slot (PoolTake's ++gRecordPending) before the fault, so
// the record table loses nothing. Its pool bytes and charge stay taken (the
// pool is never reused; the charge is the faulting unit's).
void DevMemCommitCheckCreate(uint64_t home, uint64_t i) {
  if (DevMemCommitOk(home, i, kK6NoDev)) return;
  --gRecordPending;
  DevMemCommitFault(kSccRtDevmemCreate, &gLock);
}

void DevMemK6Added(uint64_t i) {
  // The start package's: owner 0 (the root, published by
  // DevMemStartOwners once it exists), grantor 0, generation 0, OWNED.
  gDevK6[i] = {};
  DomStore16(&gDevGen[i], 0);
  OrdStore64(&gDevOwner[i], 0);
}

bool DevMemStaleGen(uint64_t i, uint64_t gen) {
  return gen != KRAKEN_DEV_GEN_LOAD(i);
}

namespace {

// The owner word of device i := name, published (release) under gLock.
void PublishOwner(uint64_t i, uint64_t name) {
  Locked lock;
  OrdStore64(&gDevK6[i].grantor, 0);  // K6a: a return target holds it as the start package does (grants: K10b)
  Xchg8(reinterpret_cast<uint8_t*>(&gDevK6[i].torn), 0);  // after a gone store (MarkGone)
  OrdStore64(&gDevOwner[i], name);
}

void MarkGone(DeviceK6* k) {
  // The quarantine's edge: gone := 1 (Xchg8, locked: SDM Vol. 3A 11.2.2,
  // later stores are not reordered with it) before the return's TORN := 0
  // (PublishOwner, Xchg8); the owner gate reads TORN (Load8), then gone
  // (Load8), and loads are not reordered with older loads (11.2.2). So a
  // caller that sees the device no longer TORN also sees it gone. No C++
  // memory-model argument.
  static_assert(sizeof(k->gone) == 1, "gone is one byte");
  Locked lock;
  Xchg8(reinterpret_cast<uint8_t*>(&k->gone), 1);
}

void AssertGoneUnmapped(uint64_t handle) {
  const Device* d = FindDevice(handle);
  for (uint64_t e = 0; e < gDeviceCount; ++e) {
    Device* x = &gDevices[e];
    Hold hold(&x->lock);
    for (uint64_t q = x->buffers; q != 0; q = *Below(q, kLendNextBelow)) {
      for (const Mapping& m : RecordAt(q)->map) {
        if (m.live && (x == d || m.dev == handle)) PANIC("devmem: a live mapping is left for a quarantined device");
      }
    }
  }
  Locked lock;
  for (uint64_t n = 0; n < gRecordCount; ++n) {
    for (const Mapping& m : gRecords[n].map) {
      if (m.live && (m.dev == handle || gRecords[n].created_for == handle)) {
        PANIC("devmem: a live mapping is left for a quarantined device");
      }
    }
  }
}

// The assertion (the inverse of c7's AssertGrantedBusMastering): no TORN
// device has bus mastering on.
void AssertTornNotMastering() {
  for (uint64_t i = 0; i < gDeviceCount; ++i) {
    const DeviceK6& d = gDevK6[i];
    if (GoneAt(i)) continue;  // not answering: its reads are all ones (its teardown said so)
    if (d.torn && d.have_f && BusMasteringOn(d.f)) {
      PANIC("devmem: a TORN device has bus mastering on");
    }
  }
}

// Removes every live mapping m of the lendable buffer q for which
// pick(m) holds; under the lock of q's device.
template <typename F>
void UnmapLendableWhere(uint64_t q, F pick) {
  LendRecord* r = RecordAt(q);
  for (Mapping& m : r->map) {
    if (m.live && pick(m)) {
      UnmapRange(DomainOf(m.dev), q, r->base + r->bytes);
      m.live = false;
    }
  }
}

}  // namespace

void DevMemStartOwners() {
  Locked lock;
  uint64_t root = RootName();
  if (root == 0) PANIC("DevMemStartOwners: no root domain yet");
  for (uint64_t i = 0; i < gDeviceCount; ++i) {
    if (OrdLoad64(&gDevOwner[i]) == 0) {
      OrdStore64(&gDevOwner[i], root);
    }
  }
  DisplayString("devmem: K6 device owners: the root (start package), ");
  DisplayUint64(gDeviceCount);
  DisplayString(" devices\n");
#if defined(KRAKEN_K6_NEG_FORCED_TEARER) && KRAKEN_K6_NEG_FORCED_TEARER
  // A negative control: a tearer forced on device 0, as
  // if a kill had torn it down, then that kill's return: must PANIC.
  if (gDeviceCount > 0) {
    gDevK6[0].tearer = root;
    gDevK6[0].torn = true;
    DevMemKillReturn(DomRoot());  // PANIC "K6: a production device return before (f)"
  }
#endif
}

bool DevMemSetFunction(uint64_t handle, const PciFunctionId& f, const MsixTable* msix) {
  Locked lock;
  Device* d = FindDevice(handle);
  if (d == nullptr) return false;
  gDevK6[Index(d)].msix = msix;
  gDevK6[Index(d)].f = f;
  // The capability offsets the teardown uses (it never walks the list: a
  // function not answering would end the walk at its bound, reading as
  // having neither). One source for MSI-X: the table's own when it has one.
  gDevK6[Index(d)].msi_cap = FindCapability(f, kPCICapabilityMSI);
  gDevK6[Index(d)].msix_cap = msix != nullptr ? msix->cap : FindCapability(f, kPCICapabilityMSIX);
  gDevK6[Index(d)].have_f = true;
  return true;
}

// Teardown's steps 2a and 2b: MSI and MSI-X Enable cleared, then the MSI
// vector's mask bit (UnmaskMsiVector, only once MSI Enable reads 0), and
// whether all of it read back (a capability f lacks reads as off). At the
// recorded offsets; a function seen not answering (now or before) is left
// alone and reads as done: nothing more is written to it.
static bool MsiOffReadBack(DeviceK6* k) {
  if (GoneAt(static_cast<uint64_t>(k - gDevK6))) return true;
  bool gone = false;
  MsiControls m = DisableMsiAndMsixAt(k->f, k->msi_cap, k->msix_cap, &gone);
  if (gone) {
    MarkGone(k);
    return true;
  }
  if ((m.msi_cap != 0 && (m.msi_control & kPCIMSIEnable) != 0) ||
      (m.msix_cap != 0 && (m.msix_control & kPCIMSIXEnable) != 0)) {
    return false;
  }
  gone = false;
  const bool unmasked = UnmaskMsiVectorOrGone(k->f, m.msi_cap, m.msi_control, &gone);
  if (gone) MarkGone(k);
  return unmasked;
}

#if defined(KRAKEN_KMSI_SELFTEST) && KRAKEN_KMSI_SELFTEST
void (*gDevMemTeardownProbe)(uint64_t dev) = nullptr;
#if !(defined(KRAKEN_DEVMEM_SELFTEST) && KRAKEN_DEVMEM_SELFTEST)
void (*gDevMemGateProbe)(uint64_t dev) = nullptr;  // as the device-memory self-test's
#endif
#endif

bool DevMemTeardown(uint64_t handle) {
  Device* d = FindDevice(handle);
  DeviceK6* k = d == nullptr ? nullptr : &gDevK6[Index(d)];
  if (k == nullptr || !k->have_f || k->torn) {
    Say("teardown", "not an OWNED device with a function");
    return false;
  }
  // 1. Bus mastering off, read back (the read completes the write), first:
  // with it off the function issues no DMA and no MSI, so it cannot raise
  // interrupt remapping faults against the entries cleared below (n5).
#if !(defined(KRAKEN_K6_NEG_BME_ON) && KRAKEN_K6_NEG_BME_ON)
  {
    // A function not answering (FFFFh), or one that does not take the
    // write (stuck), is marked gone; the teardown goes on: the IOMMU steps
    // below carry the kill's safety (the return's unmap for DMA; the IRTEs,
    // below, for interrupts).
    bool gone = false;
    StopBusMasteringOrGone(k->f, &gone);
    if (gone) MarkGone(k);
  }
#endif
  PollDmarFaults("devmem: teardown");
  // 2. Its MSI-X vectors masked, and its IRTEs made not present (each
  // invalidated and waited for). 3. Its line slot unbound (K6b, below).
#if !(defined(KRAKEN_K6_NEG_NO_MSIX_MASK) && KRAKEN_K6_NEG_NO_MSIX_MASK)
  if (GoneAt(Index(d))) {
    DisplayString("quiesce: ");
    DisplayBdf(k->f);
    DisplayString(" not answering: messages not masked at the function\n");
  } else {
    bool gone = false;
    const bool masked = MaskMsixAt(k->f, k->msix_cap, k->msix, &gone);
    if (gone) MarkGone(k);
    if (!masked) PANIC("devmem: teardown: the MSI-X mask did not read back");
  }
#endif
#if !(defined(KRAKEN_KMSI_NEG_NO_MSI_OFF) && KRAKEN_KMSI_NEG_NO_MSI_OFF)
  // 2a. Its MSI and MSI-X Enable cleared and read back (DisableMsiAndMsix):
  // an MSI function has no vector mask the kill could set, and its next
  // owner must not inherit a message left on. Then the MSI vector's mask
  // bit cleared, so that it does not inherit a storm mask either.
  if (!MsiOffReadBack(k)) PANIC("devmem: teardown: MSI or MSI-X Enable, or the MSI mask bit, did not read back 0");
#endif
#if !(defined(KRAKEN_K6_NEG_NO_IRTE_CLEAR) && KRAKEN_K6_NEG_NO_IRTE_CLEAR)
  {
    // Submit and the IRT's allocator (DmarRemapInterrupt's irt_next) are
    // under the IOMMU's lock (dmar_x64.cc Submit).
    DmarHold dmar;
    DmarClearIrtes(k->f);
  }
#endif
  // 3. Its line slot, if it has one, unbound: closure {0, 0} (line_x64.h,
  // K6b: the bind lock, then one 16-byte store, from any CPU).
  if (k->line != 0) LineUnbind(reinterpret_cast<LineSlot*>(k->line));
  // 4. The device's translation domain: its IOTLB invalidated, and waited for,
  // so that no DMA translated under the old mappings completes after this.
  // The range is the domain's whole prepared range (DmarPrepareRange: the
  // pool), which holds every mapping devmem ever makes for it (n4).
  {
    DmarHold dmar;
    DmarFlushDomain(d->domain);
    // Interrupts from a function that ignores the masks are blocked only by
    // remapping (IRTEs not present, step 2) with compatibility format off.
    if (!DmarIrBlocking(d->domain)) PANIC("devmem: teardown: interrupt remapping off, or compatibility format allowed");
  }
  PollDmarFaultsIfAny("devmem: teardown, after the flush");
#if defined(KRAKEN_KMSI_SELFTEST) && KRAKEN_KMSI_SELFTEST
  if (gDevMemTeardownProbe != nullptr) gDevMemTeardownProbe(handle);  // a re-arm between step 2a and TORN
#endif
  {
    Locked lock;
    // TORN := 1 by XCHG, a locked instruction (its LOCK is implied with a
    // memory operand: SDM Vol. 1 7.3.1.2): the reads and writes after it,
    // step 2b's configuration reads and writes included, are not reordered
    // with it (Vol. 3A 11.2.2), and locked instructions wait for every
    // earlier access and drain the store buffer (Vol. 3A 11.2.5). Paired
    // with rebind's MFENCE before its read of TORN (LineAfterSwap): of the
    // re-arm's Message Control write and this store, the later one sees the
    // other (store buffering, forbidden on both sides by the fence and the
    // locked instruction). No C++ memory-model argument.
    // The XCHG is ord_x64.asm's Xchg8 (one locked byte exchange).
    static_assert(sizeof(k->torn) == 1, "TORN is one byte");
    Xchg8(reinterpret_cast<uint8_t*>(&k->torn), 1);
  }
#if !(defined(KRAKEN_KMSI_NEG_NO_MSI_OFF) && KRAKEN_KMSI_NEG_NO_MSI_OFF) && \
    !(defined(KRAKEN_KMSI_NEG_NO_STEP2B) && KRAKEN_KMSI_NEG_NO_STEP2B)
  // 2b. After TORN, MSI off once more, read back: a re-arm that read TORN
  // clear wrote Message Control before the store above, so before this.
  if (!MsiOffReadBack(k)) PANIC("devmem: teardown: MSI or MSI-X Enable, or the MSI mask bit, did not read back 0 after TORN");
#endif
#if !(defined(KRAKEN_KMSI_NEG_NO_STEP2B) && KRAKEN_KMSI_NEG_NO_STEP2B)
  // 3b. After TORN, the line unbound once more: a rebind that read TORN
  // clear swapped its closure in before the store above (line_x64.h).
  if (k->line != 0) LineUnbind(reinterpret_cast<LineSlot*>(k->line));
#endif
  AssertTornNotMastering();
  return true;
}

#if KRAKEN_DOMAINS_OPASS
namespace {
void PassDeclsLapse(uint64_t i);
bool ReturnedLapse(uint64_t q, uint64_t was);
}  // namespace
extern "C" KRAKEN_SCC_ABI void DevGenStore(uint16_t* p, uint16_t v);  // pass_x64.asm
// The return's bump, under the device's lock: one 16-bit MOV store (pass_x64.asm).
#define KRAKEN_DEV_GEN_BUMP(i) DevGenStore(&gDevGen[i], static_cast<uint16_t>(gDevGen[i] + 1));
#define KRAKEN_PASS_DECLS_LAPSE(i) PassDeclsLapse(i);
#define KRAKEN_PASS_RETURNED_LAPSE(q, was) \
  if (ReturnedLapse(q, was)) break;        \
  if (((was) & KRAKEN_LEND_FREE_FIELD) == (kLendFree | kLendReturned)) continue;
#else
// The return's bump, under the device's lock: one 16-bit MOV store (dom_ord_x64.asm).
#define KRAKEN_DEV_GEN_BUMP(i) DomStore16(&gDevGen[i], static_cast<uint16_t>(gDevGen[i] + 1));
#define KRAKEN_PASS_DECLS_LAPSE(i)
#define KRAKEN_PASS_RETURNED_LAPSE(q, was)
#endif

// DevMemReturn's steps; with nearest_of (K6b, the kill's return) the target
// is chosen at step 4 instead: the nearest ALIVE ancestor of nearest_of.
static bool ReturnImpl(uint64_t handle, uint64_t target, const DomRecord* nearest_of) {
  Device* d = FindDevice(handle);
  const DeviceK6* k = d == nullptr ? nullptr : &gDevK6[Index(d)];
  if (k == nullptr || !k->torn || !k->have_f || (target == 0 && nearest_of == nullptr) || (!GoneAt(Index(d)) && BusMasteringOn(k->f))) {
    Say("return", "not a TORN device with bus mastering off, or no target");
    return false;
  }
  const uint64_t i = Index(d);
#if defined(KRAKEN_K6_NEG_OWNER_FIRST) && KRAKEN_K6_NEG_OWNER_FIRST
  if (nearest_of != nullptr) {  // a kill's return: the target it will publish at step 4 (K6b c2: the owner-last control)
    DomK6Lock();
    target = DomK6NearestAlive(nearest_of);
    DomK6Unlock();
  }
  PublishOwner(i, target);  // the negative control: the owner first
#endif
  // (1) Unmap: every mapping of d's buffers (enforced and vouched),
  // and every mapping FOR d of the other devices' buffers, each device's
  // list under its own lock (one device lock at a time: the order is a
  // device's lock, then gLock, then gDmarLock); then the creations, under
  // gLock. Each DmarUnmap waits for its invalidation (one per range, not
  // batched: a cost, not an order, difference).
  for (uint64_t e = 0; e < gDeviceCount; ++e) {
    Device* x = &gDevices[e];
    Hold hold(&x->lock);
    for (uint64_t q = x->buffers; q != 0; q = *Below(q, kLendNextBelow)) {
#if defined(KRAKEN_K6_NEG_KEEP_VOUCHED) && KRAKEN_K6_NEG_KEEP_VOUCHED
      // The negative control: the device's vouched mappings stay (the vouched unmap undone).
      if (x == d && (StateWord(q) & kLendVouched) != 0) continue;
#endif
      UnmapLendableWhere(q, [&](const Mapping& m) { return x == d || m.dev == handle; });
      if (x == d KRAKEN_LEND_TEARDOWN_ZERO(q)) RecordAt(q)->lent_to = 0;  // the unmap above runs on every buffer
    }
  }
  {
    Locked lock;
    for (uint64_t n = 0; n < gRecordCount; ++n) {
      Record& rec = gRecords[n];
      for (Mapping& m : rec.map) {
        if (m.live && (m.dev == handle || rec.created_for == handle)) {
          UnmapRange(DomainOf(m.dev), rec.base, rec.base + rec.bytes);
          m.live = false;
        }
      }
    }
  }
  if (GoneAt(i)) {
    PollDmarFaultsIfAny("devmem: return, after the unmap");
    AssertGoneUnmapped(handle);
  }
  KRAKEN_K6_PROBE(1, i);
  {
    Hold hold(&d->lock);
    // (2) The bump (16 bits, wrapping; equality only).
#if !(defined(KRAKEN_K6_NEG_NO_BUMP) && KRAKEN_K6_NEG_NO_BUMP)
    KRAKEN_DEV_GEN_BUMP(i)
#endif
    // The pass declarations of the old owner lapse with the bump: the new
    // owner declares its own (devmem_x64.h, the pass routines).
    KRAKEN_PASS_DECLS_LAPSE(i)
    KRAKEN_K6_PROBE(2, i);
    // (3) Reclaim: lent and handed-out buffers of d to free, at the current
    // cycle. Reservations stay (devmem_x64.h). A buffer handed back to the
    // old owner (Free with the returned bit) loses the bit: the new owner
    // may not reclaim it.
    // The leaves store a state word with no lock, so a holder's
    // take_back or unmap may race this CAS; re-read until the buffer is free
    // or the swap took (each failure means the word changed under us).
    for (uint64_t q = d->buffers; q != 0; q = *Below(q, kLendNextBelow)) {
      for (;;) {
        uint64_t was = StateWord(q);
        uint64_t state = was & KRAKEN_LEND_STATE_FIELD;
        KRAKEN_PASS_RETURNED_LAPSE(q, was)
        if ((state != kLendLent && state != kLendHandedOut) || SetState(q, was, kLendFree)) break;
      }
    }
    KRAKEN_K6_PROBE(3, i);
  }
  // (4) Publish the owner LAST. The kill's return (K6b)
  // chooses the target here, under the give mutex that step 1's DYING stamp
  // holds: a kill of the chosen ancestor either stamped it before (it is not
  // chosen) or stamps it after the publish, and then its step 2 finds the
  // device OWNED by it and tears it down itself.
  if (nearest_of != nullptr) {
    DomK6Lock();
    target = DomK6NearestAlive(nearest_of);
    PublishOwner(i, target);
    DomK6Unlock();
  } else {
    PublishOwner(i, target);
  }
  KRAKEN_K6_PROBE(4, i);
  return true;
}

bool DevMemReturn(uint64_t handle, uint64_t target) { return ReturnImpl(handle, target, nullptr); }

namespace {
// The kill-device lock (K6b): a kill's scan and teardowns, and a kill's
// returns, one at a time. Order: it, then the give mutex, then a device's
// lock, then gLock, then gDmarLock. A line slot's bind lock (LineUnbind,
// teardown step 3; SccRtRebind) is a leaf: teardown takes it with at most
// this lock held, never under gLock or gDmarLock, and rebind holds it with
// interrupts masked on the line's CPU (K6b c2).
uint32_t gK6KillLock = 0;
}  // namespace

#if defined(KRAKEN_DEVMEM_SELFTEST) && KRAKEN_DEVMEM_SELFTEST
void (*gDevMemKillProbe)(DomRecord* d) = nullptr;
#endif

void DevMemKillTeardown(DomRecord* d) {
  Hold kill(&gK6KillLock);
  for (uint64_t i = 0; i < gDeviceCount; ++i) {
    DeviceK6* k = &gDevK6[i];
    if (!DomK6InSubtree(d, OwnerName(i)) || Load8(reinterpret_cast<const uint8_t*>(&k->torn)) != 0) continue;
    // Only DevMemReturn (which needs a function) and the self-test's
    // DevMemSetOwner (which refuses a function-less device) give a device a
    // non-root owner, and the root is never killed: unreachable.
    if (!k->have_f) PANIC("devmem: kill: a function-less device owned by a killed domain (M2)");
#if defined(KRAKEN_K6_NEG_STALE_TARGET) && KRAKEN_K6_NEG_STALE_TARGET
    DomK6Lock();  // the negative control: the target chosen now, at teardown
    k->stale_target = DomK6NearestAlive(d);
    DomK6Unlock();
#endif
    if (!DevMemTeardown(gDevices[i].handle)) PANIC("devmem: kill: teardown refused");
    OrdStore64(&k->tearer, DomNameOf(d));  // read lock-free by DevMemNamesDomain
  }
}

void DevMemKillReturn(DomRecord* d) {
#if defined(KRAKEN_DEVMEM_SELFTEST) && KRAKEN_DEVMEM_SELFTEST
  if (gDevMemKillProbe != nullptr) gDevMemKillProbe(d);
#endif
  Hold kill(&gK6KillLock);
  const uint64_t name = DomNameOf(d);
#if KRAKEN_DOMAINS_OPASS
  // Before any device return, on every kill: the buffers the killed
  // subtree held or was passed go to their makers' reservations, and its
  // declarations lapse (devmem_x64.h, the pass routines).
  DevMemPassSweep(d);
#endif
  for (uint64_t i = 0; i < gDeviceCount; ++i) {
    DeviceK6* k = &gDevK6[i];
    if (k->tearer != name) continue;
#if !(defined(KRAKEN_DEVMEM_SELFTEST) && KRAKEN_DEVMEM_SELFTEST) && \
    !(defined(KRAKEN_K6_PROD_RETURN) && KRAKEN_K6_PROD_RETURN)
    // K6b c2: no
    // production device return before (f). Unreachable: no production path
    // gives a device a non-root owner (no grant; DevMemSetOwner is the
    // self-test's), and the root is never killed. K6_PROD_RETURN=1 is (f)'s.
    PANIC("K6: a production device return before (f) (K6_PROD_RETURN=0)");
#endif
    OrdStore64(&k->tearer, 0);
#if defined(KRAKEN_K6_NEG_STALE_TARGET) && KRAKEN_K6_NEG_STALE_TARGET
    bool ok = ReturnImpl(gDevices[i].handle, k->stale_target, nullptr);
#else
    bool ok = ReturnImpl(gDevices[i].handle, 0, d);
#endif
    if (!ok) PANIC("devmem: kill: the return refused");
  }
}

bool DevMemSetLine(uint64_t handle, uint64_t slot) {
  Locked lock;
  Device* d = FindDevice(handle);
  if (d == nullptr || slot == 0) return false;
  gDevK6[Index(d)].line = slot;
  return true;
}

uint64_t DevMemLineDevice(uint64_t slot) {
  Locked lock;
  for (uint64_t i = 0; i < gDeviceCount; ++i) {
    if (gDevK6[i].line == slot) return gDevices[i].handle;
  }
  return 0;
}

// 0 for a line with no device (the timer line, the self-tests' lines): the
// line rebind (r4) reads 0 as the root, which binds those lines in stage 1.
uint64_t DevMemLineOwner(uint64_t slot) {
  uint64_t dev = DevMemLineDevice(slot);
  const Device* d = dev == 0 ? nullptr : FindDevice(dev);
  return d == nullptr ? 0 : OwnerName(Index(d));
}

bool DevMemMakerSameOwner(uint64_t dev, uint64_t q) {
  const Device* d = FindDevice(dev);
  if (d == nullptr || FindLendable(q) == nullptr) return true;  // the routine's own refusal follows
  return OwnerName(Index(OwnerOf(q))) == OwnerName(Index(d));
}

bool DevMemGrant(uint64_t handle, uint64_t from, uint64_t to) {
  Device* d = FindDevice(handle);
  if (d == nullptr) return false;
  const uint64_t i = Index(d);
  DeviceK6* k = &gDevK6[i];
  // Order (above): the give mutex, then the device's lock. The kill's step-1
  // stamp (and StampSubtree's) is under the give mutex, so `from` and `to`
  // stay ALIVE until the publish: no kill tears the device down meanwhile
  // (a kill of `from` or of an ancestor stamps `from` first).
  DomK6Lock();
  bool ok;
  {
    Hold hold(&d->lock);
    const uint64_t raw = OrdLoad64(&gDevOwner[i]);  // 0: the root's
    ok = k->have_f && Load8(reinterpret_cast<const uint8_t*>(&k->torn)) == 0 && !(GoneAt(i) && SayQuarantined(k->f)) &&  // TORN, then gone (MarkGone)
         (raw != 0 ? raw : RootName()) == from && DomK6Alive(from) && DomK6StrictDescendant(from, to) && DomK6Alive(to);
    for (uint64_t q = d->buffers; ok && q != 0; q = *Below(q, kLendNextBelow)) {
      uint64_t st = StateWord(q) & KRAKEN_LEND_STATE_FIELD;
      if (st == kLendLent || st == kLendHandedOut KRAKEN_LEND_LIVE_PASS(st)) ok = false;  // a live buffer
    }
    if (ok) {
      // K6b c2b: a CAS on the raw word read above (not PublishOwner: the
      // device is OWNED, so there is no torn flag to clear, and the grantor
      // word is left as it is until a later slot records it), under gLock as
      // well, so that the commits under gLock (create, map) are ordered
      // against it. A word changed since the read fails the grant.
      Locked lock;
      uint64_t want = raw;
      ok = ::Cas64(&gDevOwner[i], want, to) == want;
    }
  }
  DomK6Unlock();
  return ok;
}

uint16_t DevMemGen(uint64_t handle) {
  Device* d = FindDevice(handle);
  return d == nullptr ? 0 : static_cast<uint16_t>(KRAKEN_DEV_GEN_LOAD(d - gDevices));
}

uint64_t DevMemOwner(uint64_t handle) {
  Device* d = FindDevice(handle);
  return d == nullptr ? 0 : OwnerName(Index(d));
}

bool DevMemIsTorn(uint64_t handle) {
  Locked lock;
  Device* d = FindDevice(handle);
  return d != nullptr && gDevK6[Index(d)].torn;
}

#if defined(KRAKEN_DEVMEM_SELFTEST) && KRAKEN_DEVMEM_SELFTEST
void DevMemSetGen(uint64_t handle, uint16_t gen) {
  Device* d = FindDevice(handle);
  if (d == nullptr) PANIC("DevMemSetGen: not a device");
  Hold hold(&d->lock);
  DomStore16(&gDevGen[d - gDevices], gen);
}

void DevMemSetOwner(uint64_t handle, uint64_t name) {
  Device* d = FindDevice(handle);
  if (d == nullptr) PANIC("DevMemSetOwner: not a device");
  // K6b: a function-less device stays the root's (kill could not tear it down).
  if (!gDevK6[d - gDevices].have_f && name != RootName()) PANIC("DevMemSetOwner: a function-less device stays the root's");
  Locked lock;
  OrdStore64(&gDevOwner[d - gDevices], name);
}

uint64_t DevMemLendState(uint64_t q) {
  return FindLendable(q) == nullptr ? ~uint64_t{0} : StateWord(q) & KRAKEN_LEND_STATE_FIELD;
}
#endif

// K-MSI (devmem_x64.h): without the devmem lock, which rebind, under its
// bind lock with interrupts masked, does not take; the line words are set
// at boot.
bool DevMemLineTornNow(uint64_t slot) {
  for (uint64_t i = 0; i < gDeviceCount; ++i) {
    if (gDevK6[i].line == slot) {
      // One byte load (MOV), after the caller's MFENCE (LineAfterSwap): no
      // load or store after MFENCE is globally visible before every one
      // before it (SDM Vol. 2B MFENCE), so this read follows the re-arm's
      // Message Control write and the closure's store.
      // The load is ord_x64.asm's Load8 (one MOVZX); the caller's MFENCE is
      // its OrdMfence.
      return Load8(reinterpret_cast<const uint8_t*>(&gDevK6[i].torn)) != 0;
    }
  }
  return false;
}
#endif  // KRAKEN_DOMAINS_K6

#if KRAKEN_DOMAINS_OPASS
#if defined(KRAKEN_PASS_SKIP_AUDIT) && KRAKEN_PASS_SKIP_AUDIT
#define KRAKEN_PASS_AUDIT 1
#else
#define KRAKEN_PASS_AUDIT 0
#endif
namespace {
// The pass routines' ordering instructions are the routines of
// pass_x64.asm (NASM; each one's instructions and their SDM cites are
// there): a MOV load or store of a quadword, LOCK CMPXCHG, XCHG, LOCK XADD,
// and pass_n's publishing swap with its ALIVE re-test. Every word they
// touch is a naturally aligned uint64_t.
}  // namespace
extern "C" {
KRAKEN_SCC_ABI uint64_t DevPassLoad(const uint64_t* p);
KRAKEN_SCC_ABI void DevPassStore(uint64_t* p, uint64_t v);
KRAKEN_SCC_ABI uint64_t DevPassCas(uint64_t* p, uint64_t* expected, uint64_t now);
KRAKEN_SCC_ABI uint64_t DevPassXchg(uint64_t* p, uint64_t v);
KRAKEN_SCC_ABI uint64_t DevPassXAdd(uint64_t* p, uint64_t v);
KRAKEN_SCC_ABI uint64_t DevPassPublish(uint64_t* p, uint64_t was, uint64_t now, uint64_t hdr);
KRAKEN_SCC_ABI uint64_t DevGenLoad(const uint16_t* p);
}  // extern "C"
namespace {
uint64_t Load64(const uint64_t* p) { return DevPassLoad(p); }
void Store64(uint64_t* p, uint64_t v) { DevPassStore(p, v); }
bool Cas64(uint64_t* p, uint64_t* expected, uint64_t now) { return DevPassCas(p, expected, now) != 0; }
uint64_t Xchg64(uint64_t* p, uint64_t v) { return DevPassXchg(p, v); }
uint64_t XAdd64(uint64_t* p, uint64_t v) { return DevPassXAdd(p, v); }
// SetState that also clears `clear` (non-state bits of the low word, e.g.
// kLendReturned): the only writer that drops a bit SetState keeps.
bool SetStateClear(uint64_t q, uint64_t was, uint64_t state, uint64_t clear) {
  uint64_t now = (was & 0xFFFFFFFF & ~KRAKEN_LEND_STATE_FIELD & ~clear) | state |
                 OrdLoad64(&gLendCycle);
  return Cas64(Below(q, kLendStateBelow), &was, now);
}
}  // namespace
// The record ends below the cells' last cache line (q - 64 to q - 1), which
// holds the kernel's words right below the cells, the pass record included.
static_assert(sizeof(LendRecord) <= 4096 - 64 && kLendPassKBelow + 8 <= 64 && kLendPassKBelow > kLendNextBelow,
              "the lend record and the words below the cells");
static_assert(kLendMaxCells - 1 <= kLendPassKMask, "the pass record holds every cell count");
#if defined(KRAKEN_DEVMEM_SELFTEST) && KRAKEN_DEVMEM_SELFTEST
uint64_t DevMemLendWord(uint64_t q) { return FindLendable(q) == nullptr ? ~uint64_t{0} : StateWord(q); }
void DevMemSetLendWord(uint64_t q, uint64_t word) {
  if (FindLendable(q) == nullptr) PANIC("DevMemSetLendWord: not a buffer's cells");
  OrdStore64(Below(q, kLendStateBelow), word);
}
#endif

/* The pass routines, slots 39-46 (runtime_x64.h; the states: devmem_x64.h).
   The owner's driver passes a Free buffer to a consumer domain C (pass_n),
   C takes it (accept_vol, or accept_own on an enforced device) and gives it
   back, contents kept (handback) or zeroed onto the maker's reservations
   (release); the owner may take back a pass not yet accepted (unpass) and,
   on an enforced device, re-take a handed-back buffer as its own once
   (reclaim). The owner caps the buffers C may hold of a device (kdecl): a
   pass to a consumer with no declaration is refused. Vouched buffers change
   state with no lock (the state word's compare-and-swap decides); enforced
   ones under the maker's lock wherever a mapping is read. A refusal is the
   routine's `else` result; release and handback, whose caller holds the
   buffer, end the unit on a word that is not a buffer it holds. */
namespace {
constexpr uint64_t kPassDecls = 8;
// A device's declarations. holder1 is the entry's tag: the consumer's
// record index + 1 | the device's generation << 40 (0 = unused). capheld
// is cap << 40 | incarnation << 24 | held. Only the device's lock writes a
// tag or an incarnation: a new entry stores capheld (a new incarnation,
// held 0), then the tag; a lapse (the device's return, the consumer's
// kill) stores tag 0, then capheld (the next incarnation, cap 0, held 0).
// A credit moves by compare-and-swap on capheld within the incarnation
// read under the entry's tag, so it never lands on another entry: a
// capheld read after a lapse is followed by a tag that is not the one
// matched (tags do not come back: the generation is in the tag, and a
// killed consumer is never declared again). The incarnation's 16 bits
// would have to wrap between two loads of one routine.
struct PassDecl {
  uint64_t holder1;
  uint64_t capheld;
};
static_assert(sizeof(PassDecl) == 16 && alignof(PassDecl) == 8 && __builtin_offsetof(PassDecl, capheld) == 8,
              "an entry's two words, each an aligned quadword (pass_x64.asm)");
static_assert(kLendStateBelow % 8 == 0 && kLendPassKBelow % 8 == 0, "q is page-aligned: the words below it are aligned");
PassDecl gPassDecl[kDevMemDevices][kPassDecls];
constexpr uint64_t kHeldMask = 0xFFFFFF, kCapShift = 40, kIncShift = 24, kIncMask = uint64_t{0xFFFF} << kIncShift;
constexpr uint64_t kDeclGenShift = 40, kDeclHolderMask = (uint64_t{1} << kDeclGenShift) - 1;
uint64_t DeclTag(uint64_t holder, uint64_t gen) { return (holder + 1) | gen << kDeclGenShift; }
// A device's orphan count: the credits of live passes whose entry lapsed
// (a lapse adds the entry's held count; an exit whose credit's return
// misses its entry takes 1 off, under the device's lock). With the entries, held over all entries +
// orphan >= the device's live passes (its buffers Passed or Held): a pass's
// credit is taken before the swap that makes it and given back after the
// swap that ends it. The kill's sweep and DevMemPassNames read the entries
// and this count under the device's lock, which every lapse holds from its
// exchange to its add, and skip the device's buffers when no credit is left
// that could be a pass of theirs.
uint64_t gPassOrphan[kDevMemDevices];
// An exit's credit that missed its entry: off the orphan count, under the
// device's lock. A lapse holds the lock from its exchange to its add, so
// the lapse that ended the credit's entry (its tag cleared or its
// incarnation moved on, both under the lock) has added the credit by then:
// the count never goes below 0. No caller holds the lock.
void OrphanDown(Device* o) {
  Hold hold(&o->lock);
  const uint64_t old = XAdd64(&gPassOrphan[Index(o)], ~uint64_t{0});
#if KRAKEN_PASS_AUDIT
  if (old == 0) PANIC("devmem: pass audit: an exit's credit missed its entry with the orphan count at 0");
#else
  (void)old;
#endif
}
#if defined(KRAKEN_DEVMEM_SELFTEST) && KRAKEN_DEVMEM_SELFTEST
#define KRAKEN_PASS_PROBE(n) \
  if (gDevMemPassProbe != nullptr) gDevMemPassProbe(n);
#else
#define KRAKEN_PASS_PROBE(n)
#endif

uint64_t StateWordAcquire(uint64_t q) { return Load64(Below(q, kLendStateBelow)); }
uint64_t PassKWord(uint64_t q) { return Load64(Below(q, kLendPassKBelow)); }
void SetPassK(uint64_t q, uint64_t v) { Store64(Below(q, kLendPassKBelow), v); }
uint64_t Holder(uint64_t was) { return was >> kLendCycleShift; }
uint64_t Cycle() { return OrdLoad64(&gLendCycle); }
// The device's generation: a 16-bit MOVZX load (pass_x64.asm). A stale
// read is safe both ways: a credit taken under a stale tag is refused by
// its swap on capheld (the lapse moved the incarnation on, under the lock
// that bumps the generation), and the pass record's generation is compared
// with this one again at the pass's end (GenStale).
uint64_t Gen(const Device* o) { return DevGenLoad(&gDevGen[Index(o)]); }

// was -> state, the high half `high` (a holder << 32, or the cycle), the
// low half's other bits kept, plus `add`.
uint64_t PassNow(uint64_t was, uint64_t state, uint64_t high, uint64_t add) {
  return (was & 0xFFFFFFFF & ~kLendStateField) | state | add | high;
}
bool PassCas(uint64_t q, uint64_t was, uint64_t state, uint64_t high, uint64_t add) {
  return Cas64(Below(q, kLendStateBelow), &was, PassNow(was, state, high, add));
}
// pass_n's publishing swap and its ALIVE re-test in one routine
// (DevPassPublish): LOCK CMPXCHG on q's state word (was to now), then a
// load of the low byte of the consumer's hdr, its state (no fence).
static_assert(__builtin_offsetof(DomRecord, hdr) == 0 && sizeof(DomRecord::hdr) == 8,
              "a record's name is the address of its hdr, whose low byte is its state");
bool PassPublish(uint64_t q, uint64_t was, uint64_t now, uint64_t consumer, bool* alive) {
  const uint64_t r = DevPassPublish(Below(q, kLendStateBelow), was, now, consumer);
  *alive = (r >> 8 & 0xFF) == kDomAlive;
  return (r & 1) != 0;
}

// The lock, taken only if `take` (an enforced buffer's maker lock).
struct HoldIf {
  HoldIf(uint32_t* l, bool take) : l_(take ? l : nullptr) {
    if (l_ != nullptr) SpinAcquire32(l_);
  }
  ~HoldIf() {
    if (l_ != nullptr) SpinRelease32(l_);
  }
  uint32_t* l_;
};

// The caller's HOME, after the park of a doomed caller.
uint64_t PassHome() { return CallerHome(ParkIfDoomed()); }

// The owner's call on its buffer q: the buffer's record and maker, or null
// unless q is a buffer's cells, the caller is its maker's owner and the
// maker is not torn down.
// With nbytes (pass_n), also null unless nbytes / 8 <= q's cell count (as
// nbytes <= 8 * cells + 7: cells < 2^40), the count read by LendFindCells.
Device* OwnedMaker(uint64_t q, uint64_t home, uint64_t nbytes = 0) {
  const uint64_t cells = LendFindCells(q);  // 0: not a buffer (the cell count: LendPublish's, never rewritten)
  if (cells == 0 || nbytes > 8 * cells + 7) return nullptr;
  Device* o = OwnerOf(q);
  if (OwnerName(Index(o)) != home || Load8(reinterpret_cast<const uint8_t*>(&gDevK6[Index(o)].torn)) != 0) return nullptr;
  return o;
}

// The entry tagged `tag` and its capheld as read under that tag (the tag
// re-read after capheld), or null.
PassDecl* FindDecl(const Device* o, uint64_t tag, uint64_t* w) {
  for (PassDecl& e : gPassDecl[Index(o)]) {
    if (Load64(&e.holder1) != tag) continue;
    *w = Load64(&e.capheld);
    return Load64(&e.holder1) == tag ? &e : nullptr;
  }
  return nullptr;
}

// One more buffer held under `tag` of o, within its cap; false if none is
// declared, the cap is reached or the entry lapsed meanwhile.
bool TakeCredit(const Device* o, uint64_t tag) {
  uint64_t w;
  PassDecl* e = FindDecl(o, tag, &w);
  if (e == nullptr) return false;
  const uint64_t inc = w & kIncMask;
  KRAKEN_PASS_PROBE(2)
  do {
    if ((w & kIncMask) != inc || (w & kHeldMask) >= w >> kCapShift) return false;
  } while (!Cas64(&e->capheld, &w, w + 1));
  return true;
}
// The credit back to the entry it was taken from, if that is still there
// (true); false after a lapse (the credit is in the orphan count) or at
// held 0.
bool ReturnCredit(const Device* o, uint64_t tag) {
  uint64_t w;
  PassDecl* e = FindDecl(o, tag, &w);
  if (e == nullptr) return false;
  const uint64_t inc = w & kIncMask;
  KRAKEN_PASS_PROBE(3)
  do {
    if ((w & kIncMask) != inc || (w & kHeldMask) == 0) return false;
  } while (!Cas64(&e->capheld, &w, w - 1));
  return true;
}
// An exit's credit: back to its entry, or off the orphan count.
void CreditBack(Device* o, uint64_t tag) {
  if (!ReturnCredit(o, tag)) OrphanDown(o);
}
// The pass's tag, from its record (the holder in the state word, the
// generation in pass_k).
uint64_t PassTag(uint64_t q, uint64_t was) {
  return DeclTag(Holder(was), (PassKWord(q) & kLendPassGenMask) >> kLendPassGenShift);
}
// Under the lock of device i: the entry lapses (tag 0, then the next
// incarnation with cap and held 0, by one exchange that also reads the held
// count it ends: a credit swap of the old incarnation lands before it or
// fails), and the credits it held join the orphan count.
void DeclLapse(PassDecl* e, uint64_t i) {
  Store64(&e->holder1, 0);
  const uint64_t w = Load64(&e->capheld);
  const uint64_t old = Xchg64(&e->capheld, ((w & kIncMask) + (uint64_t{1} << kIncShift)) & kIncMask);
  KRAKEN_PASS_PROBE(8)
  XAdd64(&gPassOrphan[i], old & kHeldMask);
}

// No mapping of q's but, on a vouched buffer, its maker's own map[0] (an
// enforced buffer passes only unmapped). Enforced: under o->lock.
bool OnlyMakerMapping(const LendRecord* r, uint64_t was) {
  for (uint64_t m = 0; m < kDevMemMapsPerAlloc; ++m) {
    if (r->map[m].live && !(m == 0 && (was & kLendVouched) != 0)) return false;
  }
  return true;
}

// The buffer goes to its maker's reservations (ln_new hands it out again,
// re-mapping a vouched one): only after the swap to Reserved won. Its cells
// are zeroed first, and then o->lock taken, by one NASM routine
// (LendDropZeroAcquire); the links are written under the lock (A-LOCK).
void ZeroAndRelink(Device* o, uint64_t q) {
  LendDropZeroAcquire(q, &o->lock);
  Held hold(&o->lock);
  RecordAt(q)->reserved_next = o->reserved;
  o->reserved = q;
}

// Held or Passed -> Reserved, the whole low word reset (RETURNED cleared),
// then pass_k 0, the cells zeroed and relinked, the holder's credit returned.
// Nothing is written before the swap wins: a Passed buffer's swap can lose
// to the consumer's accept, and the consumer then writes the cells. After
// the swap the buffer is Reserved and on no list, so no other routine
// reads or writes it until the relink.
bool DropToReserved(Device* o, uint64_t q, uint64_t was) {
  uint64_t now = (was & (kLendTag | kLendDeviceMask | kLendVouched)) | kLendReserved | Cycle();
  if (!Cas64(Below(q, kLendStateBelow), &was, now)) return false;
  const uint64_t tag = PassTag(q, was);
  SetPassK(q, 0);  // below the cells (Store64), outside the range zeroed next
  ZeroAndRelink(o, q);
  CreditBack(o, tag);
  return true;
}

// The pass record's generation is not the maker's: the device was returned
// since the pass (the return unmapped every buffer of it, a vouched one's
// maker mapping too), so the buffer cannot go back Free.
bool GenStale(const Device* o, uint64_t q) {
  return (PassKWord(q) & kLendPassGenMask) >> kLendPassGenShift != Gen(o);
}

// Back to the owner, contents kept: Free, or Free|RETURNED on an enforced
// buffer (one reclaim may then re-take it). pass_k is left as it is: a
// swap that loses (to the consumer's accept) must not change the record
// the holder's handback reads, and a swap that wins publishes Free, after
// which only a new pass writes pass_k, before its own publishing swap. The
// routines read pass_k only after an acquire load saw a pass state, so a
// Free buffer's old record is never read.
bool BackToOwner(Device* o, uint64_t q, uint64_t was) {
  const uint64_t tag = PassTag(q, was);  // read before the swap: a new pass may write pass_k after it
  if (!PassCas(q, was, kLendFree, Cycle(), (was & kLendVouched) != 0 ? 0 : kLendReturned)) return false;
  CreditBack(o, tag);
  return true;
}

// The consumer's accept: w Passed to the caller's HOME, k exact.
uint64_t Accept(uint64_t w, uint64_t nbytes, bool own) {
  const uint64_t me = DomRecordIndex(PassHome());
  // 0: not a buffer (the cell count: LendPublish's, never rewritten). The
  // bound (nbytes / 8 > cells, as nbytes > 8 * cells + 7: cells < 2^40) is
  // tested here, so neither the count nor k is live across the next call.
  const uint64_t cells = LendFindCells(w);
  if (cells == 0 || nbytes > 8 * cells + 7) return 0;
  const uint64_t was = StateWordAcquire(w);  // before pass_k is read
  const uint64_t k = nbytes / 8;
  if ((was & kLendStateField) != kLendPassed || Holder(was) != me || nbytes % 8 != 0 || k == 0 ||
      k != (PassKWord(w) & kLendPassKMask)) {
    return 0;
  }
  // accept_own gives the consumer the buffer as its own: no device may
  // reach it, which only an enforced buffer passed unmapped guarantees.
  if (own && (was & kLendVouched) != 0) return 0;
  return PassCas(w, was, kLendHeld, was & kLendCycleMask, 0) ? w : 0;
}

// The holder's routine (release, handback) on q: q's maker, or the unit ends.
Device* HeldMaker(uint64_t slot, uint64_t q, uint64_t* was) {
  const uint64_t me = DomRecordIndex(PassHome());
  if (FindLendable(q) == nullptr) LendFault(slot, "not the cells of a lendable buffer");
  *was = StateWordAcquire(q);
  if ((*was & kLendStateField) != kLendHeld || Holder(*was) != me) LendFault(slot, "not a buffer the caller holds");
  return OwnerOf(q);
}
}  // namespace

extern "C" {
KRAKEN_SCC_ABI uint64_t SccRtDomKdecl(uint64_t dev, uint64_t h, uint64_t cap) {
  const uint64_t home = PassHome();
  Device* d = FindDevice(dev);
  const DomRecord* c = DomRecordOfHandle(h);
  if (d == nullptr || c == nullptr || cap > kHeldMask || OwnerName(Index(d)) != home || DomNameOf(c) == home ||
      Load8(reinterpret_cast<const uint8_t*>(&gDevK6[Index(d)].torn)) != 0 || !DomK6Alive(DomNameOf(c))) {
    return 1;
  }
  KRAKEN_PASS_PROBE(4)
  Hold hold(&d->lock);
  // ALIVE again under the lock: a kill's sweep lapses this device's entries
  // under the same lock after its stamp, so either it sees the entry stored
  // below or this test sees the stamp.
  if (!DomK6Alive(DomNameOf(c))) return 1;
  // The generation under the lock: the return bumps it and lapses the
  // entries under the same lock.
  const uint64_t tag = DeclTag(DomRecordIndex(DomNameOf(c)), Gen(d));
  // The caps of all consumers together stay within the buffers the device
  // has made, so that a consumer holding its whole cap never takes from
  // what the others were promised.
  uint64_t made = 0, sum = cap;
  for (uint64_t q = d->buffers; q != 0; q = *Below(q, kLendNextBelow)) ++made;
  PassDecl* e = nullptr;
  for (PassDecl& x : gPassDecl[Index(d)]) {
    const uint64_t h1 = Load64(&x.holder1);
    if (h1 == tag) {
      e = &x;
    } else if (h1 != 0) {
      sum += Load64(&x.capheld) >> kCapShift;
    } else if (e == nullptr) {
      e = &x;
    }
  }
  if (e == nullptr || sum > made) return 1;
  uint64_t w = Load64(&e->capheld);
  if (Load64(&e->holder1) == tag) {
    // Lowering a cap below what C holds refuses new passes only.
    while (!Cas64(&e->capheld, &w, cap << kCapShift | (w & (kIncMask | kHeldMask)))) {
    }
    return 0;
  }
  // A free entry: the next incarnation, held 0, then the tag.
  Store64(&e->capheld, cap << kCapShift | (((w & kIncMask) + (uint64_t{1} << kIncShift)) & kIncMask));
  Store64(&e->holder1, tag);
  return 0;
}

KRAKEN_SCC_ABI uint64_t SccRtDomPassN(uint64_t h, uint64_t q, uint64_t nbytes) {
  const uint64_t home = PassHome();
  Device* o = OwnedMaker(q, home, nbytes);  // null also if nbytes / 8 > the cell count
  const DomRecord* c = DomRecordOfHandle(h);
  const uint64_t k = nbytes / 8;
  if (o == nullptr || c == nullptr || DomNameOf(c) == home || nbytes % 8 != 0 || k == 0 ||
      !DomK6Alive(DomNameOf(c))) {
    return 0;
  }
  const uint64_t holder = DomRecordIndex(DomNameOf(c));
  // One generation for the credit's tag and the pass record.
  const uint64_t gen = Gen(o), tag = DeclTag(holder, gen);
  if (!TakeCredit(o, tag)) return 0;
  KRAKEN_PASS_PROBE(6)
  const bool vouched = (StateWord(q) & kLendVouched) != 0;
  bool passed, alive = false;
  {
    HoldIf hold(&o->lock, !vouched);
    const uint64_t was = StateWordAcquire(q);
    passed = (was & KRAKEN_LEND_FREE_FIELD) == kLendFree && OnlyMakerMapping(RecordAt(q), was);
    if (passed) {
      SetPassK(q, k | gen << kLendPassGenShift);
      KRAKEN_PASS_PROBE(9)
      passed = PassPublish(q, was, PassNow(was, kLendPassed, holder << kLendCycleShift, 0), DomNameOf(c), &alive);
    }
  }
  if (!passed) {
    CreditBack(o, tag);
    return 0;
  }
  KRAKEN_PASS_PROBE(1)
  // The kill's pair. PassPublish's swap is a locked instruction and its
  // ALIVE re-test a load after it (SDM Vol 3A 11.2.2: reads are not
  // reordered with locked instructions, and locked instructions have one
  // total order). C's kill stamps DYING with a locked instruction, then
  // MFENCE, then its sweep reads the entries, the orphan count and the
  // buffers' words (domain_x64.cc: StampOne and DomKill, in assembler;
  // DevMemPassSweep). A stamp before the swap in that order is seen by the
  // re-test; a stamp after it comes after the swap and after the credit's
  // take (a locked swap on capheld before it), and the sweep's reads see
  // both: the pass Passed, its credit in its entry or, after a lapse, in
  // the orphan count.
  // A pass to a dying C is taken back here if it is still Passed (the swap
  // loses if C took it or the owner's unpass did). A pass whose re-test ran
  // before the stamp is taken back by C's kill (DevMemPassSweep: Reserved,
  // the credit returned). If the kill's sweep wins first, the undo's swap
  // loses and pass_n returns q for a buffer that is now Reserved: the
  // consumer is dead and the credit came back once. This pass, published
  // after the stamp when the ALIVE test above ran before it, and its undo
  // can each make the sweep's swap lose; the sweep then reads q again.
  // Two owner threads passing one vouched buffer: the loser's pass_k store
  // may land over the winner's record (same generation, a length bounded by
  // the cells): an accept then fails or takes that length.
  if (!alive) {
    const uint64_t was = StateWordAcquire(q);
    if ((was & kLendStateField) == kLendPassed && Holder(was) == holder) {
      if (PassCas(q, was, kLendFree, Cycle(), 0)) {
        CreditBack(o, tag);
        return 0;
      }
    }
  }
  return q;
}

KRAKEN_SCC_ABI uint64_t SccRtDomAcceptVol(uint64_t w, uint64_t nbytes) { return Accept(w, nbytes, false); }
KRAKEN_SCC_ABI uint64_t SccRtDomAcceptOwn(uint64_t w, uint64_t nbytes) { return Accept(w, nbytes, true); }

KRAKEN_SCC_ABI uint64_t SccRtDomUnpass(uint64_t w, uint64_t nbytes) {
  Device* o = OwnedMaker(w, PassHome());
  if (o == nullptr) return 1;
  const uint64_t was = StateWordAcquire(w);
  if ((was & kLendStateField) != kLendPassed || nbytes % 8 != 0 || nbytes / 8 != (PassKWord(w) & kLendPassKMask)) {
    return 1;
  }
  if (GenStale(o, w)) return DropToReserved(o, w, was) ? 0 : 1;
  return BackToOwner(o, w, was) ? 0 : 1;
}

KRAKEN_SCC_ABI uint64_t SccRtDomRelease(uint64_t q) {
  uint64_t was;
  Device* o = HeldMaker(kSccRtDomRelease, q, &was);
  if (!DropToReserved(o, q, was)) LendFault(kSccRtDomRelease, kTwoThreads);
  return 0;
}

KRAKEN_SCC_ABI uint64_t SccRtDomHandback(uint64_t q) {
  uint64_t was;
  Device* o = HeldMaker(kSccRtDomHandback, q, &was);
  if (!(GenStale(o, q) ? DropToReserved(o, q, was) : BackToOwner(o, q, was))) {
    LendFault(kSccRtDomHandback, kTwoThreads);
  }
  return 0;
}

KRAKEN_SCC_ABI uint64_t SccRtDomReclaim(uint64_t q, uint64_t nbytes) {
  Device* o = OwnedMaker(q, PassHome(), nbytes);  // null also if nbytes / 8 > the cell count
  if (o == nullptr) return 0;
  // Exactly one reclaim per handback or unpass: it clears RETURNED. Not on
  // a vouched buffer (its maker's mapping stays), nor on one any device
  // maps (the result is the caller's own); read under the maker's lock.
  Hold hold(&o->lock);
  const uint64_t was = StateWordAcquire(q);
  if ((was & KRAKEN_LEND_FREE_FIELD) != (kLendFree | kLendReturned) || (was & kLendVouched) != 0 ||
      !OnlyMakerMapping(RecordAt(q), was) || nbytes % 8 != 0) {
    return 0;
  }
  return SetStateClear(q, was, kLendFree, kLendReturned) ? q : 0;
}
}  // extern "C"

// Slots 19 and 22 (ln_new, take_back) and 47 and 48 (ln_new_v, take_back_v):
// one body each (LnNewImpl, TakeBackImpl above), which refuses a device or
// buffer of the other lend mode before it changes anything.
KRAKEN_SCC_ABI uint64_t SccRtLnNew(uint64_t dev, uint64_t k) { return LnNewImpl(kSccRtLnNew, dev, k, false); }
KRAKEN_SCC_ABI uint64_t SccRtTakeBack(uint64_t token, uint64_t k) {
  return TakeBackImpl(kSccRtTakeBack, token, k, false);
}
extern "C" {
KRAKEN_SCC_ABI uint64_t SccRtLnNewV(uint64_t dev, uint64_t k) { return LnNewImpl(kSccRtLnNewV, dev, k, true); }
KRAKEN_SCC_ABI uint64_t SccRtTakeBackV(uint64_t token, uint64_t k) {
  return TakeBackImpl(kSccRtTakeBackV, token, k, true);
}
}  // extern "C"

void DevMemReportPass(uint64_t passed, uint64_t held, uint64_t returned) {
  DisplayString("devmem: pass states at the unit's end: passed ");
  DisplayUint64(passed);
  DisplayString(", held ");
  DisplayUint64(held);
  DisplayString(", free and handed back ");
  DisplayUint64(returned);
  DisplayString("\n");
}

namespace {
// The return's lapses, under d's lock right after the bump (ReturnImpl).
void PassDeclsLapse(uint64_t i) {
  for (PassDecl& e : gPassDecl[i]) {
    if (Load64(&e.holder1) != 0) DeclLapse(&e, i);
  }
}
// A Free buffer with the returned bit: the bit cleared; false if q's word
// is something else or changed (the caller re-reads).
bool ReturnedLapse(uint64_t q, uint64_t was) {
  return (was & KRAKEN_LEND_FREE_FIELD) == (kLendFree | kLendReturned) &&
         SetStateClear(q, was, kLendFree, kLendReturned);
}
bool HolderInSubtree(const DomRecord* d, uint64_t holder) {
  const uint64_t name = DomRecordName(holder);
  return name != 0 && DomK6InSubtree(d, name);
}
// The sweep's bound on lost swaps for one buffer: 3 per CPU and 2 more.
constexpr uint64_t kPassSweepLostMax = 3 * kMaxCpus + 2;
// The sweep's skip test for device i, under its lock: no orphan credit and
// no credit in an entry of a holder in d's subtree, so no pass into the
// subtree is live. *head: the device's buffer list, read under the same
// lock (ln_try links a buffer under it).
bool SweepSkips(Device* o, uint64_t i, const DomRecord* d, uint64_t* head) {
  Hold hold(&o->lock);
  *head = o->buffers;
  if (Load64(&gPassOrphan[i]) != 0) return false;
  for (const PassDecl& e : gPassDecl[i]) {
    const uint64_t h1 = Load64(&e.holder1);
    if (h1 != 0 && (Load64(&e.capheld) & kHeldMask) != 0 && HolderInSubtree(d, (h1 & kDeclHolderMask) - 1)) {
      return false;
    }
  }
  return true;
}
#if KRAKEN_PASS_AUDIT
// A pass state at q (word was) that a skip test passed over: a miss if,
// under the device's lock, neither the entry of its tag nor the orphan
// count holds a credit while the word stays was (a pass's credit is held
// while it is in a pass state; a pass begun after the test has its own).
void PassAuditSkipped(Device* o, uint64_t i, uint64_t q, uint64_t was) {
  const uint64_t tag = PassTag(q, was);
  uint64_t n;
  {
    Hold hold(&o->lock);
    n = Load64(&gPassOrphan[i]);
    for (const PassDecl& e : gPassDecl[i]) {
      if (Load64(&e.holder1) == tag) n += Load64(&e.capheld) & kHeldMask;
    }
  }
  if (n == 0 && StateWordAcquire(q) == was) PANIC("devmem: pass audit: a skip test passed over a live pass");
}
#endif
}  // namespace

void DevMemPassSweep(const DomRecord* d) {
  for (uint64_t i = 0; i < gDeviceCount; ++i) {
    Device* o = &gDevices[i];
    // The list only grows at its head (ln_try), under o's lock; a buffer
    // made after this read was never passed to the stopped subtree. The
    // kill stamped the subtree DYING and fenced before the skip test: a
    // pass_n whose re-test read ALIVE took its credit before the stamp,
    // and the test sees that credit (pass_n: the kill's pair).
    uint64_t all;
    const bool skip = SweepSkips(o, i, d, &all);
#if KRAKEN_PASS_AUDIT
    const uint64_t head = all;  // the audit walks all the same
#else
    const uint64_t head = skip ? 0 : all;
#endif
    for (uint64_t q = head; q != 0; q = *Below(q, kLendNextBelow)) {
      // The word can still change between the read and the swap: by the
      // owner's unpass, by pass_n's undo, by a pass_n that passed its ALIVE
      // test before the stamp (it may find q Free after an unpass and pass
      // it again to the stopped holder), and by a routine of the subtree
      // already running (accept: Passed to Held; handback or release). So
      // a lost swap re-reads, until q is no longer a pass state into the
      // subtree. Each of those calls changes the word at most once and runs
      // unpreempted on one CPU, so the lost swaps stay below 3 per CPU + 2.
      for (uint64_t tries = 0;; ++tries) {
        const uint64_t was = StateWordAcquire(q);
        const uint64_t st = was & kLendStateField;
        if ((st != kLendPassed && st != kLendHeld) || !HolderInSubtree(d, Holder(was))) break;
#if KRAKEN_PASS_AUDIT
        if (skip) {
          PassAuditSkipped(o, i, q, was);
          break;
        }
#endif
        KRAKEN_PASS_PROBE(5 | tries << 8)
        if (DropToReserved(o, q, was)) break;
        KRAKEN_PASS_PROBE(7 | tries << 8)
        if (tries > kPassSweepLostMax) PANIC("devmem: pass sweep: a pass state under a stopped holder keeps changing");
      }
    }
    Hold hold(&o->lock);
    for (PassDecl& e : gPassDecl[i]) {
      const uint64_t h1 = Load64(&e.holder1);
      if (h1 != 0 && HolderInSubtree(d, (h1 & kDeclHolderMask) - 1)) DeclLapse(&e, i);
    }
  }
}

bool DevMemPassNames(uint64_t index) {
  for (uint64_t i = 0; i < gDeviceCount; ++i) {
    Device* o = &gDevices[i];
    bool skip;
    uint64_t all;
    {
      // Under the device's lock, which a lapse holds from its exchange to
      // its add: a live pass to index has its credit in an entry naming
      // index or in the orphan count.
      Hold hold(&o->lock);
      for (const PassDecl& e : gPassDecl[i]) {
        const uint64_t h1 = Load64(&e.holder1);
        if (h1 != 0 && (h1 & kDeclHolderMask) - 1 == index) return true;
      }
      skip = Load64(&gPassOrphan[i]) == 0;
      all = o->buffers;  // ln_try links a buffer under the lock
    }
#if KRAKEN_PASS_AUDIT
    const uint64_t head = all;  // the audit walks all the same
#else
    const uint64_t head = skip ? 0 : all;
#endif
    for (uint64_t q = head; q != 0; q = *Below(q, kLendNextBelow)) {
      const uint64_t was = StateWordAcquire(q), st = was & kLendStateField;
      if ((st == kLendPassed || st == kLendHeld) && Holder(was) == index) {
#if KRAKEN_PASS_AUDIT
        if (skip) {
          PassAuditSkipped(o, i, q, was);
          continue;
        }
#endif
        return true;
      }
    }
  }
  return false;
}

#if defined(KRAKEN_DEVMEM_SELFTEST) && KRAKEN_DEVMEM_SELFTEST
void (*gDevMemPassProbe)(uint64_t where) = nullptr;
uint64_t DevMemLentTo(uint64_t q) {
  const LendRecord* r = FindLendable(q);
  return r == nullptr ? ~uint64_t{0} : r->lent_to;
}
bool DevMemLendMappedFor(uint64_t q, uint64_t dev) {
  const LendRecord* r = FindLendable(q);
  if (r == nullptr) return false;
  for (const Mapping& m : r->map) {
    if (m.live && m.dev == dev) return true;
  }
  return false;
}
uint64_t DevMemPassDeclHeld(uint64_t dev, uint64_t holder_name) {
  Device* d = FindDevice(dev);
  if (d == nullptr) return ~uint64_t{0};
  if (holder_name == 0) {
    uint64_t sum = 0;
    for (const PassDecl& e : gPassDecl[Index(d)]) sum += OrdLoad64(&e.capheld) & kHeldMask;
    return sum;
  }
  const uint64_t tag = DeclTag(DomRecordIndex(holder_name), Gen(d));
  for (const PassDecl& e : gPassDecl[Index(d)]) {
    if (OrdLoad64(&e.holder1) == tag) return OrdLoad64(&e.capheld) & kHeldMask;
  }
  return ~uint64_t{0};
}
uint64_t DevMemPassOrphan(uint64_t dev) {
  Device* d = FindDevice(dev);
  return d == nullptr ? ~uint64_t{0} : Load64(&gPassOrphan[Index(d)]);
}
bool DevMemDeviceLocked(uint64_t dev) {
  Device* d = FindDevice(dev);
  return d != nullptr && OrdLoad32(&d->lock) != 0;
}
#if defined(KRAKEN_PASS_SWEEP_RACE) && KRAKEN_PASS_SWEEP_RACE
uint64_t DevMemReservedCount(uint64_t dev, uint64_t q) {
  Device* d = FindDevice(dev);
  if (d == nullptr) return ~uint64_t{0};
  Hold hold(&d->lock);
  uint64_t n = 0;
  for (uint64_t r = d->reserved; r != 0; r = RecordAt(r)->reserved_next) n += r == q;
  return n;
}
#endif
#endif
#endif  // KRAKEN_DOMAINS_OPASS

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
bool DevMemNamesDomain(uint64_t name) {
  KRAKEN_DOM_RET_DEVICE(name);  // the carve return self-test's device names
#if !KRAKEN_DOMAINS_K6
  (void)name;  // no device has an owner, grantor or tearer without K6
#else
  for (uint64_t i = 0; i < gDeviceCount; ++i) {
    if (OrdLoad64(&gDevOwner[i]) == name ||
        OrdLoad64(&gDevK6[i].grantor) == name ||
        OrdLoad64(&gDevK6[i].tearer) == name)
      return true;
  }
#endif
  return false;
}
#endif  // KRAKEN_DOMAINS

// At the file's end: a line's move (line_x64.h, declared
// there). The re-target under the IOMMU lock, which orders it with the
// teardowns' DmarClearIrtes.
bool DevMemRetargetIrte(const PciFunctionId& f, uint32_t handle, uint32_t apic_id, uint8_t vector) {
  DmarHold dmar;
  return DmarRetargetInterrupt(f, handle, apic_id, vector);
}

// At the file's end too (dmar_x64.h): an entry taken under the IOMMU lock,
// which orders it with the teardowns' DmarClearIrtes and the re-targets.
DmarMsiMessage DevMemRemapInterrupt(const PciFunctionId& f, uint8_t vector, uint32_t apic_id) {
  DmarHold dmar;
  return DmarRemapInterrupt(f, vector, apic_id);
}

bool DmarLockHeldHere() { return OrdLoad32(&gDmarLock) == ThisCpuIndex() + 1; }
