/*
 * Kraken EFI stub, x86-64: the device-memory self-test
 * (devmem_selftest_x64.h). Section numbers are the virtio 1.2
 * specification's.
 */
#include "devmem_selftest_x64.h"

#include "debug.h"
#include "devmem_x64.h"
#include "dmar_x64.h"
#include "pci_x64.h"
#include "runtime_x64.h"
#include "stub.h"  // memset
#include "x64.h"
#include "x64_mmu.h"  // AllocatePages

void WaitMsec(uint64_t msecs);  // stub_x64.cc

namespace {

using CreateFn = uint64_t(KRAKEN_SCC_ABI*)(uint64_t, uint64_t, uint64_t);
using MapFn = uint64_t(KRAKEN_SCC_ABI*)(uint64_t, uint64_t);
using UnmapFn = void(KRAKEN_SCC_ABI*)(uint64_t, uint64_t);

CreateFn Create;
MapFn Map;
UnmapFn Unmap;
uint64_t gFailures = 0;

void Check(bool ok, const char* what) {
  DisplayString("devmem selftest: ");
  DisplayString(what);
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
  if (!ok) ++gFailures;
}

// Device status bits (2.1) and the feature bits asked for (6): VERSION_1
// (32) and ACCESS_PLATFORM (33), without which QEMU's device would bypass
// the IOMMU.
constexpr uint8_t kAcknowledge = 1, kDriver = 2, kDriverOk = 4, kFeaturesOk = 8;
constexpr uint8_t kNeedsReset = 0x40;
constexpr uint32_t kFeatures1 = 3;  // bits 32 and 33, in feature word 1
// The common configuration fields (4.1.4.3).
constexpr uint64_t kDeviceFeatureSelect = 0x00, kDeviceFeature = 0x04;
constexpr uint64_t kDriverFeatureSelect = 0x08, kDriverFeature = 0x0C;
constexpr uint64_t kDeviceStatus = 0x14, kQueueSelect = 0x16, kQueueSize = 0x18;
constexpr uint64_t kQueueMsixVector = 0x1A, kQueueEnable = 0x1C, kQueueNotifyOff = 0x1E;
constexpr uint64_t kQueueDesc = 0x20, kQueueDriver = 0x28, kQueueDevice = 0x30;
constexpr uint16_t kTxQueue = 1;  // virtio-net: queue 0 receives, 1 sends (5.1.2)
constexpr uint16_t kQueueEntries = 8;
constexpr uint16_t kAvailNoInterrupt = 1;  // 2.7.10
// A frame: the 12-byte virtio-net header (5.1.6, VERSION_1), then 60 bytes
// of Ethernet: broadcast, the function's MAC, the local experimental
// EtherType 88b5, and a marker the harness finds in QEMU's capture.
constexpr uint64_t kNetHdr = 12, kFrame = 60;
constexpr char kMarker[] = "kraken devmem selftest frame ";  // then a digit

struct Desc {  // 2.7.5
  uint64_t addr;
  uint32_t len;
  uint16_t flags, next;
};
struct Avail {  // 2.7.6
  uint16_t flags, idx, ring[kQueueEntries], used_event;
};
struct UsedElem {
  uint32_t id, len;
};
struct Used {  // 2.7.8
  uint16_t flags, idx;
  UsedElem ring[kQueueEntries];
  uint16_t avail_event;
};

struct Nic {
  uint64_t common, notify;
  volatile Desc* desc;
  volatile Avail* avail;
  volatile Used* used;
  volatile uint8_t* buf;
  uint64_t buf_bus;
  uint8_t mac[6];
  uint8_t r8(uint64_t o) const { return *reinterpret_cast<volatile uint8_t*>(common + o); }
  uint16_t r16(uint64_t o) const { return *reinterpret_cast<volatile uint16_t*>(common + o); }
  uint32_t r32(uint64_t o) const { return *reinterpret_cast<volatile uint32_t*>(common + o); }
  void w8(uint64_t o, uint8_t v) const { *reinterpret_cast<volatile uint8_t*>(common + o) = v; }
  void w16(uint64_t o, uint16_t v) const { *reinterpret_cast<volatile uint16_t*>(common + o) = v; }
  void w32(uint64_t o, uint32_t v) const { *reinterpret_cast<volatile uint32_t*>(common + o) = v; }
  void w64(uint64_t o, uint64_t v) const {
    w32(o, static_cast<uint32_t>(v));
    w32(o + 4, static_cast<uint32_t>(v >> 32));
  }
};

// Polls for up to `ms` milliseconds; true if done() held.
template <typename F>
bool WaitFor(F done, uint64_t ms) {
  for (uint64_t i = 0; i <= ms; ++i) {
    if (done()) return true;
    WaitMsec(1);
  }
  return false;
}

// Puts frame n (1-9) in the buffer and makes it the n-th request of the
// send queue: one descriptor, header and frame (any layout, VERSION_1),
// then the notification (4.1.5.2). x86-64 keeps stores in order, so the
// descriptor and ring entry are visible before the index.
void Send(Nic& nic, uint16_t n) {
  volatile uint8_t* f = nic.buf;
  for (uint64_t i = 0; i < kNetHdr + kFrame; ++i) f[i] = 0;
  f += kNetHdr;
  for (int i = 0; i < 6; ++i) {
    f[i] = 0xFF;
    f[6 + i] = nic.mac[i];
  }
  f[12] = 0x88;
  f[13] = 0xB5;
  for (uint64_t i = 0; i + 1 < sizeof(kMarker); ++i) f[14 + i] = kMarker[i];
  f[14 + sizeof(kMarker) - 1] = static_cast<uint8_t>('0' + n);
  nic.desc[0].addr = nic.buf_bus;
  nic.desc[0].len = kNetHdr + kFrame;
  nic.desc[0].flags = 0;
  nic.desc[0].next = 0;
  nic.avail->ring[(n - 1) % kQueueEntries] = 0;
  __asm__ volatile("" ::: "memory");
  nic.avail->idx = n;
  __asm__ volatile("mfence" ::: "memory");
  *reinterpret_cast<volatile uint16_t*>(nic.notify) = kTxQueue;
}

// Whether a fault record from the polls since `before` faults was recorded
// (DmarResults keeps the first 8) for source `source`, a read, at `page`.
bool FaultAt(uint64_t before, uint64_t source, uint64_t page) {
  const DmarReport& rep = DmarResults();
  for (uint64_t k = before; k < rep.faults && k < 8; ++k) {
    uint64_t hi = rep.records[k][0], lo = rep.records[k][1];
    if ((hi & 0xFFFF) == source && ((hi >> 62) & 1) == 1 && (lo & ~0xFFFull) == page) {
      return true;
    }
  }
  return false;
}

// The first xHCI controller (class 0C0330h) on bus 0 of segment 0, if any.
bool FindXhci(PciFunctionId* x) {
  for (uint8_t dev = 0; dev < 32; ++dev) {
    uint64_t cfg = EcamFunction(0, 0, dev, 0);
    if (cfg == 0 || *reinterpret_cast<volatile uint16_t*>(cfg) == 0xFFFF) continue;
    uint32_t cls = *reinterpret_cast<volatile uint32_t*>(cfg + 8) >> 8;
    if (cls == 0x0C0330) {
      *x = {0, 0, dev, 0};
      return true;
    }
  }
  return false;
}

// A second device object, for a function the test never drives: only its
// domain matters.
alignas(64) uint64_t gSecondObject[8] = {kDeviceObjectMagic};
// A third, given the virtio-net function's own domain: a second handle for
// the function, for the same-domain refusal.
alignas(64) uint64_t gThirdObject[8] = {kDeviceObjectMagic};

using LendFn = uint64_t(KRAKEN_SCC_ABI*)(uint64_t, uint64_t);

// The lendable buffers, through slots 18-23 (devmem_x64.h), in the lend
// mode the image gave the function (LEND_MODE): reservation and creation,
// the refusals that return 0, a lend that the device sends from (frame 5),
// the take-back (enforced: it ends the device's access, frame 6 faults;
// vouched: the buffer stays mapped, frame 6 is sent), the taken-back
// buffer handed out read-only and sent from (frame 7: the reply is built in a taken-back buffer and sent from it), a lend over
// that, and slot 16 ending the read-only use. Then the IOMMU work of 100
// lend and take-back pairs and a devmap_o and unmap (vouched: none), and
// that the unit cannot change the mode. The refusals that end the unit (a
// lend of memory ln_new did not make, a take-back with the wrong count,
// ln_new without a reservation) are not run here.
void LendSelfTest(Nic& nic, uint64_t dev, uint64_t buf, uint64_t source, uint64_t xdev) {
  auto slot = [](SccKabiSlot n) -> LendFn {
    return reinterpret_cast<LendFn>(const_cast<void*>(KabiRoutine(n)));
  };
  LendFn ln_try = slot(kSccRtLnTry), ln_new = slot(kSccRtLnNew), lend = slot(kSccRtLend);
  LendFn lend_try = slot(kSccRtLendTry), take_back = slot(kSccRtTakeBack);
  LendFn devmap_o = slot(kSccRtDevmapO);
  constexpr uint64_t kNotAHandle = 0x1000, kK = 512;  // 512 cells: one page
  const bool vouched = DevMemLendMode(dev) == LendMode::kVouched;
  // Second-stage table writes and IOTLB invalidations so far.
  auto iommu_work = [] {
    const DmarReport& r = DmarResults();
    return r.table_writes + r.iotlb_page_selective + r.iotlb_coarser;
  };
  uint64_t pool_lo, pool_hi;
  DevMemPoolRange(&pool_lo, &pool_hi);
  uint64_t use = HeapUse();
  Check(ln_try(kNotAHandle, kK) == 0 && ln_try(dev, 0) == 0 &&
            ln_try(dev, (pool_hi - pool_lo) / 8) == 0 && HeapUse() == use,
        "ln_try: not a handle, 0 cells, the whole pool: 0, nothing charged");
  Check(ln_try(dev, kK) == 1 && HeapUse() == use + 2 * 4096 / 16,
        "ln_try of 512 cells: 1, two pages charged (the header's and the cells')");
  uint64_t work = iommu_work();
  uint64_t q = ln_new(dev, kK);
  Check(vouched ? iommu_work() > work : iommu_work() == work,
        vouched ? "ln_new (vouched): the cells mapped for the device, once"
                : "ln_new (enforced): nothing mapped");
  bool zero = q != 0;
  for (uint64_t i = 0; zero && i < 8 * kK; ++i) zero = reinterpret_cast<volatile uint8_t*>(q)[i] == 0;
  Check(q % 4096 == 0 && pool_lo + 4096 <= q && q + 8 * kK <= pool_hi && zero &&
            HeapUse() == use + 2 * 4096 / 16,
        "ln_new: page-aligned zeroed cells in the pool, the header word below them free, "
        "nothing more charged");
  Check(devmap_o(dev, buf) == 0 && devmap_o(kNotAHandle, q) == 0 && devmap_o(dev, q + 8) == 0,
        "devmap_o of a plain creation, with no handle, inside the cells: 0");
  Check(Map(dev, q) == 0 && Map(dev, q - 4096) == 0, "slot 15 maps no lendable buffer: 0");
  Check(lend_try(dev, kK) == 1 && lend_try(kNotAHandle, kK) == 0 && lend_try(dev, 0) == 0,
        "lend_try: 1 for the device, 0 without a handle or for 0 cells");
  work = iommu_work();
  uint64_t bus = lend(dev, q);
  Check(bus == q, "lend: the bus word is the cells' address");
  Check(vouched ? iommu_work() == work : iommu_work() > work,
        vouched ? "lend (vouched): no IOMMU work" : "lend (enforced): the cells mapped");
  Check(devmap_o(dev, q) == 0 && devmap_o(xdev, q) == 0, "devmap_o of a lent buffer: 0");
  uint64_t refused = DevMemRefusedUnmaps();
  Unmap(dev, q);
  Check(DevMemRefusedUnmaps() == refused + 1, "slot 16 does not end a lend: refused");
  volatile uint8_t* saved_buf = nic.buf;
  uint64_t saved_bus = nic.buf_bus;
  nic.buf = reinterpret_cast<volatile uint8_t*>(q);
  nic.buf_bus = bus;
  uint16_t used_before = nic.used->idx;
  Send(nic, 5);
  bool sent = WaitFor([&] { return nic.used->idx == static_cast<uint16_t>(used_before + 1); }, 2000);
  Check(sent && PollDmarFaults("devmem selftest: frame 5, lent buffer") == 0,
        "frame 5: sent from the lent buffer, no DMA fault");
  use = HeapUse();
  work = iommu_work();
  Check(take_back(q, kK) == q && HeapUse() == use, "take_back: the same cells, nothing charged");
  Check(vouched ? iommu_work() == work : iommu_work() > work,
        vouched ? "take_back (vouched): no IOMMU work" : "take_back (enforced): unmapped");
  Check(nic.buf[kNetHdr + 12] == 0x88 && nic.buf[kNetHdr + 13] == 0xB5,
        "the taken-back cells keep their contents");
  uint64_t before = DmarResults().faults;
  used_before = nic.used->idx;
  Send(nic, 6);
  WaitMsec(500);
  uint64_t n = PollDmarFaults("devmem selftest: frame 6, buffer taken back");
  if (vouched) {
    Check(n == 0 && nic.used->idx == static_cast<uint16_t>(used_before + 1),
          "frame 6 (vouched): after take_back the buffer is still mapped: sent, no DMA fault");
  } else {
    Check(n >= 1 && FaultAt(before, source, q), "frame 6: after take_back the device's read "
          "faulted at the cells");
  }
  Check(devmap_o(dev, q) == q, "devmap_o of the taken-back buffer: its bus word");
  Check(devmap_o(dev, q) == 0, "devmap_o of it again for the device: 0");
  used_before = nic.used->idx;
  Send(nic, 7);
  sent = WaitFor([&] { return nic.used->idx == static_cast<uint16_t>(used_before + 1); }, 2000);
  Check(sent && PollDmarFaults("devmem selftest: frame 7, read-only") == 0,
        "frame 7: sent from the taken-back buffer mapped read-only, no DMA fault");
  Check(lend(dev, q) == q, "lend over the read-only mapping: writable, the same bus word");
  Check(take_back(q, kK) == q, "take_back of that lend");
  Check(devmap_o(dev, q) == q, "devmap_o again");
  refused = DevMemRefusedUnmaps();
  Unmap(dev, q);
  Check(DevMemRefusedUnmaps() == refused && devmap_o(dev, q) == q,
        "slot 16 ends the read-only mapping, and devmap_o maps it again");
  Unmap(dev, q);
  nic.buf = saved_buf;
  nic.buf_bus = saved_bus;

  // The IOMMU work of the per-packet path: 100 lend and take_back pairs, a
  // devmap_o and its unmap. Vouched: none; enforced (the control): some.
  work = iommu_work();
  bool same = true;
  for (int i = 0; i < 100; ++i) {
    same = same && lend(dev, q) == q && take_back(q, kK) == q;
  }
  same = same && devmap_o(dev, q) == q;
  Unmap(dev, q);
  Check(same && (vouched ? iommu_work() == work : iommu_work() > work),
        vouched ? "100 lend/take_back pairs, devmap_o and unmap (vouched): no table write, "
                  "no invalidation"
                : "100 lend/take_back pairs, devmap_o and unmap (enforced): table writes and "
                  "invalidations");
  if (vouched) Check(devmap_o(xdev, q) == 0, "devmap_o (vouched) for another device: 0");

  // The unit cannot change the mode. (a) No slot takes one: the routines
  // called with other words in every argument register leave it.
  using Six = uint64_t(KRAKEN_SCC_ABI*)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                        uint64_t);
  LendMode mode = DevMemLendMode(dev);
  auto lend_try6 = reinterpret_cast<Six>(const_cast<void*>(KabiRoutine(kSccRtLendTry)));
  auto ln_try6 = reinterpret_cast<Six>(const_cast<void*>(KabiRoutine(kSccRtLnTry)));
  bool a = lend_try6(dev, kK, 0, 1, 2, ~uint64_t{0}) == 1 &&
           ln_try6(dev, 0, 1, 1, 1, 1) == 0 && DevMemLendMode(dev) == mode;
  // (b) The device object the handle points to (what a unit could reach)
  // overwritten after its magic: the mode is the kernel table's.
  auto* obj = reinterpret_cast<uint64_t*>(dev);
  uint64_t saved[4];
  for (int i = 0; i < 4; ++i) {
    saved[i] = obj[1 + i];
    obj[1 + i] = ~uint64_t{0};
  }
  work = iommu_work();
  bool b = DevMemLendMode(dev) == mode && lend(dev, q) == q && take_back(q, kK) == q &&
           (vouched ? iommu_work() == work : iommu_work() > work);
  for (int i = 0; i < 4; ++i) obj[1 + i] = saved[i];
  // (c) Sealed (as the stub seals before the unit runs), the table refuses
  // the handle again with the other mode.
  DevMemSeal();
  LendMode other = vouched ? LendMode::kEnforced : LendMode::kVouched;
  bool c = !DevMemAddDevice(dev, nullptr, other) &&
           DevMemLendMode(dev) == mode;
  Check(a, "the mode: the lend routines with other argument words leave it");
  Check(b, "the mode: the device object overwritten after its magic leaves it");
  Check(c, "the mode: after the seal, adding the handle with the other mode is refused");
}

}  // namespace

void DevMemSelfTest(const VirtioNetFn& fn, uint64_t dev) {
  DisplayString("devmem selftest: start\n");
  // The routines as a unit gets them: a routine table of 17 slots (a unit
  // from before slots 17-23) and one of all 24, each checked and filled by
  // the loader's own functions. The table's words are the slot entries
  // (runtime_x64.cc, SccKabiEntry), which need a unit thread; with none
  // yet, the test calls the routine each slot's entry calls (KabiRoutine),
  // after checking the tables hold the entries.
  bool table_ok = true;
  const uint64_t counts[] = {kSccKabiSlotCountDevmem, kSccKabiSlotCount};
  for (uint64_t count : counts) {
    auto* table = reinterpret_cast<SccUnitKabi*>(AllocatePages(1));
    table->magic = kSccUnitKabiMagic;
    table->slot_count = count;
    bool ok = CheckUnitKabi(table);
    if (ok) FillUnitKabi(table);
    bool filled = ok;
    for (uint64_t n = 0; filled && n < count; ++n) filled = table->routine[n] == gKabi.routine[n];
    Check(filled, count == kSccKabiSlotCount
                      ? "a routine table of 24 slots is accepted and filled"
                      : "a routine table of 17 slots is accepted and filled");
    table_ok = table_ok && ok;
  }
  if (!table_ok) return;
  auto slot = [&](SccKabiSlot n) { return reinterpret_cast<uint64_t>(KabiRoutine(n)); };
  Create = reinterpret_cast<CreateFn>(slot(kSccRtDevmemCreate));
  Map = reinterpret_cast<MapFn>(slot(kSccRtDevmemMap));
  Unmap = reinterpret_cast<UnmapFn>(slot(kSccRtDevmemUnmap));
  uint64_t pool_lo, pool_hi;
  DevMemPoolRange(&pool_lo, &pool_hi);

  // (a) Device memory for the send queue and one buffer, mapped.
  Nic nic = {};
  nic.common = fn.bar + fn.common.offset;
  for (int i = 0; i < 6; ++i) nic.mac[i] = fn.mac[i];
  uint64_t desc = Create(dev, sizeof(Desc) * kQueueEntries, 16);
  uint64_t avail = Create(dev, sizeof(Avail), 2);
  uint64_t used = Create(dev, sizeof(Used), 4);
  uint64_t buf = Create(dev, 4096, 8);
  bool created = desc != 0 && avail != 0 && used != 0 && buf != 0;
  bool zero = created;
  const uint64_t allocs[] = {desc, avail, used, buf};
  for (uint64_t a : allocs) {
    for (uint64_t i = 0; zero && i < 4096; ++i) zero = reinterpret_cast<volatile uint8_t*>(a)[i] == 0;
  }
  Check(created && zero && pool_lo <= desc && buf + 4096 <= pool_hi,
        "create: 4 zeroed allocations in the pool");
  if (!created) return;
  uint64_t desc_bus = Map(dev, desc), avail_bus = Map(dev, avail);
  uint64_t used_bus = Map(dev, used), buf_bus = Map(dev, buf);
  Check(desc_bus == desc && avail_bus == avail && used_bus == used && buf_bus == buf,
        "map: each bus word is the memory's address");
  nic.desc = reinterpret_cast<volatile Desc*>(desc);
  nic.avail = reinterpret_cast<volatile Avail*>(avail);
  nic.used = reinterpret_cast<volatile Used*>(used);
  nic.buf = reinterpret_cast<volatile uint8_t*>(buf);
  nic.buf_bus = buf_bus;
  nic.avail->flags = kAvailNoInterrupt;

  // Bring-up (3.1.1): reset, acknowledge, features, the send queue, live.
  nic.w8(kDeviceStatus, 0);
  bool reset = WaitFor([&] { return nic.r8(kDeviceStatus) == 0; }, 100);
  nic.w8(kDeviceStatus, kAcknowledge);
  nic.w8(kDeviceStatus, kAcknowledge | kDriver);
  nic.w32(kDeviceFeatureSelect, 1);
  bool offered = (nic.r32(kDeviceFeature) & kFeatures1) == kFeatures1;
  nic.w32(kDriverFeatureSelect, 0);
  nic.w32(kDriverFeature, 0);
  nic.w32(kDriverFeatureSelect, 1);
  nic.w32(kDriverFeature, kFeatures1);
  nic.w8(kDeviceStatus, kAcknowledge | kDriver | kFeaturesOk);
  bool features_ok = (nic.r8(kDeviceStatus) & kFeaturesOk) != 0;
  nic.w16(kQueueSelect, kTxQueue);
  bool size_ok = nic.r16(kQueueSize) >= kQueueEntries;
  nic.w16(kQueueSize, kQueueEntries);
  nic.w16(kQueueMsixVector, 0xFFFF);  // no vector
  nic.w64(kQueueDesc, desc_bus);
  nic.w64(kQueueDriver, avail_bus);
  nic.w64(kQueueDevice, used_bus);
  nic.w16(kQueueEnable, 1);
  nic.notify = fn.bar + fn.notify.offset +
               uint64_t{nic.r16(kQueueNotifyOff)} * fn.notify_off_multiplier;
  nic.w8(kDeviceStatus, kAcknowledge | kDriver | kFeaturesOk | kDriverOk);
  bool live = (nic.r8(kDeviceStatus) & kNeedsReset) == 0;
  Check(reset && offered && features_ok && size_ok && live,
        "virtio-net: VERSION_1 and ACCESS_PLATFORM accepted, send queue of 8 live");

  uint64_t source = uint64_t{fn.bus} << 8 | uint64_t{fn.dev} << 3 | fn.fn;
  Send(nic, 1);
  bool sent = WaitFor([&] { return nic.used->idx == 1; }, 2000);
  Check(sent && nic.used->ring[0].id == 0, "frame 1: the device read the mapped ring and "
        "buffer and wrote the used ring");
  Check(PollDmarFaults("devmem selftest: frame 1") == 0, "frame 1: no DMA fault");

  // (d) Refusals: each changes nothing.
  uint64_t refused = DevMemRefusedUnmaps();
  constexpr uint64_t kNotAHandle = 0x1000;
  Unmap(dev, buf + 4096);
  Check(DevMemRefusedUnmaps() == refused + 1, "unmap of a word map never handed out: refused");
  Unmap(kNotAHandle, buf);
  Check(DevMemRefusedUnmaps() == refused + 2, "unmap with a word that is not a device handle: "
        "refused");
  Check(Map(dev, buf + 4096) == 0, "map of an address inside an allocation: 0");
  Check(Map(dev, buf) == 0, "map of an allocation already mapped for the device: 0");
  Check(Map(kNotAHandle, buf) == 0, "map with a word that is not a device handle: 0");
  Check(Create(kNotAHandle, 4096, 8) == 0, "create with a word that is not a device handle: 0");
  Check(Create(dev, 0, 8) == 0, "create of 0 bytes: 0");
  Check(Create(dev, pool_hi - pool_lo + 1, 8) == 0, "create larger than the pool: 0");
  Check(Create(dev, 4096, 3) == 0, "create with alignment 3: 0");
  Check(Create(dev, 4096, kDevMemMaxAlign * 2) == 0, "create with alignment 4 MiB: 0");
  uint64_t x = Create(dev, 8192, 1 << 16);
  Check(x != 0 && x % (1 << 16) == 0, "create of 8 KiB aligned to 64 KiB");
  Check(x != 0 && Map(dev, x) == x, "map of it");
  Unmap(dev, x);
  Check(DevMemRefusedUnmaps() == refused + 2, "unmap of it");
  Unmap(dev, x);
  Check(DevMemRefusedUnmaps() == refused + 3, "a second unmap of it: refused");
  Check(x != 0 && Map(dev, x) == x, "map of it again after the unmap");
  Unmap(dev, x);
  Check(DevMemRefusedUnmaps() == refused + 3, "unmap of it again");

  // (e) A second device: the buffer mapped for both, then unmapped for the
  // second only; the first still reaches it.
  PciFunctionId xid;
  bool second = FindXhci(&xid) && AddDmarFunction(xid);
  DmarDomain* xdom = second ? DmarDomainOf(xid) : nullptr;
  second = xdom != nullptr && DmarPrepareRange(xdom, pool_lo, pool_hi);
  if (second) DevMemAddDevice(reinterpret_cast<uint64_t>(gSecondObject), xdom);
  uint64_t xdev = reinterpret_cast<uint64_t>(gSecondObject);
  Check(second && Map(xdev, buf) == buf, "map of the buffer for a second device (the xHCI)");
  Unmap(xdev, buf);
  Check(second && DevMemRefusedUnmaps() == refused + 3, "unmap of it for the second device");
  Send(nic, 2);
  sent = WaitFor([&] { return nic.used->idx == 2; }, 2000);
  Check(sent && nic.used->ring[1].id == 0, "frame 2: the refusals and the second device's "
        "unmap left the mapping");
  Check(PollDmarFaults("devmem selftest: frame 2") == 0, "frame 2: no DMA fault");

  // (b) The buffer unmapped for the device: its read of it faults. The
  // device read the buffer twice through the IOMMU, so the translation was
  // in the IOMMU's IOTLB: without the invalidation it would still succeed.
  uint64_t faults = DmarResults().faults;
  uint64_t psi = DmarResults().iotlb_page_selective;
  uint64_t coarser = DmarResults().iotlb_coarser;
  Unmap(dev, buf);
  Check(DevMemRefusedUnmaps() == refused + 3, "unmap of the buffer");
  // The unit reports the granularity it used (VT-d 11.4.6.3, IAIG): with
  // CAP.PSI (bit 39) the buffer's pages alone, else the whole domain.
  if ((DmarResults().cap >> 39) & 1) {
    Check(DmarResults().iotlb_page_selective == psi + 1 && DmarResults().iotlb_coarser == coarser,
          "the unmap's IOTLB invalidation was page-selective (CAP.PSI 1)");
  } else {
    Check(DmarResults().iotlb_coarser == coarser + 1, "the unmap's IOTLB invalidation was "
          "domain-selective (CAP.PSI 0)");
  }
  // QEMU completes a request whose read was blocked with bytes that are
  // not the buffer's (a bounce buffer read from unassigned memory), so the
  // used ring may move: what shows that the device did not get the bytes is
  // the fault and the capture, which holds no frame 3 (qemu_smoke.py).
  Send(nic, 3);
  WaitMsec(500);
  uint64_t n = PollDmarFaults("devmem selftest: frame 3, buffer unmapped");
  Check(n >= 1 && FaultAt(faults, source, buf), "frame 3: the device's read of the "
        "buffer faulted at its address");
  DisplayString("devmem selftest: frame 3: used index now ");
  DisplayUint64(nic.used->idx);
  DisplayString("\n");

  // (c) The buffer mapped again, read-only (DevMemMapFor, which slot 15
  // calls with writable set). The device only reads a buffer it sends, so
  // frame 4 goes out with no fault. The unmap above invalidated the IOTLB,
  // so the device's first access walks the read-only entry.
  Check(DevMemMapFor(dev, buf, false) == buf, "map of the buffer read-only");
  uint16_t used_before = nic.used->idx;
  Send(nic, 4);
  sent = WaitFor([&] { return nic.used->idx == static_cast<uint16_t>(used_before + 1); }, 2000);
  Check(sent, "frame 4: sent from the read-only buffer (the device only reads it)");
  Check(PollDmarFaults("devmem selftest: frame 4, buffer read-only") == 0,
        "frame 4: no DMA fault");
  Check(DevMemMapFor(dev, buf, true) == 0 && Map(dev, buf) == 0,
        "map of the read-only buffer again for the device, writable or by slot 15: 0");
  // A third handle with the function's own domain: the two would share its
  // entries, so the buffer, live there through dev, is refused through it.
  DmarDomain* own = DmarDomainOf({fn.segment, fn.bus, fn.dev, fn.fn});
  uint64_t third = reinterpret_cast<uint64_t>(gThirdObject);
  if (own != nullptr) DevMemAddDevice(third, own);
  Check(own != nullptr && DevMemMapFor(third, buf, false) == 0 && Map(third, buf) == 0,
        "map of it through another handle with the function's domain: 0");
  Unmap(dev, buf);
  Check(DevMemRefusedUnmaps() == refused + 3, "unmap of the read-only buffer");
  Check(own != nullptr && Map(third, buf) == buf, "after that unmap, the other handle maps it");
  if (own != nullptr) Unmap(third, buf);
  Check(DevMemRefusedUnmaps() == refused + 3, "and unmaps it");

  // The heap budget (R6.8): lowered to the use plus two pages' worth of
  // cells. A page then a page fit; two pages after the first, or a page
  // after both, would cross it and are refused, charging nothing and taking
  // no pool. The first page's contents survive the refusals.
  {
    constexpr uint64_t kPageCells = 4096 / 16;
    uint64_t use = HeapUse(), budget = HeapBudget();
    HeapSetBudget(use + 2 * kPageCells);
    uint64_t a = Create(dev, 4096, 4096);
    if (a != 0) memset(reinterpret_cast<void*>(a), 0xA5, 4096);
    Check(a != 0 && HeapUse() == use + kPageCells, "heap budget: a page, charged 256 cells "
          "(hex 100)");
    Check(Create(dev, 8192, 4096) == 0 && HeapUse() == use + kPageCells,
          "heap budget: two more pages would cross it: 0, nothing charged");
    uint64_t c = Create(dev, 4096, 4096);
    Check(c == a + 4096 && HeapUse() == use + 2 * kPageCells, "heap budget: a page more, "
          "right after the first (the refusal took no pool), the budget reached");
    Check(Create(dev, 1, 8) == 0 && HeapUse() == use + 2 * kPageCells,
          "heap budget: one byte more: 0, nothing charged");
    bool intact = a != 0;
    for (uint64_t i = 0; intact && i < 4096; ++i) {
      intact = reinterpret_cast<const volatile uint8_t*>(a)[i] == 0xA5;
    }
    Check(intact && a != 0 && Map(dev, a) == a, "heap budget: the first page intact after the "
          "refusals, and it maps");
    if (a != 0) Unmap(dev, a);
    HeapSetBudget(budget);
  }

  // A full record table: the limit lowered to the records made plus 3 (so
  // that it fills without using up the pool, which the next check needs).
  // The fourth creation is refused, charging nothing and taking no pool;
  // allocations already recorded still map and unmap.
  {
    uint64_t made = DevMemRecordCount();
    DevMemSetRecordLimit(made + 3);
    uint64_t p[3];
    bool all = true;
    for (uint64_t& q : p) {
      q = Create(dev, 4096, 4096);
      all = all && q != 0;
    }
    Check(all && DevMemRecordCount() == made + 3, "record table: filled (3 records to the "
          "lowered limit)");
    uint64_t use = HeapUse();
    Check(Create(dev, 4096, 4096) == 0 && DevMemRecordCount() == made + 3 && HeapUse() == use,
          "record table full: the next creation 0, no record, nothing charged");
    Check(all && Map(dev, p[0]) == p[0] && Map(xdev, p[0]) == p[0],
          "record table full: a recorded allocation maps, for both devices");
    Unmap(dev, p[0]);
    Unmap(xdev, p[0]);
    Check(DevMemRefusedUnmaps() == refused + 3, "record table full: and unmaps, for both");
    Check(all && Map(dev, p[0]) == p[0], "record table full: and maps again");
    Unmap(dev, p[0]);
    DevMemSetRecordLimit(kDevMemRecords);
    uint64_t next = Create(dev, 4096, 4096);
    Check(all && next == p[2] + 4096, "record table: the limit restored, the next creation "
          "right after the last (the refusal took no pool)");
  }

  // Before exhaustion, which needs the pool; after the checks that count
  // refused unmaps from `refused` (this test refuses one more).
  LendSelfTest(nic, dev, buf, source, xdev);

  // Exhaustion: creations until one fails; the last one handed out ends
  // at the end of the pool.
  uint64_t last = 0, count = 0;
  const uint64_t sizes[] = {uint64_t{1} << 16, 4096};
  for (uint64_t size : sizes) {
    for (;;) {
      uint64_t a = Create(dev, size, 4096);
      if (a == 0) break;
      last = a + size;
      ++count;
    }
  }
  Check(count > 0 && last == pool_hi, "creations until the pool is exhausted: the last ends "
        "at the end of the pool, then 0");
  DisplayString("devmem selftest: done, failures ");
  DisplayUint64(gFailures);
  DisplayString("\n");
}
