/*
 * Kraken EFI stub, x86-64: the device-memory self-test
 * (devmem_selftest_x64.h). Section numbers are the virtio 1.2
 * specification's.
 */
#include "devmem_selftest_x64.h"

#include "acpi.h"  // K6 tF1 fabricated DMAR records
#include "debug.h"
#include "devmem_x64.h"
#include "dmar_x64.h"
#include "ord_x64.h"  // CfgRead16/32, MmioRead8/16/32, MmioWrite8/16/32, Load8, OrdLoad64, OrdStore64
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

// One virtio send (devmem_selftest.asm, VirtqSubmit): the routine makes
// every store the device reads (the frame copied from `src`, descriptor 0,
// the ring entry, the index), then MFENCE, then the notify. C++ writes only
// the staging buffer, which no device reads.
struct VirtqSubmitArgs {
  const uint8_t* src;
  uint64_t dst, bytes;
  volatile void* desc;
  uint64_t bus;
  volatile uint16_t* ring;
  volatile uint16_t* idx;
  uint64_t new_idx;
  uint64_t notify;  // the queue's notify register's address (16-bit MMIO)
  uint64_t queue;
};
static_assert(offsetof(VirtqSubmitArgs, src) == 0 && offsetof(VirtqSubmitArgs, dst) == 8 &&
                  offsetof(VirtqSubmitArgs, bytes) == 16 && offsetof(VirtqSubmitArgs, desc) == 24 &&
                  offsetof(VirtqSubmitArgs, bus) == 32 && offsetof(VirtqSubmitArgs, ring) == 40 &&
                  offsetof(VirtqSubmitArgs, idx) == 48 && offsetof(VirtqSubmitArgs, new_idx) == 56 &&
                  offsetof(VirtqSubmitArgs, notify) == 64 && offsetof(VirtqSubmitArgs, queue) == 72,
              "devmem_selftest.asm SUB_* offsets");
static_assert(offsetof(Desc, addr) == 0 && offsetof(Desc, len) == 8 && offsetof(Desc, flags) == 12 &&
                  offsetof(Desc, next) == 14,
              "devmem_selftest.asm descriptor layout");
static_assert((kNetHdr + kFrame) % 8 == 0, "VirtqSubmit copies quadwords");
extern "C" KRAKEN_SCC_ABI void VirtqSubmit(const VirtqSubmitArgs* a);

// The frame (header zeroed, then the Ethernet bytes) built in `f`, a
// staging buffer of kNetHdr + kFrame bytes.
void BuildFrame(uint8_t* f, const uint8_t* mac, char ch) {
  for (uint64_t i = 0; i < kNetHdr + kFrame; ++i) f[i] = 0;
  f += kNetHdr;
  for (int i = 0; i < 6; ++i) {
    f[i] = 0xFF;
    f[6 + i] = mac[i];
  }
  f[12] = 0x88;
  f[13] = 0xB5;
  for (uint64_t i = 0; i + 1 < sizeof(kMarker); ++i) f[14 + i] = kMarker[i];
  f[14 + sizeof(kMarker) - 1] = static_cast<uint8_t>(ch);
}

struct Nic {
  uint64_t common, notify;
  volatile Desc* desc;
  volatile Avail* avail;
  volatile Used* used;
  volatile uint8_t* buf;
  uint64_t buf_bus;
  uint8_t mac[6];
  // The common configuration's registers, each access one ord_x64.asm
  // routine.
  uint8_t r8(uint64_t o) const { return MmioRead8(reinterpret_cast<volatile uint8_t*>(common + o)); }
  uint16_t r16(uint64_t o) const { return MmioRead16(reinterpret_cast<volatile uint16_t*>(common + o)); }
  uint32_t r32(uint64_t o) const { return MmioRead32(reinterpret_cast<volatile uint32_t*>(common + o)); }
  void w8(uint64_t o, uint8_t v) const { MmioWrite8(reinterpret_cast<volatile uint8_t*>(common + o), v); }
  void w16(uint64_t o, uint16_t v) const { MmioWrite16(reinterpret_cast<volatile uint16_t*>(common + o), v); }
  void w32(uint64_t o, uint32_t v) const { MmioWrite32(reinterpret_cast<volatile uint32_t*>(common + o), v); }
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
// then the notification (4.1.5.2). The frame is built in a staging buffer;
// VirtqSubmit (devmem_selftest.asm) makes every store the device reads, in
// order, then MFENCE, then the notify.
void Send(Nic& nic, uint16_t n) {
  alignas(8) uint8_t frame[kNetHdr + kFrame];
  BuildFrame(frame, nic.mac, static_cast<char>('0' + n));
  const VirtqSubmitArgs a = {frame, reinterpret_cast<uint64_t>(nic.buf), kNetHdr + kFrame, &nic.desc[0], nic.buf_bus,
                             &nic.avail->ring[(n - 1) % kQueueEntries], &nic.avail->idx, n,
                             nic.notify, kTxQueue};
  VirtqSubmit(&a);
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
    if (cfg == 0 || CfgRead16(reinterpret_cast<volatile uint16_t*>(cfg)) == 0xFFFF) continue;
    uint32_t cls = CfgRead32(reinterpret_cast<volatile uint32_t*>(cfg + 8)) >> 8;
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
  LendFn ln_try = slot(kSccRtLnTry), ln_new = slot(KRAKEN_BY_LEND_MODE(dev, kSccRtLnNew, kSccRtLnNewV)), lend = slot(kSccRtLend);
  LendFn lend_try = slot(kSccRtLendTry), take_back = slot(KRAKEN_BY_LEND_MODE(dev, kSccRtTakeBack, kSccRtTakeBackV));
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
  for (uint64_t i = 0; zero && i < 8 * kK; ++i) zero = Load8(reinterpret_cast<const uint8_t*>(q) + i) == 0;
  Check(q % 4096 == 0 && pool_lo + 4096 <= q && q + 8 * kK <= pool_hi && zero &&
            HeapUse() == use + 2 * 4096 / 16,
        "ln_new: page-aligned zeroed cells in the pool, the header word below them free, "
        "nothing more charged");
#if defined(KRAKEN_R37_NEG) && KRAKEN_R37_NEG
  // R37_NEG=forged_owner: the negative control for LendOwnerIndexChecked. The
  // owner field is forged past the device table and the full lend routine
  // (not the leaf, which never reads the owner) must PANIC in OwnerOf.
  DisplayString("devmem selftest: R37_NEG forged owner index 255, lend through the full routine\n");
  auto* word = reinterpret_cast<uint64_t*>(q - kLendStateBelow);
  OrdStore64(word, OrdLoad64(word) | kLendDeviceMask);
  lend(dev, q);
  DisplayString("devmem selftest: R37_NEG lend returned: FAIL\n");
#endif
  Check(devmap_o(dev, buf) == 0 && devmap_o(kNotAHandle, q) == 0 && devmap_o(dev, q + 8) == 0,
        "devmap_o of a plain creation, with no handle, inside the cells: 0");
  Check(Map(dev, q) == 0 && Map(dev, q - 4096) == 0, "slot 15 maps no lendable buffer: 0");
  {
    // A forged state word: the unit owns q's cells, so it can write a tagged
    // word in their last quadword, right below the next page. That page is in
    // the lend pool but no buffer's cells (its header page's bit is clear), so
    // devmap_o must refuse it on the bitmap test, never reading the word.
    // The record such a page would have is q's first cells (base, bytes):
    // forged too, so that only the bitmap test can refuse.
    auto* forged = reinterpret_cast<uint64_t*>(q + 4096 - kLendStateBelow);
    auto* rec = reinterpret_cast<uint64_t*>(q);
    OrdStore64(&rec[0], q);
    OrdStore64(&rec[1], 2 * 4096);
    OrdStore64(forged, kLendTag | kLendFree);
    const bool refused_forged = q + 4096 >= pool_hi || devmap_o(dev, q + 4096) == 0;
    OrdStore64(forged, 0);
    OrdStore64(&rec[0], 0);
    OrdStore64(&rec[1], 0);
    Check(refused_forged, "devmap_o of the page after a buffer's cells, a tagged word forged below it: 0");
  }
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
  uint16_t used_before = MmioRead16(&nic.used->idx);
  Send(nic, 5);
  bool sent = WaitFor([&] { return MmioRead16(&nic.used->idx) == static_cast<uint16_t>(used_before + 1); }, 2000);
  Check(sent && PollDmarFaults("devmem selftest: frame 5, lent buffer") == 0,
        "frame 5: sent from the lent buffer, no DMA fault");
  use = HeapUse();
  work = iommu_work();
  Check(take_back(q, kK) == q && HeapUse() == use, "take_back: the same cells, nothing charged");
  Check(vouched ? iommu_work() == work : iommu_work() > work,
        vouched ? "take_back (vouched): no IOMMU work" : "take_back (enforced): unmapped");
  Check(MmioRead8(&nic.buf[kNetHdr + 12]) == 0x88 && MmioRead8(&nic.buf[kNetHdr + 13]) == 0xB5,
        "the taken-back cells keep their contents");
  uint64_t before = DmarResults().faults;
  used_before = MmioRead16(&nic.used->idx);
  Send(nic, 6);
  WaitMsec(500);
  uint64_t n = PollDmarFaults("devmem selftest: frame 6, buffer taken back");
  if (vouched) {
    Check(n == 0 && MmioRead16(&nic.used->idx) == static_cast<uint16_t>(used_before + 1),
          "frame 6 (vouched): after take_back the buffer is still mapped: sent, no DMA fault");
  } else {
    Check(n >= 1 && FaultAt(before, source, q), "frame 6: after take_back the device's read "
          "faulted at the cells");
  }
  Check(devmap_o(dev, q) == q, "devmap_o of the taken-back buffer: its bus word");
  Check(devmap_o(dev, q) == 0, "devmap_o of it again for the device: 0");
  used_before = MmioRead16(&nic.used->idx);
  Send(nic, 7);
  sent = WaitFor([&] { return MmioRead16(&nic.used->idx) == static_cast<uint16_t>(used_before + 1); }, 2000);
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

/* ----------------------------------------------------------------------
 * The cost of the lend routines (DevMemTiming, DevMemTimingScreen)
 * -------------------------------------------------------------------- */

namespace {

// A routine that does nothing, behind a leaf entry and behind a full entry
// (as KRAKEN_KABI_ENTRY_CALL builds the slots'), so that the entries' own
// cost can be told apart from the routines'.
extern "C" KRAKEN_SCC_ABI uint64_t DevMemTimingNothing(uint64_t, uint64_t) { return 0; }
extern "C" KRAKEN_SCC_ABI uint64_t DevMemTimingLeaf(uint64_t, uint64_t);
extern "C" KRAKEN_SCC_ABI uint64_t DevMemTimingFull(uint64_t, uint64_t);
__asm__(".text\n.globl DevMemTimingLeaf\nDevMemTimingLeaf:\n" KRAKEN_KABI_GUARD(21)
        "  xorl %eax, %eax\n  ret\n"
        KRAKEN_KABI_ENTRY_CALL("DevMemTimingFull", 21, "DevMemTimingNothing"));
// The full entries of lend and take_back (runtime_x64.cc).
extern "C" KRAKEN_SCC_ABI uint64_t SccKabiFull20(uint64_t, uint64_t);
extern "C" KRAKEN_SCC_ABI uint64_t SccKabiFull22(uint64_t, uint64_t);

constexpr uint64_t kTimingRuns = 5;
uint64_t gTimingIters = 0;  // per run (DevMemTiming's iters)
constexpr uint64_t kTimingCells = 256;      // a 2 KiB buffer: a small frame's
constexpr uint64_t kTimingBuffers = 8192;  // row C1

struct TimingRow {
  const char* label;
  uint64_t min, median;  // cycles per iteration (one call, or one pair)
  bool ok;
};
#if defined(KRAKEN_DOMAINS_K6) && KRAKEN_DOMAINS_K6
// K6b c2b: rows M1-M3 too (the owner gate's FS-base read), and the unit's
// name: rdtsc counts TSC ticks, which are core cycles only at the TSC's rate.
TimingRow gRows[16];
constexpr const char* kTimingUnit = "TSC ticks";
#else
TimingRow gRows[12];
#endif
uint64_t gRowCount = 0;

// The TSC between two LFENCEs (devmem_selftest.asm): a timed window
// brackets exactly the instructions between its two reads.
extern "C" KRAKEN_SCC_ABI uint64_t LfenceRdtscLfence();
uint64_t Tsc() { return LfenceRdtscLfence(); }

void Decimal(uint64_t v, int width) {
  char b[24];
  int n = 0;
  do {
    b[n++] = static_cast<char>('0' + v % 10);
    v /= 10;
  } while (v != 0);
  for (int i = n; i < width; ++i) DisplayString(" ");
  char out[24];
  for (int i = 0; i < n; ++i) out[i] = b[n - 1 - i];
  DisplayChars(out, static_cast<uint64_t>(n));
}

// Runs body gTimingIters times, kTimingRuns times over, and records the
// row: the least and the median cycles per iteration, and whether every
// call returned what it should.
template <typename F>
void Row(const char* label, const char* what, const char* per, F body) {
  uint64_t t[kTimingRuns];
  bool ok = true;
  for (uint64_t run = 0; run < kTimingRuns; ++run) {
    uint64_t bad = 0;
    uint64_t t0 = Tsc();
    for (uint64_t i = 0; i < gTimingIters; ++i) bad += body() ? 0 : 1;
    t[run] = Tsc() - t0;
    ok = ok && bad == 0;
  }
  for (uint64_t i = 1; i < kTimingRuns; ++i) {
    for (uint64_t j = i; j > 0 && t[j] < t[j - 1]; --j) {
      uint64_t x = t[j];
      t[j] = t[j - 1];
      t[j - 1] = x;
    }
  }
  if (gRowCount >= sizeof(gRows) / sizeof(gRows[0])) PANIC("devmem timing: more rows than gRows holds");
  TimingRow& r = gRows[gRowCount++];
  r = {label, (t[0] + gTimingIters / 2) / gTimingIters,
       (t[kTimingRuns / 2] + gTimingIters / 2) / gTimingIters, ok};
  DisplayString("devmem timing: ");
  DisplayString(label);
  DisplayString(" ");
  DisplayString(what);
  DisplayString(": min ");
  Decimal(r.min, 0);
  DisplayString(", median ");
  Decimal(r.median, 0);
#if defined(KRAKEN_DOMAINS_K6) && KRAKEN_DOMAINS_K6
  DisplayString(" ");
  DisplayString(kTimingUnit);
  DisplayString(" per ");
#else
  DisplayString(" cycles per ");
#endif
  DisplayString(per);
  DisplayString(ok ? "\n" : ", FAILED\n");
}

// A second handle for the device, given its domain, in the other lend
// mode: both modes in one boot.
alignas(64) uint64_t gTimingObject[8] = {kDeviceObjectMagic};

}  // namespace

uint64_t DevMemTiming(uint64_t dev, uint64_t iters, bool capacity) {
  gRowCount = 0;
  gTimingIters = iters;
  auto routine = [](SccKabiSlot n) {
    return reinterpret_cast<uint64_t(KRAKEN_SCC_ABI*)(uint64_t, uint64_t)>(
        const_cast<void*>(KabiRoutine(n)));
  };
  // What a unit calls: the routine table's words (leaf or full entries).
  auto entry = [](SccKabiSlot n) {
    return reinterpret_cast<uint64_t(KRAKEN_SCC_ABI*)(uint64_t, uint64_t)>(
        const_cast<void*>(gKabi.routine[n]));
  };
  using Fn = uint64_t(KRAKEN_SCC_ABI*)(uint64_t, uint64_t);
  Fn ln_try = routine(kSccRtLnTry), ln_new = routine(kSccRtLnNew) KRAKEN_OPASS_ONLY(, ln_new_v = routine(kSccRtLnNewV));
  Fn lend = entry(kSccRtLend), take_back = entry(kSccRtTakeBack) KRAKEN_OPASS_ONLY(, take_back_v = entry(kSccRtTakeBackV));
  Fn devmap_o = entry(kSccRtDevmapO), unmap = entry(kSccRtDevmemUnmap);
  Fn leaf = &DevMemTimingLeaf, full = &DevMemTimingFull;
  Fn lend_full = &SccKabiFull20, take_back_full = KRAKEN_OPASS_OR(&SccKabiFull22, &SccKabiFull48);
  uint64_t failures = 0;
  auto check = [&](bool ok, const char* what) {
    if (ok) return;
    DisplayString("devmem timing: ");
    DisplayString(what);
    DisplayString(": FAILED\n");
    ++failures;
  };
  DmarDomain* domain = DevMemDeviceDomain(dev);
  bool vouched = DevMemLendMode(dev) == LendMode::kVouched;
  uint64_t other = reinterpret_cast<uint64_t>(gTimingObject);
  check(domain != nullptr &&
            DevMemAddDevice(other, domain, vouched ? LendMode::kEnforced : LendMode::kVouched),
        "a second handle for the device, in the other lend mode");
  if (failures != 0) return failures;
  uint64_t vdev = vouched ? dev : other, edev = vouched ? other : dev;
  check(ln_try(vdev, kTimingCells) == 1 && ln_try(edev, kTimingCells) == 1,
        "a buffer of 256 cells reserved for each");
  if (failures != 0) return failures;
  uint64_t vq = KRAKEN_OPASS_OR(ln_new, ln_new_v)(vdev, kTimingCells), eq = ln_new(edev, kTimingCells);
  const uint64_t k = kTimingCells;

  // The entries and the routines need a TCB (%fs) and a kernel stack
  // (gs:0, Cpu::stack_top); there is no unit thread yet, so both are this
  // test's own for the timing, interrupts off, and put back after.
  auto* tcb = reinterpret_cast<uint64_t*>(AllocatePages(1));
  memset(tcb, 0, 4096);
  tcb[0] = reinterpret_cast<uint64_t>(tcb);  // SccTcb::self
  alignas(64) static uint64_t cpu[8];
  constexpr uint64_t kStackPages = 8;
  cpu[0] = AllocatePages(kStackPages) + kStackPages * 4096;  // Cpu::stack_top
  cpu[2] = uint64_t{1} << 63;  // Cpu::isr_stack_top: far above any stack here
  uint64_t rflags;
  __asm__ volatile("pushfq\n  popq %0\n  cli" : "=r"(rflags)::"memory");
  uint64_t saved_fs = rdmsr(kFsBaseMSR), saved_gs = rdmsr(kGsBaseMSR);
  wrmsr(kFsBaseMSR, reinterpret_cast<uint64_t>(tcb));
  wrmsr(kGsBaseMSR, reinterpret_cast<uint64_t>(cpu));

  Row("E0", "empty loop", "iteration", [] {
    __asm__ volatile("" ::: "memory");
    return true;
  });
  Row("E1", "empty call through a leaf entry", "call", [&] { return leaf(0, 0) == 0; });
  Row("E2", "empty call through a full entry", "call", [&] { return full(0, 0) == 0; });
  Row("V1", "lend + take_back, vouched (leaf entries)", "pair",
      [&] { return lend(vdev, vq) == vq && KRAKEN_OPASS_OR(take_back, take_back_v)(vq, k) == vq; });
  Row("N1", "lend + take_back, enforced (full entries, IOMMU work)", "pair",
      [&] { return lend(edev, eq) == eq && take_back(eq, k) == eq; });
  Row("V2", "devmap_o + unmap, vouched (leaf entries)", "pair", [&] {
    bool ok = devmap_o(vdev, vq) == vq;
    unmap(vdev, vq);
    return ok;
  });
  Row("N2", "devmap_o + unmap, enforced (full entries, IOMMU work)", "pair", [&] {
    bool ok = devmap_o(edev, eq) == eq;
    unmap(edev, eq);
    return ok;
  });
  Row("V3", "lend + take_back, vouched, through the full entries", "pair",
      [&] { return lend_full(vdev, vq) == vq && take_back_full(vq, k) == vq; });
  // The candidate inline sequences: what compiled code would do instead of
  // a call (devmem_x64.h, the state word), with a plain store and with
  // lock cmpxchg.
  Row("I1", "lend + take_back inline, plain stores", "pair", [&] {
    uint64_t bad = 0;
    __asm__ volatile(
        "movq -16(%[q]), %%rax\n  movl %%eax, %%ecx\n  andl $" KRAKEN_STR(KRAKEN_LEND_OWNER_DROP) ", %%ecx\n"
        "  cmpl $0xB505, %%ecx\n  jne 1f\n  cmpq -24(%[q]), %[dev]\n  jne 1f\n"
        "  andl $" KRAKEN_STR(KRAKEN_LEND_OWNER_KEEP) ", %%eax\n  orl $0xB506, %%eax\n  orq gLendCycle(%%rip), %%rax\n"
        "  movq %%rax, -16(%[q])\n"
        "  movq -16(%[q]), %%rax\n  movl %%eax, %%ecx\n  andl $" KRAKEN_STR(KRAKEN_LEND_OWNER_DROP) ", %%ecx\n"
        "  cmpl $0xB506, %%ecx\n  jne 1f\n  cmpq -32(%[q]), %[k]\n  jne 1f\n"
        "  andl $" KRAKEN_STR(KRAKEN_LEND_OWNER_KEEP) ", %%eax\n  orl $0xB505, %%eax\n  orq gLendCycle(%%rip), %%rax\n"
        "  movq %%rax, -16(%[q])\n  jmp 2f\n1:\n  incq %[bad]\n2:\n"
        : [bad] "+r"(bad)
        : [q] "r"(vq), [dev] "r"(vdev), [k] "r"(k)
        : "rax", "rcx", "memory", "cc");
    return bad == 0;
  });
  Row("I2", "lend + take_back inline, lock cmpxchg", "pair", [&] {
    uint64_t bad = 0;
    __asm__ volatile(
        "movq -16(%[q]), %%rax\n  movl %%eax, %%ecx\n  andl $" KRAKEN_STR(KRAKEN_LEND_OWNER_DROP) ", %%ecx\n"
        "  cmpl $0xB505, %%ecx\n  jne 1f\n  cmpq -24(%[q]), %[dev]\n  jne 1f\n"
        "  movl %%eax, %%ecx\n  andl $" KRAKEN_STR(KRAKEN_LEND_OWNER_KEEP) ", %%ecx\n  orl $0xB506, %%ecx\n"
        "  orq gLendCycle(%%rip), %%rcx\n  lock cmpxchgq %%rcx, -16(%[q])\n  jne 1f\n"
        "  movq -16(%[q]), %%rax\n  movl %%eax, %%ecx\n  andl $" KRAKEN_STR(KRAKEN_LEND_OWNER_DROP) ", %%ecx\n"
        "  cmpl $0xB506, %%ecx\n  jne 1f\n  cmpq -32(%[q]), %[k]\n  jne 1f\n"
        "  movl %%eax, %%ecx\n  andl $" KRAKEN_STR(KRAKEN_LEND_OWNER_KEEP) ", %%ecx\n  orl $0xB505, %%ecx\n"
        "  orq gLendCycle(%%rip), %%rcx\n  lock cmpxchgq %%rcx, -16(%[q])\n  jne 1f\n"
        "  jmp 2f\n1:\n  incq %[bad]\n2:\n"
        : [bad] "+r"(bad)
        : [q] "r"(vq), [dev] "r"(vdev), [k] "r"(k)
        : "rax", "rcx", "memory", "cc");
    return bad == 0;
  });
#if defined(KRAKEN_DOMAINS_K6) && KRAKEN_DOMAINS_K6
  // K6b c2b: what the owner gate's one FS-base read costs (rdmsr; the gate
  // runs it once per gated call, the leaves never), against the loads that
  // could replace it: %fs:0 (the TCB's self word) and %gs:0 (the CPU's).
  Row("M1", "rdmsr IA32_FS_BASE (the owner gate's read)", "read",
      [] { return rdmsr(kFsBaseMSR) != 0; });
  Row("M2", "movq %fs:0 (the TCB's self word)", "read", [] {
    uint64_t v;
    __asm__ volatile("movq %%fs:0, %0" : "=r"(v)::"memory");
    return v != 0;
  });
  Row("M3", "movq %gs:0 (the CPU's stack top)", "read", [] {
    uint64_t v;
    __asm__ volatile("movq %%gs:0, %0" : "=r"(v)::"memory");
    return v != 0;
  });
#endif
  // Capacity: 8192 buffers of 256 cells for one device; then the pair on
  // the last one made costs what it costs on the first (no search).
  if (capacity) {
    // The heap budget raised for the 64 MiB the 8192 buffers take (two
    // pages each), and put back after: the image's HEAP_MB is the unit's.
    uint64_t budget = HeapBudget();
    HeapSetBudget(budget + kTimingBuffers * 2 * 4096 / 16);
    uint64_t made = 0, last = 0;
    for (uint64_t i = 0; i < kTimingBuffers; ++i) {
      if (ln_try(vdev, kTimingCells) != 1) break;
      last = KRAKEN_OPASS_OR(ln_new, ln_new_v)(vdev, kTimingCells);
      ++made;
    }
    DisplayString("devmem timing: C1 buffers made for one device: ");
    Decimal(made, 0);
    DisplayString("\n");
    check(made == kTimingBuffers, "C1: 8192 buffers of 256 cells for one device");
    if (made == kTimingBuffers) {
      Row("C1", "lend + take_back, vouched, on the 8192nd buffer", "pair",
          [&] { return lend(vdev, last) == last && KRAKEN_OPASS_OR(take_back, take_back_v)(last, k) == last; });
    }
    HeapSetBudget(budget);
  }

  wrmsr(kGsBaseMSR, saved_gs);
  wrmsr(kFsBaseMSR, saved_fs);
  if (rflags & 0x200) __asm__ volatile("sti" ::: "memory");
  for (uint64_t i = 0; i < gRowCount; ++i) check(gRows[i].ok, gRows[i].label);
  DisplayString("devmem timing: done, failures ");
  Decimal(failures, 0);
  DisplayString("\n");
  return failures;
}

void DevMemTimingScreen(uint64_t dev) {
  uint64_t failures = dev != 0 ? DevMemTiming(dev, 100000, true) : 1;
  if (dev == 0) DisplayString("devmem timing: no device handed out\n");
  // One static screen: the whole framebuffer cleared to black first (the
  // firmware's logo and the boot text gone, so nothing old shows through a
  // short line), then the table from the top left, white on black, at twice
  // the usual size where 16 lines fit; decimal numbers in fixed columns; a
  // check value per row ((min + median) mod 97) and for the table (the sum
  // of every number mod 9973), so that a transcription from a photograph
  // or a video frame can be checked. Nothing is drawn after it.
  DisplayClear(DisplayRows(2) >= 16 ? 2 : 1);
#if defined(KRAKEN_DOMAINS_K6) && KRAKEN_DOMAINS_K6
  // K6b c2b: up to 16 rows, two to a line (rows 1 and 2, 3 and 4, ...), so
  // that the table still fits the 16 lines; the same numbers and checks.
  DisplayString("devmem timing, TSC ticks\n");
  DisplayString("row     min  median  chk   row     min  median  chk\n");
  uint64_t sum = 0;
  const char* first_bad = nullptr;
  for (uint64_t i = 0; i < gRowCount; ++i) {
    const TimingRow& r = gRows[i];
    DisplayString(r.label);
    Decimal(r.min, 8);
    Decimal(r.median, 8);
    DisplayString("   ");
    Decimal((r.min + r.median) % 97 / 10, 1);
    Decimal((r.min + r.median) % 97 % 10, 1);
    DisplayString(i % 2 == 0 && i + 1 < gRowCount ? "   " : "\n");
    sum += r.min + r.median;
    if (!r.ok && first_bad == nullptr) first_bad = r.label;
  }
#else
  DisplayString("devmem timing, cycles\n");
  DisplayString("row     min  median  chk\n");
  uint64_t sum = 0;
  const char* first_bad = nullptr;
  for (uint64_t i = 0; i < gRowCount; ++i) {
    const TimingRow& r = gRows[i];
    DisplayString(r.label);
    Decimal(r.min, 8);
    Decimal(r.median, 8);
    DisplayString("   ");
    Decimal((r.min + r.median) % 97 / 10, 1);
    Decimal((r.min + r.median) % 97 % 10, 1);
    DisplayString("\n");
    sum += r.min + r.median;
    if (!r.ok && first_bad == nullptr) first_bad = r.label;
  }
#endif
  DisplayString("table check ");
  Decimal(sum % 9973, 4);
  DisplayString("\n");
  if (failures == 0) {
    DisplayString("PASS\n");
  } else {
    DisplayString("FAIL ");
    DisplayString(first_bad != nullptr ? first_bad : "setup");
    DisplayString("\n");
  }
  for (;;) __asm__ volatile("cli\n  hlt" ::: "memory");
}

#if KRAKEN_D2_SELFTEST
/* D2_SELFTEST=1: a second virtio-net function B,
   handed out in its own DMA domain next to the first (A), and DMA isolation
   between them: N1 (B's read of a buffer mapped only for A faults with B's
   SID, B's domain and the not-present reason, with a positive control: the
   same buffer mapped for B goes out), N2 (an unmap for one device leaves the
   other's mapping), and per-maker pool ranges. Frames carry the marker with
   a letter: A's p, q, r and B's u, v, w, x, y; qemu_smoke.py --d2 checks
   which captures hold which (q, v and y must be absent). */
namespace {
alignas(64) uint64_t gD2Object[8] = {kDeviceObjectMagic};
VirtioNetFn gD2Fn;
DmarDomain* gD2Dom = nullptr;
bool gD2Ready = false;
#if defined(KRAKEN_DOMAINS_K6) && KRAKEN_DOMAINS_K6
// B's MSI-X table for the teardown checks, mapped by D2Prepare: a mapping
// that changes a range's memory type is made before the other CPUs start,
// since FlushTlbAndCaches flushes the calling CPU only.
MsixTable gD2Msix;
bool gD2HaveMsix = false;
#endif
uint32_t gD2RefReason = 0x100;  // the reason of A's own not-present read (frame 3)

// The reason of the first record of the last poll (n records) for `source`
// at `page`, or 0x100.
uint32_t D2ReasonAt(uint64_t n, uint64_t source, uint64_t page) {
  const DmarReport& rep = DmarResults();
  for (uint64_t k = 0; k < n && k < 8; ++k) {
    uint64_t hi = rep.last[k][0], lo = rep.last[k][1];
    if ((hi & 0xFFFF) == source && (lo & ~0xFFFull) == page) return (hi >> 32) & 0xFF;
  }
  return 0x100;
}

// D2FaultIs: a fault for `source` at `page` in the last poll, whose source's
// domain is `domain` and whose reason is A's reference reason.
bool D2FaultIs(uint64_t n, uint64_t source, uint64_t page, uint64_t domain) {
  uint32_t reason = D2ReasonAt(n, source, page);
  PciFunctionId f = {0, static_cast<uint8_t>(source >> 8), static_cast<uint8_t>((source >> 3) & 0x1F),
                     static_cast<uint8_t>(source & 7)};
  uint64_t did = DmarDomainId(DmarDomainOf(f));
  DisplayString("devmem selftest: d2: fault source ");
  DisplayUint64(source);
  DisplayString(" domain ");
  DisplayUint64(did);
  DisplayString(" reason ");
  DisplayUint64(reason);
  DisplayString(" (reference ");
  DisplayUint64(gD2RefReason);
  DisplayString(")\n");
  return reason != 0x100 && reason == gD2RefReason && did == domain;
}

// Hands out B before anything is created (the pool split needs an untouched
// pool): its own domain, the pool's tables (structure only: DmarPrepareRange
// writes no leaf entry), bus mastering, the split, the device table.
void D2Prepare(const VirtioNetFn& a) {
  if (!FindVirtioNetSecond(&gD2Fn)) {
    Check(false, "d2: a second virtio-net function");
    return;
  }
  PciFunctionId id = {gD2Fn.segment, gD2Fn.bus, gD2Fn.dev, gD2Fn.fn};
  gD2Dom = DmarAddDomain(id);
  if (gD2Dom == nullptr) {
    // Refused: B is under no unit set up; A stays handed out.
    DisplayString("devmem selftest: d2: second function refused, the first stays handed out\n");
    return;
  }
  uint64_t lo, hi;
  DevMemPoolRange(&lo, &hi);
  bool prepared = DmarPrepareRange(gD2Dom, lo, hi);
  StartBusMastering(id.segment, id.bus, id.dev, id.fn); StartBusMastering(a.segment, a.bus, a.dev, a.fn);  // the second walk cleared A's BME
  DmarDomain* da = DmarDomainOf({a.segment, a.bus, a.dev, a.fn});
  Check(prepared && DmarDomainId(da) == 1 && DmarDomainId(gD2Dom) == 2 && DmarDomainCount() == 2,
        "d2: two functions, domains 1 and 2, the pool's tables prepared for both (no leaf)");
  uint64_t b = reinterpret_cast<uint64_t>(gD2Object);
  Check(DevMemSplitPool(b, KRAKEN_DEVMEM_SPLIT_A), "d2: the pool split per maker");
#if defined(KRAKEN_DOMAINS_K6) && KRAKEN_DOMAINS_K6
  // K6 t3: B in the image's lend mode, so that a vouched build tests
  // the vouched unmap at the return.
  DevMemAddDevice(b, gD2Dom, KRAKEN_LEND_MODE ? LendMode::kVouched : LendMode::kEnforced);
  gD2HaveMsix = FindMsixTable(id, "k6 B", &gD2Msix);
#else
  DevMemAddDevice(b, gD2Dom);
#endif
  gD2Ready = true;
  AssertGrantedBusMastering("d2 selftest: the second function handed out");
}

// Sends one request on nic's send queue from [buf, buf + header + frame),
// marked with `ch`; returns the new avail index.
uint16_t D2Send(Nic& nic, uint64_t buf, char ch) {
  alignas(8) uint8_t frame[kNetHdr + kFrame];
  BuildFrame(frame, nic.mac, ch);
  uint16_t idx = static_cast<uint16_t>(MmioRead16(&nic.avail->idx) + 1);
  const VirtqSubmitArgs a = {frame, buf, kNetHdr + kFrame, &nic.desc[0], buf, &nic.avail->ring[(idx - 1) % kQueueEntries],
                             &nic.avail->idx, idx, nic.notify, kTxQueue};
  VirtqSubmit(&a);
  return idx;
}

// Sends and waits: true if the device used the request; `faults` gets the
// number of fault records of the poll after it.
bool D2SendWait(Nic& nic, uint64_t buf, char ch, uint64_t* faults, const char* where) {
  uint16_t idx = D2Send(nic, buf, ch);
  bool used = WaitFor([&] { return MmioRead16(&nic.used->idx) == idx; }, 2000);
  WaitMsec(100);
  *faults = PollDmarFaults(where);
  return used;
}

// B's send queue, in memory created for B (from B's part of the pool).
bool D2BringUp(Nic& nic, uint64_t dev) {
  const VirtioNetFn& fn = gD2Fn;
  nic = {};
  nic.common = fn.bar + fn.common.offset;
  for (int i = 0; i < 6; ++i) nic.mac[i] = fn.mac[i];
  uint64_t desc = Create(dev, sizeof(Desc) * kQueueEntries, 16);
  uint64_t avail = Create(dev, sizeof(Avail), 2);
  uint64_t used = Create(dev, sizeof(Used), 4);
  if (desc == 0 || avail == 0 || used == 0) return false;
  if (Map(dev, desc) != desc || Map(dev, avail) != avail || Map(dev, used) != used) return false;
  nic.desc = reinterpret_cast<volatile Desc*>(desc);
  nic.avail = reinterpret_cast<volatile Avail*>(avail);
  nic.used = reinterpret_cast<volatile Used*>(used);
  MmioWrite16(&nic.avail->flags, kAvailNoInterrupt);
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
  nic.w16(kQueueMsixVector, 0xFFFF);
  nic.w64(kQueueDesc, desc);
  nic.w64(kQueueDriver, avail);
  nic.w64(kQueueDevice, used);
  nic.w16(kQueueEnable, 1);
  nic.notify = fn.bar + fn.notify.offset +
               uint64_t{nic.r16(kQueueNotifyOff)} * fn.notify_off_multiplier;
  nic.w8(kDeviceStatus, kAcknowledge | kDriver | kFeaturesOk | kDriverOk);
  bool live = (nic.r8(kDeviceStatus) & kNeedsReset) == 0;
  return reset && offered && features_ok && size_ok && live;
}

void D2Run(Nic& a, uint64_t deva, uint64_t srca) {
  if (!gD2Ready) return;
  uint64_t devb = reinterpret_cast<uint64_t>(gD2Object);
  uint64_t srcb = uint64_t{gD2Fn.bus} << 8 | uint64_t{gD2Fn.dev} << 3 | gD2Fn.fn;
  uint64_t dida = 1, didb = DmarDomainId(gD2Dom);
  uint64_t refused = DevMemRefusedUnmaps();
  // Per maker: each maker's creations come from its own part of the pool.
  uint64_t alo, ahi, blo, bhi;
  DevMemMakerRange(deva, &alo, &ahi);
  DevMemMakerRange(devb, &blo, &bhi);
  uint64_t xa = Create(deva, 4096, 8), xb = Create(devb, 4096, 8);
  Check(xa != 0 && xb != 0 && alo <= xa && xa + 4096 <= ahi && blo <= xb && xb + 4096 <= bhi &&
            ahi == blo,
        "d2 N3: A's creation in A's part, B's in B's part, the parts adjacent");
  Nic b;
  bool up = D2BringUp(b, devb);
  Check(up, "d2: B's send queue of 8 live, in memory created for B");
  if (!up) return;
  uint64_t n = 0;
  // Positive: B sends from its own buffer.
  Check(Map(devb, xb) == xb && D2SendWait(b, xb, 'u', &n, "d2: frame u") && n == 0,
        "d2: frame u: B sent from a buffer mapped for B, no DMA fault");
  // N1: a buffer mapped only for A; B's read faults with B's SID and domain.
  Check(Map(deva, xa) == xa, "d2 N1: A's buffer mapped for A only");
  D2SendWait(b, xa, 'v', &n, "d2: frame v, A's buffer");
  Check(n >= 1 && D2FaultIs(n, srcb, xa, didb),
        "d2 N1: frame v: B's read of A's buffer faulted: B's source, B's domain, not-present reason");
  // Positive control in the same boot: the same buffer mapped for B too.
  Check(Map(devb, xa) == xa && D2SendWait(b, xa, 'w', &n, "d2: frame w") && n == 0,
        "d2 N1 control: frame w: the same buffer mapped for B goes out, no DMA fault");
  Unmap(devb, xa);
  Unmap(deva, xa);
  // N2: one allocation (B's) mapped for both; an unmap for one leaves the other.
  uint64_t s = Create(devb, 4096, 8);
  Check(s != 0 && Map(deva, s) == s && Map(devb, s) == s, "d2 N2: B's buffer mapped for A and B");
  Check(D2SendWait(a, s, 'p', &n, "d2: frame p") && n == 0, "d2 N2: frame p: A sent from it");
  Unmap(deva, s);
  Check(D2SendWait(b, s, 'x', &n, "d2: frame x") && n == 0,
        "d2 N2: frame x: after A's unmap, B still sends from it, no DMA fault");
  D2SendWait(a, s, 'q', &n, "d2: frame q, unmapped for A");
  Check(n >= 1 && D2FaultIs(n, srca, s, dida), "d2 N2: frame q: A's read faulted (A's source and domain)");
  Check(Map(deva, s) == s, "d2 N2: mapped for A again");
  Unmap(devb, s);
  Check(D2SendWait(a, s, 'r', &n, "d2: frame r") && n == 0,
        "d2 N2: frame r: after B's unmap, A still sends from it, no DMA fault");
  D2SendWait(b, s, 'y', &n, "d2: frame y, unmapped for B");
  Check(n >= 1 && D2FaultIs(n, srcb, s, didb), "d2 N2: frame y: B's read faulted (B's source and domain)");
  Unmap(deva, s);
  Unmap(devb, xb);
  Check(DevMemRefusedUnmaps() == refused, "d2: no unmap refused");
}
}  // namespace
#endif  // KRAKEN_D2_SELFTEST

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
#if KRAKEN_D2_SELFTEST
  D2Prepare(fn);
#endif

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
    for (uint64_t i = 0; zero && i < 4096; ++i) zero = Load8(reinterpret_cast<const uint8_t*>(a) + i) == 0;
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
  MmioWrite16(&nic.avail->flags, kAvailNoInterrupt);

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
  bool sent = WaitFor([&] { return MmioRead16(&nic.used->idx) == 1; }, 2000);
  Check(sent && MmioRead32(&nic.used->ring[0].id) == 0, "frame 1: the device read the mapped ring and "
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
  sent = WaitFor([&] { return MmioRead16(&nic.used->idx) == 2; }, 2000);
  Check(sent && MmioRead32(&nic.used->ring[1].id) == 0, "frame 2: the refusals and the second device's "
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
  // The granularity (the unit's report, VT-d 11.4.6.3 IAIG, through the
  // registers; the request, through the queue): with CAP.PSI (bit 39) the
  // buffer's pages alone, else the whole domain.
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
#if KRAKEN_D2_SELFTEST
  gD2RefReason = D2ReasonAt(n, source, buf);
#endif
  DisplayString("devmem selftest: frame 3: used index now ");
  DisplayUint64(MmioRead16(&nic.used->idx));
  DisplayString("\n");

  // (c) The buffer mapped again, read-only (DevMemMapFor, which slot 15
  // calls with writable set). The device only reads a buffer it sends, so
  // frame 4 goes out with no fault. The unmap above invalidated the IOTLB,
  // so the device's first access walks the read-only entry.
  Check(DevMemMapFor(dev, buf, false) == buf, "map of the buffer read-only");
  uint16_t used_before = MmioRead16(&nic.used->idx);
  Send(nic, 4);
  sent = WaitFor([&] { return MmioRead16(&nic.used->idx) == static_cast<uint16_t>(used_before + 1); }, 2000);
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

  // The heap budget: lowered to the use plus two pages' worth of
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
      intact = Load8(reinterpret_cast<const uint8_t*>(a) + i) == 0xA5;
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
    // Lendable buffers keep their records on their own header pages: a
    // full table does not refuse them.
    DevMemSetRecordLimit(made + 4);
    LendFn ln_try = reinterpret_cast<LendFn>(const_cast<void*>(KabiRoutine(kSccRtLnTry)));
    LendFn ln_new = reinterpret_cast<LendFn>(const_cast<void*>(KabiRoutine(KRAKEN_BY_LEND_MODE(dev, kSccRtLnNew, kSccRtLnNewV))));
    Check(ln_try(dev, 1) == 1 && ln_new(dev, 1) != 0 && DevMemRecordCount() == made + 4,
          "record table: filled again, a lendable buffer is still made (it needs no record there)");
    DevMemSetRecordLimit(kDevMemRecords);
  }

  // The lend routines' rows (DevMemTiming), before the lendable buffers'
  // own checks, which seal the device table: a functional check only
  // (QEMU's cycles are not the hardware's), with 1000 iterations per run so
  // that the enforced rows' IOMMU work stays short under emulation.
  gFailures += DevMemTiming(dev, 1000, false);

  // Before exhaustion, which needs the pool; after the checks that count
  // refused unmaps from `refused` (this test refuses one more).
  LendSelfTest(nic, dev, buf, source, xdev);
#if KRAKEN_D2_SELFTEST
  D2Run(nic, dev, source);
  // With the split, A's creations end at the end of A's part.
  if (gD2Ready) DevMemMakerRange(dev, &pool_lo, &pool_hi);
#endif

#if KRAKEN_DOMAINS_K6
  // The K6 self-test (after DomainInit) needs the pool: no exhaustion here.
  (void)pool_hi;
  DisplayString("devmem selftest: exhaustion skipped (DOMAINS_K6: the K6 self-test needs the pool)\n");
#else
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
#endif
  DisplayString("devmem selftest: done, failures ");
  DisplayUint64(gFailures);
  DisplayString("\n");
}

#if KRAKEN_DOMAINS_K6
/* ----------------------------------------------------------------------
 * The DOMAINS K6a self-test (DevMemK6SelfTest)
 * -------------------------------------------------------------------- */
#include "domain_x64.h"  // DomRoot, DomNew, DomNameOf
#include "line_x64.h"    // K6b: LineCreate, SccRtRebind
#include "dom_ord_x64.h"  // DomXchg64, DomCas64: the sweep race's handshake words
#include "ord_x64.h"      // OrdLoad64

#ifndef KRAKEN_K6_END
#define KRAKEN_K6_END 0
#endif

namespace {

uint64_t gK6Failures = 0;

void K6Check(bool ok, const char* what) {
  DisplayString("devmem k6: ");
  DisplayString(what);
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
  if (!ok) ++gK6Failures;
}

// t9: DevMemReturn's probe; the owner word must be the target at step 4
// only.
uint64_t gProbeTarget = 0, gProbeSteps = 0, gProbeBad = 0;
void ReturnProbe(int step, uint64_t owner) {
  ++gProbeSteps;
  if ((owner == gProbeTarget) != (step == 4)) ++gProbeBad;
}

// K6b t7: the kill probe (gDevMemKillProbe, at the start of each kill's
// return): at C2's return it records whether C2's devices are TORN with bus
// mastering read back off (the teardown rule), then kills P, C2's parent: a kill that
// overlaps C2's, after C2's teardown (M1).
DomRecord* gK6KillC2 = nullptr;
#if KRAKEN_K6_END == 7 || KRAKEN_K6_END == 8
uint64_t gK6RaceDev = 0;  // the owner-change race: the gate probe's device (END commit_ln / commit_create)
#endif
DomRecord* gK6KillP = nullptr;
uint64_t gK6KillDevs[2] = {0, 0};
PciFunctionId gK6KillFns[2] = {};
uint64_t gK6KillN = 0;
bool gK6ProbeRan = false, gK6TornSeen = false;
void KillProbe(DomRecord* d) {
  if (d != gK6KillC2 || gK6ProbeRan) return;
  gK6ProbeRan = true;
  gK6TornSeen = gK6KillN != 0;
  for (uint64_t j = 0; j < gK6KillN; ++j) {
    gK6TornSeen = gK6TornSeen && DevMemIsTorn(gK6KillDevs[j]) && !BusMasteringOn(gK6KillFns[j]);
  }
  DomKill(DomRoot(), gK6KillP, nullptr);
}

}  // namespace

// The checks, in order: start owners; t6's positive twin (a child
// domain C as owner and HOME: lend and take_back through the slot entries
// and the full entries); tB (teardown: TORN, bus mastering read back off; a
// second teardown and a return while OWNED refused); t9 and t2 (the return
// to C: the owner published last, the generation bumped, the lent buffer
// reclaimed, its mapping removed; a re-lend's token at the new generation
// takes back through both entries, returning q); t4 (0xFFFF wraps to 0, and
// a generation-0 token takes back again). The steps whose expected outcome
// ends the unit (a stale token, a foreign HOME) are K6_END builds, one per
// boot.
void DevMemK6SelfTest(const VirtioNetFn& fn, uint64_t dev) {
  DisplayString("devmem k6: start\n");
  using Fn = uint64_t(KRAKEN_SCC_ABI*)(uint64_t, uint64_t);
  auto routine = [](SccKabiSlot n) { return reinterpret_cast<Fn>(const_cast<void*>(KabiRoutine(n))); };
  // What a unit calls: the routine table's words (the leaves of 20 and 22).
  auto entry = [](SccKabiSlot n) { return reinterpret_cast<Fn>(const_cast<void*>(gKabi.routine[n])); };
  Fn ln_try = routine(kSccRtLnTry), ln_new = routine(KRAKEN_BY_LEND_MODE(dev, kSccRtLnNew, kSccRtLnNewV));
  Fn lend = entry(kSccRtLend), take_back = entry(KRAKEN_BY_LEND_MODE(dev, kSccRtTakeBack, kSccRtTakeBackV));
  Fn lend_full = &SccKabiFull20, take_back_full = KRAKEN_BY_LEND_MODE(dev, &SccKabiFull22, &SccKabiFull48);
  auto iommu_work = [] {
    const DmarReport& r = DmarResults();
    return r.table_writes + r.iotlb_page_selective + r.iotlb_coarser;
  };
  constexpr uint64_t kK = 512;
  const PciFunctionId f = {fn.segment, fn.bus, fn.dev, fn.fn};
  const uint64_t root = DomNameOf(DomRoot());

  // C, made before the test's own %gs replaces the CPU's.
  DomRecord* child = nullptr;
  bool made = DomNew(DomRoot(), false, uint64_t{1} << 16, &child) == kDomOk && child != nullptr;
  const uint64_t c = made ? DomNameOf(child) : 0;

  // A TCB (%fs, its HOME the test's to set) and a kernel stack (gs:0) of the
  // test's own, interrupts off, as in DevMemTiming; put back after.
  auto* tcb = reinterpret_cast<uint64_t*>(AllocatePages(1));
  memset(tcb, 0, 4096);
  tcb[0] = reinterpret_cast<uint64_t>(tcb);  // SccTcb::self
  auto home = [tcb](uint64_t name) { tcb[offsetof(SccTcb, home) / 8] = name; };
  home(root);
  alignas(64) static uint64_t cpu[8];
  constexpr uint64_t kStackPages = 8;
  cpu[0] = AllocatePages(kStackPages) + kStackPages * 4096;  // Cpu::stack_top
  cpu[2] = uint64_t{1} << 63;  // Cpu::isr_stack_top: far above any stack here
  uint64_t rflags;
  __asm__ volatile("pushfq\n  popq %0\n  cli" : "=r"(rflags)::"memory");
  uint64_t saved_fs = rdmsr(kFsBaseMSR), saved_gs = rdmsr(kGsBaseMSR);
  // K6b: the CPU's LAPIC and its id, for rebind's CPU test and its wake.
  reinterpret_cast<Cpu*>(cpu)->lapic = reinterpret_cast<const Cpu*>(saved_gs)->lapic;
  reinterpret_cast<Cpu*>(cpu)->lapic_id = reinterpret_cast<const Cpu*>(saved_gs)->lapic_id;
  reinterpret_cast<Cpu*>(cpu)->index = reinterpret_cast<const Cpu*>(saved_gs)->index;
  gDevMemK6TestTcb = reinterpret_cast<uint64_t>(tcb);
  wrmsr(kFsBaseMSR, reinterpret_cast<uint64_t>(tcb));
  wrmsr(kGsBaseMSR, reinterpret_cast<uint64_t>(cpu));

  K6Check(root != 0 && DevMemOwner(dev) == root && DevMemGen(dev) == 0 && !DevMemIsTorn(dev),
          "M5: after DevMemStartOwners the owner is the root, generation 0, OWNED");
  K6Check(DevMemSetFunction(dev, f), "the device's PCI function set (for teardown)");
  K6Check(made, "a child domain C of the root (DomNew)");
  K6Check(ln_try(dev, kK) == 1, "ln_try of 512 cells by the owner's HOME (the root)");
  const uint64_t q = ln_new(dev, kK);
  K6Check(q != 0, "ln_new: the buffer q");

  // t6, the positive twin: owner C, HOME C.
  DevMemSetOwner(dev, c);
  home(c);
  K6Check(lend(dev, q) == q && take_back(q, kK) == q,
          "t6 twin: owner C, HOME C: lend + take_back through the slot entries");
  K6Check(lend_full(dev, q) == q && take_back_full(q, kK) == q,
          "t6 twin: owner C, HOME C: lend + take_back through the full entries");
  DevMemSetOwner(dev, root);
  home(root);

  // tB: teardown.
  K6Check(!DevMemReturn(dev, root), "tB: a return while OWNED is refused");
  K6Check(lend(dev, q) == q, "tB: q lent before the teardown");
  uint64_t work = iommu_work();
  K6Check(DevMemTeardown(dev) && DevMemIsTorn(dev) && !BusMasteringOn(f),
          "tB: teardown: TORN, bus mastering read back off (the TORN assert held)");
  K6Check(!DevMemTeardown(dev), "tB: a second teardown is refused");

  // t9 and t2: the return to C.
  const uint16_t g0 = DevMemGen(dev);
  gProbeTarget = c;
  gProbeSteps = gProbeBad = 0;
  gDevMemReturnProbe = &ReturnProbe;
  bool returned = DevMemReturn(dev, c);
  gDevMemReturnProbe = nullptr;
  K6Check(returned && gProbeSteps == 4 && gProbeBad == 0,
          "t9: the return publishes the owner LAST (after unmap, bump and reclaim)");
  K6Check(DevMemGen(dev) == static_cast<uint16_t>(g0 + 1), "t2: the return bumps the generation");
  K6Check(DevMemLendState(q) == kLendFree && !DevMemIsTorn(dev) && DevMemOwner(dev) == c,
          "t2: the lent buffer reclaimed to free; owner C published; OWNED");
  K6Check(iommu_work() > work, "t2: the return unmapped the buffer (IOMMU table writes)");
  // The new owner's driver resets the device, then masters the bus again.
  StartBusMastering(f.segment, f.bus, f.dev, f.fn);
  home(c);
  const uint64_t tok1 = q | uint64_t{DevMemGen(dev)} << kTokenGenShift;
  K6Check(lend(dev, q) == q && take_back_full(tok1, kK) == q,
          "t2: re-lent at the new generation: its token takes back through the full entry, "
          "returning q (M1)");
  K6Check(lend(dev, q) == q && take_back(tok1, kK) == q,
          "t2: and through the slot entry (a token with a generation leaves the leaf)");

  // t4: the wrap.
  DevMemSetGen(dev, 0xFFFF);
  K6Check(lend(dev, q) == q && DevMemTeardown(dev) && DevMemReturn(dev, c) && DevMemGen(dev) == 0,
          "t4: generation 0xFFFF, teardown and return: it wraps to 0");
  StartBusMastering(f.segment, f.bus, f.dev, f.fn);
  K6Check(DevMemLendState(q) == kLendFree && lend(dev, q) == q && take_back(q, kK) == q,
          "t4: after the wrap a generation-0 token takes back through the slot entry");

  // tF1: every context entry the kernel wrote has translation
  // type 00b; the admission refusal, on the firmware's table (the function
  // handed out is not refused) and on fabricated tables: a DRHD scope
  // naming f with ATC_REQUIRED, one without it, and a SATC record naming f.
  {
    K6Check(DmarContextTT(f) == 0, "tF1: A's context entry has translation type 00b");
#if KRAKEN_D2_SELFTEST
    if (gD2Ready) {
      K6Check(DmarContextTT({gD2Fn.segment, gD2Fn.bus, gD2Fn.dev, gD2Fn.fn}) == 0,
              "tF1: B's context entry has translation type 00b");
    }
#endif
    K6Check(!DmarAtcRefused(f), "tF1: the firmware's table does not refuse A");
    alignas(8) static uint8_t t[128];
    auto fabricate = [&](uint8_t type, uint8_t flags) {
      memset(t, 0, sizeof t);
      constexpr uint64_t kRec = sizeof(DMAR);
      uint64_t first = type == kDMARTagDRHD ? sizeof(DMARRecordDRHD) : 8;
      uint64_t len = first + sizeof(DeviceScope) + 2;
      auto* hdr = reinterpret_cast<DMAR*>(t);
      hdr->header.length = static_cast<uint32_t>(kRec + len);
      auto* r = reinterpret_cast<DMARRecordHeader*>(t + kRec);
      r->type = type;
      r->length = static_cast<uint16_t>(len);
      *reinterpret_cast<uint16_t*>(t + kRec + (type == kDMARTagDRHD ? 6 : 6)) = f.segment;
      if (type == kDMARTagDRHD) reinterpret_cast<DMARRecordDRHD*>(r)->segment = f.segment;
      auto* s = reinterpret_cast<DeviceScope*>(t + kRec + first);
      s->type = kDRHDDeviceScopeTypePCIEndpoint;
      s->length = sizeof(DeviceScope) + 2;
      s->flags = flags;
      s->start_bus_number = f.bus;
      reinterpret_cast<uint8_t*>(s + 1)[0] = f.dev;
      reinterpret_cast<uint8_t*>(s + 1)[1] = f.fn;
      return reinterpret_cast<const DMAR*>(t);
    };
    K6Check(DmarAtcRefusedIn(fabricate(kDMARTagDRHD, kDRHDDeviceScopeFlagATC_REQUIRED), f),
            "tF1: a DRHD scope naming A with ATC_REQUIRED: refused");
    K6Check(!DmarAtcRefusedIn(fabricate(kDMARTagDRHD, kDRHDDeviceScopeFlagATC_HARDENED), f),
            "tF1: the same scope without ATC_REQUIRED: not refused");
    K6Check(DmarAtcRefusedIn(fabricate(kDMARTagSATC, 0), f), "tF1: a SATC record naming A: refused");
  }

#if KRAKEN_D2_SELFTEST
  // t1 and t3 on B, the second function, in its own domain (D2Prepare):
  // t1, after B's teardown its queue takes no request (bus mastering off:
  // no DMA, no fault); t3, after the return to C and C's own bring-up of
  // B, a descriptor naming B's old lent buffer q_b (a stale bus word)
  // faults with B's source, B's domain and the not-present reason, while a
  // buffer mapped for B by C goes out.
  if (gD2Ready) {
    const uint64_t devb = reinterpret_cast<uint64_t>(gD2Object);
    const PciFunctionId fb = {gD2Fn.segment, gD2Fn.bus, gD2Fn.dev, gD2Fn.fn};
    const uint64_t srcb = uint64_t{fb.bus} << 8 | uint64_t{fb.dev} << 3 | fb.fn;
    const uint64_t didb = DmarDomainId(gD2Dom);
    home(root);
    // B's MSI-X table (the per-vector masks; mapped by D2Prepare, before
    // the other CPUs started) and one IRTE for B, as a unit's handler would
    // hold: teardown must mask the one and clear the other.
    const MsixTable& tb = gD2Msix;
    bool have_table = gD2HaveMsix;
    DisplayString(have_table ? "devmem k6: B's MSI-X table mapped (per-vector masks checked)\n"
                             : "devmem k6: B's MSI-X table not mapped: the Function Mask only\n");
    K6Check(DevMemOwner(devb) == root && DevMemSetFunction(devb, fb, have_table ? &tb : nullptr),
            "t1: B owned by the root, its function set");
    DmarMsiMessage irte = DmarRemapInterrupt(fb, 0x61, 0);
    K6Check(irte.remapped && DmarIrtePresent(fb, irte.handle) && !MsixMasked(fb, have_table ? &tb : nullptr),
            "t1: before teardown: B's IRTE present, B's MSI-X not masked");
    Nic nb;
    uint64_t n = 0;
    bool up = D2BringUp(nb, devb);
    K6Check(up, "t1: B's send queue live (the root's creations for B)");
    K6Check(ln_try(devb, kK) == 1, "t1: ln_try for B");
    const uint64_t qb = ln_new(devb, kK);
    K6Check(qb != 0 && lend(devb, qb) == qb, "t1: B's buffer q_b, lent to B");
    K6Check(up && D2SendWait(nb, qb, 'k', &n, "k6: frame k") && n == 0,
            "t1 control: frame k: B sends from the lent q_b, no DMA fault");
    K6Check(DevMemTeardown(devb) && DevMemIsTorn(devb) && !BusMasteringOn(fb), "t1: B torn down, bus mastering off");
    K6Check(irte.remapped && !DmarIrtePresent(fb, irte.handle), "t1: teardown made B's IRTE not present");
    K6Check(MsixMasked(fb, have_table ? &tb : nullptr),
            have_table ? "t1: teardown masked B's MSI-X: Function Mask and every vector's Mask Bit read 1"
                       : "t1: teardown masked B's MSI-X: the Function Mask reads 1");
    uint16_t before = MmioRead16(&nb.used->idx);
    D2Send(nb, qb, 'l');
    bool used = WaitFor([&] { return MmioRead16(&nb.used->idx) != before; }, 300);
    n = PollDmarFaults("k6: frame l, after teardown");
    K6Check(!used && n == 0, "t1: frame l after the teardown: not taken, no DMA, no fault");
    K6Check(DevMemReturn(devb, c) && DevMemOwner(devb) == c && DevMemLendState(qb) == kLendFree,
            "t3: B returned to C; q_b reclaimed to free");
    // C, the new owner: bus mastering on, its own queue for B.
    home(c);
    StartBusMastering(fb.segment, fb.bus, fb.dev, fb.fn);
    Nic nc;
    bool upc = D2BringUp(nc, devb);
    K6Check(upc, "t3: C's send queue for B live (C's creations, mapped for B by C)");
    D2SendWait(nc, qb, 'm', &n, "k6: frame m, q_b after the return");
    K6Check(upc && n >= 1 && D2FaultIs(n, srcb, qb, didb),
            "t3: frame m: B's read of its old q_b faulted: B's source, B's domain, not-present");
    uint64_t fresh = Create(devb, 4096, 8);
    K6Check(fresh != 0 && Map(devb, fresh) == fresh && D2SendWait(nc, fresh, 'o', &n, "k6: frame o") && n == 0,
            "t3 control: frame o: a buffer C mapped for B goes out, no DMA fault");
    home(root);
  }
#endif

  // K6b (slot 17): A's line, as a driver's would be: a line slot made
  // for the test and set as A's (DevMemSetLine). The owner's HOME (C, after
  // t4) rebinds it; the K6_END=line_foreign build has the root try.
  LineSlot* ls = LineCreate("k6 A", reinterpret_cast<Cpu*>(cpu)->index);
  const uint64_t lslot = reinterpret_cast<uint64_t>(ls), lline = ls != nullptr ? ls->line : 0;
  K6Check(ls != nullptr && DevMemSetLine(dev, lslot) && DevMemLineDevice(lslot) == dev,
          "t10: A's line slot made and set as A's");
  const uint64_t t10_home = tcb[offsetof(SccTcb, home) / 8]; home(c);  // restored after the rebind
  LineClosure was = ls != nullptr ? SccRtRebind(lslot, lline, 0, 0) : LineClosure{1, 1};
  K6Check(DevMemOwner(dev) == c && was.code == 0 && was.env == 0,
          "t10: C, the owner's HOME, rebinds A's line (the slot 17 gate passes)");
  home(KRAKEN_K6_END == 0 ? root : t10_home);  // the kill path runs as the root; the ENDs as before t10

#if KRAKEN_K6_END == 0
  // K6b: the kill path (domain_x64.cc steps 2 and after 4). A (and, with KRAKEN_D2,
  // B) owned by C2, a child of P, a child of the root; A's line bound.
  // DomKill(C2): step 2 tears them down; its return first runs KillProbe,
  // which kills P (P's step 2 skips the TORN devices); the return then picks
  // the nearest ALIVE ancestor, the root, and publishes it last.
  {
    DomRecord* p = nullptr;
    DomRecord* c2 = nullptr;
    bool mk = DomNew(DomRoot(), false, uint64_t{1} << 16, &p) == kDomOk && p != nullptr &&
              DomNew(p, false, 0, &c2) == kDomOk && c2 != nullptr;
    const uint64_t c2n = mk ? DomNameOf(c2) : 0;
    K6Check(mk, "t7: P (a child of the root) and C2 (P's child) made");
    if (mk) {
      gK6KillN = 0;
      DevMemSetOwner(dev, c2n);
      StartBusMastering(f.segment, f.bus, f.dev, f.fn);
      gK6KillDevs[gK6KillN] = dev;
      gK6KillFns[gK6KillN++] = f;
      if (ls != nullptr) {
        uint64_t was[2];  // as if a handler were bound (interrupts are off: it never runs); one 16-byte store
        LineSwapClosure(ls->closure, 0x1111, 0x2222, was);
#if defined(KRAKEN_K6_NEG_FORCED_HOLDER) && KRAKEN_K6_NEG_FORCED_HOLDER
        // The negative control: the bind lock left held (a rebind
        // that never released it), so the kill's LineUnbind must PANIC at 1 s.
        OrdStore64(&ls->lock, 1);
#endif
      }
#if KRAKEN_D2_SELFTEST
      const uint64_t devb = reinterpret_cast<uint64_t>(gD2Object);
      const PciFunctionId fb = {gD2Fn.segment, gD2Fn.bus, gD2Fn.dev, gD2Fn.fn};
      uint64_t q2 = 0, n = 0;
      bool sent = false;
      if (gD2Ready) {
        DevMemSetOwner(devb, c2n);
        gK6KillDevs[gK6KillN] = devb;
        gK6KillFns[gK6KillN++] = fb;
        home(c2n);
        Nic n2;
        bool up2 = D2BringUp(n2, devb);
        q2 = ln_try(devb, kK) == 1 ? ln_new(devb, kK) : 0;
        sent = up2 && q2 != 0 && lend(devb, q2) == q2 && D2SendWait(n2, q2, 'p', &n, "k6: frame p") && n == 0;
        K6Check(sent, "t8 control: frame p: B, owned by C2, sends from q2 lent to it, no DMA fault");
        home(root);
      }
#endif
      gK6KillC2 = c2;
      gK6KillP = p;
      gK6ProbeRan = gK6TornSeen = false;
      gDevMemKillProbe = &KillProbe;
      DomResult kr = DomKill(DomRoot(), c2, nullptr);
      gDevMemKillProbe = nullptr;
      K6Check(kr == kDomOk && gK6ProbeRan && gK6TornSeen,
              "t7: kill C2: at its return its devices are TORN, bus mastering read back 0 (B3 (b))");
      K6Check(DevMemOwner(dev) == root && !DevMemIsTorn(dev),
              "t7: P killed inside C2's kill, after its teardown: A returned to the nearest ALIVE ancestor, the root (M1)");
      uint64_t lc[2] = {1, 1}; if (ls != nullptr) Load16(reinterpret_cast<uint64_t>(ls->closure), &lc[0], &lc[1]);
      K6Check(ls != nullptr && lc[0] == 0 && lc[1] == 0,
              "t10: the kill unbound A's line: closure {0, 0} (M4)");
      bool alive = true;
      for (uint64_t j = 0; j < gK6KillN; ++j) {
        alive = alive && !DevMemIsTorn(gK6KillDevs[j]) && DomK6Alive(DevMemOwner(gK6KillDevs[j]));
      }
      K6Check(alive, "t7: after the kills every device's owner is ALIVE (M2)");
#if KRAKEN_D2_SELFTEST
      if (gD2Ready) {
        const uint64_t srcb = uint64_t{fb.bus} << 8 | uint64_t{fb.dev} << 3 | fb.fn;
        const uint64_t didb = DmarDomainId(gD2Dom);
        StartBusMastering(fb.segment, fb.bus, fb.dev, fb.fn);
        Nic nr;
        bool upr = D2BringUp(nr, devb);
        D2SendWait(nr, q2, 'r', &n, "k6: frame r, q2 after the kill");
        K6Check(sent && upr && n >= 1 && D2FaultIs(n, srcb, q2, didb),
                "t8: frame r: after the kill's return B's read of its old q2 faulted: B's source, B's domain, not-present");
        uint64_t fresh2 = Create(devb, 4096, 8);
        K6Check(fresh2 != 0 && Map(devb, fresh2) == fresh2 && D2SendWait(nr, fresh2, 's', &n, "k6: frame s") && n == 0,
                "t8 control: frame s: a buffer the root mapped for B goes out, no DMA fault");
      }
#endif
    }
  }
  // K6b c2a-2 R-c: the grant refuses while a buffer of the device is lent,
  // grants to an ALIVE strict descendant once none is, and refuses the other
  // way up. R-d (two functions): a buffer A made, A granted to C, is refused to B
  // (owner root) by devmap_o.
  {
    home(root);
    bool mk = DevMemOwner(dev) == root && ln_try(dev, kK) == 1;
    const uint64_t qg = mk ? ln_new(dev, kK) : 0;
    bool lent = qg != 0 && lend(dev, qg) == qg;
    K6Check(lent && !DevMemGrant(dev, root, c) && DevMemOwner(dev) == root,
            "R-c: a grant of the device while one of its buffers is lent is refused");
    const uint64_t tg = qg | uint64_t{DevMemGen(dev)} << kTokenGenShift;
    bool back = lent && take_back(tg, kK) == qg;
    K6Check(back && DevMemGrant(dev, root, c) && DevMemOwner(dev) == c,
            "R-c: with none lent, the root grants it to its child C (owner C)");
    K6Check(!DevMemGrant(dev, c, root) && !DevMemGrant(dev, root, c) && DevMemOwner(dev) == c,
            "R-c: a grant up to the parent, or by a non-owner, is refused");
#if KRAKEN_D2_SELFTEST
    if (gD2Ready) {
      Fn devmap_o = routine(kSccRtDevmapO);
      const uint64_t devb = reinterpret_cast<uint64_t>(gD2Object);
      K6Check(DevMemOwner(devb) == root && devmap_o(devb, qg) == 0,
              "R-d: devmap_o of a buffer A made (A now C's) for B (the root's) is refused");
    }
#endif
    DevMemSetOwner(dev, root);
    // K6b c2b: the other refusals: a buffer handed out (devmap_o), a TORN
  // device, a dead `to` (and, in the start-owner checks above, a device with no function).
    Fn devmap_o_r = routine(kSccRtDevmapO);
    bool ho = qg != 0 && devmap_o_r(dev, qg) == qg && DevMemLendState(qg) == kLendHandedOut;
    K6Check(ho && !DevMemGrant(dev, root, c) && DevMemOwner(dev) == root,
            "R-c: a grant while one of its buffers is handed out (devmap_o) is refused");
    if (ho) Unmap(dev, qg);
    K6Check(qg != 0 && DevMemLendState(qg) == kLendFree, "R-c: the handed-out buffer unmapped (Free again)");
    bool torn = DevMemTeardown(dev) && DevMemIsTorn(dev);
    K6Check(torn && !DevMemGrant(dev, root, c) && DevMemOwner(dev) == root, "R-c: a grant of a TORN device is refused");
    K6Check(torn && DevMemReturn(dev, root) && !DevMemIsTorn(dev) && DevMemOwner(dev) == root,
            "R-c: the TORN device returned to the root");
    StartBusMastering(f.segment, f.bus, f.dev, f.fn);
    DomRecord* x = nullptr;
    bool mx = DomNew(DomRoot(), false, 0, &x) == kDomOk && x != nullptr;
    const uint64_t xn = mx ? DomNameOf(x) : 0;
    bool dead = mx && DomKill(DomRoot(), x, nullptr) == kDomOk && !DomK6Alive(xn) && DomK6StrictDescendant(root, xn);
    K6Check(dead && !DevMemGrant(dev, root, xn) && DevMemOwner(dev) == root,
            "R-c: a grant to a dead strict descendant is refused");
  }
#if KRAKEN_DOMAINS_OPASS
  // The pass slots 39-48 (runtime_x64.h) as a unit reaches them: tables of 49
  // and 39 slots are accepted; a 39-slot table is filled only up to its
  // count, so words 39-48 stay zero (no pass slot is reachable from it).
  {
    bool t49 = true;
    const uint64_t counts[] = {kSccKabiSlotCount, kSccKabiSlotCountDom};
    for (uint64_t count : counts) {
      auto* table = reinterpret_cast<SccUnitKabi*>(AllocatePages(1));
      table->magic = kSccUnitKabiMagic;
      table->slot_count = count;
      bool ok = CheckUnitKabi(table);
      if (ok) FillUnitKabi(table);
      for (uint64_t n = 0; ok && n < count; ++n) ok = table->routine[n] == gKabi.routine[n];
      for (uint64_t n = count; ok && n < kSccKabiSlotCount; ++n) ok = table->routine[n] == nullptr;
      t49 = t49 && ok;
    }
    t49 = t49 && gKabi.routine[kSccRtDomPassN] == reinterpret_cast<const void*>(&SccKabiEntry39) &&
          gKabi.routine[kSccRtTakeBackV] == reinterpret_cast<const void*>(&SccKabiLeaf48) &&
          KabiRoutine(kSccRtDomPassN) == reinterpret_cast<const void*>(&SccRtDomPassN) &&
          KabiRoutine(kSccRtTakeBackV) == reinterpret_cast<const void*>(&SccRtTakeBackV);
    K6Check(t49, "pass slots: tables of 49 and 39 slots accepted; the 39-slot table's words 39-48 stay zero");
  }
  // The pass states (devmem_x64.h): devmap_o (full entry and leaf) hands out
  // no Passed, Held or handed-back buffer, and the grant waits for a Passed
  // or Held one; the word is put back after each.
  {
    home(root);
    Fn devmap_o_full = routine(kSccRtDevmapO), devmap_o_leaf = entry(kSccRtDevmapO);
    auto unmap_leaf = reinterpret_cast<void(KRAKEN_SCC_ABI*)(uint64_t, uint64_t)>(
        const_cast<void*>(gKabi.routine[kSccRtDevmemUnmap]));
    bool mk = DevMemOwner(dev) == root && ln_try(dev, kK) == 1;
    const uint64_t qp = mk ? ln_new(dev, kK) : 0;
    const uint64_t w0 = qp != 0 ? DevMemLendWord(qp) : 0;
    K6Check(qp != 0 && (w0 & KRAKEN_LEND_FREE_FIELD) == kLendFree, "pass states: a Free buffer made");
    const uint64_t low = w0 & 0xFFFFFFFF & ~kLendStateField, slot = uint64_t{1} << kLendCycleShift;
    const uint64_t words[] = {low | kLendPassed | slot, low | kLendHeld | slot, w0 | kLendReturned};
    const char* const what[] = {"pass states: Passed: devmap_o (full, leaf) refuses; the grant is refused",
                                "pass states: Held: devmap_o (full, leaf) refuses; the grant is refused",
                                "pass states: Free|returned: devmap_o (full, leaf) refuses"};
    const char* const unmap_what[] = {"pass states: Passed: unmap (full, leaf) refuses, the word unchanged",
                                      "pass states: Held: unmap (full, leaf) refuses, the word unchanged",
                                      "pass states: Free|returned: unmap (full, leaf) refuses, the word unchanged"};
    for (uint64_t i = 0; i < 3; ++i) {
      bool ok = qp != 0;
      if (ok) DevMemSetLendWord(qp, words[i]);
      ok = ok && devmap_o_full(dev, qp) == 0 && devmap_o_leaf(dev, qp) == 0 && DevMemLendWord(qp) == words[i];
      if (i < 2) ok = ok && !DevMemGrant(dev, root, c) && DevMemOwner(dev) == root;
      const uint64_t refused = DevMemRefusedUnmaps();
      bool um = qp != 0;
      if (um) Unmap(dev, qp);
      um = um && DevMemLendWord(qp) == words[i] && DevMemRefusedUnmaps() == refused + 1;
      if (um) unmap_leaf(dev, qp);
      um = um && DevMemLendWord(qp) == words[i] && DevMemRefusedUnmaps() == refused + 2;
      if (qp != 0) DevMemSetLendWord(qp, w0);
      K6Check(ok, what[i]);
      K6Check(um, unmap_what[i]);
    }
    bool ho = qp != 0 && devmap_o_full(dev, qp) == qp && DevMemLendState(qp) == kLendHandedOut;
    if (ho) Unmap(dev, qp);
    K6Check(ho && DevMemLendState(qp) == kLendFree, "pass states: control: the Free buffer is handed out, then unmapped");
  }
  // The lend-mode split: slot 22 holds take_back's full entry (no leaf),
  // 48 the leaf that goes on to its own full entry; a buffer of the
  // device's mode is made, lent and taken back through its mode's slots.
  {
    home(root);
    bool tab = gKabi.routine[kSccRtTakeBack] == reinterpret_cast<const void*>(&SccKabiFull22) &&
               gKabi.routine[kSccRtTakeBackV] == reinterpret_cast<const void*>(&SccKabiLeaf48) &&
               KabiRoutine(kSccRtLnNewV) == reinterpret_cast<const void*>(&SccRtLnNewV) &&
               KabiRoutine(kSccRtTakeBack) == reinterpret_cast<const void*>(&SccRtTakeBack);
    K6Check(tab, "lend modes: slot 22 is take_back's full entry, 48 take_back_v's leaf, 47 ln_new_v");
    const bool v = DevMemLendMode(dev) == LendMode::kVouched;
    bool mk = DevMemOwner(dev) == root && ln_try(dev, kK) == 1;
    const uint64_t qm = mk ? ln_new(dev, kK) : 0;
    const uint64_t tm = qm | uint64_t{DevMemGen(dev)} << kTokenGenShift;  // the token at this generation
    bool rt = qm != 0 && DevMemLendState(qm) == kLendFree && lend(dev, qm) == qm && take_back(tm, kK) == qm &&
              lend(dev, qm) == qm && take_back_full(tm, kK) == qm && DevMemLendState(qm) == kLendFree;
    K6Check(rt, v ? "lend modes: vouched: ln_new_v, lend, take_back_v (leaf 48, then its full entry): the same cells"
                  : "lend modes: enforced: ln_new, lend, take_back (slot 22, then its full entry): the same cells");
  }
  // The pass routines (slots 39-46) as the owner (the root) and a consumer
  // (C) call them; HOME switches between the two.
  {
    using Fn1 = uint64_t(KRAKEN_SCC_ABI*)(uint64_t);
    using Fn3 = uint64_t(KRAKEN_SCC_ABI*)(uint64_t, uint64_t, uint64_t);
    auto at = [](SccKabiSlot n) { return const_cast<void*>(KabiRoutine(n)); };
    Fn3 pass = reinterpret_cast<Fn3>(at(kSccRtDomPassN)), kdecl = reinterpret_cast<Fn3>(at(kSccRtDomKdecl));
    Fn accept_vol = reinterpret_cast<Fn>(at(kSccRtDomAcceptVol)), accept_own = reinterpret_cast<Fn>(at(kSccRtDomAcceptOwn));
    Fn unpass = reinterpret_cast<Fn>(at(kSccRtDomUnpass)), reclaim = reinterpret_cast<Fn>(at(kSccRtDomReclaim));
    Fn1 release = reinterpret_cast<Fn1>(at(kSccRtDomRelease)), handback = reinterpret_cast<Fn1>(at(kSccRtDomHandback));
    const uint64_t hc = made ? DomHandleOf(child) : 0, nb = kK * 8;
    const bool enforced = DevMemLendMode(dev) != LendMode::kVouched;
    const uint64_t back = enforced ? kLendFree | kLendReturned : kLendFree;  // after handback / unpass
    auto st = [](uint64_t q) { return DevMemLendWord(q) & (kLendStateField | kLendReturned); };
    home(root);
    // ln_try leaves this CPU's counted lock depth as it found it (K6: the
    // device's lock is taken by LendZeroAcquire and released by Held).
    const uint64_t depth0 = readgsqword(offsetof(Cpu, lock_depth));
    bool mk = made && DevMemOwner(dev) == root && ln_try(dev, kK) == 1 && ln_try(dev, kK) == 1;
    K6Check(mk && readgsqword(offsetof(Cpu, lock_depth)) == depth0, "ln_try: the counted lock depth is unchanged after two buffers");
    const uint64_t q1 = mk ? ln_new(dev, kK) : 0, q2 = mk ? ln_new(dev, kK) : 0;
    K6Check(q1 != 0 && q2 != 0 && pass(hc, q1, nb) == 0, "pass: a pass to a consumer with no declaration is refused");
    home(c);
    bool d0 = kdecl(dev, hc, 1) == 1;
    home(root);
    K6Check(d0 && kdecl(dev, hc, 1) == 0 && kdecl(dev, DomHandleOf(DomRoot()), 1) == 1,
            "kdecl: the owner declares C a cap of 1; C itself, and a cap for the owner's own domain, are refused");
    K6Check(pass(hc, q1, nb + 8) == 0 && st(q1) == kLendFree,
            "pass: one cell more than the buffer holds is refused (the count from LendFindCells)");
    const uint64_t w = pass(hc, q1, nb);
    K6Check(w == q1 && st(q1) == kLendPassed && pass(hc, q2, nb) == 0 && st(q2) == kLendFree,
            "pass: q1 Passed to C; q2 refused at C's cap (still Free)");
    K6Check(accept_vol(w, nb) == 0, "accept: the owner (not the holder) is refused");
    home(c);
    K6Check(accept_vol(w, nb - 8) == 0 && st(q1) == kLendPassed, "accept: a length other than the pass's is refused");
    K6Check(accept_vol(w, 0) == 0 && accept_own(w, 0) == 0 && st(q1) == kLendPassed, "accept: a length of 0 is refused");
    K6Check(accept_vol(w, nb) == w && st(q1) == kLendHeld && accept_vol(w, nb) == 0,
            "accept_vol: C takes q1 (Held); a second accept is refused");
    handback(q1);
    K6Check(st(q1) == back, "handback: q1 back to the owner, contents kept (enforced: Free|returned)");
    home(root);
    if (enforced) {
      K6Check(reclaim(q1, nb + 8) == 0 && st(q1) == back, "reclaim: one cell more than the buffer holds is refused");
      K6Check(reclaim(q1, nb) == q1 && st(q1) == kLendFree && reclaim(q1, nb) == 0,
              "reclaim: the owner re-takes q1 once (returned cleared); a second reclaim is refused");
    } else {
      K6Check(reclaim(q1, nb) == 0 && st(q1) == kLendFree, "reclaim: refused on a vouched buffer");
    }
    K6Check(reclaim(q2, nb) == 0, "reclaim: a buffer never handed back is refused");
    bool p2 = pass(hc, q1, nb) == q1;
    home(c);
    const uint64_t own = accept_own(q1, nb);
    K6Check(p2 && (enforced ? own == q1 && st(q1) == kLendHeld : own == 0 && st(q1) == kLendPassed),
            "accept_own: an enforced buffer is taken as C's own; a vouched one is refused");
    if (own == q1) {
      OrdStore64(reinterpret_cast<uint64_t*>(q1), 0x5A);
      release(q1);
    } else {
      home(root);
      (void)unpass(q1, nb);
      p2 = pass(hc, q1, nb) == q1;
      home(c);
      p2 = p2 && accept_vol(q1, nb) == q1;
      OrdStore64(reinterpret_cast<uint64_t*>(q1), 0x5A);
      release(q1);
    }
    home(root);
    K6Check(p2 && st(q1) == kLendReserved && ln_new(dev, kK) == q1 && st(q1) == kLendFree &&
                OrdLoad64(reinterpret_cast<const uint64_t*>(q1)) == 0,
            "release: q1 zeroed onto the maker's reservations; ln_new hands it out again");
    p2 = pass(hc, q1, nb) == q1;
    K6Check(p2 && unpass(q1, nb - 8) == 1 && st(q1) == kLendPassed, "unpass: a length other than the pass's is refused");
    home(c);
    bool u0 = unpass(q1, nb) == 1;
    home(root);
    K6Check(u0 && unpass(q1, nb) == 0 && st(q1) == back, "unpass: C is refused; the owner takes the pass back");
    if (enforced) (void)reclaim(q1, nb);
    const uint16_t g = DevMemGen(dev);
    p2 = pass(hc, q1, nb) == q1;
    DevMemSetGen(dev, static_cast<uint16_t>(g + 1));
    home(c);
    p2 = p2 && accept_vol(q1, nb) == q1;
    handback(q1);
    home(root);
    DevMemSetGen(dev, g);
    K6Check(p2 && st(q1) == kLendReserved && ln_new(dev, kK) == q1 && st(q1) == kLendFree,
            "handback after a return of the device (another generation): Reserved, ln_new hands it out again");
    K6Check(pass(hc, q1, nb) == q1 && unpass(q1, nb) == 0 && pass(hc, q2, nb) == q2 && unpass(q2, nb) == 0,
            "the held count went back to 0: two more passes within the cap of 1");
    if (enforced) {
      (void)reclaim(q1, nb);
      (void)reclaim(q2, nb);
    }
    K6Check(st(q1) == kLendFree && st(q2) == kLendFree, "pass routines: both buffers Free at the end");
  }
  // Deaths and the return (devmem_x64.h, DevMemPassSweep; the return's
  // lapses): consumers killed while they hold or are passed a buffer, the
  // credit races with a lapse (through gDevMemPassProbe), and a return of
  // the device.
  {
    using Fn1 = uint64_t(KRAKEN_SCC_ABI*)(uint64_t);
    using Fn3 = uint64_t(KRAKEN_SCC_ABI*)(uint64_t, uint64_t, uint64_t);
    auto at = [](SccKabiSlot n) { return const_cast<void*>(KabiRoutine(n)); };
    static Fn3 s_kdecl;
    static DomRecord* s_kill;
    static uint64_t s_dev, s_decl, s_p8n, s_p8win;
    static bool s_p8lock;
    Fn3 pass = reinterpret_cast<Fn3>(at(kSccRtDomPassN));
    s_kdecl = reinterpret_cast<Fn3>(at(kSccRtDomKdecl));
    Fn accept_vol = reinterpret_cast<Fn>(at(kSccRtDomAcceptVol)), unpass = reinterpret_cast<Fn>(at(kSccRtDomUnpass));
    Fn reclaim = reinterpret_cast<Fn>(at(kSccRtDomReclaim));
    Fn1 handback = reinterpret_cast<Fn1>(at(kSccRtDomHandback)), release = reinterpret_cast<Fn1>(at(kSccRtDomRelease));
    const uint64_t nb = kK * 8, none = ~uint64_t{0}, hc = made ? DomHandleOf(child) : 0;
    const bool enforced = DevMemLendMode(dev) != LendMode::kVouched;
    const uint64_t back = enforced ? kLendFree | kLendReturned : kLendFree;
    auto st = [](uint64_t q) { return DevMemLendWord(q) & (kLendStateField | kLendReturned); };
    auto cell = [](uint64_t q) { return reinterpret_cast<uint64_t*>(q); };
    auto mk = [](DomRecord* parent, uint64_t budget) {
      DomRecord* x = nullptr;
      return DomNew(parent, false, budget, &x) == kDomOk ? x : nullptr;
    };
    auto kill = [](DomRecord* x) { return x != nullptr && DomKill(DomRoot(), x, nullptr) == kDomOk; };
    auto kdecl = [](uint64_t d, DomRecord* x, uint64_t cap) { return x != nullptr && s_kdecl(d, DomHandleOf(x), cap) == 0; };
    auto re_take = [&](uint64_t q) {
      if (enforced) (void)reclaim(q, nb);
    };
    s_dev = dev;
    home(root);
    bool mb = made && ln_try(dev, kK) == 1 && ln_try(dev, kK) == 1 && ln_try(dev, kK) == 1;
    const uint64_t qa = mb ? ln_new(dev, kK) : 0, qb = mb ? ln_new(dev, kK) : 0, qc = mb ? ln_new(dev, kK) : 0;
    K6Check(qa != 0 && qb != 0 && qc != 0 && DomRecordName(DomRecordIndex(root)) == root &&
                DomRecordName(DomRecordIndex(c)) == c && DomRecordName(0xFFFFFFFF) == 0,
            "record index: the name round trip (the root, C); an index past the frames gives 0");
    // The credit's take: the consumer killed (its entry lapses) and the
    // entry reused for another consumer between the take's read and its
    // swap.
    DomRecord* w = mk(DomRoot(), uint64_t{1} << 16);
    DomRecord* v = mk(DomRoot(), uint64_t{1} << 16);
    bool ok = w != nullptr && v != nullptr && kdecl(dev, w, 1);
    s_kill = w;
    s_decl = v != nullptr ? DomHandleOf(v) : 0;
    gDevMemPassProbe = [](uint64_t where) {
      if (where != 2 || s_kill == nullptr) return;
      DomRecord* x = s_kill;
      s_kill = nullptr;
      (void)DomKill(DomRoot(), x, nullptr);
      (void)s_kdecl(s_dev, s_decl, 1);
    };
    const uint64_t r8 = ok ? pass(DomHandleOf(w), qa, nb) : 1;
    gDevMemPassProbe = nullptr;
    K6Check(ok && r8 == 0 && st(qa) == kLendFree && !DomK6Alive(DomNameOf(w)) &&
                DevMemPassDeclHeld(dev, DomNameOf(v)) == 0 && DevMemPassDeclHeld(dev, 0) == 0,
            "pass vs a lapse: the consumer killed and its entry reused during the credit's take: refused, "
            "the new entry holds 0");
    (void)kill(v);
    // kdecl: the consumer killed between kdecl's first ALIVE test and the
    // device's lock: refused, no entry stored.
    DomRecord* t = mk(DomRoot(), uint64_t{1} << 16);
    s_kill = t;
    gDevMemPassProbe = [](uint64_t where) {
      if (where != 4 || s_kill == nullptr) return;
      DomRecord* x = s_kill;
      s_kill = nullptr;
      (void)DomKill(DomRoot(), x, nullptr);
    };
    const bool d4 = t != nullptr && kdecl(dev, t, 1);
    gDevMemPassProbe = nullptr;
    K6Check(t != nullptr && !d4 && !DomK6Alive(DomNameOf(t)) && DevMemPassDeclHeld(dev, DomNameOf(t)) == none &&
                !DevMemPassNames(DomRecordIndex(DomNameOf(t))),
            "kdecl vs a kill: the consumer killed before the device's lock: refused, no declaration names it");
    // The credit's return: the consumer killed between the return's read
    // and its swap.
    DomRecord* u = mk(DomRoot(), uint64_t{1} << 16);
    ok = kdecl(dev, u, 1) && pass(DomHandleOf(u), qa, nb) == qa && DevMemPassDeclHeld(dev, DomNameOf(u)) == 1;
    s_kill = u;
    gDevMemPassProbe = [](uint64_t where) {
      if (where != 3 || s_kill == nullptr) return;
      DomRecord* x = s_kill;
      s_kill = nullptr;
      (void)DomKill(DomRoot(), x, nullptr);
    };
    const uint64_t r9 = ok ? unpass(qa, nb) : 1;
    gDevMemPassProbe = nullptr;
    K6Check(ok && r9 == 0 && st(qa) == back && DevMemPassDeclHeld(dev, DomNameOf(u)) == none &&
                DevMemPassDeclHeld(dev, 0) == 0,
            "credit return vs a lapse: the consumer killed during the return: no credit left in any entry");
    re_take(qa);
    // A grandchild holder, killed through its parent after it took the
    // buffer and wrote it.
    DomRecord* p = mk(DomRoot(), uint64_t{1} << 16);
    DomRecord* g = p != nullptr ? mk(p, 0) : nullptr;
    const uint64_t gn = g != nullptr ? DomNameOf(g) : 0;
    ok = kdecl(dev, g, 1) && pass(DomHandleOf(g), qb, nb) == qb;
    home(gn);
    ok = ok && accept_vol(qb, nb) == qb;
    if (ok) OrdStore64(cell(qb), 0x77);
    home(root);
    ok = ok && DevMemPassNames(DomRecordIndex(gn)) && DevMemPassDeclHeld(dev, gn) == 1 && kill(p) &&
         st(qb) == kLendReserved && DevMemPassDeclHeld(dev, gn) == none && !DevMemPassNames(DomRecordIndex(gn)) &&
         DevMemPassOrphan(dev) == 0;
    K6Check(ok && ln_new(dev, kK) == qb && st(qb) == kLendFree && OrdLoad64(cell(qb)) == 0,
            "kill of a holder's parent: the held buffer Reserved and zeroed, the declaration gone, no record names "
            "the holder (its entry held 1; no orphan credit after); ln_new hands it out again"); KRAKEN_DOM_RECLAIM_TEST(p, g)
    // Passed, not taken, then the consumer killed.
    DomRecord* x = mk(DomRoot(), uint64_t{1} << 16);
    const uint64_t xn = x != nullptr ? DomNameOf(x) : 0;
    ok = kdecl(dev, x, 1) && pass(DomHandleOf(x), qc, nb) == qc && DevMemPassDeclHeld(dev, xn) == 1 && kill(x) &&
         st(qc) == kLendReserved && DevMemPassDeclHeld(dev, xn) == none && DevMemPassOrphan(dev) == 0;
    K6Check(ok && ln_new(dev, kK) == qc && st(qc) == kLendFree,
            "kill of a consumer passed a buffer: Reserved (its entry held 1, then gone; no orphan credit); ln_new "
            "hands it out again");
    // pass_n's window: the consumer stamped dying after pass_n's ALIVE test
    // and before its publishing swap (probe 9: the re-test after the swap
    // sees the stamp, the pass takes itself back), or killed after the swap
    // and the re-test (probe 1: the sweep takes it; pass_n returns q, the
    // credit came back once).
    DomRecord* y = mk(DomRoot(), uint64_t{1} << 16);
    ok = kdecl(dev, y, 1);
    s_kill = y;
    gDevMemPassProbe = [](uint64_t where) {
      if (where != 9 || s_kill == nullptr) return;
      uint64_t h = OrdLoad64(&s_kill->hdr);
      if ((h & 0xFF) == kDomAlive) {
        OrdStore64(&s_kill->hdr, (h & ~uint64_t{0xFF}) | kDomDying);
      }
      OrdMfence();
      s_kill = nullptr;
    };
    const uint64_t r3 = ok ? pass(DomHandleOf(y), qa, nb) : 1;
    gDevMemPassProbe = nullptr;
    K6Check(ok && r3 == 0 && st(qa) == kLendFree && DevMemPassDeclHeld(dev, DomNameOf(y)) == 0,
            "pass to a consumer stamped dying before the swap, after its ALIVE test: the re-test after the swap "
            "sees it; taken back (Free), the credit returned");
    (void)kill(y);
    DomRecord* z = mk(DomRoot(), uint64_t{1} << 16);
    ok = kdecl(dev, z, 1);
    s_kill = z;
    gDevMemPassProbe = [](uint64_t where) {
      if (where != 1 || s_kill == nullptr) return;
      DomRecord* k = s_kill;
      s_kill = nullptr;
      (void)DomKill(DomRoot(), k, nullptr);
    };
    const uint64_t r3b = ok ? pass(DomHandleOf(z), qa, nb) : 0;
    gDevMemPassProbe = nullptr;
    K6Check(ok && r3b == qa && st(qa) == kLendReserved && DevMemPassDeclHeld(dev, DomNameOf(z)) == none &&
                DevMemPassDeclHeld(dev, 0) == 0 && ln_new(dev, kK) == qa,
            "pass to a consumer killed after the swap: the sweep takes it (Reserved), pass_n returns q, no credit "
            "left"); KRAKEN_PASS_SWEEP_RACE_TEST(dev, qa, nb)
    // The return lapses the declarations and the returned bit.
    ok = pass(hc, qa, nb) == qa && DevMemPassNames(DomRecordIndex(c));
    home(c);
    ok = ok && accept_vol(qa, nb) == qa;
    if (ok) handback(qa);
    home(root);
    ok = ok && st(qa) == back && DevMemPassNames(DomRecordIndex(c));
    const uint16_t g0 = DevMemGen(dev);
    ok = ok && DevMemTeardown(dev) && DevMemReturn(dev, root) && DevMemOwner(dev) == root &&
         DevMemGen(dev) == static_cast<uint16_t>(g0 + 1);
    StartBusMastering(f.segment, f.bus, f.dev, f.fn);
    K6Check(ok && st(qa) == kLendFree && reclaim(qa, nb) == 0 && DevMemPassDeclHeld(dev, c) == none &&
                pass(hc, qb, nb) == 0 && !DevMemPassNames(DomRecordIndex(c)),
            "the return: the buffer handed back loses the returned bit (no reclaim); C's declaration lapsed "
            "(a pass is refused)");
    K6Check(kdecl(dev, child, 1) && DevMemPassDeclHeld(dev, c) == 0 && pass(hc, qb, nb) == qb &&
                unpass(qb, nb) == 0 && DevMemPassDeclHeld(dev, c) == 0,
            "after the return: C declared again starts at 0 held; a pass and an unpass");
    re_take(qb);
    // A return while a pass is live (qb passed to V, not taken): the return
    // lapses V's entry, its held credit goes to the orphan count, and V's
    // kill must still walk the device (the entries hold nothing): Reserved,
    // the exit's credit off the orphan count. Probe 8, between a lapse's
    // exchange and its orphan add: the device's lock is held there (a
    // reader of the entries and the count takes it), and at V's lapse the
    // credit is in neither (a reader without the lock would skip).
    {
      DomRecord* rv = mk(DomRoot(), uint64_t{1} << 16);
      const uint64_t rn = rv != nullptr ? DomNameOf(rv) : 0;
      bool rl = kdecl(dev, rv, 1) && pass(DomHandleOf(rv), qb, nb) == qb && DevMemPassDeclHeld(dev, rn) == 1 &&
                DevMemPassOrphan(dev) == 0;
      s_p8n = s_p8win = 0;
      s_p8lock = true;
      gDevMemPassProbe = [](uint64_t where) {
        if (where != 8) return;
        ++s_p8n;
        s_p8lock = s_p8lock && DevMemDeviceLocked(s_dev);
        if (DevMemPassOrphan(s_dev) == 0 && DevMemPassDeclHeld(s_dev, 0) == 0) ++s_p8win;
      };
      rl = rl && DevMemTeardown(dev) && DevMemReturn(dev, root) && DevMemOwner(dev) == root;
      gDevMemPassProbe = nullptr;
      StartBusMastering(f.segment, f.bus, f.dev, f.fn);
      K6Check(rl && s_p8n >= 2 && s_p8lock && s_p8win >= 1 && DevMemPassDeclHeld(dev, rn) == none &&
                  DevMemPassDeclHeld(dev, 0) == 0 && DevMemPassOrphan(dev) == 1 && st(qb) == kLendPassed,
              "a return while V is passed a buffer: V's entry lapses, its credit in the orphan count; between a "
              "lapse's exchange and its add (probe 8) the device's lock is held");
      rl = rl && DevMemPassNames(DomRecordIndex(rn)) && kill(rv) && st(qb) == kLendReserved &&
           DevMemPassOrphan(dev) == 0 && !DevMemPassNames(DomRecordIndex(rn));
      K6Check(rl && ln_new(dev, kK) == qb && st(qb) == kLendFree && kdecl(dev, child, 1),
              "then V's kill: the sweep walks the device on the orphan credit (Reserved), the orphan count back to "
              "0, no record names V; ln_new hands it out again");
    }
    // The generation is part of a declaration's tag: C holds qb under
    // generation G; at G+1 (no lapse here: the generation alone) C's new
    // declaration is a new entry at held 0, and qb's handback returns its
    // credit to the old one.
    {
      const uint16_t gg = DevMemGen(dev);
      bool hg = pass(hc, qb, nb) == qb;
      home(c);
      hg = hg && accept_vol(qb, nb) == qb && DevMemPassDeclHeld(dev, c) == 1;
      DevMemSetGen(dev, static_cast<uint16_t>(gg + 1));
      home(root);
      hg = hg && kdecl(dev, child, 1) && DevMemPassDeclHeld(dev, c) == 0;
      home(c);
      if (DevMemLendState(qb) == kLendHeld) handback(qb);
      DevMemSetGen(dev, gg);
      home(root);
      K6Check(hg && st(qb) == kLendReserved && DevMemPassDeclHeld(dev, c) == 0 && ln_new(dev, kK) == qb,
              "a declaration under the next generation: a new entry at 0 held, the old pass's handback "
              "credits the old one");
    }
    // A real teardown and return of the maker while C holds qd, a buffer
    // made after the last return (so a vouched one has its maker's mapping
    // live): the return leaves a Held buffer to its holder (its word as it
    // was, on no reservation list, C still named), the teardown ends the
    // maker's mapping of it all the same; C's release then puts it on the
    // maker's reservations and the new owner's ln_new hands it out.
    const uint64_t qd = ln_try(dev, kK) == 1 ? ln_new(dev, kK) : 0;
    {
      bool h = qd != 0 && kdecl(dev, child, 1) && pass(hc, qd, nb) == qd;
      home(c);
      h = h && accept_vol(qd, nb) == qd && st(qd) == kLendHeld;
      home(root);
      const uint64_t w = DevMemLendWord(qd);
      h = h && DevMemLendMappedFor(qd, dev) == !enforced && DevMemLentTo(qd) == 0;
      bool r = h && DevMemTeardown(dev) && DevMemReturn(dev, root) && DevMemOwner(dev) == root;
      StartBusMastering(f.segment, f.bus, f.dev, f.fn);
      K6Check(r && DevMemLendWord(qd) == w && !DevMemLendMappedFor(qd, dev) && DevMemLentTo(qd) == 0 &&
                  DevMemPassNames(DomRecordIndex(c)),
              "a real return while C holds a buffer: its word unchanged (still Held, C still named), the maker's "
              "mapping of it gone");
      home(c);
      if (r && st(qd) == kLendHeld) release(qd);
      home(root);
      K6Check(r && st(qd) == kLendReserved && !DevMemPassNames(DomRecordIndex(c)) && ln_new(dev, kK) == qd &&
                  st(qd) == kLendFree,
              "then C's release: Reserved on the maker's list; the new owner's ln_new hands it out");
    }
    // The pool stays flat: 64 consumers killed while each holds qa, then 64
    // returns of the device while C holds it.
    {
      const uint64_t use = HeapUse();
      bool flat = true;
      for (int i = 0; i < 64 && flat; ++i) {
        DomRecord* y = mk(DomRoot(), 4096);
        flat = kdecl(dev, y, 1) && pass(DomHandleOf(y), qa, nb) == qa;
        home(DomNameOf(y));
        flat = flat && accept_vol(qa, nb) == qa;
        home(root);
        flat = flat && kill(y) && st(qa) == kLendReserved && ln_new(dev, kK) == qa && HeapUse() == use;
      }
      K6Check(flat, "64 consumers killed while each holds the buffer: it comes back each time, the pool flat");
      flat = true;
      for (int i = 0; i < 64 && flat; ++i) {
        flat = kdecl(dev, child, 1) && pass(hc, qa, nb) == qa;
        home(c);
        flat = flat && accept_vol(qa, nb) == qa;
        home(root);
        flat = flat && DevMemTeardown(dev) && DevMemReturn(dev, root);
        StartBusMastering(f.segment, f.bus, f.dev, f.fn);
        home(c);
        if (flat && st(qa) == kLendHeld) release(qa);
        home(root);
        flat = flat && st(qa) == kLendReserved && ln_new(dev, kK) == qa && HeapUse() == use;
      }
      K6Check(flat, "64 returns of the device while C holds the buffer: C's release brings it back each time, the "
              "pool flat");
    }
    K6Check(st(qa) == kLendFree && st(qb) == kLendFree && st(qc) == kLendFree && st(qd) == kLendFree &&
                DevMemPassOrphan(dev) == 0 && DevMemPassDeclHeld(dev, 0) == 0,
            "deaths and the return: the buffers Free at the end, no credit held, the orphan count 0");
#if KRAKEN_K6_END == 0
    // The kill sweep's cost (the number, not a check): one walk of every
    // buffer of every device. Up to 8192 one-cell buffers made for the
    // device (the image's pool allowing), then the sweep of a killed
    // consumer that held none, the least of 8 runs, in TSC ticks and
    // nanoseconds. The heap budget is put back after.
    {
      extern uint64_t gTicksPerSecond;  // stub_x64.cc (CalibrateTicks)
      const uint64_t budget = HeapBudget();
      HeapSetBudget(budget + 8192 * 2 * 4096 / 16);
      uint64_t n = 0;
      while (n < 8192 && ln_try(dev, 1) == 1 && ln_new(dev, 1) != 0) ++n;
      HeapSetBudget(budget);
      DomRecord* y = mk(DomRoot(), 4096);
      bool k = kill(y);
      // Twice: no live pass on the device, then one to C (qa passed, not
      // taken). y's subtree holds no credit and the orphan count is 0, so
      // both times the sweep skips the device's buffers.
      for (int live = 0; live < 2; ++live) {
        if (live == 1) k = k && kdecl(dev, child, 1) && pass(hc, qa, nb) == qa && DevMemPassDeclHeld(dev, c) == 1;
        uint64_t best = ~uint64_t{0};
        for (int i = 0; k && i < 8; ++i) {
          const uint64_t t0 = rdtsc();
          DevMemPassSweep(y);
          const uint64_t t = rdtsc() - t0;
          if (t < best) best = t;
        }
        DisplayString(live == 0 ? "devmem k6: kill sweep, no live pass, over "
                                : "devmem k6: kill sweep, one live pass to another consumer, over ");
        Decimal(n + 4, 0);
        DisplayString(" buffers: ");
        Decimal(best, 0);
        DisplayString(" TSC ticks, ");
        Decimal(gTicksPerSecond != 0 ? best * 1000000000 / gTicksPerSecond : 0, 0);
        DisplayString(" ns\n");
      }
      k = k && st(qa) == kLendPassed && unpass(qa, nb) == 0 && DevMemPassDeclHeld(dev, c) == 0 &&
          DevMemPassOrphan(dev) == 0;
      re_take(qa);
      K6Check(k && n > 0, "kill sweep timing: buffers made, a consumer killed; the pass to C kept, then unpassed");
    }
#endif
  }
#endif
  // Back as found: the root owns the device, bus mastering on.
  K6Check(DevMemTeardown(dev) && DevMemReturn(dev, root) && DevMemOwner(dev) == root,
          "the device returned to the root");
  StartBusMastering(f.segment, f.bus, f.dev, f.fn);
#endif
  DisplayString("devmem k6: done, failures ");
  DisplayUint64(gK6Failures);
  DisplayString("\n");
#if KRAKEN_K6_END == 1 || KRAKEN_K6_END == 2
  // A stale token: generation 0 after a bump to 1, through the slot entry
  // (vouched: the leaf, M2) or the full entry; q lent again first, so that
  // only the generation can refuse it.
  bool ready = DevMemTeardown(dev) && DevMemReturn(dev, c) && DevMemGen(dev) == 1;
  StartBusMastering(f.segment, f.bus, f.dev, f.fn);
  ready = ready && lend(dev, q) == q;
  DisplayString(KRAKEN_K6_END == 1 ? "devmem k6: END stale_leaf" : "devmem k6: END stale_full");
  DisplayString(ready ? ": take_back of a generation-0 token after the bump to 1; expected: its unit fault\n"
                      : ": setup FAILED\n");
  uint64_t got = KRAKEN_K6_END == 1 ? take_back(q, kK) : take_back_full(q, kK);
  DisplayString("devmem k6: END take_back returned: FAIL ");
  DisplayUint64(got);
  DisplayString("\n");
#elif KRAKEN_K6_END == 3
  // The wrap: a 0xFFFF token after 0xFFFF -> 0.
  DevMemSetGen(dev, 0xFFFF);
  bool ready = DevMemTeardown(dev) && DevMemReturn(dev, c) && DevMemGen(dev) == 0;
  StartBusMastering(f.segment, f.bus, f.dev, f.fn);
  ready = ready && lend(dev, q) == q;
  DisplayString(ready ? "devmem k6: END wrap_stale: take_back of a generation-0xFFFF token after the "
                        "wrap to 0; expected: its unit fault\n"
                      : "devmem k6: END wrap_stale: setup FAILED\n");
  uint64_t got = take_back_full(q | uint64_t{0xFFFF} << kTokenGenShift, kK);
  DisplayString("devmem k6: END take_back returned: FAIL ");
  DisplayUint64(got);
  DisplayString("\n");
#elif KRAKEN_K6_END == 4
  // A HOME that is not the owner: the root lends C's device's buffer
  // through the slot entry (vouched: the leaf's owner compare, then the full
  // routine's).
  home(root);
  DisplayString(DevMemOwner(dev) == c && DevMemLendState(q) == kLendFree
                    ? "devmem k6: END foreign_owner: lend by HOME root of C's device; expected: its "
                      "unit fault\n"
                    : "devmem k6: END foreign_owner: setup FAILED\n");
  uint64_t got = lend(dev, q);
  DisplayString("devmem k6: END lend returned: FAIL ");
  DisplayUint64(got);
  DisplayString("\n");
#elif KRAKEN_K6_END == 5
  // K6b (slot 17): a HOME that is not the owner rebinds the device's line.
  home(root);
  DisplayString(DevMemOwner(dev) == c && ls != nullptr
                    ? "devmem k6: END line_foreign: rebind of C's device's line by HOME root; expected: its "
                      "unit fault\n"
                    : "devmem k6: END line_foreign: setup FAILED\n");
  LineClosure got = SccRtRebind(lslot, lline, 0, 0);
  DisplayString("devmem k6: END rebind returned: FAIL ");
  DisplayUint64(got.code);
  DisplayString("\n");
#elif KRAKEN_K6_END == 6
  // K6b c2: a TORN device called by its owner's HOME while
  // that HOME is ALIVE (torn down without a kill): park-if-doomed does not
  // apply, the call stays the TORN gate's unit fault (slot 18 = 0x12).
  home(c);
  bool ready = DevMemOwner(dev) == c && DevMemTeardown(dev) && DevMemIsTorn(dev) && DomK6Alive(c);
  DisplayString(ready ? "devmem k6: END torn_alive: ln_try on C's TORN device by HOME C, C ALIVE; expected: its "
                        "unit fault\n"
                      : "devmem k6: END torn_alive: setup FAILED\n");
  LendFn ln_try_t = reinterpret_cast<LendFn>(const_cast<void*>(KabiRoutine(kSccRtLnTry)));
  uint64_t got = ln_try_t(dev, 1);
  DisplayString("devmem k6: END ln_try returned: FAIL ");
  DisplayUint64(got);
  DisplayString("\n");
#elif KRAKEN_K6_END == 7 || KRAKEN_K6_END == 8
  // The owner race: the owner changes between the gate (passed: C owns, HOME C) and
  // the commit (the probe gives the device to the root): ln_try (7, slot
  // 18 = 0x12) or create (8, slot 14 = 0xe) must end the unit at the commit.
  home(c);
  gK6RaceDev = dev;
  gDevMemGateProbe = [](uint64_t d) {
    if (d == gK6RaceDev && gK6RaceDev != 0) { gK6RaceDev = 0; DevMemSetOwner(d, DomNameOf(DomRoot())); }
  };
  bool ready = DevMemOwner(dev) == c && !DevMemIsTorn(dev);
  DisplayString(KRAKEN_K6_END == 7 ? "devmem k6: END commit_ln: " : "devmem k6: END commit_create: ");
  DisplayString(ready ? "the owner changes between the gate and the commit; expected: the unit fault at the commit\n"
                      : "setup FAILED\n");
#if KRAKEN_K6_END == 7
  LendFn ln_try_r = reinterpret_cast<LendFn>(const_cast<void*>(KabiRoutine(kSccRtLnTry)));
  uint64_t got = ln_try_r(dev, 1);
#else
  CreateFn create_r = reinterpret_cast<CreateFn>(const_cast<void*>(KabiRoutine(kSccRtDevmemCreate)));
  uint64_t got = create_r(dev, 4096, 8);
#endif
  DisplayString("devmem k6: END commit_race returned: FAIL ");
  DisplayUint64(got);
  DisplayString("\n");
#elif KRAKEN_K6_END >= 9 && KRAKEN_K6_END <= 14
  // The pass states and the lend-mode split (DOMAINS_OPASS): one refusal
  // that ends the unit, as the device's owner (C here) at generation 0 (so
  // that a leaf would take the fast path), through the entry a unit would
  // call.
  // 9: lend's leaf on a Passed buffer (vouched); 10: lend's full entry on a
  // handed-back one (enforced); 11: take_back on a Held one (enforced); 12:
  // slot 22 on a vouched Lent buffer (its leaf would take it back); 13:
  // slot 19 for a vouched device; 14: slot 48 on an enforced Lent buffer.
  home(c);
  DevMemSetGen(dev, 0);
  constexpr bool kWantVouched = KRAKEN_K6_END == 9 || KRAKEN_K6_END == 12 || KRAKEN_K6_END == 13;
  bool ready = DevMemOwner(dev) == c && !DevMemIsTorn(dev) && DevMemGen(dev) == 0 &&
               (DevMemLendMode(dev) == LendMode::kVouched) == kWantVouched && ln_try(dev, kK) == 1;
  static const char* const kEndName[] = {"lend_passed", "lend_returned", "tb_held",
                                         "qd_tb22",     "qd_ln19",       "qd_tbv_enf"};
  DisplayString("devmem k6: END ");
  DisplayString(kEndName[KRAKEN_K6_END - 9]);
#if KRAKEN_K6_END == 13
  DisplayString(ready ? ": ln_new (slot 19) for a vouched device; expected: its unit fault\n" : ": setup FAILED\n");
  uint64_t got = routine(kSccRtLnNew)(dev, kK);
  DisplayString("devmem k6: END ln_new returned: FAIL ");
#else
  const uint64_t qe = ready ? ln_new(dev, kK) : 0;
  const uint64_t we = qe != 0 ? DevMemLendWord(qe) : 0;
  ready = ready && qe != 0 && (we & KRAKEN_LEND_FREE_FIELD) == kLendFree;
#if KRAKEN_K6_END <= 11
  const uint64_t low = we & 0xFFFFFFFF & ~kLendStateField, cyc = uint64_t{1} << kLendCycleShift;
  const uint64_t word = KRAKEN_K6_END == 9    ? (low | kLendPassed | cyc)
                        : KRAKEN_K6_END == 10 ? (we | kLendReturned)
                                              : (low | kLendHeld | cyc);
  if (ready) DevMemSetLendWord(qe, word);
#else
  ready = ready && lend(dev, qe) == qe && DevMemLendState(qe) == kLendLent;
#endif
  static const char* const kEndWhat[] = {
      ": lend (slot 20's leaf) of a Passed buffer; expected: its unit fault\n",
      ": lend (slot 20's full entry) of a handed-back buffer; expected: its unit fault\n",
      ": take_back (slot 22) of a Held buffer; expected: its unit fault\n",
      ": take_back (slot 22) of a vouched Lent buffer; expected: its unit fault\n",
      "",
      ": take_back_v (slot 48's leaf) of an enforced Lent buffer; expected: its unit fault\n"};
  DisplayString(ready ? kEndWhat[KRAKEN_K6_END - 9] : ": setup FAILED\n");
  Fn end_fn = KRAKEN_K6_END == 9    ? entry(kSccRtLend)
              : KRAKEN_K6_END == 10 ? lend_full
              : KRAKEN_K6_END == 14 ? entry(kSccRtTakeBackV)
                                    : entry(kSccRtTakeBack);
  uint64_t got = end_fn(KRAKEN_K6_END <= 10 ? dev : qe, KRAKEN_K6_END <= 10 ? qe : kK);
  DisplayString(KRAKEN_K6_END <= 10 ? "devmem k6: END lend returned: FAIL " : "devmem k6: END take_back returned: FAIL ");
#endif
  DisplayUint64(got);
  DisplayString("\n");
#elif KRAKEN_K6_END == 15
  // Device failure (devmem_x64.cc, the quarantine): a device marked not answering
  // (the hook stands in for the all-ones read QEMU cannot give) is torn down
  // and returned in full, then stays quarantined: a grant is refused, and an
  // owner call by its owner's HOME ends the unit (slot 18 = 0x12).
  home(root);
  DevMemK6TestMarkGone(dev);
  const bool torn_q = DevMemTeardown(dev) && DevMemIsTorn(dev);
  K6Check(torn_q, "R-g: a device not answering is torn down (no function writes after its first)");
  K6Check(torn_q && DevMemReturn(dev, root) && !DevMemIsTorn(dev) && DevMemOwner(dev) == root,
          "R-g: and returned in full (unmap, bump, reclaim, publish)");
  K6Check(!DevMemGrant(dev, root, c) && DevMemOwner(dev) == root, "R-g: a grant of the quarantined device is refused");
  DisplayString(DevMemOwner(dev) == root ? "devmem k6: END quarantine: ln_try on the quarantined device by HOME root; "
                                           "expected: its unit fault\n"
                                         : "devmem k6: END quarantine: setup FAILED\n");
  LendFn ln_try_q = reinterpret_cast<LendFn>(const_cast<void*>(KabiRoutine(kSccRtLnTry)));
  uint64_t got = ln_try_q(dev, 1);
  DisplayString("devmem k6: END ln_try returned: FAIL ");
  DisplayUint64(got);
  DisplayString("\n");
#endif
  gDevMemK6TestTcb = 0;
  wrmsr(kFsBaseMSR, saved_fs);
  wrmsr(kGsBaseMSR, saved_gs);
  __asm__ volatile("pushq %0\n  popfq" ::"r"(rflags) : "memory", "cc");
}
#endif  // KRAKEN_DOMAINS_K6

#if defined(KRAKEN_DOM_RECLAIM) && KRAKEN_DOM_RECLAIM
/* K7-free-a (domain_x64.h, DomRecordReclaim): on the holder g and its parent
   p of the "kill of a holder's parent" test, both DEAD, the pass gone with
   the kill's sweep. KRAKEN_DOM_RECLAIM_END (build.sh DOM_RECLAIM_END) ends
   the boot with one reclaim that must PANIC: 1 an ALIVE record, 2 a DYING
   one, 3 a DEAD, unlinked one before any cycle began, 4 a DEAD one with an
   empty children list still on its creator's list (the parent), 5 a DEAD,
   unlinked one that a give-link still targets, 6 the unlinked holder with
   a device's owner word set to it by hand, 7 the parent again, after its
   slot was retired (its death epoch is zeroed, so the epoch check fires). */
namespace {
bool RecDead(const DomRecord* r) { return (OrdLoad64(&r->hdr) & 0xFF) == kDomDead; }
#if defined(KRAKEN_DOM_RECLAIM_END) && KRAKEN_DOM_RECLAIM_END
void ReclaimEnd(DomRecord* r) {
  DisplayString("devmem k6: record reclaim END\n");
  const bool got = r != nullptr && DomRecordReclaim(r);
  DisplayString("devmem k6: END record reclaim returned: FAIL ");
  DisplayUint64(got);
  DisplayString("\n");
}
#endif
}  // namespace

void DomReclaimSelfTest(DomRecord* p, DomRecord* g) {
  if (p == nullptr || g == nullptr) {
    K6Check(false, "record reclaim: the killed holder and its parent exist");
    return;
  }
#if KRAKEN_DOM_RECLAIM_END == 1 || KRAKEN_DOM_RECLAIM_END == 2
  DomRecord* x = nullptr;
  if (DomNew(DomRoot(), false, 0, &x) == kDomOk && x != nullptr && KRAKEN_DOM_RECLAIM_END == 2)
    OrdStore64(&x->hdr, (OrdLoad64(&x->hdr) & ~uint64_t{0xFF}) |
                            kDomDying);
  ReclaimEnd(x);
#endif
  const uint64_t gn = DomNameOf(g), pn = DomNameOf(p), gh = DomHandleOf(g);
  bool ok = RecDead(p) && RecDead(g) && !DomDeadAtStart(g, DomCycleStarts()) &&
            !DevMemPassNames(DomRecordIndex(gn)) && !DevMemNamesDomain(gn) && !DevMemNamesDomain(pn) &&
            DevMemNamesDomain(DomNameOf(DomRoot()));
  K6Check(ok, "record reclaim: holder and parent DEAD, not yet dead at a cycle's start; no pass or device names "
              "the holder or the parent (a device names the root)");
  const bool unl = DomTestUnlink(g) && !DomTestUnlink(g) && OrdLoad64(&p->children) == 0;
  K6Check(unl, "record reclaim: the holder taken off its parent's list, once; the parent's list empty");
#if KRAKEN_DOM_RECLAIM_END == 5
  // Given to B (B's list keeps a link to it), then killed and unlinked.
  DomRecord* gv = nullptr;
  DomRecord* gb = nullptr;
  if (DomNew(DomRoot(), false, 0, &gv) != kDomOk || DomNew(DomRoot(), false, uint64_t{1} << 16, &gb) != kDomOk ||
      DomGive(DomRoot(), gv, gb) != kDomOk || DomKill(DomRoot(), gv, nullptr) != kDomOk || !DomTestUnlink(gv))
    gv = nullptr;
#endif
#if KRAKEN_DOM_RECLAIM_END == 3
  ReclaimEnd(g);
#endif
  DomCycleBegin();
  DomCycleEnd();
  K6Check(DomDeadAtStart(g, DomCycleStarts()) && DomDeadAtStart(p, DomCycleStarts()),
          "record reclaim: after one cycle both are dead at its start");
#if KRAKEN_DOM_RECLAIM_END == 4
  ReclaimEnd(p);
#elif KRAKEN_DOM_RECLAIM_END == 5
  ReclaimEnd(gv);
#elif KRAKEN_DOM_RECLAIM_END == 6
  OrdStore64(&gDevOwner[0], gn);
  ReclaimEnd(g);
#endif
  const uint64_t g0 = OrdLoad64(&g->gen);
  bool zero = true;
  const bool given = unl && DomRecordReclaim(g);
  const uint64_t* w = reinterpret_cast<const uint64_t*>(g);
  for (uint64_t i = 0; i < kDomRecordBytes / 8; ++i)
    if (i != __builtin_offsetof(DomRecord, gen) / 8 && w[i] != 0) zero = false;
  K6Check(given && zero && g->gen == ((g0 + 1) & kDomGenMask) && DomRecordOfHandle(gh) == nullptr &&
              DomRecordOfName(gn) == nullptr,
          "record reclaim: the holder's slot given back: generation + 1, every other word zero, its handle and name "
          "refused");
  DomRecord* re = given ? DomRecordAlloc(p) : nullptr;
  K6Check(re == g && g->gen == ((g0 + 1) & kDomGenMask) && DomRecordOfHandle(gh) == g,
          "record reclaim: the slot is the next one its creator's page hands out, the generation kept");
  // The new record dies (stamped by hand: it was never on a list) and goes back too.
  if (re == g) {
    OrdStore64(&g->epochs, uint64_t{1});
    OrdStore64(&g->hdr, uint64_t{kDomDead});
  }
  K6Check(re == g && DomRecordReclaim(g) && g->gen == ((g0 + 2) & kDomGenMask) && DomRecordOfName(gn) == nullptr,
          "record reclaim: reused, dead and reclaimed again: generation + 2");
  // The parent at the last generation: its slot is retired.
  ok = DomTestUnlink(p);
  if (ok) OrdStore64(&p->gen, kDomGenMask);
  ok = ok && !DomRecordReclaim(p) && DomRecordOfName(pn) == p && RecDead(p) && p->gen == kDomGenMask;
  const uint64_t* pw = reinterpret_cast<const uint64_t*>(p);
  for (uint64_t i = 1; ok && i < kDomRecordBytes / 8; ++i)
    if (i != __builtin_offsetof(DomRecord, gen) / 8 && pw[i] != 0) ok = false;
  K6Check(ok, "record reclaim: at the last generation the slot is retired: the record stays DEAD, its slot taken, "
              "every word but hdr and the generation zero");
  K6Check(DomReclaimCount() == 2 && DomRetireCount() == 1, "record reclaim: 2 slots given back, 1 retired");
#if KRAKEN_DOM_RECLAIM_END == 7
  ReclaimEnd(p);
#endif
}
#endif  // KRAKEN_DOM_RECLAIM

#if defined(KRAKEN_PASS_SWEEP_RACE) && KRAKEN_PASS_SWEEP_RACE
/* PASS_SWEEP_RACE (build.sh): a kill's pass sweep that loses its swap on
   one buffer q twice, between its read and its swap (probe 5). Each round
   passes q to a new consumer C, with a credit to spare, and kills C.
   Rounds 1-3 use a second CPU: the first AP to arrive, B, plays a second
   owner call (outside any thread its home is the root, the owner; it is no
   thread, so nothing preempts it). B runs pass_n(q -> C) and waits after
   the credit's take (probe 6). In the sweep's first try the owner unpasses
   q (and reclaims it, enforced), so the swap loses; then (probe 7) B goes
   on, finds q Free and passes it to the dying C (probe 1), and the sweep
   reads a pass state again. (B's pass before the swap would give the same
   word, and the swap would win: Reserved, B's credit returned.) Before its
   second swap the word changes again: round 1, B goes on and its re-test
   takes its pass back; round 2, the owner unpasses B's pass; round 3, a
   call of C's already running accepts it (Passed to Held), and the third
   try's swap wins (Reserved). Rounds 4 and 5, on this CPU only: C's
   running calls accept q, then hand it back (round 4) or release it
   (round 5, Held to Reserved). The sweep must read again and end, with no
   credit held and no orphan credit; q Free (rounds 3 and 5: Reserved, once,
   and ln_new hands it out). Round 6 (two CPUs): B's pass_n waits after its
   credit's take (probe 6) while C is killed; the sweep finds q Free and
   lapses C's entry, and between the lapse's exchange and its orphan add
   (probe 8, the device's lock held) B goes on: its re-test sees C dying,
   its undo's credit misses the lapsed entry, and its orphan step must wait
   for the lapse's add (the lock), never run at 0. B's pass_n returns 0, the
   orphan count ends at 0, q Free. On a vouched buffer B reaches its orphan
   step inside the window; on an enforced one it waits at the maker's lock
   before its swap. */
namespace {
constexpr uint64_t kSrStop = ~uint64_t{0};
constexpr uint64_t kSrWait = uint64_t{1} << 34;  // TSC ticks
uint64_t gSrAp = 0;      // an AP took B's part
uint64_t gSrRound = 0;   // B's round; kSrStop: B returns
uint64_t gSrMode = 0;    // the round probe 5 plays
uint64_t gSrAt = 0;      // where B is: 6 or 1 (waiting at that probe), 9 (pass_n returned)
uint64_t gSrGo6 = 0, gSrGo1 = 0;  // B may go past probe 6, probe 1
uint64_t gSrH = 0, gSrQ = 0, gSrNb = 0, gSrRet = 0, gSrC = 0;
uint64_t gSrSeen = 0;    // bit t: the sweep reached probe 5 with tries t
bool gSrEnforced = false, gSrOk = true, gSrChanged = false;
bool gSrLapsed = false, gSrEarly = false;  // round 6: probe 8 reached; B returned inside the lapse
constexpr uint64_t kSrLapseWait = uint64_t{1} << 30;  // TSC ticks, inside the lapse
using SrFn1 = uint64_t(KRAKEN_SCC_ABI*)(uint64_t);
using SrFn = uint64_t(KRAKEN_SCC_ABI*)(uint64_t, uint64_t);
using SrFn3 = uint64_t(KRAKEN_SCC_ABI*)(uint64_t, uint64_t, uint64_t);
void* SrAt(SccKabiSlot n) { return const_cast<void*>(KabiRoutine(n)); }

void SrWait(const uint64_t* w, uint64_t v) {
  const uint64_t t0 = rdtsc();
  while (OrdLoad64(w) != v) {
    if (rdtsc() - t0 > kSrWait) {
      gSrOk = false;
      return;
    }
    __asm__ volatile("pause");
  }
}
// This CPU's calls as `name` (the test's TCB's home).
void SrHome(uint64_t name) {
  OrdStore64(&reinterpret_cast<SccTcb*>(gDevMemK6TestTcb)->home, name);
}
// The owner's reclaim of q, on an enforced buffer only.
void SrReclaim() {
  if (gSrEnforced) (void)reinterpret_cast<SrFn>(SrAt(kSccRtDomReclaim))(gSrQ, gSrNb);
}
// The owner's unpass of q, and its one reclaim.
void SrUnpass() {
  (void)reinterpret_cast<SrFn>(SrAt(kSccRtDomUnpass))(gSrQ, gSrNb);
  SrReclaim();
}
// A call of C's that was already running: accept (Passed to Held).
void SrAccept() {
  SrHome(gSrC);
  (void)reinterpret_cast<SrFn>(SrAt(kSccRtDomAcceptVol))(gSrQ, gSrNb);
  SrHome(DomNameOf(DomRoot()));
}
// Round 6, probe 8 on this CPU (in C's lapse, the device's lock held): B
// goes on; whether it returns before the lapse's add.
void SrLapseWindow() {
  gSrMode = 0;  // once
  gSrLapsed = true;
  (void)DomXchg64(&gSrGo6, 1);
  (void)DomXchg64(&gSrGo1, 1);
  const uint64_t t0 = rdtsc();
  while (OrdLoad64(&gSrAt) != 9 && rdtsc() - t0 < kSrLapseWait) __asm__ volatile("pause");
  gSrEarly = OrdLoad64(&gSrAt) == 9;
}
void SrProbe(uint64_t where) {
  const bool boot = rdmsr(kFsBaseMSR) == gDevMemK6TestTcb;
  if (boot && where == 8 && gSrMode == 6) {
    SrLapseWindow();
    return;
  }
  if (!boot && (where == 6 || where == 1)) {  // B, inside pass_n
    (void)DomXchg64(&gSrAt, where);
    SrWait(where == 6 ? &gSrGo6 : &gSrGo1, 1);
    return;
  }
  const uint64_t tries = where >> 8, mode = gSrMode;
  if (boot && where == 7 && mode <= 3) {  // the first swap lost: B goes on
    (void)DomXchg64(&gSrGo6, 1);
    SrWait(&gSrAt, 1);  // B passed q to C again
    return;
  }
  if (!boot || (where & 0xFF) != 5) return;
  gSrSeen |= uint64_t{1} << (tries < 63 ? tries : 63);
  if (tries == 0) {
    if (mode >= 4) SrAccept();
    else SrUnpass();
  } else if (tries == 1) {
    const uint64_t before = DevMemLendWord(gSrQ);
    if (mode == 2) SrUnpass();
    if (mode == 3) SrAccept();
    if (mode == 4) {  // C's handback, then the owner's reclaim
      SrHome(gSrC);
      (void)reinterpret_cast<SrFn1>(SrAt(kSccRtDomHandback))(gSrQ);
      SrHome(DomNameOf(DomRoot()));
      SrReclaim();
    } else if (mode == 5) {  // C's release: Held to Reserved
      SrHome(gSrC);
      (void)reinterpret_cast<SrFn1>(SrAt(kSccRtDomRelease))(gSrQ);
      SrHome(DomNameOf(DomRoot()));
    } else {
      (void)DomXchg64(&gSrGo1, 1);
      SrWait(&gSrAt, 9);  // B's pass_n returned
    }
    gSrChanged = DevMemLendWord(gSrQ) != before;
  }
}
}  // namespace

void DevMemSweepRaceAp() {
  uint64_t zero = 0;
  if (DomCas64(&gSrAp, &zero, 1) == 0) return;
  for (uint64_t seen = 0;;) {
    uint64_t r;
    while ((r = OrdLoad64(&gSrRound)) == seen) __asm__ volatile("pause");
    if (r == kSrStop) return;
    seen = r;
    const uint64_t got = reinterpret_cast<SrFn3>(SrAt(kSccRtDomPassN))(gSrH, gSrQ, gSrNb);
    (void)DomXchg64(&gSrRet, got);
    (void)DomXchg64(&gSrAt, 9);
  }
}

// Round 6 (the comment above DevMemSweepRaceAp's namespace).
void SrLapseRound(uint64_t dev, uint64_t q, uint64_t records) {
  SrFn3 kdecl = reinterpret_cast<SrFn3>(SrAt(kSccRtDomKdecl));
  DomRecord* c = nullptr;
  bool ok = q != 0 && DomNew(DomRoot(), false, uint64_t{1} << 16, &c) == kDomOk && c != nullptr &&
            kdecl(dev, DomHandleOf(c), 2) == 0;
  const uint64_t cn = c != nullptr ? DomNameOf(c) : 0;
  gSrAt = gSrGo6 = gSrGo1 = 0;
  gSrRet = ~uint64_t{0};
  gSrOk = true;
  gSrLapsed = gSrEarly = false;
  gSrC = cn;
  gSrH = ok ? DomHandleOf(c) : 0;
  if (ok) {
    gSrMode = 6;
    gDevMemPassProbe = SrProbe;
    (void)DomXchg64(&gSrRound, 6);
    SrWait(&gSrAt, 6);
    ok = gSrOk && DomKill(DomRoot(), c, nullptr) == kDomOk;
    (void)DomXchg64(&gSrGo6, 1);  // B goes on whatever the kill did, so that it ends
    (void)DomXchg64(&gSrGo1, 1);
    SrWait(&gSrAt, 9);
    gDevMemPassProbe = nullptr;
    gSrMode = 0;
  } else if (c != nullptr) {
    (void)DomKill(DomRoot(), c, nullptr);
  }
  const uint64_t word = DevMemLendWord(q) & (kLendStateField | kLendReturned);
  const uint64_t orphan = DevMemPassOrphan(dev), held = DevMemPassDeclHeld(dev, cn), sum = DevMemPassDeclHeld(dev, 0);
  DisplayString("devmem k6: sweep race 6: lapse window reached ");
  DisplayUint64(gSrLapsed);
  DisplayString(", B returned inside it ");
  DisplayUint64(gSrEarly);
  DisplayString(gSrRet == 0 ? ", B's pass_n returned 0" : gSrRet == q ? ", B's pass_n returned q" : ", B's pass_n returned other");
  DisplayString(", state ");
  DisplayUint64(word);
  DisplayString(", orphan ");
  DisplayUint64(orphan);
  DisplayString(", held ");
  DisplayUint64(sum);
  DisplayString("\n");
  ok = ok && gSrOk && gSrLapsed && !gSrEarly && gSrRet == 0 && word == kLendFree && orphan == 0 &&
       held == ~uint64_t{0} && sum == 0 && DevMemRecordCount() == records;
  K6Check(ok, "sweep race 6: a pass_n's undo whose entry lapses under it (probe 8): its orphan step waits for the "
              "lapse's add; orphan 0, q Free");
}

void DevMemSweepRaceTest(uint64_t dev, uint64_t q, uint64_t nb) {
  SrFn3 pass = reinterpret_cast<SrFn3>(SrAt(kSccRtDomPassN)), kdecl = reinterpret_cast<SrFn3>(SrAt(kSccRtDomKdecl));
  SrFn ln_new = reinterpret_cast<SrFn>(SrAt(KRAKEN_BY_LEND_MODE(dev, kSccRtLnNew, kSccRtLnNewV)));
  gSrQ = q;
  gSrNb = nb;
  gSrEnforced = DevMemLendMode(dev) != LendMode::kVouched;
  const uint64_t records = DevMemRecordCount();
  const uint64_t t0 = rdtsc();
  while (OrdLoad64(&gSrAp) == 0 && rdtsc() - t0 < kSrWait) __asm__ volatile("pause");
  const bool ap = OrdLoad64(&gSrAp) != 0;
  K6Check(ap, "sweep race: a second CPU plays the other owner call");
  static const char* const kWhat[] = {
      "",
      "sweep race 1: lost swaps to the owner's unpass, then to the second pass_n's own undo: q Free",
      "sweep race 2: lost swaps to the owner's unpass, then to its unpass of the second pass: q Free",
      "sweep race 3: lost swaps to the owner's unpass, then to an accept of the second pass: q Reserved once, then handed out",
      "sweep race 4 (one CPU): lost swaps to an accept, then to the handback: q Free",
      "sweep race 5 (one CPU): lost swaps to an accept, then to the release: q Reserved once, then handed out"};
  for (uint64_t round = ap ? 1 : 4; round <= 5; ++round) {
    const bool b = round <= 3;
    DomRecord* c = nullptr;
    bool ok = q != 0 && DomNew(DomRoot(), false, uint64_t{1} << 16, &c) == kDomOk && c != nullptr &&
              kdecl(dev, DomHandleOf(c), 2) == 0 && pass(DomHandleOf(c), q, nb) == q;
    const uint64_t cn = c != nullptr ? DomNameOf(c) : 0;
    gSrAt = gSrGo6 = gSrGo1 = gSrSeen = 0;
    gSrRet = ~uint64_t{0};
    gSrOk = true;
    gSrChanged = false;
    gSrC = cn;
    gSrH = ok ? DomHandleOf(c) : 0;
    gSrMode = round;
    if (ok) {
      gDevMemPassProbe = SrProbe;
      if (b) {
        (void)DomXchg64(&gSrRound, round);
        SrWait(&gSrAt, 6);
      }
      ok = gSrOk && DomKill(DomRoot(), c, nullptr) == kDomOk;
      if (b) {  // B goes on whatever the sweep did, so that it ends
        (void)DomXchg64(&gSrGo6, 1);
        (void)DomXchg64(&gSrGo1, 1);
        SrWait(&gSrAt, 9);
      }
      gDevMemPassProbe = nullptr;
    } else if (c != nullptr) {
      (void)DomKill(DomRoot(), c, nullptr);
    }
    const uint64_t word = DevMemLendWord(q) & (kLendStateField | kLendReturned);
    const uint64_t orphan = DevMemPassOrphan(dev), held = DevMemPassDeclHeld(dev, cn), sum = DevMemPassDeclHeld(dev, 0);
    const uint64_t rsv = DevMemReservedCount(dev, q);
    DisplayString("devmem k6: sweep race ");
    DisplayUint64(round);
    DisplayString(": probe 5 tries mask (hex) ");
    DisplayUint64(gSrSeen);
    DisplayString(", changed ");
    DisplayUint64(gSrChanged);
    DisplayString(", waits ok ");
    DisplayUint64(gSrOk);
    DisplayString(!b ? ", no B" : gSrRet == q ? ", B's pass_n returned q" : gSrRet == 0 ? ", B's pass_n returned 0"
                                                                                  : ", B's pass_n returned other");
    DisplayString(", state ");
    DisplayUint64(word);
    DisplayString(", reserved ");
    DisplayUint64(rsv);
    DisplayString(", orphan ");
    DisplayUint64(orphan);
    DisplayString(", C's entry ");
    if (held == ~uint64_t{0}) DisplayString("lapsed");
    else DisplayUint64(held);
    DisplayString(", held ");
    DisplayUint64(sum);
    DisplayString("\n");
    ok = ok && gSrOk && gSrSeen == (round == 3 ? 7u : 3u) && gSrChanged && orphan == 0 && held == ~uint64_t{0} &&
         sum == 0 && DevMemRecordCount() == records;
    if (round == 1) ok = ok && gSrRet == 0;
    if (round == 2 || round == 3) ok = ok && gSrRet == q;
    if (round == 3 || round == 5) {
      ok = ok && word == kLendReserved && rsv == 1 && ln_new(dev, nb / 8) == q;
    }
    ok = ok && (DevMemLendWord(q) & (kLendStateField | kLendReturned)) == kLendFree &&
         DevMemReservedCount(dev, q) == 0;
    K6Check(ok, kWhat[round]);
  }
  if (ap) SrLapseRound(dev, q, records);
  (void)DomXchg64(&gSrRound, kSrStop);
}
#endif  // KRAKEN_PASS_SWEEP_RACE
