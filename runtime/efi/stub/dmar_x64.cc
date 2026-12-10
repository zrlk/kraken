/*
 * Kraken EFI stub, x86-64: DMA remapping for the PCI function handed to a
 * raw unit (see dmar_x64.h). Section numbers are those of the Intel
 * Virtualization Technology for Directed I/O Architecture Specification,
 * rev. 4.1 ("VT-d"). Legacy-mode translation only (3.4.2: root table,
 * context tables, second-stage tables). Invalidation through the queue
 * (6.5.2) where the unit has one (ECAP.QI), else through the registers
 * (6.5.1). Interrupt remapping (chapter 5) for the function handed out,
 * xAPIC destinations only. No scalable mode, no posted interrupts.
 */
#include "dmar_x64.h"

#include "acpi.h"
#include "debug.h"
#include "pci.h"
#include "pci_x64.h"
#include "stub.h"  // halt_forever
#include "x64.h"
#include "x64_mmu.h"

extern DMAR* gDmar;  // stub_x64.cc (GetACPITables)
extern uint64_t gTicksPerSecond;  // stub_x64.cc (CalibrateTicks)

#if !defined(KRAKEN_DMAR_ALL_UNITS) || !defined(KRAKEN_DMAR_RMRR_WRITABLE) || \
    !defined(KRAKEN_DMAR_RMRR_PROBE) || !defined(KRAKEN_DMAR_PROBE_RESET) || \
    !defined(KRAKEN_DMAR_FORCE_REGISTER_INVAL)
#error "build with runtime/efi/build.sh: it says whether every unit blocks (DMAR_ALL_UNITS)"
#endif
#if KRAKEN_DMAR_FORCE_REGISTER_INVAL && (KRAKEN_IR_SELFTEST || KRAKEN_RAW_UNIT_START == 2)
#error "DMAR_FORCE_REGISTER_INVAL=1 is a QEMU test build: not with IR_SELFTEST or RAW_UNIT_START=rtl8168 (the board)"
#endif

namespace {

// Registers (11.4), as offsets from the unit's base address.
constexpr uint64_t kVerReg = 0x00;     // 11.4.1
constexpr uint64_t kCapReg = 0x08;     // 11.4.2
constexpr uint64_t kEcapReg = 0x10;    // 11.4.3
constexpr uint64_t kGcmdReg = 0x18;    // 11.4.4.1
constexpr uint64_t kGstsReg = 0x1C;    // 11.4.4.2
constexpr uint64_t kRtaddrReg = 0x20;  // 11.4.5
constexpr uint64_t kCcmdReg = 0x28;    // 11.4.6.1
constexpr uint64_t kFstsReg = 0x34;    // 11.4.7.1
constexpr uint64_t kIqhReg = 0x80;     // 11.4.9.1
constexpr uint64_t kIqtReg = 0x88;     // 11.4.9.2
constexpr uint64_t kIqaReg = 0x90;     // 11.4.9.3
constexpr uint64_t kIqercdReg = 0xB0;  // 11.4.9.9
constexpr uint64_t kIrtaReg = 0xB8;    // 11.4.10
constexpr uint64_t kPmenReg = 0x64;    // 11.4.8.1
// PMEN: enable protected memory (EPM) and its status (PRS).
constexpr uint32_t kPmenEpm = 1u << 31, kPmenPrs = 1;

// Global Command and Status bits (11.4.4.1, 11.4.4.2): the command bit and
// the status bit that reports it are at the same position.
constexpr uint32_t kTranslation = 1u << 31;       // TE / TES
constexpr uint32_t kSetRootTable = 1u << 30;      // SRTP / RTPS
constexpr uint32_t kQueuedInvalidation = 1u << 26;  // QIE / QIES
constexpr uint32_t kInterruptRemapping = 1u << 25;  // IRE / IRES
constexpr uint32_t kWriteBufferFlush = 1u << 27;    // WBF / WBFS
constexpr uint32_t kSetIrtp = 1u << 24;             // SIRTP / IRTPS
// Compatibility Format Interrupt Status (CFIS, 11.4.4.2): with interrupt
// remapping on, compatibility-format interrupts pass only if it is set.
constexpr uint32_t kCompatibilityFormat = 1u << 23;
// What GSTS is masked with before a command is written to GCMD, so that the
// one-shot commands (SRTP, SFL, WBF, SIRTP) are not repeated (11.4.4.1).
constexpr uint32_t kGstsPersistent = 0x96FFFFFF;

// Capability fields (11.4.2).
constexpr uint64_t kCapRwbf = 1ull << 4;         // RWBF: write buffers to flush
constexpr uint64_t kCapPlmr = 1ull << 5;         // PLMR: protected low-memory region
constexpr uint64_t kCapPhmr = 1ull << 6;         // PHMR: protected high-memory region
constexpr uint64_t kCapCachingMode = 1ull << 7;  // CM
constexpr uint64_t kCapPsi = 1ull << 39;         // PSI: page-selective invalidation
constexpr uint64_t kCapDwd = 1ull << 54;         // DWD: write draining
constexpr uint64_t kCapDrd = 1ull << 55;         // DRD: read draining
// MAMV: the largest address mask a page-selective invalidation may give
// (valid if PSI is set).
uint64_t CapMamv(uint64_t cap) { return (cap >> 48) & 0x3F; }
uint64_t CapSagaw(uint64_t cap) { return (cap >> 8) & 0x1F; }
// MGAW: the unit translates addresses of this many bits; it blocks
// untranslated requests above (11.4.2).
uint64_t CapMgaw(uint64_t cap) { return ((cap >> 16) & 0x3F) + 1; }
uint64_t CapFro(uint64_t cap) { return (cap >> 24) & 0x3FF; }
uint64_t CapNfr(uint64_t cap) { return ((cap >> 40) & 0xFF) + 1; }
// Extended capability fields (11.4.3).
constexpr uint64_t kEcapCoherent = 1;  // C: page walks snoop the caches
// SC: the unit honours SNP in second-stage leaf entries (11.4.3, p. 11-17).
constexpr uint64_t kEcapSnoopControl = 1ull << 7;
constexpr uint64_t kEcapQi = 1ull << 1;  // QI: queued invalidation
constexpr uint64_t kEcapIr = 1ull << 3;  // IR: interrupt remapping
uint64_t EcapIro(uint64_t ecap) { return (ecap >> 8) & 0x3FF; }

// The context-cache and IOTLB invalidation commands, global (11.4.6.1:
// ICC, CIRG = 01b; 11.4.6.3: IVT, IIRG = 01b, draining reads and writes).
constexpr uint64_t kCcmdGlobal = (1ull << 63) | (1ull << 61);
constexpr uint64_t kIotlbGlobal = (1ull << 63) | (1ull << 60) | (1ull << 49) | (1ull << 48);
// The parts of a domain-selective or page-selective-within-domain IOTLB
// invalidation (11.4.6.3): IVT, IIRG = 10b or 11b, the domain id at 47:32,
// DR and DW (drain reads and writes, each set only if the unit can: CAP.DRD,
// CAP.DWD), and IAIG at 58:57, the granularity the unit used (01b global,
// 10b domain, 11b page), 0 if it did not invalidate. A page-selective one
// takes its range from the Invalidate Address register (11.4.6.4), at the
// IOTLB register's offset - 8: the address in 63:12, the address mask AM in
// 5:0 (2^AM pages, size-aligned), the hint IH in bit 6.
constexpr uint64_t kIotlbIvt = 1ull << 63;
constexpr uint64_t kIotlbDomain = 2ull << 60;
constexpr uint64_t kIotlbPage = 3ull << 60;
constexpr uint64_t kIotlbDrainReads = 1ull << 49;
constexpr uint64_t kIotlbDrainWrites = 1ull << 48;
uint64_t IotlbIaig(uint64_t r) { return (r >> 57) & 3; }

// Queued invalidation descriptors, 128-bit (6.5.2; legacy mode takes types
// 1-5, Table 23 in 6.5.2.10). Low quadword: the type in bits 3:0, the
// granularity G in 5:4 (01b global, 10b domain, 11b page, as CIRG and IIRG).
// Context-cache invalidate (6.5.2.1): type 1. IOTLB invalidate (6.5.2.3):
// type 2, DW and DR in bits 6 and 7, the domain id in 31:16; for a
// page-selective one the high quadword holds the address in 63:12 and the
// address mask AM in 5:0 (IH, bit 6, 0). Invalidation wait (6.5.2.8): type
// 5, SW (bit 5: write the status data, bits 63:32, to the status address in
// the high quadword) and FN (bit 6: what follows waits for it).
// Interrupt entry cache invalidate (6.5.2.7): type 4, G (bit 4) 0 global,
// 1 index-selective with the index in bits 47:32 and the index mask IM in
// 31:27 (0: one entry).
constexpr uint64_t kQiContext = 1, kQiIotlb = 2, kQiIec = 4, kQiWait = 5;
constexpr uint64_t kQiIecIndex = 1ull << 4;
constexpr uint64_t kQiGlobal = 1ull << 4, kQiDomain = 2ull << 4, kQiPage = 3ull << 4;
constexpr uint64_t kQiDrainWrites = 1ull << 6, kQiDrainReads = 1ull << 7;
constexpr uint64_t kQiWaitStatus = 1ull << 5, kQiWaitFence = 1ull << 6;
// The queue: one page of 128-bit descriptors (IQA.QS = 0, DW = 0, 11.4.9.3).
constexpr uint64_t kIqEntries = 4096 / 16;

// The interrupt remapping table: one page of 128-bit entries, 2^(S+1) of
// them with IRTA.S = 7 (11.4.10); EIME 0 (xAPIC). An entry for a remapped
// interrupt (9.9), low quadword: P (bit 0), FPD (1) 0: faults recorded, DM
// (2) 0: physical, RH (3) 0, TM (4) 0: edge, DLM (7:5) 000b: fixed, IM (15)
// 0: remapped, the vector in 23:16, the destination APIC id in 47:40
// (xAPIC). High quadword: SID (15:0), SQ (17:16) and SVT (19:18), 01b:
// the request's requester id must equal SID in all 16 bits.
constexpr uint64_t kIrteEntries = 256, kIrtaSize = 7;
constexpr uint64_t kIrtePresent = 1;
constexpr uint64_t kIrteSvtExact = 1ull << 18;
// Interrupt-remapping fault reasons (Table 13, 5.1.4.1): 20h-28h. For them
// the fault record's FI field holds the interrupt index in bits 63:48 of
// its low quadword (11.4.7.6), undefined for 25h (compatibility format).
constexpr uint64_t kFaultIrFirst = 0x20, kFaultIrLast = 0x28, kFaultIrCompat = 0x25;

// Second-stage paging entries (9.8, legacy mode): read and write
// permission. A non-leaf entry needs both for the pages below it to be
// readable and writable; a leaf with R alone maps a read-only page
// (DmarMapIdentity). No superpages, memory type from the unit (no EMT).
// Snoop: on a unit with Snoop Control (ECAP.SC = 1) every leaf the runtime
// maps sets SNP (bit 11, 9.8 Table 43, p. 9-28), so the device's accesses
// to that page snoop the CPU caches whatever No Snoop the request carries
// (3.10, p. 3-20, and Table 6): case (i) of the device memory rule
// (requirements R6.14). Without SC the bit is reserved in a present leaf
// (3.7, p. 3-15) and stays 0; the function's Enable No Snoop is then
// cleared and read back (pci_x64.cc), case (ii). Non-leaf entries never set
// it (reserved there, 3.7).
constexpr uint64_t kSlRead = 1ull << 0;
constexpr uint64_t kSlWrite = 1ull << 1;
constexpr uint64_t kSlSnoop = 1ull << 11;
constexpr uint64_t kSlAddress = 0x000FFFFFFFFFF000ull;

// Fault Status bits (11.4.7.1): primary fault overflow, primary pending
// fault, and the RW1C bits written back to clear them.
constexpr uint32_t kFstsPfo = 1u << 0;
constexpr uint32_t kFstsPpf = 1u << 1;
constexpr uint32_t kFstsClear = 0x71;
// Invalidation queue error and invalidation time-out error (11.4.7.1): the
// unit fetches no descriptor while either is set (6.5.2.10).
constexpr uint32_t kFstsIqe = 1u << 4;
constexpr uint32_t kFstsIte = 1u << 6;
// The fault bit of a fault recording register's upper quadword (11.4.7.6).
constexpr uint64_t kFrcdFault = 1ull << 63;

// The domain of the function handed out. Any non-zero value: with caching
// mode set, domain 0 is reserved (11.4.2, CM).
constexpr uint64_t kDomain = 1;

// A unit's invalidation queue (6.5.2): the ring, the next slot software
// writes (the tail, in descriptors), and the word each wait descriptor's
// status write sets to its sequence number.
struct InvalidationQueue {
  uint64_t* ring = nullptr;
  uint64_t tail = 0;
  volatile uint32_t* status = nullptr;
  uint32_t seq = 0;
};
// The remapping units the stub sets up at most: the one covering the
// function handed out and, with DMAR_ALL_UNITS=1, every other one.
constexpr uint64_t kMaxUnits = 8;
// Their invalidation queues, handed out in order by EnableQueue.
InvalidationQueue gQueues[kMaxUnits];
uint64_t gQueuesUsed = 0;

struct Unit {
  uint64_t base = 0;  // the registers, mapped uncached at their address
  // Its interrupt remapping table once remapping is on, else null; the
  // next free entry.
  uint64_t* irt = nullptr;
  uint64_t irt_next = 0;
  // Its invalidation queue once on (EnableQueue), else null: register-based
  // invalidation.
  InvalidationQueue* iq = nullptr;
  uint64_t cap = 0, ecap = 0;
  uint64_t* root = nullptr;  // the root table
  uint64_t aw = 0;           // the address width of its domains (9.3)
  uint64_t first_sl = 0;     // the second-stage table of domain kDomain
  uint64_t next_did = 3;     // the next domain id for a reserved region's function
  // For DmarSummary: VER_REG, why interrupt remapping is off (null: on),
  // the reserved memory identity maps made in it, and the global status
  // the firmware left.
  uint32_t version = 0;
  const char* irq_off = nullptr;
  uint64_t rmrr_maps = 0;
  // Translation was on at hand-over and is left on (QuiesceUnit): the
  // root table is switched under it (InstallRootTable).
  bool te_kept = false;
  uint32_t fw_status = 0;  // the global status the firmware left (QuiesceUnit)
};
// The unit SetupDMAR set up for the function handed out, if any.
Unit gUnit;
// With DMAR_ALL_UNITS=1 (build.sh), the other units it set up to block.
Unit gOtherUnits[kMaxUnits - 1];
uint64_t gOtherUnitCount = 0;
DmarReport gReport;

}  // namespace

// A translation domain of gUnit: the one SetupDMAR made for the function
// handed out (domain id 1) or the one AddDmarFunction made (2).
struct DmarDomain {
  Unit* unit = nullptr;  // null: no such domain
  uint64_t did = 0;
  PciFunctionId f = {};
  uint64_t* sl = nullptr;  // its second-stage table (top level)
  uint64_t levels = 0;     // 3 or 4 (the context entry's AW + 2)
  // [lo, hi): the range DmarPrepareRange built the tables for; 0, 0 before.
  uint64_t lo = 0, hi = 0;
};

namespace {

DmarDomain gDomains[2];

uint32_t Read32(const Unit& u, uint64_t r) { return *reinterpret_cast<volatile uint32_t*>(u.base + r); }
uint64_t Read64(const Unit& u, uint64_t r) { return *reinterpret_cast<volatile uint64_t*>(u.base + r); }
void Write32(const Unit& u, uint64_t r, uint32_t v) { *reinterpret_cast<volatile uint32_t*>(u.base + r) = v; }
void Write64(const Unit& u, uint64_t r, uint64_t v) { *reinterpret_cast<volatile uint64_t*>(u.base + r) = v; }

// With DMAR_ALL_UNITS=1, while SetupDMAR runs: each command, invalidation
// and wait on a unit is said (Step) before it starts, so that a unit that
// stops the stub shows where.
bool gTrace = false;

void Step(const Unit& u, const char* what) {
  if (!gTrace) return;
  DisplayString("dmar: ");
  DisplayUint64(u.base);
  DisplayString(": ");
  DisplayString(what);
  DisplayString("\n");
}

// How long Await waits for the unit, in seconds of TSC time. Typical
// completions take microseconds; this bound only stops the stub on a broken
// unit. It does not make a waiting routine meet K-6 (a scheduling point within
// 20 us): that needs the invalidation's issue split from its poll, separately.
constexpr uint64_t kAwaitSeconds = 1;

// Waits until done() holds, for at most kAwaitSeconds (2^32 polls if the TSC
// is not calibrated yet). The unit completes every command it accepts; a unit
// that does not is broken, and the stub stops. done() is tested once more
// after the deadline, so a wait that was itself delayed past it (an SMI, a
// slow emulator) still succeeds if the unit has finished.
//
// What the bound assumes of the time-stamp counter, and what is checked:
// - it runs at a constant rate in every power state (an invariant TSC,
//   CPUID 80000007h EDX bit 8, SDM 20.17.1) and, since the lending path
//   (devmem_x64.cc, under gDmarLock) may call this on any CPU and its
//   thread could move between CPUs while it waits, every CPU's counter has
//   the same value. Checked once at boot, after the waits SetupDMAR makes
//   on the BSP alone and before the unit runs (CheckTsc, stub_x64.cc: the
//   flag and a cross-CPU order test; the "tsc:" boot line). A failure
//   keeps the RTL8168 start's unit from starting (SealTscRate) and is only
//   reported for the other starts. Drift after boot is not checked;
// - that rate is gTicksPerSecond. Not checked: CalibrateTicks takes it
//   from CPUID 15h (or 16h's nominal base frequency), else from PIT
//   channel 2, else from the firmware's Stall, and nothing compares it
//   with a second clock.
// If either fails, only this give-up bound moves: the wait may be cut
// short or last longer than a second; a counter that went backwards would
// make the unsigned difference huge and stop the stub at once.
#ifndef KRAKEN_DMAR_AWAIT_TEST
#define KRAKEN_DMAR_AWAIT_TEST 0
#endif

template <typename F>
void Await(F done_real, const char* what) {
  // DMAR_AWAIT_TEST=1 (build.sh; a test image only): every wait sees a unit
  // that never completes, to show the timeout path (qemu_smoke.py
  // --dmar-await-test). The real condition is still evaluated, so the unit
  // sees the same register reads.
  auto done = [&] { return done_real() && !KRAKEN_DMAR_AWAIT_TEST; };
  const uint64_t limit = kAwaitSeconds * gTicksPerSecond;
  const uint64_t start = rdtsc();
  for (uint64_t i = 0;; ++i) {
    if (done()) return;
    if (limit != 0 ? rdtsc() - start > limit : i >= (1ull << 32)) break;
    cpu_relax();
  }
  if (done()) return;
#if KRAKEN_DMAR_AWAIT_TEST
  DisplayString("dmar await test: gave up after 0x");  // DisplayUint64 prints hex
  DisplayUint64(gTicksPerSecond ? (rdtsc() - start) * 1000 / gTicksPerSecond : 0);
  DisplayString(" ms of TSC time\n");
#endif
  DisplayString("dmar: the unit never completed: ");
  DisplayString(what);
  DisplayString("\n");
  halt_forever();
}

// Sets or clears one persistent command bit, or issues SRTP, and waits for
// the status bit (11.4.4.1, its five steps).
void Command(const Unit& u, uint32_t bit, bool on, const char* what) {
  Step(u, what);
  uint32_t status = Read32(u, kGstsReg) & kGstsPersistent;
  Write32(u, kGcmdReg, on ? status | bit : status & ~bit);
  Await([&] { return ((Read32(u, kGstsReg) & bit) != 0) == on; }, what);
}

// Writes n descriptors and an invalidation wait (status write and fence)
// behind them into u's queue, moves the tail and waits for the wait's
// status write (6.5.2.8): the unit then has completed the n before it,
// draining included (6.5.2.3, DR and DW; 6.5.4). The callers hold the
// IOMMU's lock (gDmarLock, devmem_x64.cc) or run alone at boot, and each
// call waits until the queue is empty again, so n + 1 < kIqEntries is all
// the room needed. A queue error stops the stub (6.5.2.10).
void Submit(const Unit& u, const uint64_t (*d)[2], uint64_t n, const char* what) {
  Step(u, what);
  InvalidationQueue& q = *u.iq;
  uint32_t seq = ++q.seq;
  for (uint64_t i = 0; i <= n; ++i) {
    uint64_t* e = q.ring + 2 * q.tail;
    e[0] = i < n ? d[i][0] : kQiWait | kQiWaitStatus | kQiWaitFence | uint64_t{seq} << 32;
    e[1] = i < n ? d[i][1] : reinterpret_cast<uint64_t>(q.status);
    q.tail = (q.tail + 1) % kIqEntries;
  }
  // The descriptors are in write-back memory, which the unit's queue reads
  // snoop (11.4.3, C); x86 keeps these stores before the tail's.
  __asm__ volatile("" ::: "memory");
  Write64(u, kIqtReg, q.tail << 4);  // 11.4.9.2: QT in bits 18:4
  Await([&] {
    uint32_t fsts = Read32(u, kFstsReg);
    if (fsts & (kFstsIqe | kFstsIte)) {
      DisplayString("dmar: invalidation queue error: FSTS ");
      DisplayHex(fsts, 8);
      DisplayString(", IQERCD ");
      DisplayHex(Read64(u, kIqercdReg), 16);
      DisplayString(", during ");
      DisplayString(what);
      DisplayString("\n");
      halt_forever();
    }
    return *q.status == seq;
  }, what);
}

// Turns queued invalidation on for u (6.5.2): no register-based
// invalidation is pending (each was waited for), the tail is 0, the queue's
// address with QS = 0 (one page) and DW = 0 (128-bit descriptors), then
// QIE. From then on every invalidation goes through the queue: with it on,
// the registers must not be used (6.5.2).
void EnableQueue(Unit& u) {
  if (gQueuesUsed == kMaxUnits) PANIC("dmar: more remapping units than kMaxUnits");
  InvalidationQueue& q = gQueues[gQueuesUsed++];
  q.ring = reinterpret_cast<uint64_t*>(AllocatePages(1));
  q.status = reinterpret_cast<volatile uint32_t*>(AllocatePages(1));
  Write64(u, kIqtReg, 0);
  Write64(u, kIqaReg, reinterpret_cast<uint64_t>(q.ring));
  Command(u, kQueuedInvalidation, true, "queued invalidation on");
  u.iq = &q;
}

// Global invalidation of the context cache, then of the IOTLB, each waited
// for (6.5.1.1, 6.5.1.2, or the queue's 6.5.2.1, 6.5.2.3; the order 6.6 asks
// for after SRTP).
void InvalidateAll(const Unit& u) {
  if (u.iq != nullptr) {
    const uint64_t d[2][2] = {{kQiContext | kQiGlobal, 0},
                              {kQiIotlb | kQiGlobal | kQiDrainReads | kQiDrainWrites, 0}};
    Submit(u, d, 2, "global context-cache and IOTLB invalidation");
    return;
  }
  Step(u, "global context-cache invalidation");
  Write64(u, kCcmdReg, kCcmdGlobal);
  Await([&] { return (Read64(u, kCcmdReg) >> 63) == 0; }, "context-cache invalidation");
  uint64_t iotlb = 16 * EcapIro(u.ecap) + 8;  // 11.4.6.2
  Step(u, "global IOTLB invalidation");
  Write64(u, iotlb, kIotlbGlobal);
  Await([&] { return (Read64(u, iotlb) >> 63) == 0; }, "IOTLB invalidation");
}

// Writes a page the unit reads back to memory, if its page walks do not
// snoop the caches (ECAP.C = 0, 11.4.3): the zeroes AllocatePages wrote and
// any entry since may still be only in this CPU's caches.
void Publish(const Unit& u, uint64_t page) {
  if ((u.ecap & kEcapCoherent) != 0) return;
  for (uint64_t a = page; a < page + 4096; a += 64) {
    __asm__ volatile("clflush (%0)" : : "r"(a) : "memory");
  }
  __asm__ volatile("mfence" ::: "memory");
}

// Writes the cache line of one entry the unit reads to memory, if its page
// walks do not snoop the caches (as Publish does for a page); Fence orders
// such flushes before what follows.
void FlushEntry(const Unit& u, const volatile uint64_t* e) {
  if ((u.ecap & kEcapCoherent) != 0) return;
  __asm__ volatile("clflush (%0)" : : "r"(e) : "memory");
}
void Fence(const Unit& u) {
  if ((u.ecap & kEcapCoherent) != 0) return;
  __asm__ volatile("mfence" ::: "memory");
}

// Flushes the unit's write buffers, if it has any to flush (CAP.RWBF, 6.8):
// after a change to the tables, before anything relies on it.
void FlushWriteBuffers(const Unit& u) {
  if ((u.cap & kCapRwbf) == 0) return;
  Step(u, "write buffer flush");
  uint32_t status = Read32(u, kGstsReg) & kGstsPersistent;
  Write32(u, kGcmdReg, status | kWriteBufferFlush);
  Await([&] { return (Read32(u, kGstsReg) & kWriteBufferFlush) == 0; }, "write buffer flush");
}

// The address mask of the smallest size-aligned block of pages that holds
// the pages of [lo, hi) (hi > lo): the low bits in which the first and the
// last page number differ.
uint64_t AddressMask(uint64_t lo, uint64_t hi) {
  uint64_t first = lo >> 12, last = (hi - 1) >> 12, am = 0;
  while ((first >> am) != (last >> am)) ++am;
  return am;
}

// Invalidates the IOTLB entries of domain did for [lo, hi) (whole pages),
// draining the requests already translated where the unit can (6.5.1.2,
// 6.5.5), and waits until it is done. Page-selective within the domain
// (IIRG 11b) over the smallest size-aligned block holding the range, if the
// unit can (CAP.PSI) and that block's mask is at most CAP.MAMV; otherwise
// domain-selective (IIRG 10b). IH is 0: the unit drops its cached
// paging-structure entries for the block too, although only leaf entries
// change here. The unit may invalidate more than asked (IAIG). A unit that
// reports it did not invalidate stops the stub: a device might still reach
// memory that was unmapped. Through the queue (6.5.2.3) the same request is
// made, but the unit reports no granularity: the report counts what was
// asked for.
void InvalidateIotlb(const Unit& u, uint64_t did, uint64_t lo, uint64_t hi) {
  uint64_t am = AddressMask(lo, hi);
  bool page = (u.cap & kCapPsi) != 0 && am <= CapMamv(u.cap);
  if (u.iq != nullptr) {
    uint64_t lo_word = kQiIotlb | (page ? kQiPage : kQiDomain) | did << 16;
    if (u.cap & kCapDrd) lo_word |= kQiDrainReads;
    if (u.cap & kCapDwd) lo_word |= kQiDrainWrites;
    const uint64_t d[1][2] = {{lo_word, page ? ((lo >> (12 + am)) << (12 + am)) | am : 0}};
    Submit(u, d, 1, "IOTLB invalidation");
    ++(page ? gReport.iotlb_page_selective : gReport.iotlb_coarser);
    return;
  }
  uint64_t iva = 16 * EcapIro(u.ecap);  // 11.4.6.2
  uint64_t iotlb = iva + 8;
  uint64_t cmd = kIotlbIvt | kIotlbDomain | did << 32;
  if (page) {
    cmd = kIotlbIvt | kIotlbPage | did << 32;
    // Written only here, under the caller's lock and with no invalidation
    // pending (the last one was waited for), as 11.4.6.3 asks.
    Write64(u, iva, ((lo >> (12 + am)) << (12 + am)) | am);
  }
  if (u.cap & kCapDrd) cmd |= kIotlbDrainReads;
  if (u.cap & kCapDwd) cmd |= kIotlbDrainWrites;
  Write64(u, iotlb, cmd);
  Await([&] { return (Read64(u, iotlb) & kIotlbIvt) == 0; }, "IOTLB invalidation");
  uint64_t iaig = IotlbIaig(Read64(u, iotlb));
  if (iaig == 0) {
    DisplayString("dmar: the unit did not invalidate the IOTLB of domain ");
    DisplayUint64(did);
    DisplayString("\n");
    halt_forever();
  }
  if (iaig == 3) {
    ++gReport.iotlb_page_selective;
  } else {
    ++gReport.iotlb_coarser;
  }
}

// The leaf entry (level 1) of iova in domain d. With build set, makes the
// missing tables on the way (fresh zeroed pages, published, linked read and
// write); without, every table on the way must exist.
volatile uint64_t* LeafEntry(const DmarDomain& d, uint64_t iova, bool build) {
  const Unit& u = *d.unit;
  uint64_t* table = d.sl;
  for (uint64_t level = d.levels; level > 1; --level) {
    volatile uint64_t* e = &table[(iova >> (12 + 9 * (level - 1))) & 511];
    if ((*e & (kSlRead | kSlWrite)) == 0) {
      if (!build) PANIC("dmar: no second-stage table on the way to a leaf");
      uint64_t page = AllocatePages(1);
      Publish(u, page);
      *e = page | kSlRead | kSlWrite;
      FlushEntry(u, e);
    }
    table = reinterpret_cast<uint64_t*>(*e & kSlAddress);
  }
  return &table[(iova >> 12) & 511];
}

// The function's configuration space through ECAM: one byte.
uint8_t Config8(uint16_t segment, uint8_t bus, uint8_t dev, uint8_t fn, uint32_t offset) {
  uint64_t page = EcamFunction(segment, bus, dev, fn);
  return page == 0 ? 0xFF : *reinterpret_cast<volatile uint8_t*>(page + offset);
}

// The function the path of Device Scope entry s (8.3.1) of a structure
// for `segment` ends at: false if s is not a PCI endpoint or
// sub-hierarchy entry, or has no path. The path starts on its start bus
// and goes through bridges, each (device, function) pair but the last one
// naming a bridge whose secondary bus the next pair is on.
bool ScopeTarget(uint16_t segment, const DeviceScope* s, PciFunctionId* out) {
  if (s->type != kDRHDDeviceScopeTypePCIEndpoint &&
      s->type != kDRHDDeviceScopeTypePCISubHierarchy) {
    return false;
  }
  const uint8_t* path = reinterpret_cast<const uint8_t*>(s + 1);
  uint64_t pairs = (s->length - sizeof(DeviceScope)) / 2;
  if (pairs == 0) return false;
  uint8_t bus = s->start_bus_number;
  for (uint64_t k = 0; k + 1 < pairs; ++k) {
    bus = Config8(segment, bus, path[2 * k], path[2 * k + 1], kPCIBridgeSecondaryBus);
  }
  *out = {segment, bus, path[2 * pairs - 2], path[2 * pairs - 1]};
  return true;
}

// Whether s names f: an endpoint that is f, or a bridge (a sub-hierarchy)
// that is f or whose bus range holds f's bus.
bool ScopeNames(uint16_t segment, const DeviceScope* s, const PciFunctionId& f) {
  PciFunctionId t;
  if (segment != f.segment || !ScopeTarget(segment, s, &t)) return false;
  if (t.bus == f.bus && t.dev == f.dev && t.fn == f.fn) return true;
  if (s->type != kDRHDDeviceScopeTypePCISubHierarchy) return false;
  uint8_t secondary = Config8(segment, t.bus, t.dev, t.fn, kPCIBridgeSecondaryBus);
  uint8_t subordinate = Config8(segment, t.bus, t.dev, t.fn, kPCIBridgeSubordinateBus);
  return secondary <= f.bus && f.bus <= subordinate;
}

// Whether some Device Scope entry of the structure at r, whose entries
// start at byte `first`, names f.
bool AnyScopeNames(const DMARRecordHeader* r, uint64_t first, uint16_t segment,
                   const PciFunctionId& f) {
  const uint8_t* p = reinterpret_cast<const uint8_t*>(r);
  for (uint64_t at = first; at + sizeof(DeviceScope) <= r->length;) {
    const auto* s = reinterpret_cast<const DeviceScope*>(p + at);
    if (s->length < sizeof(DeviceScope)) break;
    if (ScopeNames(segment, s, f)) return true;
    at += s->length;
  }
  return false;
}

// The unit that covers f: the one whose Device Scope names it, else the
// INCLUDE_PCI_ALL unit of its segment (8.3), or null.
const DMARRecordDRHD* CoveringUnit(const PciFunctionId& f) {
  const auto* table = reinterpret_cast<const uint8_t*>(gDmar);
  const DMARRecordDRHD* fallback = nullptr;
  for (uint64_t at = sizeof(DMAR); at + sizeof(DMARRecordHeader) <= gDmar->header.length;) {
    const auto* r = reinterpret_cast<const DMARRecordHeader*>(table + at);
    if (r->length < sizeof(DMARRecordHeader) || at + r->length > gDmar->header.length) break;
    at += r->length;
    if (r->type != kDMARTagDRHD) continue;
    const auto* d = reinterpret_cast<const DMARRecordDRHD*>(r);
    if (AnyScopeNames(r, sizeof(DMARRecordDRHD), d->segment, f)) return d;
    if ((d->flags & kDRHDFlagINCLUDE_PCI_ALL) && d->segment == f.segment) fallback = d;
  }
  return fallback;
}

// Why interrupt remapping cannot be turned on in u for f, or null if it
// can (dmar_x64.h).
const char* IrqRemapRefusal(const Unit& u, const PciFunctionId* f) {
  if ((gDmar->flags & kDMARFlagINTR_REMAP) == 0) return "the DMAR table's INTR_REMAP flag is clear";
  if ((u.ecap & kEcapIr) == 0) return "the unit has no interrupt remapping, ECAP.IR 0";
  if (u.iq == nullptr) {
    return KRAKEN_DMAR_FORCE_REGISTER_INVAL
               ? "queued invalidation not used, DMAR_FORCE_REGISTER_INVAL=1, a test build"
               : "the unit has no queued invalidation, ECAP.QI 0";
  }
  // IA32_APIC_BASE (MSR 1Bh) bit 10, EXTD: x2APIC mode (SDM Vol. 3A
  // 12.12.1). Its 32-bit destinations need IRTA.EIME 1, which this code
  // does not set.
  if (rdmsr(0x1B) & (1u << 10)) return "x2APIC is on at hand-over";
  if (f != nullptr && BehindConventionalBridge(*f)) {
    return "the function is behind a conventional or PCI Express-to-PCI bridge";
  }
  return nullptr;
}

// Turns interrupt remapping on in u, with an empty table (6.7, 5.1.4): any
// firmware remapping off first; IRTA (table, S, EIME 0), SIRTP and its
// status; a global interrupt entry cache invalidation (6.7: needed when
// ECAP.ESIRTPS is 0, done always); compatibility format blocked (CFI 0);
// then IRE, which the unit acknowledges in IRES once earlier interrupt
// requests are drained (6.5.5).
void EnableInterruptRemapping(Unit& u) {
  if (Read32(u, kGstsReg) & kInterruptRemapping) {
    Command(u, kInterruptRemapping, false, "the firmware's interrupt remapping off");
  }
  u.irt = reinterpret_cast<uint64_t*>(AllocatePages(1));
  Publish(u, reinterpret_cast<uint64_t>(u.irt));
  Write64(u, kIrtaReg, reinterpret_cast<uint64_t>(u.irt) | kIrtaSize);
  Command(u, kSetIrtp, true, "set interrupt remap table pointer");
  const uint64_t d[1][2] = {{kQiIec, 0}};
  Submit(u, d, 1, "global interrupt entry cache invalidation");
  Command(u, kCompatibilityFormat, false, "compatibility-format interrupts blocked");
  Command(u, kInterruptRemapping, true, "interrupt remapping on");
  DisplayString("irq remap: on: table at ");
  DisplayUint64(reinterpret_cast<uint64_t>(u.irt));
  DisplayString(", 256 entries, none present; compatibility format blocked (CFIS 0); "
                "xAPIC destinations (EIME 0)\n");
}

// Reads u's capabilities and says what they are, and picks the address
// width of its domains (u.aw; 0 if it has neither 3- nor 4-level tables).
void DescribeUnit(Unit& u) {
  u.cap = Read64(u, kCapReg);
  u.ecap = Read64(u, kEcapReg);
  DisplayString("dmar: setting up the unit at ");
  DisplayUint64(u.base);
  DisplayString(": cap ");
  DisplayUint64(u.cap);
  DisplayString(" ecap ");
  DisplayUint64(u.ecap);
  DisplayString((u.cap & kCapCachingMode) ? " (caching mode)\n" : "\n");
  DisplayString((u.ecap & kEcapSnoopControl)
                    ? "dmar: snoop control (ECAP.SC 1): device-memory leaf entries set SNP, "
                      "so the function's accesses to them snoop (R6.14 case i)\n"
                    : "dmar: no snoop control (ECAP.SC 0): SNP stays 0 (reserved); the "
                      "function's Enable No Snoop is cleared instead (R6.14 case ii)\n");
  if (u.cap & kCapPsi) {
    DisplayString("dmar: IOTLB invalidation after a change: page-selective (CAP.PSI 1) "
                  "over blocks of up to 2^MAMV pages, MAMV ");
    DisplayUint64(CapMamv(u.cap));
    DisplayString(" (hex); domain-selective for larger blocks\n");
  } else {
    DisplayString("dmar: IOTLB invalidation after a change: domain-selective (CAP.PSI 0)\n");
  }
  // The address width of its domains (the context entry's AW, 9.3), one
  // the unit supports (SAGAW): 39 bits, 3-level tables, else 48 bits,
  // 4-level.
  u.aw = (CapSagaw(u.cap) & 2) ? 1 : (CapSagaw(u.cap) & 4) ? 2 : 0;
}

bool DisplayOnlyUnit(const DMARRecordDRHD* d);
const DMARRecordRMRR* ReservedRegionOf(uint64_t a);
uint64_t PollUnitFaults(const Unit& u, uint64_t n0, uint32_t* fsts);
void DisplayFunction(const PciFunctionId& f);

// Whether translation, on at hand-over in unit d (u), stays on: d serves
// display functions only (DisplayOnlyUnit) and the firmware's root table
// is in legacy mode (RTADDR TTM 00b, 11.4.5), the mode ours is in, which
// must not change while translation is on when ECAP.ESRTPS is 0 (6.6).
// Linux leaves translation on in such units (drivers/iommu/intel/iommu.c:
// quirk_igfx_skip_te_disable, for Intel graphics whose device id's high
// byte is 45h, 46h, 4Ch, 4Eh, 8Ah, 98h, 9Ah, A7h or 7Dh, and
// iommu_disable_translation, which then skips units dedicated to graphics
// with CAP.DRD or DWD): some graphics never finish the drain that turning
// translation off waits for. Here it is done for every display-only unit,
// whatever the id, as the id list grows with each generation.
bool KeepTranslation(const Unit& u, const DMARRecordDRHD* d) {
  if (!DisplayOnlyUnit(d)) return false;
  uint64_t ttm = (Read64(u, kRtaddrReg) >> 10) & 3;
  if (ttm == 0) return true;
  DisplayString("dmar: ");
  DisplayUint64(u.base);
  DisplayString(": translation on at hand-over in a unit serving display functions only, but "
                "the firmware's root table is not in legacy mode (TTM ");
  DisplayUint64(ttm);
  DisplayString("): turned off\n");
  return false;
}

// Takes u (unit d) over from the firmware: translation off (unless
// KeepTranslation) and the firmware's queued invalidation off, then the
// unit's version printed and its own queue on where it has one. Returns
// the global status the firmware left.
uint32_t QuiesceUnit(Unit& u, const DMARRecordDRHD* d) {
  // Translation off before the root table changes (6.6: else the new
  // tables must translate as the old ones), and queued invalidation off,
  // with its queue drained, so that the registers can invalidate (6.5.1,
  // 6.5.2). The firmware may have left either on.
  uint32_t status = Read32(u, kGstsReg);
  u.fw_status = status;
  if (gTrace) {
    DisplayString("dmar: ");
    DisplayUint64(u.base);
    DisplayString(": global status at hand-over ");
    DisplayUint64(status);
    DisplayString("\n");
  }
  if ((status & kTranslation) && KeepTranslation(u, d)) {
    u.te_kept = true;
    DisplayString("dmar: ");
    DisplayUint64(u.base);
    DisplayString(": translation on at hand-over in a unit serving display functions only: "
                  "left on (as Linux does), the root table switched under it\n");
  } else if (status & kTranslation) {
    Command(u, kTranslation, false, "translation off");
  }
  if (status & kQueuedInvalidation) {
    Step(u, "the firmware's invalidation queue drain");
    Await([&] { return Read64(u, kIqhReg) == Read64(u, kIqtReg); }, "invalidation queue drain");
    Command(u, kQueuedInvalidation, false, "queued invalidation off");
  }
  // VER_REG (11.4.1): major in bits 7:4, minor in 3:0. Register-based
  // invalidation works only up to major version 5 (6.5); the queue, where
  // the unit has one, is used either way.
  uint32_t version = Read32(u, kVerReg);
  u.version = version;
  DisplayString("dmar: version ");
  DisplayUint64((version >> 4) & 0xF);
  DisplayString(".");
  DisplayUint64(version & 0xF);
  // DMAR_FORCE_REGISTER_INVAL=1 (a test build): the queue is left off,
  // so that the registers invalidate (6.5.1) under QEMU too.
  if ((u.ecap & kEcapQi) && KRAKEN_DMAR_FORCE_REGISTER_INVAL) {
    DisplayString(", invalidation: register-based (ECAP.QI 1, queue not used: "
                  "DMAR_FORCE_REGISTER_INVAL=1, a test build)\n");
  } else if (u.ecap & kEcapQi) {
    DisplayString(", invalidation: queued (ECAP.QI 1)\n");
    EnableQueue(u);  // after the line: its step (Step) is a line of its own
  } else {
    DisplayString(", invalidation: register-based (ECAP.QI 0)\n");
  }
  return status;
}

// Turns interrupt remapping on in u, or says why not (f: the function
// handed out under u, if any).
void RemapInterrupts(Unit& u, const PciFunctionId* f, uint32_t firmware_status) {
  const char* off = IrqRemapRefusal(u, f);
  u.irq_off = off;
  if (off != nullptr) {
    DisplayString("irq remap: OFF (");
    DisplayString(off);
    DisplayString("): interrupts NOT confined\n");
  } else {
    EnableInterruptRemapping(u);
  }
  if (firmware_status & kInterruptRemapping) {
    DisplayString("dmar: interrupt remapping was on at hand-over (the firmware's)\n");
  }
}

// The pages second-stage table `table` (at `level`, mapping from va)
// maps outside every reserved memory region, superpages (PS, bit 7)
// counted page by page.
uint64_t PagesOutsideReserved(uint64_t table, uint64_t level, uint64_t va) {
  const auto* t = reinterpret_cast<const uint64_t*>(table);
  uint64_t n = 0;
  for (uint64_t i = 0; i < 512; ++i) {
    uint64_t e = t[i];
    if ((e & (kSlRead | kSlWrite)) == 0) continue;
    uint64_t a = va | i << (12 + 9 * (level - 1));
    if (level > 1 && (e & (1ull << 7)) == 0) {
      n += PagesOutsideReserved(e & kSlAddress, level - 1, a);
      continue;
    }
    for (uint64_t k = 0; k < (1ull << (9 * (level - 1))); ++k) {
      if (ReservedRegionOf(a + 4096 * k) == nullptr) ++n;
    }
  }
  return n;
}

// With translation kept on (KeepTranslation): for each function unit d's
// Device Scope names, what the firmware's root table (legacy mode, 9.1,
// 9.3) gives it: no context entry, pass-through, or how many pages its
// tables map outside every reserved region. Switching to the stub's
// tables, which map only reserved memory, cuts those, while requests may
// be in flight: 6.6 asks that the new tables translate as the old ones
// until the invalidations are done, and this says by how much they do not.
void DescribeFirmwareTables(const Unit& u, const DMARRecordDRHD* d) {
  const auto* root = reinterpret_cast<const uint64_t*>(Read64(u, kRtaddrReg) & ~0xFFFull);
  const uint8_t* p = reinterpret_cast<const uint8_t*>(d);
  for (uint64_t at = sizeof(DMARRecordDRHD); at + sizeof(DeviceScope) <= d->header.length;) {
    const auto* sc = reinterpret_cast<const DeviceScope*>(p + at);
    if (sc->length < sizeof(DeviceScope)) break;
    at += sc->length;
    PciFunctionId f;
    if (!ScopeTarget(d->segment, sc, &f)) continue;
    DisplayString("dmar: ");
    DisplayUint64(u.base);
    DisplayString(": the firmware's tables for ");
    DisplayFunction(f);
    uint64_t re = root[2 * f.bus];
    const auto* context = reinterpret_cast<const uint64_t*>(re & ~0xFFFull);
    uint64_t devfn = uint64_t{f.dev} << 3 | f.fn;
    if ((re & 1) == 0 || (context[2 * devfn] & 1) == 0) {
      DisplayString(": no context entry\n");
    } else if (((context[2 * devfn] >> 2) & 3) == 2) {
      DisplayString(": pass-through (every address), cut by the switch\n");
    } else {
      uint64_t levels = (context[2 * devfn + 1] & 7) + 2;
      DisplayString(": ");
      DisplayUint64(PagesOutsideReserved(context[2 * devfn] & kSlAddress, levels, 0));
      DisplayString(" pages mapped outside reserved memory (hex), cut by the switch\n");
    }
  }
}

// Installs u's root table (11.4.5, TTM = 00b: legacy mode), SRTP (6.6),
// then the global invalidations 6.6 asks for when ESRTPS = 0 (done
// whatever ESRTPS says: they are cheap). They also cover what caching mode
// asks for (6.1: invalidate after making a context entry present), and
// they flush the write buffers that RWBF = 1 hardware has (6.8). Then
// translation on (11.4.4.1, TE). With translation kept on (u.te_kept,
// unit d), what the switch cuts is said first (DescribeFirmwareTables) and
// the unit's faults are read once after it, with no TE command.
void InstallRootTable(Unit& u, const DMARRecordDRHD* d) {
  if (u.te_kept) DescribeFirmwareTables(u, d);
  Write64(u, kRtaddrReg, reinterpret_cast<uint64_t>(u.root));
  Command(u, kSetRootTable, true, "set root table pointer");
  InvalidateAll(u);
  if (!u.te_kept) {
    Command(u, kTranslation, true, "translation on");
    return;
  }
  uint32_t fsts = 0;
  uint64_t n = PollUnitFaults(u, 0, &fsts);
  gReport.faults += n;
  DisplayString("dmar: ");
  DisplayUint64(u.base);
  DisplayString(": faults right after the switch: ");
  DisplayUint64(n);
  DisplayString("\n");
}

void DisplayFunction(const PciFunctionId& f) {
  DisplayUint64(f.bus);
  DisplayString(":");
  DisplayUint64(f.dev);
  DisplayString(".");
  DisplayUint64(f.fn);
}

// The context table of `bus` under u's root table (a root entry, 9.1, is
// 16 bytes, one per bus), a fresh zeroed page if the bus has none yet.
uint64_t* ContextTable(Unit& u, uint8_t bus) {
  if (u.root[2 * bus] & 1) return reinterpret_cast<uint64_t*>(u.root[2 * bus] & ~0xFFFull);
  auto* context = reinterpret_cast<uint64_t*>(AllocatePages(1));
  Publish(u, reinterpret_cast<uint64_t>(context));
  u.root[2 * bus] = reinterpret_cast<uint64_t>(context) | 1;
  Publish(u, reinterpret_cast<uint64_t>(u.root));
  return context;
}

// Gives f a context entry (9.3, 16 bytes, one per device and function) in
// u: present, faults recorded (FPD = 0), translation type 00b (untranslated
// requests go through the second-stage table, others are blocked), address
// width u.aw, domain did, and a fresh second-stage table that maps nothing,
// which it returns. Invalidates nothing.
uint64_t AddContextEntry(Unit& u, const PciFunctionId& f, uint64_t did) {
  uint64_t* context = ContextTable(u, f.bus);
  uint64_t devfn = uint64_t{f.dev} << 3 | f.fn;
  uint64_t second_stage = AllocatePages(1);
  Publish(u, second_stage);
  context[2 * devfn + 1] = u.aw | did << 8;
  context[2 * devfn] = second_stage | 1;
  Publish(u, reinterpret_cast<uint64_t>(context));
  return second_stage;
}

// The domain of f's context entry in u, made (in domain u.next_did) if it
// has none yet.
DmarDomain ReservedDomain(Unit& u, const PciFunctionId& f) {
  uint64_t* context = ContextTable(u, f.bus);
  uint64_t devfn = uint64_t{f.dev} << 3 | f.fn;
  if ((context[2 * devfn] & 1) == 0) {
    AddContextEntry(u, f, u.next_did);
    u.next_did = u.next_did + 1;
  }
  return {&u, (context[2 * devfn + 1] >> 8) & 0xFFFF, f,
          reinterpret_cast<uint64_t*>(context[2 * devfn] & ~0xFFFull), u.aw + 2};
}

// Whether unit d serves display functions only: not INCLUDE_PCI_ALL, and
// every Device Scope entry (8.3.1) a PCI endpoint whose base class (PCI
// configuration offset 0Bh) is 03h, display controller; at least one. As
// Linux's gfx_dedicated (drivers/iommu/intel/iommu.c).
bool DisplayOnlyUnit(const DMARRecordDRHD* d) {
  if (d->flags & kDRHDFlagINCLUDE_PCI_ALL) return false;
  const uint8_t* p = reinterpret_cast<const uint8_t*>(d);
  uint64_t n = 0;
  for (uint64_t at = sizeof(DMARRecordDRHD); at + sizeof(DeviceScope) <= d->header.length;) {
    const auto* s = reinterpret_cast<const DeviceScope*>(p + at);
    if (s->length < sizeof(DeviceScope)) return false;
    at += s->length;
    PciFunctionId f;
    if (s->type != kDRHDDeviceScopeTypePCIEndpoint || !ScopeTarget(d->segment, s, &f)) return false;
    if (Config8(f.segment, f.bus, f.dev, f.fn, 0x0B) != 0x03) return false;
    ++n;
  }
  return n != 0;
}

// Maps the memory of reserved memory structure m (8.4) one to one, read
// and, if writable, write, for t (in u; the caller invalidates if
// translation is on), and says so; or says why not.
void MapReservedRange(Unit& u, const DMARRecordRMRR* m, const PciFunctionId& t, bool writable) {
  DisplayString("dmar: reserved memory [");
  DisplayUint64(m->base_address);
  DisplayString(", ");
  DisplayUint64(m->limit_address);
  DisplayString("] ");
  DmarDomain d = ReservedDomain(u, t);
  // [base_address, limit_address], both inclusive, whole pages (8.4); the
  // domain's width, or the unit's MGAW if narrower.
  uint64_t width = 12 + 9 * d.levels;
  if (CapMgaw(u.cap) < width) width = CapMgaw(u.cap);
  uint64_t lo = m->base_address & ~0xFFFull, hi = (m->limit_address | 0xFFF) + 1;
  if (lo >= hi || hi > (1ull << width)) {
    DisplayString("NOT identity-mapped for ");
    DisplayFunction(t);
    DisplayString(": not below 2^");
    DisplayUint64(width);
    DisplayString("; its DMA there faults\n");
    return;
  }
  const uint64_t access = kSlRead | (writable ? kSlWrite : 0);
  uint64_t start = rdtsc();
  for (uint64_t a = lo; a < hi; a += 4096) {
    volatile uint64_t* e = LeafEntry(d, a, true);
    *e = a | access;
    FlushEntry(u, e);
  }
  Fence(u);
  uint64_t ticks = rdtsc() - start;
  FlushWriteBuffers(u);
  u.rmrr_maps = u.rmrr_maps + 1;
  DisplayString("identity-mapped for ");
  DisplayFunction(t);
  DisplayString(writable ? " (writable), domain " : " (read-only), domain ");
  DisplayUint64(d.did);
  DisplayString("\n");
  if (gTrace) {
    uint64_t per_us = gTicksPerSecond / 1000000;
    DisplayString("dmar: ");
    DisplayUint64(u.base);
    DisplayString(": ");
    DisplayUint64((hi - lo) >> 12);
    DisplayString(" pages of reserved memory mapped in ");
    DisplayUint64(per_us != 0 ? ticks / per_us : ticks);
    DisplayString(per_us != 0 ? " us (hex)\n" : " ticks (hex)\n");
  }
}

// For each reserved memory structure (8.4): maps its memory, as
// Says what the firmware's memory map calls reserved memory structure m's
// region: the EFI memory type at its first and last page (none: not in the
// map). Then, if a page of it is memory the stub may hand out or occupies
// (MemoryMapMayHandOut), says so and returns true.
bool DescribeReservedRange(const DMARRecordRMRR* m) {
  uint64_t lo = m->base_address & ~0xFFFull, hi = (m->limit_address | 0xFFF) + 1;
  uint32_t first = MemoryMapTypeOf(lo), last = MemoryMapTypeOf(hi - 4096);
  DisplayString("dmar: reserved memory [");
  DisplayUint64(m->base_address);
  DisplayString(", ");
  DisplayUint64(m->limit_address);
  DisplayString("]: EFI memory type at its first page ");
  if (first == 0xFFFFFFFF) DisplayString("none"); else DisplayUint64(first);
  DisplayString(", at its last page ");
  if (last == 0xFFFFFFFF) DisplayString("none"); else DisplayUint64(last);
  DisplayString("\n");
  uint32_t type;
  uint64_t at;
  if (!MemoryMapMayHandOut(lo, hi, &type, &at)) return false;
  DisplayString("dmar: reserved memory: page ");
  DisplayUint64(at);
  DisplayString(" is EFI memory type ");
  DisplayUint64(type);
  DisplayString(", which the stub may hand out or occupies\n");
  return true;
}

// Whether reserved memory structure m's identity map in unit d is
// writable, saying why if it is or why it is not though it would be:
// with DMAR_RMRR_WRITABLE=1 (or `force`) always; else only if d serves
// display functions only (DisplayOnlyUnit: the display writes its stolen
// memory, which the firmware's GOP framebuffer lies in, through the unit)
// and no page of m is memory the stub may hand out or occupies
// (DescribeReservedRange), which would then be open to the display's
// writes. With DMAR_RMRR_PROBE=1 the display rule is off: the probe needs
// the read-only map. Every map but a forced one is described first
// (DescribeReservedRange); for a read-only one that is information only.
bool ReservedWritable(const DMARRecordDRHD* d, const DMARRecordRMRR* m, bool force) {
  if (force || KRAKEN_DMAR_RMRR_WRITABLE) {
    DisplayString(force ? "dmar: reserved memory writable: the probe\n"
                        : "dmar: reserved memory writable: DMAR_RMRR_WRITABLE=1\n");
    return true;
  }
  bool may_hand_out = DescribeReservedRange(m);
  if (KRAKEN_DMAR_RMRR_PROBE || !DisplayOnlyUnit(d)) return false;
  if (may_hand_out) {
    DisplayString("dmar: reserved memory NOT writable though its unit serves display functions "
                  "only: mapped read-only\n");
    return false;
  }
  DisplayString("dmar: reserved memory writable: its unit serves display functions only, and "
                "no page of it is memory the stub may hand out\n");
  return true;
}

// MapReservedRange, for each function its Device Scope names as an
// endpoint that unit d (u) covers, writable as ReservedWritable says
// (`force`: always). A function under a bridge it names gets nothing, and
// that is said.
void MapReservedMemory(Unit& u, const DMARRecordDRHD* d, bool force = false) {
  const auto* table = reinterpret_cast<const uint8_t*>(gDmar);
  for (uint64_t at = sizeof(DMAR); at + sizeof(DMARRecordHeader) <= gDmar->header.length;) {
    const auto* r = reinterpret_cast<const DMARRecordHeader*>(table + at);
    if (r->length < sizeof(DMARRecordHeader) || at + r->length > gDmar->header.length) break;
    at += r->length;
    if (r->type != kDMARTagRMRR) continue;
    const auto* m = reinterpret_cast<const DMARRecordRMRR*>(r);
    const uint8_t* p = reinterpret_cast<const uint8_t*>(r);
    for (uint64_t k = sizeof(DMARRecordRMRR); k + sizeof(DeviceScope) <= r->length;) {
      const auto* sc = reinterpret_cast<const DeviceScope*>(p + k);
      if (sc->length < sizeof(DeviceScope)) break;
      k += sc->length;
      PciFunctionId t;
      if (!ScopeTarget(m->segment, sc, &t) || CoveringUnit(t) != d) continue;
      if (sc->type == kDRHDDeviceScopeTypePCIEndpoint) {
        MapReservedRange(u, m, t, ReservedWritable(d, m, force));
      } else {
        DisplayString("dmar: reserved memory names the bridge ");
        DisplayFunction(t);
        DisplayString(": functions under it NOT identity-mapped; their DMA there faults\n");
      }
    }
  }
}

// Turns u's protected memory regions off (11.4.8.1, PMEN.EPM 0), so that
// the tables alone decide; after translation is on (3.17: no window in
// which DMA is unchecked).
void DisableProtectedMemory(const Unit& u) {
  if ((u.cap & (kCapPlmr | kCapPhmr)) == 0) {
    DisplayString("dmar: no protected memory regions (CAP.PLMR 0, CAP.PHMR 0)\n");
    return;
  }
  if ((Read32(u, kPmenReg) & kPmenPrs) == 0) {
    DisplayString("dmar: protected memory regions were off (PMEN.PRS 0)\n");
    return;
  }
  Step(u, "protected memory off");
  Write32(u, kPmenReg, Read32(u, kPmenReg) & ~kPmenEpm);
  Await([&] { return (Read32(u, kPmenReg) & kPmenPrs) == 0; }, "protected memory off");
  DisplayString("dmar: protected memory regions turned off (PMEN.EPM 0)\n");
}

// Gives f a context entry in unit u (a domain whose second-stage table
// maps nothing), installs the root table, invalidates and turns
// translation on. With DMAR_ALL_UNITS=1 the functions under u (d) that
// reserved memory names get identity maps of it too, and u's protected
// memory regions are turned off. Says why and returns false if it cannot.
bool EnableUnit(Unit& u, const PciFunctionId& f, const DMARRecordDRHD* d) {
  DescribeUnit(u);
  if (u.aw == 0) {
    DisplayString("dmar: function refused: its unit supports neither 3- nor 4-level tables\n");
    return false;
  }
  RemapInterrupts(u, &f, QuiesceUnit(u, d));

  // A fresh zeroed root table and f's context entry, domain kDomain
  // (AddContextEntry). Every other bus and function has no entry, so its
  // requests fault and are blocked; the boot disk's virtio function is one
  // of them (idle since ExitBootServices, and its bus mastering is off
  // anyway).
  u.root = reinterpret_cast<uint64_t*>(AllocatePages(1));
  Publish(u, reinterpret_cast<uint64_t>(u.root));
  u.first_sl = AddContextEntry(u, f, kDomain);
  if (KRAKEN_DMAR_ALL_UNITS) MapReservedMemory(u, d);
  InstallRootTable(u, d);
  DisplayString("dmar: translation on; context entry for ");
  DisplayFunction(f);
  DisplayString(" in domain 1, nothing mapped\n");
  if (KRAKEN_DMAR_ALL_UNITS) DisableProtectedMemory(u);
  return true;
}

void ProbeReservedWrites(Unit& u, const DMARRecordDRHD* d);
void ProbeReset();  // after PollUnitFaults, as ProbeReservedWrites

// With DMAR_ALL_UNITS=1: takes over unit d, which covers no function
// handed out, as EnableUnit does but with no function's context entry:
// interrupt remapping, identity maps for the functions reserved memory
// names, translation on (every other function's DMA blocked), protected
// memory off. Says what it did, or why it left the unit as found.
void BlockUnit(const DMARRecordDRHD* d) {
  if (gOtherUnitCount == kMaxUnits - 1) PANIC("dmar: more remapping units than kMaxUnits");
  Unit& u = gOtherUnits[gOtherUnitCount];
  u.base = d->base_address;
  MapDeviceRegisters(u.base, u.base + (4096ull << (d->size & 0xF)));
  DescribeUnit(u);
  if (u.aw == 0) {
    DisplayString("dmar: unit at ");
    DisplayUint64(u.base);
    DisplayString(" left as found (it supports neither 3- nor 4-level tables): "
                  "DMA and interrupts under it NOT confined\n");
    u = Unit{};
    return;
  }
  gOtherUnitCount = gOtherUnitCount + 1;
  RemapInterrupts(u, nullptr, QuiesceUnit(u, d));
  u.root = reinterpret_cast<uint64_t*>(AllocatePages(1));
  Publish(u, reinterpret_cast<uint64_t>(u.root));
  MapReservedMemory(u, d);
  InstallRootTable(u, d);
  if (KRAKEN_DMAR_RMRR_PROBE && u.rmrr_maps != 0) ProbeReservedWrites(u, d);
  DisplayString("dmar: unit at ");
  DisplayUint64(u.base);
  DisplayString(" blocks every function it does not list\n");
  DisableProtectedMemory(u);
}

// With DMAR_ALL_UNITS=1: BlockUnit for every unit but `set_up` (the one
// covering the function handed out; null if none).
void BlockOtherUnits(const DMARRecordDRHD* set_up) {
  DisplayString("dmar: every unit taken over (DMAR_ALL_UNITS=1); DMAR flags ");
  DisplayUint64(gDmar->flags);
  DisplayString((gDmar->flags & kDMARFlagDMA_CTRL_PLATFORM_OPT_IN_FLAG)
                    ? " (DMA_CTRL_PLATFORM_OPT_IN 1)\n"
                    : " (DMA_CTRL_PLATFORM_OPT_IN 0)\n");
  const auto* table = reinterpret_cast<const uint8_t*>(gDmar);
  for (uint64_t at = sizeof(DMAR); at + sizeof(DMARRecordHeader) <= gDmar->header.length;) {
    const auto* r = reinterpret_cast<const DMARRecordHeader*>(table + at);
    if (r->length < sizeof(DMARRecordHeader) || at + r->length > gDmar->header.length) break;
    at += r->length;
    if (r->type == kDMARTagDRHD && r != reinterpret_cast<const DMARRecordHeader*>(set_up)) {
      BlockUnit(reinterpret_cast<const DMARRecordDRHD*>(r));
    }
  }
}

}  // namespace

const DmarReport& DmarResults() { return gReport; }

bool SetupDMAR(const PciFunctionId* f, const PciFunctionId* keep_off) {
  DmarReport& rep = gReport;
  // InitPlatform calibrates the TSC (CalibrateTicks) before anything sets
  // up the IOMMU; uncalibrated, Await would not wait at all.
  if (gTicksPerSecond == 0) {
    DisplayString("dmar: TSC not calibrated\n");
    halt_forever();
  }
  // Steps said (Step) only here, at boot, not on the lending path.
  struct TraceScope {
    TraceScope() { gTrace = KRAKEN_DMAR_ALL_UNITS != 0; }
    ~TraceScope() { gTrace = false; }
  } trace;
  // GetACPITables requires the DMAR. Its structures follow its header
  // (8.1); each starts with its type and length (8.2).
  const auto* table = reinterpret_cast<const uint8_t*>(gDmar);
  uint64_t end = gDmar->header.length;
  bool reserved = false;  // an RMRR names f
  for (uint64_t at = sizeof(DMAR); at + sizeof(DMARRecordHeader) <= end;) {
    const auto* r = reinterpret_cast<const DMARRecordHeader*>(table + at);
    if (r->length < sizeof(DMARRecordHeader) || at + r->length > end) break;
    at += r->length;
    if (r->type == kDMARTagDRHD) {  // 8.3
      const auto* d = reinterpret_cast<const DMARRecordDRHD*>(r);
      DisplayString("dmar: unit at ");
      DisplayUint64(d->base_address);
      DisplayString(" segment ");
      DisplayUint64(d->segment);
      DisplayString((d->flags & kDRHDFlagINCLUDE_PCI_ALL) ? " (every other function)\n" : "\n");
      if (rep.units < 4) {
        rep.unit_base[rep.units] = d->base_address;
        rep.unit_all[rep.units] = (d->flags & kDRHDFlagINCLUDE_PCI_ALL) != 0;
      }
      ++rep.units;
    } else if (r->type == kDMARTagRMRR) {  // 8.4
      // Memory some device keeps using for DMA after boot (3.16). A
      // function that needs one is not handed out; with DMAR_ALL_UNITS=1
      // the functions it names get identity maps of it (MapReservedMemory).
      const auto* m = reinterpret_cast<const DMARRecordRMRR*>(r);
      DisplayString("dmar: reserved memory [");
      DisplayUint64(m->base_address);
      DisplayString(", ");
      DisplayUint64(m->limit_address);
      DisplayString("] segment ");
      DisplayUint64(m->segment);
      DisplayString("\n");
      ++rep.rmrrs;
      if (f != nullptr && AnyScopeNames(r, sizeof(DMARRecordRMRR), m->segment, *f)) reserved = true;
    }
  }
  if (f == nullptr) {
    if (KRAKEN_DMAR_ALL_UNITS) {
      DisplayString("dmar: no function handed out\n");
      BlockOtherUnits(nullptr);
      PollDmarFaults("translation on");
    } else {
      DisplayString("dmar: no function handed out; every unit left as found\n");
    }
    return true;
  }
  rep.rmrr_names_target = reserved;
  const DMARRecordDRHD* cover = CoveringUnit(*f);
  const DMARRecordDRHD* kept = keep_off != nullptr ? CoveringUnit(*keep_off) : nullptr;
  rep.target_unit = cover != nullptr ? cover->base_address : 0;
  rep.keep_off_unit = kept != nullptr ? kept->base_address : 0;
  if (cover == nullptr) {
    DisplayString("dmar: function refused: no remapping unit covers it\n");
    return false;
  }
  if (reserved) {
    DisplayString("dmar: function refused: a reserved memory region (RMRR) names it\n");
    return false;
  }
  if (cover == kept) {
    DisplayString("dmar: function refused: the unit that covers it also covers the display\n");
    return false;
  }
  // The registers: 2^size pages (8.3), uncached. With DMAR_ALL_UNITS=0 the
  // other units are left as the firmware left them: they cover no function
  // handed out. I: on the board the graphics unit translates the
  // framebuffer's scanout for the firmware, which with DMAR_ALL_UNITS=1 the
  // identity map of its reserved memory keeps doing.
  Unit u;
  u.base = cover->base_address;
  MapDeviceRegisters(u.base, u.base + (4096ull << (cover->size & 0xF)));
  bool enabled = EnableUnit(u, *f, cover);
  rep.cap = u.cap;
  rep.ecap = u.ecap;
  rep.gsts = Read32(u, kGstsReg);
  if (!enabled) return false;
  rep.installed = true;
  rep.irq_remap = u.irt != nullptr;
  gUnit = u;
  gDomains[0] = {&gUnit, kDomain, *f, reinterpret_cast<uint64_t*>(u.first_sl), u.aw + 2};
  if (KRAKEN_DMAR_ALL_UNITS) BlockOtherUnits(cover);
  PollDmarFaults("translation on");
  if (KRAKEN_DMAR_PROBE_RESET) ProbeReset();
  return true;
}

bool AddDmarFunction(const PciFunctionId& g) {
  Unit& u = gUnit;
  const DMARRecordDRHD* cover = CoveringUnit(g);
  if (u.base == 0 || cover == nullptr || cover->base_address != u.base) {
    DisplayString("dmar: no context entry for the second function: not under the unit set up\n");
    return false;
  }
  // Its own domain (2) and an empty second-stage table, as for the first
  // function (AddContextEntry). Then the global invalidations: a new
  // present entry needs none with caching mode clear, and they cover
  // caching mode set (6.1).
  uint64_t second_stage = AddContextEntry(u, g, 2);
  InvalidateAll(u);
  gDomains[1] = {&gUnit, 2, g, reinterpret_cast<uint64_t*>(second_stage), u.aw + 2};
  DisplayString("dmar: context entry for ");
  DisplayFunction(g);
  DisplayString(" in domain 2, nothing mapped\n");
  return true;
}

namespace {

// The reserved memory structure (8.4) whose memory holds the page at a, or
// null.
const DMARRecordRMRR* ReservedRegionOf(uint64_t a) {
  const auto* table = reinterpret_cast<const uint8_t*>(gDmar);
  for (uint64_t at = sizeof(DMAR); at + sizeof(DMARRecordHeader) <= gDmar->header.length;) {
    const auto* r = reinterpret_cast<const DMARRecordHeader*>(table + at);
    if (r->length < sizeof(DMARRecordHeader) || at + r->length > gDmar->header.length) break;
    at += r->length;
    if (r->type != kDMARTagRMRR) continue;
    const auto* m = reinterpret_cast<const DMARRecordRMRR*>(r);
    if ((m->base_address & ~0xFFFull) <= a && a <= m->limit_address) return m;
  }
  return nullptr;
}

// "dmar: fault in RMRR <base>-<limit> of bb:dd.f: write blocked (its map
// read-only)" for the fault record whose high half is hi.
void DisplayRmrrFault(uint64_t hi, uint64_t base, uint64_t limit) {
  DisplayString("dmar: fault in RMRR ");
  DisplayUint64(base);
  DisplayString("-");
  DisplayUint64(limit);
  DisplayString(" of ");
  DisplayUint64((hi >> 8) & 0xFF);
  DisplayString(":");
  DisplayUint64((hi >> 3) & 0x1F);
  DisplayString(".");
  DisplayUint64(hi & 7);
  DisplayString(((hi >> 62) & 1) ? ": read blocked" : ": write blocked");
  DisplayString(" (its map read-only)\n");
}

// Prints and frees u's fault records (PollDmarFaults); returns how many,
// counting from gReport.faults + n0, and ORs u's fault status into *fsts.
uint64_t PollUnitFaults(const Unit& u, uint64_t n0, uint32_t* fsts) {
  // The fault recording registers (11.4.7.6, 16 bytes each, from FRO): a
  // record is valid while its F bit is set; writing 1 there frees it.
  uint64_t n = n0;
  uint32_t status = Read32(u, kFstsReg);
  *fsts = *fsts | status;
  if (status & (kFstsPfo | kFstsPpf)) {
    for (uint64_t i = 0; i < CapNfr(u.cap); ++i) {
      uint64_t r = 16 * CapFro(u.cap) + 16 * i;
      uint64_t hi = Read64(u, r + 8);
      if ((hi & kFrcdFault) == 0) continue;
      uint64_t lo = Read64(u, r);
      if (gReport.faults + n == 0) {
        gReport.first_fault_hi = hi;
        gReport.first_fault_lo = lo;
      }
      if (gReport.faults + n < 8) {
        gReport.records[gReport.faults + n][0] = hi;
        gReport.records[gReport.faults + n][1] = lo;
      }
      if (n < 8) {
        gReport.last[n][0] = hi;
        gReport.last[n][1] = lo;
      }
      ++n;
      DisplayString("dmar: fault: source ");
      DisplayUint64((hi >> 8) & 0xFF);
      DisplayString(":");
      DisplayUint64((hi >> 3) & 0x1F);
      DisplayString(".");
      DisplayUint64(hi & 7);
      DisplayString(" reason ");
      uint64_t reason = (hi >> 32) & 0xFF;
      DisplayUint64(reason);
      if (reason >= kFaultIrFirst && reason <= kFaultIrLast) ++gReport.ir_faults;
      if (reason == kFaultIrCompat) {
        DisplayString(" interrupt in compatibility format");
      } else if (reason >= kFaultIrFirst && reason <= kFaultIrLast) {
        DisplayString(" interrupt index ");
        DisplayUint64(lo >> 48);
      } else {
        DisplayString(((hi >> 62) & 1) ? " read " : " write ");
        DisplayUint64(lo & ~0xFFFull);
      }
      DisplayString("\n");
      // A DMA fault in reserved memory: most likely firmware's own DMA
      // there (e.g. legacy USB emulation) that a read-only identity map
      // (DMAR_RMRR_WRITABLE=0) or a missing one blocks, not an escape.
      const DMARRecordRMRR* m = reason < kFaultIrFirst ? ReservedRegionOf(lo & ~0xFFFull) : nullptr;
      if (m != nullptr) {
        if (gReport.rmrr_faults == 0) {
          gReport.rmrr_fault[0] = hi;
          gReport.rmrr_fault[1] = lo;
          gReport.rmrr_fault[2] = m->base_address;
          gReport.rmrr_fault[3] = m->limit_address;
        }
        gReport.rmrr_faults = gReport.rmrr_faults + 1;
        DisplayRmrrFault(hi, m->base_address, m->limit_address);
      }
      Write64(u, r + 8, kFrcdFault);
    }
    Write32(u, kFstsReg, status & kFstsClear);
  }
  return n - n0;
}

// With DMAR_RMRR_PROBE=1 (a diagnostic), right after translation went on
// in u with read-only identity maps of reserved memory: draws a line,
// waits 10 ms, reads and frees u's fault records (PollUnitFaults, which
// prints a line for each as it reads it), makes the maps writable and
// invalidates globally (the leaf entries only gain W: no root table
// change, 6.6 does not apply), then prints a summary of what it read. If
// the display's writes go through u into reserved memory, the drawn line
// and the fault lines printed while the maps were read-only are lost from
// the screen, and the summary, printed once the maps are writable, shows
// them: a write fault from the display in the reserved region.
void ProbeReservedWrites(Unit& u, const DMARRecordDRHD* d) {
  DisplayString("dmar: probe: this line is drawn with the reserved memory map read-only\n");
  uint64_t start = rdtsc();
  while (rdtsc() - start < gTicksPerSecond / 100) cpu_relax();
  uint64_t rmrr0 = gReport.rmrr_faults;
  uint32_t fsts = 0;
  uint64_t n = PollUnitFaults(u, 0, &fsts);
  gReport.faults += n;
  MapReservedMemory(u, d, true);
  InvalidateAll(u);
  DisplayString("dmar: probe: ");
  DisplayUint64(u.base);
  DisplayString(" while read-only: faults ");
  DisplayUint64(n);
  DisplayString(", in reserved memory ");
  DisplayUint64(gReport.rmrr_faults - rmrr0);
  DisplayString(", FSTS ");
  DisplayUint64(fsts);
  DisplayString((fsts & kFstsPfo) ? " (overflow: more lost)\n" : "\n");
  if (n != 0) {
    DisplayString("dmar: probe: first record hi ");
    DisplayUint64(gReport.last[0][0]);
    DisplayString(" lo ");
    DisplayUint64(gReport.last[0][1]);
    DisplayString("\n");
  }
  if (gReport.rmrr_faults != rmrr0 && rmrr0 == 0) {
    DisplayRmrrFault(gReport.rmrr_fault[0], gReport.rmrr_fault[2], gReport.rmrr_fault[3]);
  }
  DisplayString("dmar: probe: reserved memory maps now writable\n");
}

// With DMAR_PROBE_RESET=1 (a diagnostic): says so, waits 20 s, then
// resets the machine (06h to I/O CF9h, RST_CNT: host reset without power
// cycle), so that a reboot shows the CPU got here even if the screen
// stopped showing what it draws.
void ProbeReset() {
  DisplayString("dmar: probe: host reset (CF9h = 06h) in 20 s\n");
  uint64_t start = rdtsc();
  while (rdtsc() - start < 20 * gTicksPerSecond) cpu_relax();
  outb(0xCF9, 0x06);
  halt_forever();
}

}  // namespace

uint64_t PollDmarFaults(const char* where) {
  const Unit* units[kMaxUnits] = {&gUnit};
  uint64_t count = gUnit.base != 0 ? 1 : 0;
  for (uint64_t i = 0; i < gOtherUnitCount; ++i) units[count++] = &gOtherUnits[i];
  if (count == 0) return 0;
  uint64_t n = 0;
  uint32_t status = 0;
  for (uint64_t i = 0; i < count; ++i) n += PollUnitFaults(*units[i], n, &status);
  gReport.fsts = status;
  gReport.faults += n;
  DisplayString("dmar: faults ");
  DisplayString(where);
  DisplayString(": ");
  DisplayUint64(n);
  DisplayString((status & kFstsPfo) ? " (and more lost: overflow)\n" : "\n");
  return n;
}

void DmarPrintFaultTotals() {
  if (gUnit.base == 0 && gOtherUnitCount == 0) return;
  DisplayString("dmar: faults since boot ");
  DisplayUint64(gReport.faults);
  DisplayString(", interrupt remapping ");
  DisplayUint64(gReport.ir_faults);
  DisplayString("\n");
}

uint64_t DmarCoveringUnitBase(const PciFunctionId& f) {
  const DMARRecordDRHD* d = CoveringUnit(f);
  return d != nullptr ? d->base_address : 0;
}

void DmarSummary() {
  const Unit* units[kMaxUnits] = {&gUnit};
  uint64_t count = gUnit.base != 0 ? 1 : 0;
  for (uint64_t i = 0; i < gOtherUnitCount; ++i) units[count++] = &gOtherUnits[i];
  if (count == 0) DisplayString("dmar: no unit set up\n");
  for (uint64_t i = 0; i < count; ++i) {
    const Unit& u = *units[i];
    DisplayString("dmar: unit at ");
    DisplayUint64(u.base);
    DisplayString(", version ");
    DisplayUint64((u.version >> 4) & 0xF);
    DisplayString(".");
    DisplayUint64(u.version & 0xF);
    DisplayString(", reserved memory identity maps ");
    DisplayUint64(u.rmrr_maps);
    DisplayString(", hand-over status ");
    DisplayUint64(u.fw_status);
    DisplayString("\n");
    if (u.irq_off != nullptr) {
      DisplayString("irq remap: OFF (");
      DisplayString(u.irq_off);
      DisplayString("): interrupts NOT confined\n");
    } else {
      DisplayString("irq remap: on\n");
    }
  }
  if (gReport.rmrr_faults != 0) {
    DisplayString("dmar: DMA faults in reserved memory ");
    DisplayUint64(gReport.rmrr_faults);
    DisplayString(", the first:\n");
    DisplayRmrrFault(gReport.rmrr_fault[0], gReport.rmrr_fault[2], gReport.rmrr_fault[3]);
  }
}

DmarDomain* DmarDomainOf(const PciFunctionId& f) {
  for (DmarDomain& d : gDomains) {
    if (d.unit != nullptr && d.f.segment == f.segment && d.f.bus == f.bus &&
        d.f.dev == f.dev && d.f.fn == f.fn) {
      return &d;
    }
  }
  return nullptr;
}

bool DmarReservedOverlaps(uint64_t lo, uint64_t hi) {
  const auto* table = reinterpret_cast<const uint8_t*>(gDmar);
  uint64_t end = gDmar->header.length;
  for (uint64_t at = sizeof(DMAR); at + sizeof(DMARRecordHeader) <= end;) {
    const auto* r = reinterpret_cast<const DMARRecordHeader*>(table + at);
    if (r->length < sizeof(DMARRecordHeader) || at + r->length > end) break;
    at += r->length;
    if (r->type != kDMARTagRMRR) continue;
    const auto* m = reinterpret_cast<const DMARRecordRMRR*>(r);
    // [base_address, limit_address], both inclusive (8.4).
    if (m->base_address < hi && lo <= m->limit_address) return true;
  }
  return false;
}

bool DmarPrepareRange(DmarDomain* d, uint64_t lo, uint64_t hi) {
  if (d == nullptr || d->unit == nullptr || d->hi != 0) {
    PANIC("DmarPrepareRange: no such domain, or prepared already");
  }
  const Unit& u = *d->unit;
  // The domain's width (3 levels: 39 bits, 4 levels: 48) and the unit's
  // MGAW, which may be narrower (the board's is 39 bits).
  uint64_t width = 12 + 9 * d->levels;
  if (CapMgaw(u.cap) < width) width = CapMgaw(u.cap);
  if (lo % 4096 != 0 || hi % 4096 != 0 || lo >= hi || hi > (1ull << width)) {
    DisplayString("dmar: range refused: not whole pages below 2^");
    DisplayUint64(width);
    DisplayString("\n");
    return false;
  }
  for (uint64_t a = lo; a < hi; a += 4096) LeafEntry(*d, a, true);
  Fence(u);
  FlushWriteBuffers(u);
  d->lo = lo;
  d->hi = hi;
  return true;
}

bool DmarMapIdentity(DmarDomain* d, uint64_t lo, uint64_t hi, bool writable) {
  if (d == nullptr || d->unit == nullptr || lo < d->lo || hi > d->hi || lo >= hi ||
      lo % 4096 != 0 || hi % 4096 != 0) {
    return false;
  }
  const Unit& u = *d->unit;
  ++gReport.table_writes;
  const uint64_t snoop = (u.ecap & kEcapSnoopControl) != 0 ? kSlSnoop : 0;
  const uint64_t access = kSlRead | (writable ? kSlWrite : 0);
  bool changed = false;  // a present entry's permissions changed
  for (uint64_t a = lo; a < hi; a += 4096) {
    volatile uint64_t* e = LeafEntry(*d, a, false);
    uint64_t old = *e;
    if ((old & (kSlRead | kSlWrite)) != 0 && (old & (kSlRead | kSlWrite)) != access) {
      changed = true;
    }
    *e = a | access | snoop;
    FlushEntry(u, e);
  }
  Fence(u);
  FlushWriteBuffers(u);
  // Not present to present: a unit without caching mode caches no
  // not-present entry, so nothing to invalidate; with caching mode it may
  // have, and must be told (6.1). A present entry whose permissions
  // changed: the unit may hold the old ones, R and W or R alone, until
  // told, with or without caching mode (dmar_x64.h).
  if (changed || (u.cap & kCapCachingMode)) InvalidateIotlb(u, d->did, lo, hi);
  return true;
}

void DmarUnmap(DmarDomain* d, uint64_t lo, uint64_t hi) {
  if (d == nullptr || d->unit == nullptr || lo < d->lo || hi > d->hi || lo >= hi ||
      lo % 4096 != 0 || hi % 4096 != 0) {
    PANIC("DmarUnmap: outside the domain's prepared range");
  }
  const Unit& u = *d->unit;
  ++gReport.table_writes;
  for (uint64_t a = lo; a < hi; a += 4096) {
    volatile uint64_t* e = LeafEntry(*d, a, false);
    *e = 0;
    FlushEntry(u, e);
  }
  Fence(u);
  FlushWriteBuffers(u);
  // The unit may hold the old translations in its IOTLB until told (6.5),
  // with or without caching mode; the invalidation waits for them to go.
  InvalidateIotlb(u, d->did, lo, hi);
}

DmarMsiMessage DmarRemapInterrupt(const PciFunctionId& f, uint8_t vector, uint8_t apic_id) {
  Unit& u = gUnit;
  if (u.base == 0) {
    DisplayString("dmar: no remapping unit set up: no interrupt can be given\n");
    halt_forever();
  }
  uint32_t status = Read32(u, kGstsReg);
  DisplayString("dmar: GSTS ");
  DisplayHex(status, 8);
  DisplayString(": interrupt remapping (IRES) ");
  DisplayString((status & kInterruptRemapping) ? "on" : "off");
  DisplayString(", compatibility-format interrupts (CFIS) ");
  DisplayString((status & kCompatibilityFormat) ? "allowed\n" : "not allowed\n");
  if (u.irt == nullptr) {
    if (status & kInterruptRemapping) {
      Command(u, kInterruptRemapping, false, "interrupt remapping off");
      DisplayString("dmar: interrupt remapping was on at hand-over: turned off for MSI, GSTS now ");
      DisplayHex(Read32(u, kGstsReg), 8);
      DisplayString("\n");
    }
    // Compatibility format (5.1.2.1; SDM Vol. 3A 13.11.1): 0xFEE in bits
    // 31:20, the destination APIC id in 19:12, RH = DM = 0; data: the
    // vector, fixed, edge.
    return {0xFEE00000u | (uint32_t{apic_id} << 12), vector, false, 0};
  }
  if (u.irt_next == kIrteEntries) {
    DisplayString("dmar: the interrupt remapping table is full\n");
    halt_forever();
  }
  uint32_t handle = static_cast<uint32_t>(u.irt_next++);
  uint64_t sid = uint64_t{f.bus} << 8 | uint64_t{f.dev} << 3 | f.fn;
  volatile uint64_t* e = u.irt + 2 * handle;
  // The entry is not present yet: the high quadword first, then the low
  // one with P, in one 8-byte store each (the unit reads an entry in one
  // access, 5.1.4); then out of the caches if the unit does not snoop, and
  // the interrupt entry cache's copy of it (with caching mode, a
  // not-present entry may be cached, 6.4) invalidated and waited for.
  e[1] = sid | kIrteSvtExact;
  e[0] = kIrtePresent | uint64_t{vector} << 16 | uint64_t{apic_id} << 40;
  FlushEntry(u, e);
  Fence(u);
  const uint64_t d[1][2] = {{kQiIec | kQiIecIndex | uint64_t{handle} << 32, 0}};
  Submit(u, d, 1, "interrupt entry cache invalidation");
  DisplayString("dmar: IRTE ");
  DisplayUint64(handle);
  DisplayString(": vector ");
  DisplayUint64(vector);
  DisplayString(", fixed, edge, physical, to APIC id ");
  DisplayUint64(apic_id);
  DisplayString(", source ");
  DisplayHex(f.bus, 2);
  DisplayString(":");
  DisplayHex(f.dev, 2);
  DisplayString(".");
  DisplayHex(f.fn, 1);
  DisplayString(" verified (SVT 01b, SQ 00b)\n");
  // Remappable format (5.1.5.2): 0xFEE in 31:20, handle[14:0] in 19:5, IF
  // (bit 4), SHV (bit 3), handle[15] in bit 2; data 0, the subhandle, so
  // the interrupt index is the handle (5.1.3).
  uint32_t address = 0xFEE00000u | (handle & 0x7FFF) << 5 | 1u << 4 | 1u << 3 | (handle >> 15) << 2;
  return {address, 0, true, handle};
}
