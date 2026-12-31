// Kraken EFI stub, x86-64: the interrupt remapping self-test
// (ir_selftest_x64.h). Section numbers are the VT-d specification's (rev.
// 4.1); edu's registers are QEMU's (hw/misc/edu.c, docs/specs/edu.rst).

#include "ir_selftest_x64.h"

#include "debug.h"
#include "dmar_x64.h"
#include "irq_x64.h"
#include "ord_x64.h"  // CfgRead16/32, CfgWrite16Readback, MmioRead32, MmioWrite32, OrdLoad64, OrdStore32/64
#include "x64.h"
#include "x64_mmu.h"  // AllocatePages

void WaitMsec(uint64_t msecs);  // stub_x64.cc

#if KRAKEN_IR_SELFTEST != 1 && KRAKEN_IR_SELFTEST != 3
#error "build with runtime/efi/build.sh IR_SELFTEST=1 or IR_SELFTEST=3"
#endif

namespace {

// edu's BAR 0 registers: interrupt status, raise and lower interrupt, and the
// DMA engine: source, destination, count, command (bit 0 run, bit 1
// direction: 1 from its buffer to the bus address). Its buffer is at
// 40000h in its own address space.
constexpr uint64_t kEduStatus = 0x24, kEduRaise = 0x60, kEduLower = 0x64;
constexpr uint64_t kEduDmaSrc = 0x80, kEduDmaDst = 0x88, kEduDmaCount = 0x90, kEduDmaCmd = 0x98;
constexpr uint64_t kEduDmaRun = 1, kEduDmaToBus = 2, kEduBuffer = 0x40000;
// Fault reasons for interrupt requests (7.1.3).
constexpr uint64_t kReasonReserved = 0x20, kReasonIndex = 0x21, kReasonPresent = 0x22;
constexpr uint64_t kReasonSource = 0x26;
// The source id QEMU records for a request that carries none.
constexpr uint64_t kNoSource = 0xFFFF;
// IR_SELFTEST=3: no function handed out; edu is under a blocking unit.
constexpr bool kBlocking = KRAKEN_IR_SELFTEST == 3;
// IR_SELFTEST=3: the word the page edu's DMA is aimed at holds. edu's
// buffer starts zeroed, so a write that got through would change it.
constexpr uint32_t kPagePattern = 0x5AA5C33Cu;

struct State {
  bool ready;
  PciFunctionId edu;
  PciFunctionId owner;        // mode 1: the function handed out
  uint64_t bar;               // edu's BAR 0, mapped uncached
  uint64_t page;              // mode 1: mapped read-only for edu, the 20h case's data;
                              // mode 3: mapped for no one, kPagePattern
  uint32_t owner_vector, edu_vector;
  DmarMsiMessage owner_msg, edu_msg;
};
State gState;
uint64_t gFailures = 0;

KRAKEN_SCC_ABI void Counted(uint64_t, uint64_t) {}  // IrqDispatch counts

#if defined(KRAKEN_IR_TO_AP) && KRAKEN_IR_TO_AP
}  // namespace
extern Cpu gCpus[kMaxCpus];     // stub_x64.cc
extern "C" uint32_t gCpuCount;  // stub_x64.cc: the CPUs started
namespace {
// IR_TO_AP: the dense index + 1 of the CPU that took entry 2's interrupt.
uint32_t gToApWhere = 0;
KRAKEN_SCC_ABI void ToApTaken(uint64_t, uint64_t) {
  OrdStore32(&gToApWhere, ThisCpuIndex() + 1);
}
#endif

uint64_t Count(uint32_t vector) {
  return OrdLoad64(&gIrqVectors[vector].count);
}

// edu's registers, each access one ord_x64.asm routine (a MOV of the
// register's width).
template <typename T>
T* EduReg(uint64_t r) {
  return reinterpret_cast<T*>(gState.bar + r);
}
uint32_t EduRead32(uint64_t r) { return MmioRead32(EduReg<volatile uint32_t>(r)); }
uint64_t EduRead64(uint64_t r) { return OrdLoad64(EduReg<const uint64_t>(r)); }
void EduWrite32(uint64_t r, uint32_t v) { MmioWrite32(EduReg<volatile uint32_t>(r), v); }
void EduWrite64(uint64_t r, uint64_t v) { OrdStore64(EduReg<uint64_t>(r), v); }

// Raises edu's interrupt, which it sends as the MSI its capability holds,
// lowers it again, then waits 10 ms with interrupts enabled.
void RaiseAndWait() {
  EduWrite32(kEduRaise, 1);
  EduWrite32(kEduLower, 1);
  (void)EduRead32(kEduStatus);  // the writes are done
  __asm__ volatile("sti" ::: "memory");
  WaitMsec(10);
  disable_interrupts();
}

// Runs one DMA transfer of 4 bytes and waits up to a second for it.
bool EduDma(uint64_t src, uint64_t dst, uint64_t direction) {
  EduWrite64(kEduDmaSrc, src);
  EduWrite64(kEduDmaDst, dst);
  EduWrite64(kEduDmaCount, 4);
  EduWrite64(kEduDmaCmd, kEduDmaRun | direction);
  for (int i = 0; i < 1000; ++i) {
    if ((EduRead64(kEduDmaCmd) & kEduDmaRun) == 0) return true;
    WaitMsec(1);
  }
  return false;
}

void Line(bool ok, const char* what) {
  DisplayString("irq remap selftest: ");
  DisplayString(what);
  DisplayString(ok ? ": ok\n" : ": BAD\n");
  if (!ok) ++gFailures;
}

// The remappable-format address for `handle` with SHV set (5.1.5.2).
uint32_t Remappable(uint32_t handle) {
  return 0xFEE00000u | (handle & 0x7FFF) << 5 | 1u << 4 | 1u << 3 | (handle >> 15) << 2;
}

// After a forged request: exactly one new fault, with this reason, source
// and interrupt index, and no interrupt on either entry's vector.
void ExpectFault(const char* what, uint64_t reason, uint64_t source, uint64_t index,
                 uint64_t faults_before, uint64_t owner_before, uint64_t edu_before) {
  uint64_t n = PollDmarFaults("irq remap selftest");
  const DmarReport& r = DmarResults();
  bool recorded = n == 1 && faults_before < 8;
  uint64_t hi = recorded ? r.records[faults_before][0] : 0;
  uint64_t lo = recorded ? r.records[faults_before][1] : 0;
  bool ok = recorded && ((hi >> 32) & 0xFF) == reason && (hi & 0xFFFF) == source &&
            (lo >> 48) == index && (kBlocking || Count(gState.owner_vector) == owner_before) &&
            Count(gState.edu_vector) == edu_before;
  Line(ok, what);
}

void SayEdu(const char* rest) {
  const PciFunctionId& e = gState.edu;
  DisplayString("irq remap selftest: edu at ");
  DisplayHex(e.bus, 2);
  DisplayString(":");
  DisplayHex(e.dev, 2);
  DisplayString(".");
  DisplayHex(e.fn, 1);
  DisplayString(", BAR 0 at ");
  DisplayUint64(gState.bar);
  DisplayString(rest);
}

// IR_SELFTEST=3, after edu was found and its memory decoding turned on:
// nothing was handed out, so with DMAR_ALL_UNITS=1 the unit covering edu
// is a blocking unit, which lists no function. edu gets no context entry,
// only entry 0 of that unit's remapping table, on a device vector, and
// bus mastering (an MSI is a memory write by the function).
void BlockingSetup() {
  const PciFunctionId& e = gState.edu;
  if (DmarDomainOf(e) != nullptr) {
    DisplayString("irq remap selftest: edu has a translation domain: not under a blocking unit\n");
    return;
  }
  gState.page = AllocatePages(1);
  OrdStore32(reinterpret_cast<uint32_t*>(gState.page), kPagePattern);
  StartBusMastering(e.segment, e.bus, e.dev, e.fn);
  uint32_t eax, ebx, ecx, edx;
  __cpuid(1, eax, ebx, ecx, edx);
  uint8_t apic = ebx >> 24;
  gState.edu_vector = IrqAllocate(&Counted, 0);
  gState.edu_msg = DmarRemapInterrupt(e, gState.edu_vector, apic);
  if (!gState.edu_msg.remapped || gState.edu_msg.handle != 0) {
    DisplayString(gState.edu_msg.refused ? "irq remap selftest: entry 0 not given (refused: the table is full)\n"
                                         : "irq remap selftest: entry 0 not given (remapping off?)\n");
    return;
  }
  SayEdu(", no context entry, entry 0 for edu under a blocking unit\n");
  gState.ready = true;
}

// IR_SELFTEST=3: interrupts through the blocking unit's table, DMA blocked.
void BlockingRun() {
  const PciFunctionId& e = gState.edu;
  uint64_t edu_sid = uint64_t{e.bus} << 8 | uint64_t{e.dev} << 3 | e.fn;
  auto delivered = [](uint64_t n) { return Count(gState.edu_vector) == n; };
  MsiState s = EnableMsi(e, gState.edu_msg.address, static_cast<uint16_t>(gState.edu_msg.data));
  RaiseAndWait();
  Line(s.cap != 0 && delivered(1) && PollDmarFaults("irq remap selftest") == 0,
       "edu through its entry under a blocking unit: delivered, no fault");
  {
    uint64_t faults = DmarResults().faults;
    EnableMsi(e, Remappable(255), 0);
    RaiseAndWait();
    ExpectFault("edu through entry 255 (not present): blocked, fault 22h", kReasonPresent, edu_sid,
                255, faults, 0, 1);
  }
  // A DMA write from edu's buffer to the page: no context entry lists edu,
  // so the unit blocks it and records a fault. Which reason and source
  // QEMU gives are on the fault lines; the test needs the page unchanged
  // and at least one fault.
  {
    bool done = EduDma(kEduBuffer, gState.page, kEduDmaToBus);
    uint64_t n = PollDmarFaults("irq remap selftest");
    uint32_t word = OrdLoad32(reinterpret_cast<const uint32_t*>(gState.page));
    Line(done && word == kPagePattern && n >= 1 && delivered(1),
         "edu's DMA under a blocking unit: blocked, fault (no context entry)");
  }
  EnableMsi(e, gState.edu_msg.address, static_cast<uint16_t>(gState.edu_msg.data));
  RaiseAndWait();
  Line(delivered(2) && PollDmarFaults("irq remap selftest") == 0,
       "edu through its entry again: delivered, no fault");
}

#if defined(KRAKEN_IR_TABLE_TEST) && KRAKEN_IR_TABLE_TEST
}  // namespace
#include "line_x64.h"  // DevMemRetargetIrte
namespace {
// IR_TABLE_TEST (ir_selftest_x64.h): the table's rows. Every take is
// DevMemRemapInterrupt and every clear DmarClearIrtesAtEnd, each under
// the IOMMU's lock.
uint64_t gTableFailures = 0;

void TableLine(bool ok, const char* what) {
  DisplayString("irq remap table test: ");
  DisplayString(what);
  DisplayString(ok ? ": ok\n" : ": BAD\n");
  if (!ok) ++gTableFailures;
}

void TableSay(const char* what, uint64_t v, const char* rest) {
  DisplayString("irq remap table test: ");
  DisplayString(what);
  DisplayUint64(v);
  DisplayString(rest);
}

DmarMsiMessage TableTake(const PciFunctionId& f, uint32_t vector, uint8_t apic) {
  return DevMemRemapInterrupt(f, static_cast<uint8_t>(vector), apic);
}

uint64_t TableClear(const PciFunctionId& f) {
  uint64_t cleared = 0;
  if (!DmarClearIrtesAtEnd(f, &cleared)) TableLine(false, "a clear found the IOMMU's lock held by this CPU");
  return cleared;
}

// Churn: kChurn cycles of take, aim edu's MSI at the entry, raise, see the
// delivery, clear. 300 = 0x12c: more than the table holds.
constexpr uint64_t kChurn = 300;

void TableChurn(uint8_t apic) {
  const PciFunctionId& e = gState.edu;
  TableSay("churn: entries present before: ", DmarIrtesPresent(e), "\n");
  uint64_t given = 0, delivered = 0, refused = 0, faulted = 0, high = 0, first_refusal = 0;
  for (uint64_t i = 0; i < kChurn; ++i) {
    DmarMsiMessage m = TableTake(e, gState.edu_vector, apic);
    if (m.refused || !m.remapped) {
      if (refused++ == 0) first_refusal = i;
      continue;
    }
    ++given;
    if (m.handle >= 256) ++high;
    const uint64_t before = Count(gState.edu_vector);
    EnableMsi(e, m.address, static_cast<uint16_t>(m.data));
    RaiseAndWait();
    if (Count(gState.edu_vector) == before + 1) ++delivered;
    if (PollDmarFaults("irq remap table test") != 0) ++faulted;
    TableClear(e);
  }
  if (refused != 0) TableSay("churn: first refusal at cycle ", first_refusal, "\n");
  TableSay("churn ", kChurn, ": given ");
  DisplayUint64(given);
  DisplayString(", delivered ");
  DisplayUint64(delivered);
  DisplayString(", refused ");
  DisplayUint64(refused);
  DisplayString("\n");
  TableLine(given == kChurn && delivered == kChurn && refused == 0 && faulted == 0 && high == 0,
            "churn: every cycle given, delivered, no fault");
}

// Full: edu takes entries without clearing until one is refused.
void TableFull(uint8_t apic) {
  const PciFunctionId& e = gState.edu;
  const uint64_t pre = DmarIrtesPresent(e);
  TableSay("full: entries present before: ", pre, "\n");
  uint64_t seen[4] = {};
  uint64_t given = 0, refused = 0, bad = 0;
  for (uint64_t i = 0; i <= 256 && refused == 0; ++i) {
    DmarMsiMessage m = TableTake(e, gState.edu_vector, apic);
    if (m.refused) {
      ++refused;
    } else if (!m.remapped || m.handle >= 256 || (seen[m.handle / 64] >> (m.handle % 64) & 1) != 0) {
      ++bad;
      break;
    } else {
      seen[m.handle / 64] |= 1ull << (m.handle % 64);
      ++given;
    }
  }
  TableClear(e);
  TableSay("full: given ", given, ", refused ");
  DisplayUint64(refused);
  DisplayString("\n");
  TableLine(pre <= 256 && given == 256 - pre && refused == 1 && bad == 0,
            "full: every free entry given once, then one refusal");
}

// Stale: an entry edu returned and the handed-out function took again is
// not edu's: its re-target is refused, the entry unchanged, and it is not
// present for edu.
void TableStale(uint8_t apic) {
  const PciFunctionId& e = gState.edu;
  const PciFunctionId& o = gState.owner;
  TableSay("stale: entries present before: ", DmarIrtesPresent(e), "\n");
  DmarMsiMessage m = TableTake(e, gState.edu_vector, apic);
  if (m.refused || !m.remapped) {
    TableLine(false, "stale: edu given an entry");
    return;
  }
  const uint32_t h = m.handle;
  TableSay("stale: edu's entry ", h, "\n");
  TableClear(e);
  DmarMsiMessage n = TableTake(o, gState.owner_vector, apic);
  if (n.refused || !n.remapped) {
    TableLine(false, "stale: the handed-out function given an entry");
    return;
  }
  TableSay("stale: the handed-out function's entry ", n.handle, "\n");
  uint64_t lo0 = 0, hi0 = 0, lo1 = 0, hi1 = 0;
  const bool read0 = DmarIrteRead(o, n.handle, &lo0, &hi0);
  const uint8_t other = apic == 0 ? 1 : 0;
  const bool moved = DevMemRetargetIrte(e, h, other);
  const bool read1 = DmarIrteRead(o, n.handle, &lo1, &hi1);
  const bool present = DmarIrtePresent(e, h);
  TableLine(n.handle == h && read0 && read1 && !moved && lo0 == lo1 && hi0 == hi1 && !present,
            "stale: entry taken again, edu's re-target refused, the entry unchanged");
  // Report only: edu raised through the entry, now another function's.
  EnableMsi(e, Remappable(h), 0);
  RaiseAndWait();
  TableSay("stale: edu through it: faults ", PollDmarFaults("irq remap table test"), "\n");
}

void TableTest() {
  DisplayString("irq remap table test: start\n");
  uint32_t eax, ebx, ecx, edx;
  __cpuid(1, eax, ebx, ecx, edx);
  const uint8_t apic = ebx >> 24;
  TableChurn(apic);
  TableFull(apic);
  TableStale(apic);
  // edu gets an entry again and its MSI back, as the self-test leaves it.
  gState.edu_msg = TableTake(gState.edu, gState.edu_vector, apic);
  if (gState.edu_msg.remapped) {
    EnableMsi(gState.edu, gState.edu_msg.address, static_cast<uint16_t>(gState.edu_msg.data));
  } else {
    TableLine(false, "edu given an entry again");
  }
  DisplayString("irq remap table test: done, failures ");
  DisplayUint64(gTableFailures);
  DisplayString("\n");
  gFailures += gTableFailures;
}
#endif

}  // namespace

void IrRemapSelfTestSetup(bool have, const PciFunctionId& owner) {
  gState = {};
  gState.owner = owner;
  DisplayString("irq remap selftest: setup\n");
  if (!have && !kBlocking) {
    DisplayString("irq remap selftest: no function handed out\n");
    return;
  }
  bool found = false;
  for (uint8_t dev = 0; dev < 32 && !found; ++dev) {
    uint64_t cfg = EcamFunction(0, 0, dev, 0);
    if (cfg != 0 && CfgRead32(reinterpret_cast<volatile uint32_t*>(cfg)) == 0x11E81234u) {
      gState.edu = {0, 0, dev, 0};
      found = true;
    }
  }
  if (!found) {
    DisplayString("irq remap selftest: no edu device (1234:11e8) on bus 0\n");
    return;
  }
  const PciFunctionId& e = gState.edu;
  uint64_t cfg = EcamFunction(e.segment, e.bus, e.dev, e.fn);
  // BAR 0: 32-bit memory, as the firmware placed it.
  gState.bar = CfgRead32(reinterpret_cast<volatile uint32_t*>(cfg + 0x10)) & ~0xFull;
  MapDeviceRegisters(gState.bar, gState.bar + 4096);
  auto* command = reinterpret_cast<volatile uint16_t*>(cfg + 4);
  CfgWrite16Readback(command, static_cast<uint16_t>(CfgRead16(command) | 2));  // memory decoding on
  if (kBlocking) {
    BlockingSetup();
    return;
  }
  // Its domain: one page, read-only, holding the 20h case's MSI data (a
  // subhandle of 0 with a reserved bit, 16, set). QEMU's unit snoops.
  if (!AddDmarFunction(e)) return;
  DmarDomain* d = DmarDomainOf(e);
  gState.page = AllocatePages(1);
  OrdStore32(reinterpret_cast<uint32_t*>(gState.page), 0x00010000u);
  if (d == nullptr || !DmarPrepareRange(d, gState.page, gState.page + 4096) ||
      !DmarMapIdentity(d, gState.page, gState.page + 4096, false)) {
    DisplayString("irq remap selftest: the data page cannot be mapped for edu\n");
    return;
  }
  StartBusMastering(e.segment, e.bus, e.dev, e.fn);
  uint32_t eax, ebx, ecx, edx;
  __cpuid(1, eax, ebx, ecx, edx);
  uint8_t apic = ebx >> 24;
  gState.owner_vector = IrqAllocate(&Counted, 0);
  gState.edu_vector = IrqAllocate(&Counted, 1);
  gState.owner_msg = DmarRemapInterrupt(owner, gState.owner_vector, apic);
  gState.edu_msg = DmarRemapInterrupt(e, gState.edu_vector, apic);
  if (!gState.owner_msg.remapped || !gState.edu_msg.remapped || gState.owner_msg.handle != 0 ||
      gState.edu_msg.handle != 1) {
    DisplayString(gState.owner_msg.refused || gState.edu_msg.refused
                      ? "irq remap selftest: entries 0 and 1 not given (refused: the table is full)\n"
                      : "irq remap selftest: entries 0 and 1 not given (remapping off?)\n");
    return;
  }
  SayEdu(", entry 0 for the handed-out function, entry 1 for edu\n");
  gState.ready = true;
}

void IrRemapSelfTestRun() {
  DisplayString("irq remap selftest: start\n");
  if (!gState.ready) {
    DisplayString("irq remap selftest: not set up\nirq remap selftest: done, failures 1\n");
    return;
  }
  if (kBlocking) {
    BlockingRun();
    DisplayString("irq remap selftest: done, failures ");
    DisplayUint64(gFailures);
    DisplayString("\n");
    return;
  }
  const PciFunctionId& e = gState.edu;
  uint64_t edu_sid = uint64_t{e.bus} << 8 | uint64_t{e.dev} << 3 | e.fn;
  auto counts_ok = [](uint64_t owner, uint64_t edu) {
    return Count(gState.owner_vector) == owner && Count(gState.edu_vector) == edu;
  };
  // edu through its own entry: one interrupt on its vector, no fault.
  MsiState s = EnableMsi(e, gState.edu_msg.address, static_cast<uint16_t>(gState.edu_msg.data));
  RaiseAndWait();
  Line(s.cap != 0 && counts_ok(0, 1) && PollDmarFaults("irq remap selftest") == 0,
       "edu through entry 1: delivered, no fault");
  // The forged messages.
  struct Forge {
    const char* what;
    uint32_t handle;
    uint64_t reason;
  };
  const Forge forges[] = {
      {"edu through entry 0 (another function's): blocked, fault 26h", 0, kReasonSource},
      {"edu through entry 255 (not present): blocked, fault 22h", 255, kReasonPresent},
      {"edu through entry 256 (beyond the table): blocked, fault 21h", 256, kReasonIndex},
  };
  for (const Forge& f : forges) {
    uint64_t faults = DmarResults().faults;
    EnableMsi(e, Remappable(f.handle), 0);
    RaiseAndWait();
    ExpectFault(f.what, f.reason, edu_sid, f.handle, faults, 0, 1);
  }
  // A reserved bit in the data: a DMA write by edu to entry 0's address of
  // the page's word, fetched into edu's buffer first.
  {
    uint64_t faults = DmarResults().faults;
    bool done = EduDma(gState.page, kEduBuffer, 0) &&
                EduDma(kEduBuffer, Remappable(0), kEduDmaToBus);
    __asm__ volatile("sti" ::: "memory");
    WaitMsec(10);
    disable_interrupts();
    Line(done, "edu's DMA transfers completed");
    ExpectFault("edu writes entry 0's address with data bit 16 set (reserved): blocked, "
                "fault 20h", kReasonReserved, kNoSource, 0, faults, 0, 1);
  }
  // edu's own entry still works.
  EnableMsi(e, gState.edu_msg.address, static_cast<uint16_t>(gState.edu_msg.data));
  RaiseAndWait();
  Line(counts_ok(0, 2) && PollDmarFaults("irq remap selftest") == 0,
       "edu through entry 1 again: delivered, no fault");
#if defined(KRAKEN_IR_TABLE_TEST) && KRAKEN_IR_TABLE_TEST
  TableTest();
#endif
  DisplayString("irq remap selftest: done, failures ");
  DisplayUint64(gFailures);
  DisplayString("\n");
}

#if defined(KRAKEN_IR_TO_AP) && KRAKEN_IR_TO_AP
// IR_TO_AP, at the file's end (ir_selftest_x64.h). Before
// the join the APs wait with interrupts masked, so entry 2's row runs here,
// after it, as a test job on CPU 1 (TestThreadOn) with interrupts enabled:
// entry 2 to the last CPU (idle in the scheduler), then re-targeted as a
// line's move does it (DevMemRetargetIrte) to CPU 1 and back. The boot CPU
// waits for the job's end (IrToApSmpWait) before the unit's first thread.
#include "line_x64.h"    // DevMemRetargetIrte
#include "ord_x64.h"     // OrdLoad32, OrdStore32, IrqSaveCli, IrqRestore
#include "smp_ord_x64.h"  // OrdStore64
#include "thread_x64.h"   // TestThreadOn

static uint32_t gIrApDone = 0;  // 1 + the job's failures, once it ended

static void IrToApRaise(uint32_t vector, uint32_t to, uint64_t count, bool rewritten, const char* what) {
  EduWrite32(kEduRaise, 1);
  EduWrite32(kEduLower, 1);
  (void)EduRead32(kEduStatus);
  for (int i = 0; i < 1000 && OrdLoad32(&gToApWhere) == 0; ++i) WaitMsec(1);
  const uint32_t where = OrdLoad32(&gToApWhere);
  DisplayString("irq remap selftest: entry 2 to CPU ");
  DisplayUint64(to);
  DisplayString(", APIC id ");
  DisplayUint64(gCpus[to].lapic_id);
  DisplayString(", taken on CPU ");
  DisplayUint64(where == 0 ? ~0ull : where - 1);
  DisplayString(", count ");
  DisplayUint64(Count(vector));
  DisplayString("\n");
  Line(rewritten && where == to + 1 && Count(vector) == count && PollDmarFaults("irq remap selftest") == 0, what);
}

static void IrToApJob() {
  IrqRestore(IrqSaveCli() | kRflagsIf);  // TestThreadEntry masked them
  const uint64_t failures_before = gFailures;
  const PciFunctionId e = gState.edu;
  const uint32_t ap = gCpuCount - 1, here = ThisCpuIndex();
  const uint32_t vector = IrqAllocate(&ToApTaken, 0);
  DmarMsiMessage m = DevMemRemapInterrupt(e, static_cast<uint8_t>(vector), gCpus[ap].lapic_id);
  EnableMsi(e, m.address, static_cast<uint16_t>(m.data));
  OrdStore32(&gToApWhere, 0);
  IrToApRaise(vector, ap, 1, m.remapped && m.handle == 2 && ap > here,
              "edu through entry 2 to the last CPU: taken there once, no fault");
  OrdStore32(&gToApWhere, 0);
  IrToApRaise(vector, here, 2, DevMemRetargetIrte(e, m.handle, gCpus[here].lapic_id),
              "edu through entry 2 moved to CPU 1: taken there once, no fault");
  OrdStore32(&gToApWhere, 0);
  IrToApRaise(vector, ap, 3, DevMemRetargetIrte(e, m.handle, gCpus[ap].lapic_id),
              "edu through entry 2 moved back to the last CPU: taken there once, no fault");
  const uint64_t failures = gFailures - failures_before;
  DisplayString("irq remap selftest: entry 2 rows done, failures ");
  DisplayUint64(failures);
  DisplayString("\n");
  OrdStore32(&gIrApDone, static_cast<uint32_t>(1 + failures));
}

void IrToApSmpStart() {
  if (gCpuCount < 3) PANIC("irq remap selftest: IR_TO_AP needs 3 CPUs or more");
  TestThreadOn(1, &IrToApJob);
}

void IrToApSmpWait() {
  for (int i = 0; i < 10000 && OrdLoad32(&gIrApDone) == 0; ++i) WaitMsec(1);
  if (OrdLoad32(&gIrApDone) == 0) DisplayString("irq remap selftest: entry 2 rows did not end\n");
}
#endif
