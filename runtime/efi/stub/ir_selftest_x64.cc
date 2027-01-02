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
#if defined(KRAKEN_IR_LINE_MOVE) && KRAKEN_IR_LINE_MOVE
#define KRAKEN_IR_LINE_MOVE_ON 1
void IrLineMoveSetup();  // at the file's end
#define KRAKEN_IR_LINE_MOVE_SETUP() IrLineMoveSetup();
#else
#define KRAKEN_IR_LINE_MOVE_ON 0
#define KRAKEN_IR_LINE_MOVE_SETUP()
#endif
namespace {
// IR_TO_AP: the dense index + 1 of the CPU that took entry 2's interrupt.
uint32_t gToApWhere = 0;
KRAKEN_SCC_ABI void ToApTaken(uint64_t, uint64_t) {
  OrdStore32(&gToApWhere, ThisCpuIndex() + 1);
}
// The job's vectors, taken at set-up, before the APs start (the BSP then
// writes every CPU's space, irq_x64.h; later each space's writer is its own
// CPU, and the boot CPU waits for the job masked, answering no call): one in
// the last CPU's space and one in CPU 1's (a vector means something only in
// its CPU's space).
uint32_t gIrApVector = 0, gIrApVectorHere = 0;
#define KRAKEN_IR_TO_AP_VECTORS() \
  gIrApVector = IrqAllocate(gCpuCount - 1, &ToApTaken, 0); gIrApVectorHere = IrqAllocate(1, &ToApTaken, 0);
#else
#define KRAKEN_IR_TO_AP_VECTORS()
#define KRAKEN_IR_LINE_MOVE_SETUP()
#endif

// The CPU the BSP-aimed vectors were taken on (their APIC id is its).
uint32_t gIrCpu = 0;

// Deliveries on vector in CPU cpu's registry.
uint64_t Count(uint32_t cpu, uint32_t vector) {
  return OrdLoad64(&IrqEntry(cpu, vector).count);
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
            (lo >> 48) == index && (kBlocking || Count(gIrCpu, gState.owner_vector) == owner_before) &&
            Count(gIrCpu, gState.edu_vector) == edu_before;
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
  gIrCpu = ThisCpuIndex();
  gState.edu_vector = IrqAllocate(gIrCpu, &Counted, 0);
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
  auto delivered = [](uint64_t n) { return Count(gIrCpu, gState.edu_vector) == n; };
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
    const uint64_t before = Count(gIrCpu, gState.edu_vector);
    EnableMsi(e, m.address, static_cast<uint16_t>(m.data));
    RaiseAndWait();
    if (Count(gIrCpu, gState.edu_vector) == before + 1) ++delivered;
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

// Full: edu takes entries without clearing until one is refused. The
// table's size is the unit's (DmarIrtEntries): 256, or 512 under
// IR_TABLE_TEST=2.
constexpr uint64_t kTableMax = 512;
void TableFull(uint8_t apic) {
  const PciFunctionId& e = gState.edu;
  const uint64_t pre = DmarIrtesPresent(e), size = DmarIrtEntries(e);
  TableSay("full: entries present before: ", pre, "\n");
  TableSay("full: table entries ", size, "\n");
  uint64_t seen[kTableMax / 64] = {};
  uint64_t given = 0, refused = 0, bad = 0;
  for (uint64_t i = 0; i <= size && size <= kTableMax && refused == 0; ++i) {
    DmarMsiMessage m = TableTake(e, gState.edu_vector, apic);
    if (m.refused) {
      ++refused;
    } else if (!m.remapped || m.handle >= size || (seen[m.handle / 64] >> (m.handle % 64) & 1) != 0) {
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
  const uint64_t want_size = KRAKEN_IR_TABLE_TEST == 2 ? 512 : 256;
  TableLine(size == want_size && pre <= size && given == size - pre && refused == 1 && bad == 0,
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
  const bool moved = DevMemRetargetIrte(e, h, other, gState.edu_vector);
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
  gIrCpu = ThisCpuIndex();
  gState.owner_vector = IrqAllocate(gIrCpu, &Counted, 0);
  gState.edu_vector = IrqAllocate(gIrCpu, &Counted, 1);
  gState.owner_msg = DmarRemapInterrupt(owner, gState.owner_vector, apic);
  gState.edu_msg = DmarRemapInterrupt(e, gState.edu_vector, apic);
  if (!gState.owner_msg.remapped || !gState.edu_msg.remapped || gState.owner_msg.handle != 0 ||
      gState.edu_msg.handle != 1) {
    DisplayString(gState.owner_msg.refused || gState.edu_msg.refused
                      ? "irq remap selftest: entries 0 and 1 not given (refused: the table is full)\n"
                      : "irq remap selftest: entries 0 and 1 not given (remapping off?)\n");
    return;
  }
  SayEdu(", entry 0 for the handed-out function, entry 1 for edu\n"); KRAKEN_IR_TO_AP_VECTORS() KRAKEN_IR_LINE_MOVE_SETUP()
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
    return Count(gIrCpu, gState.owner_vector) == owner && Count(gIrCpu, gState.edu_vector) == edu;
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
#if defined(KRAKEN_IR_TABLE_TEST) && KRAKEN_IR_TABLE_TEST == 2
      {"edu through entry 512 (beyond the table): blocked, fault 21h", 512, kReasonIndex},  // the table is 512
#else
      {"edu through entry 256 (beyond the table): blocked, fault 21h", 256, kReasonIndex},
#endif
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

#if defined(KRAKEN_IR_LINE_MOVE) && KRAKEN_IR_LINE_MOVE
#include <stddef.h>  // clang's own header: offsetof

extern uint64_t gStrayInterrupts;  // stub_x64.cc: interrupts on a vector with no handler

// IR_LINE_MOVE (ir_selftest_x64.h): the line, made at set-up on the last
// CPU (the boot CPU waits for the job masked, answering no call and taking
// no interrupt: IrToApSmpWait), and the vector it had there.
static LineSlot* gMv = nullptr;
static uint32_t gMvHome = 0;
static uint32_t gMvOld = 0;
static uint64_t gMvPending = 0;  // 1: edu's interrupt seen pending on the line's CPU inside MoveOutFn
static const char* const kFullRow =
    "line full: the bind from a full CPU 1 kept on the last CPU, counted on CPU 1, the line taken there, the "
    "fill returned";
static const char* const kMoveRow =
    "line move: moved from the last CPU to CPU 1 on its own vector, the entry re-aimed, taken on CPU 1, the old "
    "vector freed after the drain, no stray interrupt";

// At set-up (the BSP writes every space): the line on the last CPU, and
// CPU 1's next free vector made different from the line's (a vector equal
// to it held in CPU 1's space for good: test-only, at most 1, and in
// IrqUsed(1)'s baselines).
void IrLineMoveSetup() {
  gMvHome = gCpuCount - 1;
  gMv = LineCreate("ir move", gMvHome);
  if (gMv == nullptr) return;
  const uint32_t v = IrqAllocate(1, &Counted, 0);
  if (v != 0 && v != static_cast<uint32_t>(gMv->vector)) IrqFree(1, v);
}

// In MoveOutFn on the line's CPU, interrupts masked: edu raised, so its
// interrupt waits in that CPU's IRR on the old vector until the call
// returns.
static void MoveOutRaise(LineSlot* s) {
  if (s != gMv) return;
  EduWrite32(kEduRaise, 1);
  EduWrite32(kEduLower, 1);
  (void)EduRead32(kEduStatus);
  auto lapic = reinterpret_cast<volatile uint32_t*>(readgsqword(offsetof(Cpu, lapic)));
  const uint32_t v = static_cast<uint32_t>(s->vector);
  for (int i = 0; i < 100000 && gMvPending == 0; ++i) {
    if ((ApicRead(lapic, kLapicIrr0 + 4 * (v / 32)) >> (v % 32) & 1) != 0) gMvPending = 1;
  }
}

static bool RaiseCounted(uint32_t cpu, uint32_t vector) {
  const uint64_t before = Count(cpu, vector);
  EduWrite32(kEduRaise, 1);
  EduWrite32(kEduLower, 1);
  (void)EduRead32(kEduStatus);
  for (int i = 0; i < 1000 && Count(cpu, vector) == before; ++i) WaitMsec(1);
  return Count(cpu, vector) == before + 1;
}

static uint64_t UsedAll() {
  uint64_t n = 0;
  for (uint32_t c = 0; c < gCpuCount; ++c) n += IrqUsed(c);
  return n;
}

// full, on CPU 1: its space filled, a bind of the line (on the last CPU)
// from here is kept there (LineRebindSmp: no vector free here,
// RebindThere, counted in this CPU's Cpu::line_moves_full); edu's next
// interrupt is taken there; the fill goes back.
static void IrLineFullRow() {
  const uint64_t used1 = IrqUsed(1), all0 = UsedAll(), free1 = kIrqDeviceVectors - used1;
  uint32_t fill[kIrqDeviceVectors];
  uint64_t taken = 0;
  while (taken < kIrqDeviceVectors) {
    const uint32_t v = IrqAllocate(1, &Counted, 0);
    if (v == 0) break;
    fill[taken++] = v;
  }
  const uint64_t kept0 = OrdLoad64(&gCpus[1].line_moves_full);
  (void)SccRtRebind(reinterpret_cast<uint64_t>(gMv), gMv->line, 0, 0);
  const uint64_t kept = OrdLoad64(&gCpus[1].line_moves_full) - kept0;
  const uint64_t owner = gMv->owner;
  const bool on0 = RaiseCounted(gMvHome, gMvOld);
  for (uint64_t i = 0; i < taken; ++i) IrqFree(1, fill[i]);
  const uint64_t used1_after = IrqUsed(1), all1 = UsedAll();
  DisplayString("irq remap selftest: line full: CPU 1's free vectors ");
  DisplayUint64(free1);
  DisplayString(", taken to fill it ");
  DisplayUint64(taken);
  DisplayString(", kept on the owner (target full) on CPU 1 ");
  DisplayUint64(kept);
  DisplayString(", owner after ");
  DisplayUint64(owner);
  DisplayString(", taken there after ");
  DisplayUint64(on0 ? 1 : 0);
  DisplayString("; CPU 1 used before ");
  DisplayUint64(used1);
  DisplayString(" after ");
  DisplayUint64(used1_after);
  DisplayString(", all CPUs before ");
  DisplayUint64(all0);
  DisplayString(" after ");
  DisplayUint64(all1);
  DisplayString("\n");
  Line(taken == free1 && taken > 0 && kept == 1 && owner == gMvHome && on0 && used1_after == used1 && all1 == all0,
       kFullRow);
}

// On CPU 1 (the job): the line gets a remapping entry for edu on the last
// CPU and is taken there once; then the full row; then it is bound from CPU 1 with
// a vector free here, which moves it here.
static void IrLineMoveRows() {
  const PciFunctionId e = gState.edu;
  if (gMv == nullptr) {
    DisplayString("irq remap selftest: line move: VOID, no line\n");
    Line(false, kFullRow);
    Line(false, kMoveRow);
    return;
  }
  gMvOld = static_cast<uint32_t>(gMv->vector);
  DmarMsiMessage m = DevMemRemapInterrupt(e, static_cast<uint8_t>(gMvOld), gCpus[gMvHome].lapic_id);
  if (!m.remapped) {
    DisplayString("irq remap selftest: line move: VOID, no remapping entry\n");
    Line(false, kFullRow);
    Line(false, kMoveRow);
    return;
  }
  LineSetIrte(gMv, e, m.handle);
  EnableMsi(e, m.address, static_cast<uint16_t>(m.data));
  const bool before = RaiseCounted(gMvHome, gMvOld);
  IrLineFullRow();
  const uint64_t stray0 = OrdLoad64(&gStrayInterrupts);
  gLineMoveOutHook = &MoveOutRaise;
  (void)SccRtRebind(reinterpret_cast<uint64_t>(gMv), gMv->line, 0, 0);
  gLineMoveOutHook = nullptr;
  const uint32_t nv = static_cast<uint32_t>(gMv->vector);
  const uint64_t owner = gMv->owner;
  uint64_t lo = 0, hi = 0;
  const bool read = DmarIrteRead(e, m.handle, &lo, &hi);
  const uint64_t irte_v = (lo >> 16) & 0xFF, irte_d = gX2apic ? lo >> 32 : (lo >> 40) & 0xFF;
  const bool after = RaiseCounted(1, nv);
  WaitMsec(10);
  const uint64_t stray = OrdLoad64(&gStrayInterrupts) - stray0;
  const bool old_free = IrqEntry(gMvHome, gMvOld).handler == nullptr;
  const uint64_t drain = OrdLoad64(&gLineMoveDrainSeq), freed = OrdLoad64(&gLineMoveFreeSeq);
  DisplayString("irq remap selftest: line move: from CPU ");
  DisplayUint64(gMvHome);
  DisplayString(" vector ");
  DisplayUint64(gMvOld);
  DisplayString(", on CPU 1 ");
  DisplayUint64(nv);
  DisplayString(", owner ");
  DisplayUint64(owner);
  DisplayString("; pending there in the move-out ");
  DisplayUint64(gMvPending);
  DisplayString("; entry ");
  DisplayUint64(m.handle);
  DisplayString(" vector ");
  DisplayUint64(irte_v);
  DisplayString(" destination ");
  DisplayUint64(irte_d);
  DisplayString("; taken there before ");
  DisplayUint64(before ? 1 : 0);
  DisplayString(", on CPU 1 after ");
  DisplayUint64(after ? 1 : 0);
  DisplayString("; drain seq ");
  DisplayUint64(drain);
  DisplayString(", free seq ");
  DisplayUint64(freed);
  DisplayString("; old vector free ");
  DisplayUint64(old_free ? 1 : 0);
  DisplayString("; stray ");
  DisplayUint64(stray);
  DisplayString("\n");
  if (gMvPending == 0) DisplayString("irq remap selftest: line move: VOID, no interrupt pending in the move-out\n");
  if (nv == gMvOld) DisplayString("irq remap selftest: line move: VOID, the same vector on both CPUs\n");
  Line(gMvPending == 1 && nv != gMvOld && before && owner == 1 && read && irte_v == nv &&
           irte_d == gCpus[1].lapic_id && after && old_free && drain != 0 && freed > drain && stray == 0,
       kMoveRow);
}
// race: two binders, test threads on CPU 2 and on the last CPU, each bind
// the line (on CPU 1 after the move) kLineRaceBinds times at once; their
// first moves race to take it from CPU 1 (the loser's MoveOutFn answers
// kRetry), and later binds spin waiting on the other's move. The first
// collision is forced (RaceStep), so the row does not depend on how the
// host schedules the two binders. CPU 1's job
// waits with interrupts enabled, answering their calls. At the end each
// CPU's used count is its count before, less the line's vector on its
// owner before, plus the line's vector on its owner after; no bind was
// kept for want of a vector.
constexpr uint64_t kLineRaceBinds = 1000;
static uint64_t gRaceGo = 0, gRaceApDone = 0;
static void RaceAp() {
  IrqRestore(IrqSaveCli() | kRflagsIf);  // TestThreadEntry masked them
  while (OrdLoad64(&gRaceGo) == 0) __asm__ volatile("pause");
  for (uint64_t k = 0; k < kLineRaceBinds; ++k) (void)SccRtRebind(reinterpret_cast<uint64_t>(gMv), gMv->line, 0, 0);
  Xadd64(&gRaceApDone, 1);
}
// The forced collision, through LineRebindSmp's step hook, once per
// binder: the last CPU's binder, at its first MoveOutFn call, says so and
// waits until CPU 2's binder has the line out (moving); CPU 2's, at its
// first call, waits for that word, and after its move-out waits until the
// race has counted a retry and a spin. So the last CPU's MoveOutFn finds
// the line moving (kRetry), and its next try spins on CPU 2's move. A wait
// that never ends leaves the binders not done: the row is BAD.
static uint64_t gRaceAtCall = 0, gRaceOut = 0, gRaceR0 = 0, gRaceM0 = 0;
static uint64_t gRaceArmCall2 = 0, gRaceArmCallLast = 0, gRaceArmOut = 0;
static uint32_t gRaceLast = 0;
static void RaceStep(LineSlot*, uint32_t step) {
  const uint32_t self = ThisCpuIndex();
  if (step == kLineMoveStepCall && self == gRaceLast && Xchg64(&gRaceArmCallLast, 0) != 0) {
    OrdStore64(&gRaceAtCall, 1);
    while (OrdLoad64(&gRaceOut) == 0) __asm__ volatile("pause");
  } else if (step == kLineMoveStepCall && self == 2 && Xchg64(&gRaceArmCall2, 0) != 0) {
    while (OrdLoad64(&gRaceAtCall) == 0) __asm__ volatile("pause");
  } else if (step == kLineMoveStepOut && self == 2 && Xchg64(&gRaceArmOut, 0) != 0) {
    OrdStore64(&gRaceOut, 1);
    while (OrdLoad64(&gLineMoveRetries) == gRaceR0 || OrdLoad64(&gLineMoveWaitSpins) == gRaceM0)
      __asm__ volatile("pause");
  }
}
static const char* const kRaceRow =
    "line race: two binders, retries and spins waiting on another binder's move, the used counts one vector for "
    "the line, none kept";
static void IrLineRaceRow() {
  if (gMv == nullptr || gCpuCount < 4 || gMv->owner != 1) {
    DisplayString("irq remap selftest: line race: VOID, no line on CPU 1 or fewer than 4 CPUs\n");
    Line(false, kRaceRow);
    return;
  }
  uint64_t before[kMaxCpus], kept0 = 0;
  for (uint32_t c = 0; c < gCpuCount; ++c) {
    before[c] = IrqUsed(c);
    kept0 += OrdLoad64(&gCpus[c].line_moves_full);
  }
  const uint64_t owner0 = gMv->owner, r0 = OrdLoad64(&gLineMoveRetries), m0 = OrdLoad64(&gLineMoveWaitSpins);
  const uint32_t b2 = gCpuCount - 1;
  gRaceLast = b2;
  gRaceR0 = r0;
  gRaceM0 = m0;
  OrdStore64(&gRaceArmCall2, 1);
  OrdStore64(&gRaceArmCallLast, 1);
  OrdStore64(&gRaceArmOut, 1);
  gLineMoveStepHook = &RaceStep;
  TestThreadOn(2, &RaceAp);
  TestThreadOn(b2, &RaceAp);
  WaitMsec(10);  // most likely both threads at the go flag
  OrdStore64(&gRaceGo, 1);
  for (int i = 0; i < 40000 && OrdLoad64(&gRaceApDone) < 2; ++i) WaitMsec(1);
  const bool done = OrdLoad64(&gRaceApDone) == 2;
  gLineMoveStepHook = nullptr;
  const uint64_t owner1 = gMv->owner, retries = OrdLoad64(&gLineMoveRetries) - r0,
                 seen = OrdLoad64(&gLineMoveWaitSpins) - m0;
  uint64_t kept1 = 0, wrong = 0;
  DisplayString("irq remap selftest: line race: binds ");
  DisplayUint64(kLineRaceBinds);
  DisplayString(" on CPU 2 and ");
  DisplayUint64(kLineRaceBinds);
  DisplayString(" on CPU ");
  DisplayUint64(b2);
  DisplayString(", both done ");
  DisplayUint64(done ? 1 : 0);
  DisplayString(", retries ");
  DisplayUint64(retries);
  DisplayString(", spins waiting on another binder's move ");
  DisplayUint64(seen);
  DisplayString(", owner before ");
  DisplayUint64(owner0);
  DisplayString(" after ");
  DisplayUint64(owner1);
  DisplayString("; used per CPU before/after");
  for (uint32_t c = 0; c < gCpuCount; ++c) {
    const uint64_t after = IrqUsed(c), want = before[c] - (c == owner0 ? 1 : 0) + (c == owner1 ? 1 : 0);
    if (after != want) ++wrong;
    kept1 += OrdLoad64(&gCpus[c].line_moves_full);
    DisplayString(" ");
    DisplayUint64(before[c]);
    DisplayString("/");
    DisplayUint64(after);
  }
  DisplayString("; kept (target full) ");
  DisplayUint64(kept1 - kept0);
  DisplayString("\n");
  if (retries == 0 || seen == 0)
    DisplayString("irq remap selftest: line race: VOID, no retry or no spin waiting on another binder's move\n");
  Line(done && retries >= 1 && seen >= 1 && wrong == 0 && kept1 == kept0, kRaceRow);
}
#define KRAKEN_IR_LINE_MOVE_ROWS() IrLineMoveRows(); IrLineRaceRow();
#if defined(KRAKEN_IR_LINE_TORN) && KRAKEN_IR_LINE_TORN
// IR_LINE_TORN (ir_selftest_x64.h): the unit's main thread, on the boot
// CPU after the job: a bind of the line (on a binder's CPU after the
// race) from here, with edu's remapping entries cleared in its move-out,
// so that the retarget finds no entry. The refusal ends the unit, so the
// row is judged in the torn path's hook, before it.
#include "runtime_x64.h"  // gKabi, kSccRtRebind, SccTcb

static uint64_t gTornCleared = 0, gTornUsed0 = 0, gTornOwner0 = 0;
static const char* const kTornRow =
    "line torn: edu's entries cleared in the move-out, the bind refused as torn, the binder's vector returned, the "
    "line kept on its owner";

// In MoveOutFn on the line's CPU, interrupts masked (the IOMMU's lock is
// not this CPU's: it holds none in a call).
static void MoveOutTear(LineSlot* s) {
  if (s != gMv) return;
  uint64_t cleared = 0;
  if (DmarClearIrtesAtEnd(gState.edu, &cleared)) gTornCleared = cleared;
}

// On the binder, its vector back and the line no longer moving.
static void TornJudge(LineSlot* s, uint32_t cpu) {
  if (s != gMv) return;
  const uint64_t used = IrqUsed(cpu), owner = s->owner;
  DisplayString("irq remap selftest: line torn: entries cleared ");
  DisplayUint64(gTornCleared);
  DisplayString(", CPU ");
  DisplayUint64(cpu);
  DisplayString(" used before ");
  DisplayUint64(gTornUsed0);
  DisplayString(" after ");
  DisplayUint64(used);
  DisplayString(", owner before ");
  DisplayUint64(gTornOwner0);
  DisplayString(" after ");
  DisplayUint64(owner);
  DisplayString(", moving ");
  DisplayUint64(OrdLoad64(&s->moving));
  DisplayString("\n");
  Line(gTornCleared >= 1 && used == gTornUsed0 && owner == gTornOwner0 && OrdLoad64(&s->moving) == 0, kTornRow);
}

KRAKEN_SCC_ABI void IrTornMain(SccTcb*, const SccStartBlock*) {
  using RebindFn = KRAKEN_SCC_ABI LineClosure (*)(uint64_t, uint64_t, uint64_t, uint64_t);
  using ExitFn = KRAKEN_SCC_ABI void (*)(uint64_t);
  auto rebind = reinterpret_cast<RebindFn>(const_cast<void*>(gKabi.routine[kSccRtRebind]));
  auto exit_process = reinterpret_cast<ExitFn>(const_cast<void*>(gKabi.routine[kSccRtExitProcess]));
  const uint32_t self = ThisCpuIndex();
  if (gMv == nullptr || gMv->route != kLineIrte || gMv->owner == self) {
    DisplayString("irq remap selftest: line torn: VOID, no remapped line on another CPU\n");
    Line(false, kTornRow);
    exit_process(1);
  }
  gTornOwner0 = gMv->owner;
  gTornUsed0 = IrqUsed(self);
  gLineMoveTornHook = &TornJudge;
  gLineMoveOutHook = &MoveOutTear;
  (void)rebind(reinterpret_cast<uint64_t>(gMv), gMv->line, 0, 0);  // ends the unit when torn
  DisplayString("irq remap selftest: line torn: the bind returned\n");
  Line(false, kTornRow);
  exit_process(1);
}
#endif
#else
#define KRAKEN_IR_LINE_MOVE_ROWS()
#endif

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
  DisplayUint64(Count(to, vector));
  DisplayString("\n");
  Line(rewritten && where == to + 1 && Count(to, vector) == count && PollDmarFaults("irq remap selftest") == 0, what);
}

static void IrToApJob() {
  IrqRestore(IrqSaveCli() | kRflagsIf);  // TestThreadEntry masked them
  const uint64_t failures_before = gFailures;
  const PciFunctionId e = gState.edu;
  const uint32_t ap = gCpuCount - 1, here = ThisCpuIndex();
  const uint32_t vector = gIrApVector, vector_here = gIrApVectorHere;
  DmarMsiMessage m = DevMemRemapInterrupt(e, static_cast<uint8_t>(vector), gCpus[ap].lapic_id);
  EnableMsi(e, m.address, static_cast<uint16_t>(m.data));
  OrdStore32(&gToApWhere, 0);
  IrToApRaise(vector, ap, 1, m.remapped && m.handle == 2 && ap > here,
              "edu through entry 2 to the last CPU: taken there once, no fault");
  // The move to CPU 1 re-targets vector and destination together, as a
  // line's move does; the move back takes the first vector again.
  OrdStore32(&gToApWhere, 0);
  IrToApRaise(vector_here, here, 1,
              vector_here != 0 && DevMemRetargetIrte(e, m.handle, gCpus[here].lapic_id, static_cast<uint8_t>(vector_here)),
              "edu through entry 2 moved to CPU 1: taken there once, no fault");
  OrdStore32(&gToApWhere, 0);
  IrToApRaise(vector, ap, 2, DevMemRetargetIrte(e, m.handle, gCpus[ap].lapic_id, static_cast<uint8_t>(vector)),
              "edu through entry 2 moved back to the last CPU: taken there once, no fault");
  KRAKEN_IR_LINE_MOVE_ROWS()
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
  // IR_LINE_MOVE: the race row's 2,000 binds take longer under emulation.
  const int bound = KRAKEN_IR_LINE_MOVE_ON ? 60000 : 10000;
  for (int i = 0; i < bound && OrdLoad32(&gIrApDone) == 0; ++i) WaitMsec(1);
  if (OrdLoad32(&gIrApDone) == 0) DisplayString("irq remap selftest: entry 2 rows did not end\n");
}
#endif
