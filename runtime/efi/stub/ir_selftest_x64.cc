// Kraken EFI stub, x86-64: the interrupt remapping self-test
// (ir_selftest_x64.h). Section numbers are the VT-d specification's (rev.
// 4.1); edu's registers are QEMU's (hw/misc/edu.c, docs/specs/edu.rst).

#include "ir_selftest_x64.h"

#include "debug.h"
#include "dmar_x64.h"
#include "irq_x64.h"
#include "ord_x64.h"  // CfgRead16/32, CfgWrite16Readback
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
  uint64_t bar;               // edu's BAR 0, mapped uncached
  uint64_t page;              // mode 1: mapped read-only for edu, the 20h case's data;
                              // mode 3: mapped for no one, kPagePattern
  uint32_t owner_vector, edu_vector;
  DmarMsiMessage owner_msg, edu_msg;
};
State gState;
uint64_t gFailures = 0;

KRAKEN_SCC_ABI void Counted(uint64_t, uint64_t) {}  // IrqDispatch counts

uint64_t Count(uint32_t vector) {
  return __atomic_load_n(&gIrqVectors[vector].count, __ATOMIC_RELAXED);
}

template <typename T>
volatile T* EduReg(uint64_t r) {
  return reinterpret_cast<volatile T*>(gState.bar + r);
}
uint32_t EduRead32(uint64_t r) { return *EduReg<uint32_t>(r); }
uint64_t EduRead64(uint64_t r) { return *EduReg<uint64_t>(r); }
void EduWrite32(uint64_t r, uint32_t v) { *EduReg<uint32_t>(r) = v; }
void EduWrite64(uint64_t r, uint64_t v) { *EduReg<uint64_t>(r) = v; }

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
  *reinterpret_cast<volatile uint32_t*>(gState.page) = kPagePattern;
  StartBusMastering(e.segment, e.bus, e.dev, e.fn);
  uint32_t eax, ebx, ecx, edx;
  __cpuid(1, eax, ebx, ecx, edx);
  uint8_t apic = ebx >> 24;
  gState.edu_vector = IrqAllocate(&Counted, 0);
  gState.edu_msg = DmarRemapInterrupt(e, gState.edu_vector, apic);
  if (!gState.edu_msg.remapped || gState.edu_msg.handle != 0) {
    DisplayString("irq remap selftest: entry 0 not given (remapping off?)\n");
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
    uint32_t word = *reinterpret_cast<volatile uint32_t*>(gState.page);
    Line(done && word == kPagePattern && n >= 1 && delivered(1),
         "edu's DMA under a blocking unit: blocked, fault (no context entry)");
  }
  EnableMsi(e, gState.edu_msg.address, static_cast<uint16_t>(gState.edu_msg.data));
  RaiseAndWait();
  Line(delivered(2) && PollDmarFaults("irq remap selftest") == 0,
       "edu through its entry again: delivered, no fault");
}

}  // namespace

void IrRemapSelfTestSetup(bool have, const PciFunctionId& owner) {
  gState = {};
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
  *reinterpret_cast<volatile uint32_t*>(gState.page) = 0x00010000u;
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
    DisplayString("irq remap selftest: entries 0 and 1 not given (remapping off?)\n");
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
  DisplayString("irq remap selftest: done, failures ");
  DisplayUint64(gFailures);
  DisplayString("\n");
}
