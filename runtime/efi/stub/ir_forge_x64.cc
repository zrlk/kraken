// Kraken EFI stub, x86-64: the interrupt remapping forge (ir_forge_x64.h).
// Section numbers are the VT-d specification's (rev. 4.1); the RTL8168's
// registers are Linux r8169's names (TxPoll 38h: FSWInt bit 0; IntrMask
// 3Ch, IntrStatus 3Eh: SWInt bit 8, PCSTimeout bit 14; TCTR 48h, the
// timer's count, which a write restarts; TimerInt 58h: PCSTimeout when TCTR
// reaches it, 0 off; ChipCmd 37h: reset bit 4); edu's are QEMU's
// (hw/misc/edu.c).

#include "ir_forge_x64.h"

#include "debug.h"
#include "irq_x64.h"
#include "ord_cpu_x64.h"  // IrqEnable
#include "ord_x64.h"  // CfgRead16/32, CfgWrite16Readback, MmioReadAt, MmioWriteAt
#include "x64.h"

void WaitMsec(uint64_t msecs);  // stub_x64.cc

#if KRAKEN_IR_SELFTEST != 2
#error "build with runtime/efi/build.sh IR_SELFTEST=2"
#endif

namespace {

constexpr uint64_t kRtlChipCmd = 0x37, kRtlTxPoll = 0x38, kRtlIntrMask = 0x3C;
constexpr uint64_t kRtlIntrStatus = 0x3E, kRtlTctr = 0x48, kRtlTimerInt = 0x58;
constexpr uint8_t kRtlReset = 0x10, kRtlFswInt = 0x01;
constexpr uint16_t kRtlSwInt = 0x0100, kRtlPcsTimeout = 0x4000;
constexpr uint64_t kEduStatus = 0x24, kEduRaise = 0x60, kEduLower = 0x64;
constexpr uint64_t kReasonCompat = 0x25, kReasonSource = 0x26;
// How long the summary screen stays up before the unit runs.
constexpr uint32_t kHoldSeconds = 60;

struct State {
  bool ready;
  bool rtl;  // the forger is an RTL8168, else edu
  PciFunctionId victim, forger;
  uint64_t bar;  // the forger's registers, mapped uncached
  DmarMsiMessage victim_msg, own_msg;
  uint32_t victim_vector, own_vector, compat_vector;
  uint8_t apic;
};
State gState;
uint64_t gFailures = 0;
// The case lines, kept for the summary screen, with the faults of each
// case's poll: how many, and the first one's record (hi, lo).
struct CaseLine {
  const char* what;
  bool ok;
  uint64_t faults, hi, lo;
};
CaseLine gLines[8];
uint64_t gLineCount = 0;
// The last poll's faults and first record (Poll).
uint64_t gPolled = 0, gPolledHi = 0, gPolledLo = 0;

uint64_t Poll() {
  gPolled = PollDmarFaults("irq forge");
  const DmarReport& r = DmarResults();
  gPolledHi = gPolled != 0 ? r.last[0][0] : 0;
  gPolledLo = gPolled != 0 ? r.last[0][1] : 0;
  return gPolled;
}

KRAKEN_SCC_ABI void Counted(uint64_t, uint64_t) {}  // IrqDispatch counts

uint64_t Count(uint32_t vector) {
  return OrdLoad64(&IrqEntry(ThisCpuIndex(), vector).count);  // the forger aims at this CPU (the BSP)
}

// The forger's register at offset r: one MmioReadAt / MmioWriteAt (ord_x64.h)
// of type T's width.
template <typename T>
T RegRead(uint64_t r) {
  return MmioReadAt<T>(gState.bar + r);
}
template <typename T>
void RegWrite(uint64_t r, T v) {
  MmioWriteAt<T>(gState.bar + r, v);
}

uint64_t Sid(const PciFunctionId& f) {
  return uint64_t{f.bus} << 8 | uint64_t{f.dev} << 3 | f.fn;
}

void DisplayBdf(const PciFunctionId& f) {
  DisplayHex(f.bus, 2);
  DisplayString(":");
  DisplayHex(f.dev, 2);
  DisplayString(".");
  DisplayHex(f.fn, 1);
}

// Makes the forger send the message its MSI capability holds, then waits
// 10 ms with interrupts enabled.
void Trigger() {
  if (gState.rtl) {
    // Two triggers, either of which raises the message (one message:
    // the chip sends again only after IntrStatus is acknowledged): a forced
    // software interrupt, and the timer about 1 ms on.
    RegWrite<uint16_t>(kRtlIntrStatus, 0xFFFF);  // write 1 to clear
    RegWrite<uint16_t>(kRtlIntrMask, kRtlSwInt | kRtlPcsTimeout);
    RegWrite<uint32_t>(kRtlTimerInt, 0x20000);
    RegWrite<uint32_t>(kRtlTctr, 0);
    RegWrite<uint8_t>(kRtlTxPoll, kRtlFswInt);
    (void)RegRead<uint16_t>(kRtlIntrStatus);  // the writes are done
  } else {
    RegWrite<uint32_t>(kEduRaise, 1);
    RegWrite<uint32_t>(kEduLower, 1);
    (void)RegRead<uint32_t>(kEduStatus);
  }
  IrqEnable();
  WaitMsec(10);
  disable_interrupts();
  if (gState.rtl) {
    RegWrite<uint16_t>(kRtlIntrMask, 0);
    RegWrite<uint32_t>(kRtlTimerInt, 0);
    RegWrite<uint16_t>(kRtlIntrStatus, 0xFFFF);
  }
}

void Line(bool ok, const char* what) {
  DisplayString("irq forge: ");
  DisplayString(what);
  DisplayString(ok ? ": ok\n" : ": BAD\n");
  if (!ok) gFailures = gFailures + 1;
  if (gLineCount < 8) {
    gLines[gLineCount] = {what, ok, gPolled, gPolledHi, gPolledLo};
    gLineCount = gLineCount + 1;
  }
}

// Sends `address`/`data` from the forger; true if it raised no vector and
// left exactly one fault with this reason from the forger (and, for 26h,
// the victim's handle as its index).
bool Blocked(uint32_t address, uint32_t data, uint64_t reason) {
  uint64_t v = Count(gState.victim_vector), o = Count(gState.own_vector);
  uint64_t c = Count(gState.compat_vector);
  EnableMsi(gState.forger, address, static_cast<uint16_t>(data));
  Trigger();
  uint64_t n = Poll();
  uint64_t hi = gPolledHi, lo = gPolledLo;
  bool index_ok = reason != kReasonSource || (lo >> 48) == gState.victim_msg.handle;
  return n == 1 && ((hi >> 32) & 0xFF) == reason && (hi & 0xFFFF) == Sid(gState.forger) &&
         index_ok && Count(gState.victim_vector) == v && Count(gState.own_vector) == o &&
         Count(gState.compat_vector) == c;
}

// The forger through its own entry: one interrupt on its vector, no fault.
bool Delivered() {
  uint64_t o = Count(gState.own_vector);
  EnableMsi(gState.forger, gState.own_msg.address, static_cast<uint16_t>(gState.own_msg.data));
  Trigger();
  return Poll() == 0 && Count(gState.own_vector) == o + 1;
}

// The first function other than `victim` with this vendor and device id
// (the dword at offset 0), on any bus; false if none.
bool FindOther(uint32_t id, const PciFunctionId& victim, PciFunctionId* out) {
  for (uint32_t bus = 0; bus < 256; ++bus) {
    for (uint8_t dev = 0; dev < 32; ++dev) {
      for (uint8_t fn = 0; fn < 8; ++fn) {
        uint64_t cfg = EcamFunction(victim.segment, static_cast<uint8_t>(bus), dev, fn);
        if (cfg == 0) continue;
        uint32_t v = CfgRead32(reinterpret_cast<volatile uint32_t*>(cfg));
        if (fn == 0 && (v & 0xFFFF) == 0xFFFF) break;
        if (v != id) continue;
        if (bus == victim.bus && dev == victim.dev && fn == victim.fn) continue;
        *out = {victim.segment, static_cast<uint8_t>(bus), dev, fn};
        return true;
      }
    }
  }
  return false;
}

}  // namespace

void IrForgeSetup(const PciFunctionId& victim, const DmarMsiMessage& message, uint32_t vector) {
  gState = {};
  gState.victim = victim;
  gState.victim_msg = message;
  gState.victim_vector = vector;
  DisplayString("irq forge: setup\n");
  if (!message.remapped) {
    DisplayString("irq forge: the victim's message is not remapped (remapping OFF)\n");
    return;
  }
  PciFunctionId& f = gState.forger;
  if (FindOther(0x816810ECu, victim, &f)) {
    gState.rtl = true;
  } else if (!FindOther(0x11E81234u, victim, &f)) {
    DisplayString("irq forge: no forger: no second 10ec:8168 and no edu (1234:11e8)\n");
    return;
  }
  if (DmarCoveringUnitBase(f) != DmarCoveringUnitBase(victim)) {
    DisplayString("irq forge: the forger is under another remapping unit than the victim\n");
    return;
  }
  if (FindCapability(f, 0x05) == 0) {
    DisplayString("irq forge: the forger has no MSI capability\n");
    return;
  }
  uint64_t cfg = EcamFunction(f.segment, f.bus, f.dev, f.fn);
  if (gState.rtl) {
    // BAR 2: 64-bit memory, as the firmware placed it.
    gState.bar = (CfgRead32(reinterpret_cast<volatile uint32_t*>(cfg + 0x18)) & ~0xFull) |
                 uint64_t{CfgRead32(reinterpret_cast<volatile uint32_t*>(cfg + 0x1C))} << 32;
  } else {
    gState.bar = CfgRead32(reinterpret_cast<volatile uint32_t*>(cfg + 0x10)) & ~0xFull;
  }
  if (gState.bar == 0) {
    DisplayString("irq forge: the forger's registers are not assigned\n");
    return;
  }
  MapDeviceRegisters(gState.bar, gState.bar + 4096);
  auto* command = reinterpret_cast<volatile uint16_t*>(cfg + 4);
  CfgWrite16Readback(command, static_cast<uint16_t>(CfgRead16(command) | 2));  // memory decoding on
  if (gState.rtl) {
    // A reset stops whatever DMA the firmware's driver left running (its
    // rings) and clears IntrMask; up to 100 ms.
    RegWrite<uint8_t>(kRtlChipCmd, kRtlReset);
    for (int i = 0; i < 100 && (RegRead<uint8_t>(kRtlChipCmd) & kRtlReset); ++i) WaitMsec(1);
    RegWrite<uint16_t>(kRtlIntrMask, 0);
    RegWrite<uint16_t>(kRtlIntrStatus, 0xFFFF);
  }
  // An MSI is a memory write: bus mastering on. The forger has no context
  // entry, so any DMA of its own is blocked (and faults).
  StartBusMastering(f.segment, f.bus, f.dev, f.fn);
  uint32_t eax, ebx, ecx, edx;
  __cpuid(1, eax, ebx, ecx, edx);
  gState.apic = static_cast<uint8_t>(ebx >> 24);
  gState.own_vector = IrqAllocate(ThisCpuIndex(), &Counted, 0);
  gState.compat_vector = IrqAllocate(ThisCpuIndex(), &Counted, 1);
  if (gState.own_vector == 0 || gState.compat_vector == 0) {
    DisplayString("irq forge: no device vector left\n");
    return;
  }
  gState.own_msg = DmarRemapInterrupt(f, static_cast<uint8_t>(gState.own_vector), gState.apic);
  if (gState.own_msg.refused) {
    DisplayString("irq forge: no interrupt remapping entry left\n");
    return;
  }
  DisplayString("irq forge: forger ");
  DisplayString(gState.rtl ? "rtl8168 " : "edu ");
  DisplayBdf(f);
  DisplayString(", registers at ");
  DisplayUint64(gState.bar);
  DisplayString("; victim ");
  DisplayBdf(victim);
  DisplayString(" handle ");
  DisplayUint64(message.handle);
  DisplayString(" vector ");
  DisplayUint64(vector);
  DisplayString("\n");
  gState.ready = true;
}

void IrForgeRun() {
  DisplayString("irq forge: start\n");
  if (!gState.ready) {
    gPolled = 0;
    Line(false, "not set up (the lines above say why)");
  } else {
    Line(Delivered(), "control: forger through its own entry: delivered, no fault");
    Line(Blocked(gState.victim_msg.address, gState.victim_msg.data, kReasonSource),
         "forger with the victim's handle: blocked, fault 26h");
    Line(Blocked(0xFEE00000u | uint32_t{gState.apic} << 12, gState.compat_vector,
                 kReasonCompat),
         "forger in compatibility format: blocked, fault 25h");
    Line(Delivered(), "control again: delivered, no fault");
    // The forger sends nothing more: MSI off, bus mastering off.
    uint64_t cfg = EcamFunction(gState.forger.segment, gState.forger.bus, gState.forger.dev,
                                gState.forger.fn);
    uint8_t cap = FindCapability(gState.forger, 0x05);
    auto* control = reinterpret_cast<volatile uint16_t*>(cfg + cap + 2);
    CfgWrite16Readback(control, static_cast<uint16_t>(CfgRead16(control) & ~1u));
    auto* command = reinterpret_cast<volatile uint16_t*>(cfg + 4);
    CfgWrite16Readback(command, static_cast<uint16_t>(CfgRead16(command) & ~4u));
  }
  DisplayString("irq forge: done, failures ");
  DisplayUint64(gFailures);
  DisplayString("\n");
  // The summary screen, for a photograph.
  DisplayClear(DisplayRows(2) >= 20 ? 2 : 1);
  DisplayString("KRAKEN IRQ REMAP FORGE\n");
  DmarSummary();
  if (gState.ready) {
    DisplayString("victim ");
    DisplayBdf(gState.victim);
    DisplayString(" handle ");
    DisplayUint64(gState.victim_msg.handle);
    DisplayString(", forger ");
    DisplayString(gState.rtl ? "rtl8168 " : "edu ");
    DisplayBdf(gState.forger);
    DisplayString(" handle ");
    DisplayUint64(gState.own_msg.handle);
    DisplayString("\n");
  }
  // Each case with its faults: how many, and the first one's reason,
  // source and interrupt index (hex); no index for 25h, whose fault info
  // is undefined (11.4.7.6, FI).
  for (uint64_t i = 0; i < gLineCount; ++i) {
    const CaseLine& l = gLines[i];
    DisplayString(l.ok ? "ok  " : "BAD ");
    DisplayString(l.what);
    DisplayString("\n    faults ");
    DisplayUint64(l.faults);
    if (l.faults != 0) {
      DisplayString(", first: reason ");
      DisplayUint64((l.hi >> 32) & 0xFF);
      DisplayString(" source ");
      DisplayHex((l.hi >> 8) & 0xFF, 2);
      DisplayString(":");
      DisplayHex((l.hi >> 3) & 0x1F, 2);
      DisplayString(".");
      DisplayHex(l.hi & 7, 1);
      if (((l.hi >> 32) & 0xFF) != kReasonCompat) {
        DisplayString(" index ");
        DisplayUint64(l.lo >> 48);
      }
    }
    DisplayString("\n");
  }
  if (gState.ready && gLineCount != 0 && !gLines[0].ok) {
    DisplayString("the control failed: the forger raised nothing, so the forge lines prove "
                  "nothing\n");
  }
  DisplayString(gFailures == 0 ? "FORGE PASS\n" : "FORGE FAIL\n");
  for (uint32_t left = kHoldSeconds; left > 0; --left) {
    DisplayString("\runit runs in ");
    DisplayUint64(left / 10);
    DisplayUint64(left % 10);
    DisplayString(" s ");
    WaitMsec(1000);
  }
  DisplayString("\n");
}
