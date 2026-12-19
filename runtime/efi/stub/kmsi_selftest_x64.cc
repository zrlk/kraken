// Kraken EFI stub, x86-64: the K-MSI self-test (build.sh KMSI_SELFTEST=1;
// devmem_x64.h, KmsiSelfTest). Untrusted test code.
//
// It runs at boot, once the devices have their start owners, on the window
// package's function (FNPKG_FUNCTION) and its line, with the storm bound in
// enforce mode, as the root (the boot path's HOME). The cases whose
// expected outcome is a unit fault are KMSI_END builds, one per image, run
// after the others. Without an END the self-test halts after its summary
// line: the function's interrupt remapping entries are cleared by the
// teardowns here, so the unit does not run.

#include "debug.h"
#include "devmem_x64.h"
#include "dmar_x64.h"
#include "domain_x64.h"  // DomRoot, DomNameOf
#include "irq_x64.h"     // LineStormCount
#include "line_x64.h"
#include "pci.h"
#include "pci_x64.h"
#include "runtime_x64.h"
#include "stub.h"  // memset
#include "x64.h"
#include "x64_mmu.h"  // AllocatePages

#if !(defined(KRAKEN_LINE_STORM_LIMIT) && KRAKEN_LINE_STORM_LIMIT) || !KRAKEN_LINE_STORM_ENFORCE || \
    !(defined(KRAKEN_FNPKG_FUNCTION) && KRAKEN_FNPKG_FUNCTION) || !KRAKEN_DOMAINS_K6
#error "build with runtime/efi/build.sh: KMSI_SELFTEST needs LINE_STORM=enforce, FNPKG_FUNCTION and DOMAINS_K6"
#endif
#ifndef KRAKEN_KMSI_END
#define KRAKEN_KMSI_END 0
#endif

// stub_x64.cc: the window package's function, device object, line and message.
bool KmsiFunction(PciFunctionId* f, uint64_t* dev, LineSlot** line, DmarMsiMessage* m);

namespace {

uint64_t gFailures = 0;

void Check(bool ok, const char* what) {
  DisplayString("kmsi: ");
  DisplayString(what);
  DisplayString(ok ? ": ok\n" : ": FAILED\n");
  if (!ok) ++gFailures;
}

// The code the test binds: never run as a handler while it is bound with
// interrupts masked; a wake taken after the test finds code 0 or this.
KRAKEN_SCC_ABI void Nop(uint64_t, uint64_t) {}

PciFunctionId gF;
uint64_t gDev = 0, gSlot = 0, gLine = 0, gCode = 0;
uint8_t gCap = 0;
LineSlot* gS = nullptr;
// Whether the line's closure is (code, env), read in one 16-byte load
// (Load16, ord_x64.asm), the access LineEntry and LineSwapClosure use.
bool ClosureIs(uint64_t code, uint64_t env) {
  uint64_t c, e;
  Load16(reinterpret_cast<uint64_t>(gS->closure), &c, &e);
  return c == code && e == env;
}
LineClosure gProbeRebind = {1, 1};

bool MsiOn() { return (PciRead16(gF, gCap + 2) & kPCIMSIEnable) != 0; }

// Deliveries on the line as IrqDispatch counts them, n times. After a
// rebind the first is taken as rebind's own wake (not counted): the test
// runs with interrupts masked, so that wake is still pending in the IRR.
void Deliver(uint64_t n) {
  for (uint64_t i = 0; i < n; ++i) LineStormCount(gS->vector);
}

// After a teardown: the device back to the root, bus mastering and MSI on
// again (the message as at boot; its remapping entry stays cleared, and the
// function sends nothing here).
void Restore(const DmarMsiMessage& m, uint64_t root) {
  bool ok = DevMemReturn(gDev, root);
  StartBusMastering(gF.segment, gF.bus, gF.dev, gF.fn);
  MsiState s = EnableMsi(gF, m.address, static_cast<uint16_t>(m.data));
  Check(ok && !DevMemIsTorn(gDev) && (s.control & kPCIMSIEnable) != 0,
        "restore: returned to the root, bus mastering and MSI on again");
}

// The teardown probe of t3c (order 2): the re-arm runs between teardown's
// step 2a and its TORN store, so its read of TORN sees it clear.
void TeardownProbe(uint64_t d) {
  if (d != gDev) return;
  gDevMemTeardownProbe = nullptr;
  gProbeRebind = SccRtRebind(gSlot, gLine, gCode, 0x33);
}

#if KRAKEN_KMSI_END == 1 || KRAKEN_KMSI_END == 2
// END rearm_race / bind_race: the gate probe tears the device down after
// rebind's gate passed, before its swap and re-arm.
void GateProbe(uint64_t d) {
  if (d != gDev) return;
  gDevMemGateProbe = nullptr;
  DisplayString(DevMemTeardown(d) ? "kmsi: END probe: torn down inside the gate window\n"
                                  : "kmsi: END probe: teardown FAILED\n");
}
#endif

}  // namespace

void KmsiSelfTest() {
  DisplayString("kmsi: start\n");
  DmarMsiMessage m;
  if (!KmsiFunction(&gF, &gDev, &gS, &m)) {
    DisplayString("kmsi: setup FAILED: no window function with a line\n");
    return;
  }
  uint64_t rflags;
  __asm__ volatile("pushfq\n  popq %0\n  cli" : "=r"(rflags)::"memory");
  const uint64_t root = DomNameOf(DomRoot());
  // A TCB of the test's own (%fs: self and the routine's return word), so
  // that a unit fault (an END case, or a negative control) has its frame;
  // the HOME stays the root's (not a slot thread's TCB: the boot path's).
  auto* tcb = reinterpret_cast<SccTcb*>(AllocatePages(1));
  memset(tcb, 0, 4096);
  static uint64_t ret_word = 0;
  reinterpret_cast<uint64_t*>(tcb)[0] = reinterpret_cast<uint64_t>(tcb);  // SccTcb::self
  tcb->gprs.rsp = reinterpret_cast<uint64_t>(&ret_word);
  wrmsr(kFsBaseMSR, reinterpret_cast<uint64_t>(tcb));
  gSlot = reinterpret_cast<uint64_t>(gS);
  gLine = gS->line;
  gCap = FindCapability(gF, kPCICapabilityMSI);
  gCode = reinterpret_cast<uint64_t>(&Nop);
  LineAllowCode(gCode, gCode + 1);
  Check(gCap != 0 && MsiOn() && DevMemOwner(gDev) == root && !DevMemIsTorn(gDev),
        "setup: MSI on, the device the root's, OWNED");

  // t6: the limit is only lowered, and a lowered limit masks sooner.
  Check(LineLowerStormLimit(gS, 8), "t6: the limit lowered to 8");
  Check(!LineLowerStormLimit(gS, 9), "t6: a raise to 9 refused");
  Check(!LineLowerStormLimit(gS, 0), "t6: a limit of 0 refused");
  Deliver(8);
  Check(MsiOn(), "t6: 8 deliveries in one window: not masked");
  Deliver(1);
  Check(!MsiOn(), "t6: the 9th masks the line: MSI Enable reads 0");
  Check((PciRead16(gF, 4) & kPCICommandInterruptDisable) != 0,
        "t6: Interrupt Disable reads 1 while masked (no INTx in its place)");

  // t4b: the returned closure passed back as it is (bit 63 set) binds and
  // re-arms; the next result has bit 63 clear.
  LineClosure r = SccRtRebind(gSlot, gLine, gCode | kLineStormMaskedBit, 0x77);
  Check(r.code == kLineStormMaskedBit && r.env == 0, "t4b: rebind returns bit 63 after the mask");
  Check(ClosureIs(gCode, 0x77), "t4b: bound without bit 63");
  Check(MsiOn(), "t4b: re-armed: MSI Enable reads 1");
  r = SccRtRebind(gSlot, gLine, gCode, 0x78);
  Check(r.code == gCode && r.env == 0x77, "t4b: no mask since: bit 63 clear");

  // t3: teardown of the bound line's device.
  Check(DevMemTeardown(gDev), "t3: teardown");
  Check(!MsiOn(), "t3: MSI Enable reads 0");
  Check(!BusMasteringOn(gF), "t3: bus mastering off");
  Check(ClosureIs(0, 0), "t3: the line unbound: closure {0, 0}");
  Check(DevMemIsTorn(gDev), "t3: TORN");
  Restore(m, root);

  // t3c order 2: the line masked, then a re-arm between teardown's step 2a
  // and its TORN store; steps 2b and 3b must leave MSI off and the line
  // unbound.
  r = SccRtRebind(gSlot, gLine, gCode, 0);
  Deliver(1 + 8);
  Check(MsiOn(), "t5w: rebind's wake not counted: 1 + 8 deliveries, not masked");
  Deliver(1);
  Check(!MsiOn(), "t3c-2: masked");
  gProbeRebind = {1, 1};
  gDevMemTeardownProbe = &TeardownProbe;
  Check(DevMemTeardown(gDev), "t3c-2: teardown");
  gDevMemTeardownProbe = nullptr;
  Check((gProbeRebind.code & kLineStormMaskedBit) != 0, "t3c-2: the re-arm ran inside teardown (bit 63 returned)");
  Check(!MsiOn(), "t3c-2: MSI Enable reads 0 after teardown");
  Check(ClosureIs(0, 0), "t3c-2: closure {0, 0} after teardown");
  Restore(m, root);

  DisplayString("kmsi: done, failures ");
  DisplayUint64(gFailures);
  DisplayString("\n");

#if KRAKEN_KMSI_END == 0
  for (;;) __asm__ volatile("cli; hlt");
#else
#if KRAKEN_KMSI_END == 1
  // rearm_race: masked; teardown inside the gate window; the re-arm's read
  // of TORN must undo its write and clear the closure.
  r = SccRtRebind(gSlot, gLine, gCode, 0);
  Deliver(1 + 9);  // rebind's wake, then 9 > the limit of 8
  DisplayString(!MsiOn() ? "kmsi: END rearm_race: masked, teardown between rebind's gate and its re-arm; "
                           "expected: its unit fault\n"
                         : "kmsi: END rearm_race: setup FAILED\n");
  gDevMemGateProbe = &GateProbe;
#elif KRAKEN_KMSI_END == 2
  // bind_race: not masked; teardown inside the gate window; the read of
  // TORN after the swap must clear the closure.
  DisplayString(MsiOn() ? "kmsi: END bind_race: teardown between rebind's gate and its swap; expected: its "
                          "unit fault\n"
                        : "kmsi: END bind_race: setup FAILED\n");
  gDevMemGateProbe = &GateProbe;
#elif KRAKEN_KMSI_END == 3
  // torn_rearm: masked, then torn down; a re-arm must stop at the gate.
  r = SccRtRebind(gSlot, gLine, gCode, 0);
  Deliver(1 + 9);  // rebind's wake, then 9 > the limit of 8
  bool ready = !MsiOn() && DevMemTeardown(gDev) && DevMemIsTorn(gDev);
  DisplayString(ready ? "kmsi: END torn_rearm: rebind with code != 0 on a masked TORN device; expected: its "
                        "unit fault at the gate\n"
                      : "kmsi: END torn_rearm: setup FAILED\n");
#endif
  r = SccRtRebind(gSlot, gLine, gCode, 0);
  DisplayString("kmsi: END rebind returned: FAIL ");
  DisplayUint64(r.code);
  DisplayString(", MSI control ");
  DisplayHex(PciRead16(gF, gCap + 2), 4);
  DisplayString("\n");
  for (;;) __asm__ volatile("cli; hlt");
#endif
  (void)rflags;
}
