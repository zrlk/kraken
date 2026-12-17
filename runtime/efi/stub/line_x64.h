/*
 * Kraken EFI stub, x86-64: interrupt lines, native (WeakCore's binding
 * start without its line threads). A line is one device vector of a
 * function handed to the unit (the RTL8168's MSI or MSI-X entry 0). Each
 * line has a slot record made at boot (WeakCore's mkSlot): the bind lock,
 * the bound closure (code, env), the vector and the CPU that takes it.
 *
 * The unit binds a handler with scc_rt_rebind (slot 17, SccRtRebind): on
 * the slot's CPU, with interrupts masked, it takes the lock, exchanges the
 * closure in one aligned 16-byte store, releases the lock, and then wakes
 * the line: a self-IPI on the line's vector, so the new handler runs once
 * through the interrupt path as soon as interrupts are unmasked again.
 *
 * At interrupt time (LineEntry, entry.asm) the closure is read with one
 * aligned 16-byte load, without the lock (WeakCore: the interrupt-time
 * routine need not take it), and code(env) is called with the System V
 * convention: rdi = env, rsp 16-byte aligned at the call, DF = 0, IF = 0,
 * on IST 1, on the line's CPU. Every general register and the whole
 * extended state (XSAVE) of the interrupted code are kept around it: scc
 * names no callee-saved register on x86-64, and VEX code would clear the
 * upper halves of the ymm registers. A closure with code 0 (the initial
 * one, {0, 0}) runs nothing. The EOI follows (InterruptStub).
 *
 * What a handler may do: read and write its env's cells and the shared
 * registers it holds, and call unpark (slot 4) and abort (slot 5). Any
 * other kernel routine ends the unit (runtime_x64.h, KRAKEN_KABI_GUARD),
 * and so does any exception in it (TrapStub; exceptions run on their own
 * IST, so the handler's frames on IST 1 stay whole for the report). Handlers do not nest:
 * an interrupt of the same vector during a run is taken after the EOI, and
 * the handler runs again.
 *
 * No collector scans the slots: when a collector runs, line slots must
 * become roots (their env words). None frees memory today.
 *
 * The timer line (TIMER_LINE_US=P, build.sh):
 * a line with no device, made at boot when P != 0, owned by the BSP, and
 * handed to the unit as the last (slot, line) pair of a version 4 or 5
 * start block. While it is bound (rebind with code != 0) its entry is in
 * the owner's deadline queue (thread_x64.h) and each expiry wakes the line
 * as rebind does, with a self-IPI on its vector, so the handler runs
 * through LineEntry like any line's, about every P microseconds; a period
 * that has passed unseen is skipped, never caught up, so P times the runs
 * never exceeds the time that went by. Rebind with code 0 takes the entry
 * out: an unbound timer line causes no interrupt. Its runs are a unit's
 * time source (a runtime property: no proved statement depends on it).
 */
#ifndef KRAKEN_EFI_LINE_X64_H_
#define KRAKEN_EFI_LINE_X64_H_

#include <stddef.h>  // clang's own header: offsetof
#include <stdint.h>  // clang's own header

#include "runtime_x64.h"  // KRAKEN_SCC_ABI
#if defined(KRAKEN_THREADS_SMP) && KRAKEN_THREADS_SMP
#include "ord_x64.h"   // OrdLoad64: LineStormCount's read of moving
#include "pci_x64.h"   // PciFunctionId: a line's route
#include "x64_mmu.h"   // AllocatePages: the APs' save areas
#endif

constexpr uint64_t kLineSlotMagic = 0x31454e494c434353ull;  // "SCCLINE1"

struct alignas(64) LineSlot {
  uint64_t magic;   // kLineSlotMagic once made
  uint64_t lock;    // the bind lock: 0 free, 1 held
  alignas(16) uint64_t closure[2];  // code, env: one 16-byte access
  uint64_t vector;  // the line's vector
  uint64_t owner;   // the dense index (Cpu::index) of the CPU that takes it
  uint64_t line;    // the line word handed to the unit (= vector)
  uint64_t runs;    // handler runs (code != 0)
#if defined(KRAKEN_THREADS_SMP) && KRAKEN_THREADS_SMP
  // THREADS_SMP (lines follow their binder, below): owner changes, and
  // moving is 1 while a move is under way; both are read and written under
  // the bind lock (LineStormCount reads moving through OrdLoad64). route
  // says how the line's interrupts reach its CPU (kLineFixed, kLineNoDevice,
  // kLineIrte), set at boot before any unit runs and not changed after.
  uint64_t moving;
  uint64_t route;
  PciFunctionId route_f;  // kLineIrte: the function
  uint32_t route_handle;  // and its interrupt remapping entry
#endif
};
static_assert(offsetof(LineSlot, closure) == 16, "LineEntry loads it at 16");
static_assert(alignof(LineSlot) % 16 == 0 && offsetof(LineSlot, closure) % 16 == 0,
              "the closure is 16-aligned: its MOVDQA loads (LineEntry, Load16, LineStopWaitLoad16)");
static_assert(offsetof(LineSlot, runs) == 56, "LineEntry counts at 56");

#if !defined(KRAKEN_LINE_SLOTS) || !defined(KRAKEN_TIMER_LINE_US)
#error "build with runtime/efi/build.sh: it says how many lines (LINE_SLOTS) and the timer line's period"
#endif

// Lines the runtime can make (LINE_SLOTS, build.sh).
constexpr uint64_t kLines = KRAKEN_LINE_SLOTS;
// The timer line's period in microseconds (TIMER_LINE_US); 0: no timer line.
constexpr uint64_t kTimerLineUs = KRAKEN_TIMER_LINE_US;

// Makes a line on a new device vector (IrqAllocate, counted under `name`),
// taken by the CPU with dense index `owner`, with the closure {0, 0}. Returns
// the slot, or null when no slot or vector is left. At boot, on the BSP.
LineSlot* LineCreate(const char* name, uint32_t owner);

// The result of scc_rt_rebind: the old closure, in rax:rdx.
struct LineClosure {
  uint64_t code, env;
};

/* scc_rt_rebind (slot 17): binds (code, env) to the line `line` of slot
   `slot` and returns the closure it replaces. Ends the unit with a fault
   frame naming slot 17 unless slot is a slot LineCreate made, line is its
   line word, the calling CPU is its owner (with THREADS_SMP any CPU: the
   line follows its binder, below), and code is 0 or lies in the unit's
   executable segment (or a range LineAllowCode added). */
KRAKEN_SCC_ABI LineClosure SccRtRebind(uint64_t slot, uint64_t line, uint64_t code,
                                       uint64_t env);

// For the line self-test: code in [lo, hi) may be bound too.
void LineAllowCode(uint64_t lo, uint64_t hi);

// The timer line: made on the first call when kTimerLineUs != 0, taken by
// the CPU with dense index `owner` (the BSP, 0); null when kTimerLineUs is 0 or no
// line is left. At boot, on the BSP, after the timer's calibration.
LineSlot* TimerLine(uint32_t owner);

/* DOMAINS K6b: a line set as a device's (DevMemSetLine) is rebound only
   by the device owner's HOME, never while the device is TORN (slot 17's
   gate: DevMemOwnerGate, the unit fault otherwise). Kill step 2 unbinds it
   from any CPU (LineUnbind): the bind lock (spun for: its holder is a rebind
   on the line's CPU with interrupts masked, a few instructions), then the
   closure := {0, 0} in one aligned 16-byte store, the same access rebind
   and LineEntry use, so the interrupt path reads the old closure or {0, 0},
   never half of each. A handler that read the old closure before the store
   finishes that one run on its CPU (handlers do not nest and run with
   interrupts masked); its device masters no bus by then (BME off, MSI-X
   masked, IRTEs cleared). Before K7 frees a dying domain's memory, line
   slots must be roots or quiesced (line_x64.h's own collector note). */
void LineUnbind(LineSlot* s);  // every image: the unit-end quiesce uses it too
// entry.asm: old := closure in one aligned 16-byte load, then closure :=
// (code, env) in one aligned 16-byte store. The two accesses are each
// atomic but not one atomic swap, so a caller holds the slot's bind lock
// (rebind, LineUnbind) or the slot is not yet published (LineCreate, a
// self-test's own slot); LineEntry only loads.
extern "C" __attribute__((sysv_abi)) void LineSwapClosure(uint64_t* closure, uint64_t code, uint64_t env,
                                                          uint64_t* old);
#if defined(KRAKEN_DOMAINS_K6) && KRAKEN_DOMAINS_K6
uint64_t DevMemLineDevice(uint64_t slot);
void DevMemOwnerGate(uint64_t slot, uint64_t dev);
#define KRAKEN_K6_LINE_GATE(s) \
  { uint64_t k6_dev_ = DevMemLineDevice(reinterpret_cast<uint64_t>(s)); if (k6_dev_ != 0) DevMemOwnerGate(kSccRtRebind, k6_dev_); }
#else
#define KRAKEN_K6_LINE_GATE(s)
#endif

/* K-MSI: the storm bound of a line on an MSI function (build.sh
   LINE_STORM_LIMIT=N; with 0, the default, none of it is built and the
   hooks below are empty), line_storm_x64.cc.

   Each delivery on the line's vector is counted in IrqDispatch, before the
   handler runs (entry.asm, LineStormCount), in a window of
   LINE_STORM_US microseconds of TSC time; rebind's own wake is not counted.
   When a window's count passes the line's limit (N at boot; the kernel may
   only lower it, LineLowerStormLimit):
   - LINE_STORM=report (the default) prints "line L storm: ..." once for the
     line and changes nothing;
   - LINE_STORM=enforce masks the line in the interrupt path, through
     configuration space only (MsiGate, pci_x64.h): the Mask Bits register's
     bit 0 when the function has per-vector masking, else MSI Enable := 0,
     read back; and prints "line L masked: storm ...".
   The count, the mask and the re-arm all run on the line's CPU with
   interrupts masked, so the record needs no lock.

   The unit's side (slot 17, scc_rt_rebind): rebind returns the old (code,
   env). If the kernel masked the line for a storm since the last rebind,
   bit 63 of the returned code is set. Rebind ignores bit 63 of its own code
   argument: it clears it before slot 17's code check, so a unit that passes
   a returned closure back as it is binds that code and is not faulted. Unit
   text addresses never have it set: they are lower-half canonical. A rebind
   with code != 0 on a masked line re-arms it: the mask bit is cleared or
   MSI Enable := 1 (read back), the window is reset, and the line is woken
   as usual. A rebind with code 0 leaves it masked. Messages the function
   sent while MSI Enable was 0 are lost: on re-arm the unit must poll its
   device for work it missed. A function without per-vector masking has no
   pending bit to replay them. */
#if defined(KRAKEN_LINE_STORM_LIMIT) && KRAKEN_LINE_STORM_LIMIT
struct PciFunctionId;
constexpr uint64_t kLineStormLimit = KRAKEN_LINE_STORM_LIMIT;
constexpr uint64_t kLineStormMaskedBit = uint64_t{1} << 63;
/* At boot, on the BSP: s is the line of the MSI function f, whose MSI
   capability is at msi_cap; its deliveries are counted from now on. */
void LineStormAttach(LineSlot* s, const PciFunctionId& f, uint8_t msi_cap);
/* Kernel-internal: lowers s's limit to n; refuses (false, nothing changed)
   a raise or n = 0. On s's CPU with interrupts masked. The unit-facing way
   needs a kernel slot and is not here. */
bool LineLowerStormLimit(LineSlot* s, uint64_t n);
#if defined(KRAKEN_KMSI_NEG_NO_STRIP) && KRAKEN_KMSI_NEG_NO_STRIP
#define KRAKEN_LINE_STRIP63(code)  // the negative control: bit 63 reaches the code check
#else
#define KRAKEN_LINE_STRIP63(code) (code) &= ~kLineStormMaskedBit;
#endif
#else
#define KRAKEN_LINE_STRIP63(code)
#endif

/* After rebind's swap, under its bind lock, interrupts masked (both the
   storm bound and DOMAINS K6): the storm part (bit 63 of the old code, the
   re-arm, the wake not counted), then, for a line set as a device's, the
   device's TORN flag read again after a full fence. A teardown can run
   wholly between rebind's gate (KRAKEN_K6_LINE_GATE) and its swap, or
   between the gate and the re-arm's write; the gate takes no lock. Teardown
   stores TORN (sequentially consistent) and then turns the function's MSI
   off once more (devmem_x64.cc, step 2b); rebind writes Message Control,
   fences, and reads TORN. In the single order of the two, either the read
   sees TORN, and rebind undoes its own write and sets the closure back to
   {0, 0}, or it does not, and then rebind's write came before step 2b,
   which turns MSI off last. Returns whether the read saw TORN: rebind then
   ends the unit (slot 17, after the lock's release). */
#if (defined(KRAKEN_LINE_STORM_LIMIT) && KRAKEN_LINE_STORM_LIMIT) || \
    (defined(KRAKEN_DOMAINS_K6) && KRAKEN_DOMAINS_K6)
bool LineAfterSwap(LineSlot* s, uint64_t code, LineClosure* old);
#define KRAKEN_LINE_AFTER_SWAP(s, code, old) const bool line_torn_ = LineAfterSwap((s), (code), (old));
#define KRAKEN_LINE_TORN_FAULT() if (line_torn_) refuse("the device was torn down during the rebind");
#define KRAKEN_LINE_AFTER_SWAP_TORN(s, code, old) LineAfterSwap((s), (code), (old))
#else
#define KRAKEN_LINE_AFTER_SWAP(s, code, old)
#define KRAKEN_LINE_TORN_FAULT()
#define KRAKEN_LINE_AFTER_SWAP_TORN(s, code, old) false
#endif

/* THREADS_SMP=1: lines follow their binder. A rebind
   from a thread on a CPU other than the line's (a thread runs only on its
   home CPU) moves the line to that CPU, paid by the binder, which waits:
   1. on the old CPU, by CpuCall, interrupts masked, under the bind lock:
      moving := 1, the closure := {0, 0} (the old one goes back to the
      binder), the timer line's entry out of the old CPU's queue;
   2. on the binder's CPU, interrupts enabled, no lock held: a kLineIrte
      line's present remapping entry gets the new CPU's APIC id, an index
      invalidation and its wait (DevMemRetargetIrte; an entry a teardown
      cleared stays clear and the move goes on: the line is dead). After
      the wait every old-entry interrupt is in the old CPU's IRR (6.5.5);
   3. a CpuCall to the old CPU that runs nothing: its vector (0x31, smp_x64.cc)
      is below every device vector, so when it is served the old CPU has
      taken those interrupts, which ran the closure {0, 0};
   4. on the binder's CPU, under the bind lock, interrupts masked: owner :=
      this CPU, the new closure, the storm and K6 part (LineAfterSwap),
      moving := 0; then the timer line's entry and the wake, as a rebind on
      the line's CPU.
   So a closure with code != 0 runs only on the owner CPU, and a rebind
   that finds moving set waits for the move to finish. A kLineNoDevice line
   (the timer line) skips 2 and 3. A kLineFixed line (every line the stub
   gave no route: no remapping entry, or a compatibility-format message)
   is not moved: its rebind runs on its CPU by CpuCall. Cost of a move: two
   or three call IPIs, the bind lock taken three times, the IOMMU lock and
   one invalidation wait; a rebind on the line's CPU adds two loads and
   compares under the lock and no locked instruction. */
#if defined(KRAKEN_THREADS_SMP) && KRAKEN_THREADS_SMP
constexpr uint64_t kLineFixed = 0, kLineNoDevice = 1, kLineIrte = 2;
// At boot, on the BSP, before any unit runs: s's interrupts come through
// f's remapping entry `handle` (kLineIrte), or s has no device (kLineNoDevice).
void LineSetIrte(LineSlot* s, const PciFunctionId& f, uint32_t handle);
void LineSetNoDevice(LineSlot* s);
// At boot, on the BSP, after the CPUs are counted and before the APs start:
// LineEntry's save area for each CPU (entry.asm, gLineCpu).
void LineCpusSetup();
// devmem_x64.cc: under the IOMMU lock, f's remapping entry `handle` gets the
// destination apic_id, with its interrupt entry cache invalidation and wait;
// false (nothing written) if the entry is not present (a teardown cleared it).
bool DevMemRetargetIrte(const PciFunctionId& f, uint32_t handle, uint32_t apic_id);
// SccRtRebind after its checks (line_x64.cc, at the file's end).
LineClosure LineRebindSmp(LineSlot* s, uint64_t code, uint64_t env);
#define KRAKEN_LINE_ROUTE(s, f, m) \
  if ((s) != nullptr && (m).remapped) LineSetIrte((s), (f), (m).handle);
#define KRAKEN_LINE_CPUS_SETUP() LineCpusSetup();
#define KRAKEN_LINE_OWNER_CHECK(s)
#define KRAKEN_LINE_REBIND_SMP(s, code, env) return LineRebindSmp((s), (code), (env));
#define KRAKEN_LINE_TIMER_NO_DEVICE(s) if ((s) != nullptr) LineSetNoDevice(s);
// LineStormCount: a delivery during a move is not counted, so only one CPU
// (the old owner before the move, the new one after) changes the record.
#define KRAKEN_LINE_STORM_MOVING(slot) if (OrdLoad64(&(slot)->moving) != 0) return;
#else
#define KRAKEN_LINE_ROUTE(s, f, m)
#define KRAKEN_LINE_CPUS_SETUP()
#define KRAKEN_LINE_OWNER_CHECK(s) if (ThisCpuIndex() != (s)->owner) refuse("not on the line's CPU");
#define KRAKEN_LINE_REBIND_SMP(s, code, env)
#define KRAKEN_LINE_TIMER_NO_DEVICE(s)
#define KRAKEN_LINE_STORM_MOVING(slot)
#endif

/* LINE_STOP_TEST (build.sh), stub_x64.cc: the unit-end stop of the
   function's line against a rebind on another CPU. _AP: from every AP's
   entry, outside the scheduler; on CPU 1 it waits for the exit's request,
   takes the line's bind lock as rebind does, holds it for half a second,
   swaps in a closure of its own and releases the lock. _EXIT: from the
   unit's exit, asks for that and waits until CPU 1 holds the lock. _CHECK:
   after the stop, waits for CPU 1's release and says whether the closure is
   {0, 0}. Empty in every other build. */
#if defined(KRAKEN_LINE_STOP_TEST) && KRAKEN_LINE_STOP_TEST
void LineStopTestAp();
void LineStopTestExit();
void LineStopTestCheck();
#if defined(KRAKEN_THREADS_SMP) && KRAKEN_THREADS_SMP
#define KRAKEN_LINE_STOP_TEST_AP()  // a test thread on CPU 1 runs it (TestThreadOn)
#else
#define KRAKEN_LINE_STOP_TEST_AP() LineStopTestAp();
#endif
#define KRAKEN_LINE_STOP_TEST_EXIT() LineStopTestExit();
#define KRAKEN_LINE_STOP_TEST_CHECK() LineStopTestCheck();
#else
#define KRAKEN_LINE_STOP_TEST_AP()
#define KRAKEN_LINE_STOP_TEST_EXIT()
#define KRAKEN_LINE_STOP_TEST_CHECK()
#endif

#endif  // KRAKEN_EFI_LINE_X64_H_
