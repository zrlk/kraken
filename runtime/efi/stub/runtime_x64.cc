/*
 * Kraken EFI stub, x86-64: the host side of scc's raw ABI (runtime_x64.h).
 */
#include "runtime_x64.h"
#include "devmem_x64.h"  // SccRtDevmemCreate, SccRtDevmemMap, SccRtDevmemUnmap
#include "dmar_x64.h"  // PollDmarFaults
#include "irq_x64.h"  // IrqPrintCounts
#include "line_x64.h"  // SccRtRebind
#include "pci_x64.h"  // StopHandedOutBusMastering
#include "unit_teardown_x64.h"  // TeardownAdvance, TeardownMayReusePages
#include "stack_x64.h"  // the stack pool, SccRtStackTake, SccRtStackRelease
#include "start.h"  // SccStartBlock, and its layout checks
#include "x64.h"
#include "debug.h"
#include "stub.h"  // halt_forever
#include "thread_x64.h"  // the thread routines, ThreadsAddMain, ThreadReport
#include "page_alloc_x64.h"  // PageAlloc, PageAllocForUnit, PagesAvailableForUnit
#include "windows_x64.h"  // kSlotWindowBase, kSlotWindowBytes, kSlotStride, kTcbPrefix, kColourMask
#include "x64_mmu.h"  // Map4kPage
#include "ord_x64.h"  // SpinAcquireIrq32, SpinReleaseIrq32: the slot lock
#if KRAKEN_GC_DUMP
#include "gctab_x64.h"
#endif

/* scc's object header (Scc/Config.lean, ObjLayout; Scc/Lower/Obj.lean): the
   tag (low 3 bits, all ones: the header is self-identifying), the kind and
   the collector's bits, then the scalar word count n, the trace word count m
   and the element count len, for the default layout (the header between the
   regions, [trace][header][scalars]). */
constexpr unsigned kHeaderNShift = 3 + 2 + 3;
constexpr unsigned kHeaderNBits = 14;
constexpr unsigned kHeaderMShift = kHeaderNShift + kHeaderNBits;
constexpr unsigned kHeaderMBits = 14;
constexpr unsigned kHeaderLenShift = kHeaderMShift + kHeaderMBits;
constexpr unsigned kHeaderLenBits = 28;

/* The heap budget in MiB (build.sh, HEAP_MB): below 4 GiB, as scc requires
   of heapBytes. */
#if !defined(KRAKEN_HEAP_MB)
#error "build with runtime/efi/build.sh: it says what the heap budget is"
#endif
static_assert(KRAKEN_HEAP_MB >= 1 && KRAKEN_HEAP_MB < 4096);

namespace {
uint64_t gHeapUse = 0;  // cells
uint64_t gHeapCells = (uint64_t{KRAKEN_HEAP_MB} << 20) / 16;
}  // namespace

bool HeapCharge(uint64_t cells) {
  uint64_t budget = __atomic_load_n(&gHeapCells, __ATOMIC_RELAXED);
  uint64_t old = __atomic_load_n(&gHeapUse, __ATOMIC_RELAXED);
  do {
    if (old > budget || cells > budget - old) return false;
  } while (!__atomic_compare_exchange_n(&gHeapUse, &old, old + cells, true, __ATOMIC_RELAXED,
                                        __ATOMIC_RELAXED));
  return true;
}

uint64_t HeapUse() { return __atomic_load_n(&gHeapUse, __ATOMIC_RELAXED); }
uint64_t HeapBudget() { return __atomic_load_n(&gHeapCells, __ATOMIC_RELAXED); }
void HeapSetBudget(uint64_t cells) { __atomic_store_n(&gHeapCells, cells, __ATOMIC_RELAXED); }

/* Calls fn(a0, a1, a2) on this CPU's kernel stack and never returns
   (runtime.asm). */
using KernelStackFn = KRAKEN_SCC_ABI void (*)(uint64_t, uint64_t, uint64_t);
extern "C" [[noreturn]] KRAKEN_SCC_ABI void RuntimeOnKernelStack(uint64_t a0, uint64_t a1,
                                                                 uint64_t a2, KernelStackFn fn);
static_assert(offsetof(Cpu, stack_top) == 0, "runtime.asm reads it at gs:0");

/* Where the unit's teardown is (unit_teardown_x64.h). Only
   step 1 happens today: a unit's end halts, and nothing reuses its pages. */
static TeardownStep gTeardown = TeardownStep::kRunning;

/* For the unload path to come (open_item_unitgc), before it frees any page
   the unit's devices could reach: PANICs unless bus mastering went off and
   then the IOTLB was flushed. Called by nothing yet. */
[[maybe_unused]] static void AssertUnitPagesReusable() {
  if (!TeardownMayReusePages(gTeardown)) {
    PANIC("unit pages reused before bus mastering off and the IOTLB flush");
  }
}

/* The end of the unit, after its terminal frame: interrupts masked, the
   handed-out functions' MSI, MSI-X and remapping entries off
   (StopHandedOutInterrupts), bus mastering off for them
   (StopHandedOutBusMastering), the
   unit's lendable buffers counted by state (DevMemReportAtEnd: a buffer
   still lent is one the unit did not take back), the faults the IOMMU
   recorded during the unit's run printed (there is no
   fault interrupt, dmar_x64.h; a device write the unit's read-only
   mappings blocked shows only there), the CPU's status mark idle, halted
   for good. Every ending (exit, abort, fault) comes here. */
[[noreturn]] static void HaltUnit() {
  disable_interrupts();
  // Every ending stops the handed-out functions' interrupts (pci_x64.h); at
  // an exit QuiesceHandedOutInterrupts did it already and this does nothing.
  StopHandedOutInterrupts();
  StopHandedOutBusMastering();
  // Step 1 of the teardown order. A second end (a fault in the end) finds
  // it done already, which is not an error here.
  (void)TeardownAdvance(&gTeardown, TeardownStep::kBusMasteringOff);
  DevMemReportAtEnd();
  PollDmarFaults("at the unit's end");
  BumpReport();  // x64_mmu.h: the bump's use, the evidence for its cap
  DebugSetIdleStatus();
  halt_forever();
}

/* UnitFault's work, on the kernel stack. */
[[noreturn]] KRAKEN_SCC_ABI static void FaultOnKernelStack(uint64_t slot, uint64_t ret,
                                                           uint64_t why) {
  disable_interrupts();
  uint64_t payload[2] = {slot, ret};
  SerialFrame(kSerialFrameFault, payload, sizeof payload);
  DisplayString("scc_rt_fault: slot ");
  DisplayUint64(slot);
  DisplayString(" from ");
  DisplayUint64(ret);
  DisplayString(": ");
  DisplayString(reinterpret_cast<const char*>(why));
  DisplayString("\n");
  HaltUnit();
}

/* A broken routine contract or a routine this kernel does not provide:
   called at `slot` from the unit's return address `ret` (the address after
   the unit's call: the trampoline jumps). A fault frame (slot, ret), a line
   saying why, and the unit ends; on the kernel stack. */
[[noreturn]] void UnitFault(uint64_t slot, uint64_t ret, const char* why) {
  RuntimeOnKernelStack(slot, ret, reinterpret_cast<uint64_t>(why), &FaultOnKernelStack);
}

/* scc's abort codes (Scc/IR/Core.lean, AbortKind.code; 6 is a device
   start's refused start block, Scc/Lower/Runtime.lean, boardStopCode;
   start.h, Entry) and what scc's Linux runtime says for each
   (AbortKind.message). */
static const char* AbortMessage(uint64_t k) {
  switch (k) {
    case 1: return "Int addition overflow";
    case 2: return "out of heap or threads";
    case 3: return "out of stack";
    case 4: return "write to standard output failed";
    case 5: return "cannot create a thread";
    case 6: return "the start block is not the one the unit was compiled for";
    default: return nullptr;
  }
}

/* UnitAbort's work, on the kernel stack: k and the unit's return address. */
[[noreturn]] KRAKEN_SCC_ABI static void AbortOnKernelStack(uint64_t k, uint64_t ret, uint64_t) {
  const char* message = AbortMessage(k);
  if (message == nullptr) {
    FaultOnKernelStack(kSccRtAbort, ret,
                       reinterpret_cast<uint64_t>("the abort code is none of 1 to 6"));
  }
  disable_interrupts();
  StackReport();
  SerialFrame(kSerialFrameAbort, &k, sizeof k);
  DisplayString("scc_rt_abort: code ");
  DisplayUint64(k);
  DisplayString(": ");
  DisplayString(message);
  DisplayString("\n");
  HaltUnit();
}

/* The abort outcome with scc's abort code k, for a routine the unit called
   from return address ret: an abort frame with k, the message in text, and
   the unit ends (a code scc never passes is a fault); on the kernel stack. */
[[noreturn]] void UnitAbort(uint64_t k, uint64_t ret) {
  RuntimeOnKernelStack(k, ret, 0, &AbortOnKernelStack);
}

/* scc_rt_alloc(h, k, u): an object of k elements with header h (length 0),
   as scc's allocator lays it out (Scc/Lower/Runtime.lean, allocF): the k*m
   trace words, the header h | k << len, then the k*n scalar words; the
   result is the base, the first scalar word. Bump-allocated from the current
   CPU's small_alloc_slab, never freed, and zeroed, as scc requires. Each
   object takes a multiple of 16 bytes, as scc's 16-byte cells do. u is the
   allocation's source units, added to the heap counter (HeapCharge) as
   scc's allocator adds them. As in scc's allocator, k >= 2^lenBits or u
   crossing the budget is the heap abort (UnitAbort, code 2). scc promises
   that an object takes at most 16 bytes per source unit (Scc/Lower/
   Runtime.lean, allocF: the counter is also its arena's cursor); one that
   takes more breaks the routine's contract (UnitFault). The CPU that runs
   the unit has a slab of the whole budget (SetupStacksAndTables), so the
   slab's limit is never reached first; it stays checked. Per CPU and not
   atomic: nothing else allocates from this CPU's slab. */
KRAKEN_SCC_ABI uint64_t SccRtAlloc(uint64_t h, uint64_t k, uint64_t u) {
  // TODO: small_alloc_slab is probably not right here.
  uint64_t ret = UnitReturnAddress();
  if (k >= (uint64_t{1} << kHeaderLenBits) || !KRAKEN_DOM_ALLOC_CHARGE(h, k, u)) {
    UnitAbort(kAbortHeap, ret);
  }
  uint64_t n = (h >> kHeaderNShift) & ((uint64_t{1} << kHeaderNBits) - 1);
  uint64_t m = (h >> kHeaderMShift) & ((uint64_t{1} << kHeaderMBits) - 1);
  uint64_t trace_bytes = 8 * k * m;
  uint64_t bytes = (8 * (1 + k * (n + m)) + 15) & ~uint64_t{15};
  if (bytes > 16 * u) {  // u <= the budget (HeapCharge), so 16 * u fits
    UnitFault(kSccRtAlloc, ret, "the object takes more than 16 bytes per source unit");
  }
  uint64_t slab = readgsqword(offsetof(Cpu, small_alloc_slab));
  uint64_t limit = readgsqword(offsetof(Cpu, small_alloc_slab_limit));
  if (bytes > limit - slab) {
    PANIC("scc_rt_alloc: the small alloc slab is exhausted");
  }
  writegsqword(offsetof(Cpu, small_alloc_slab), slab + bytes);
  uint64_t* words = reinterpret_cast<uint64_t*>(slab);
  for (uint64_t i = 0; i < bytes / 8; ++i) words[i] = 0;
  words[trace_bytes / 8] = h | (k << kHeaderLenShift);
  return slab + trace_bytes + 8;
}

// Slot 1, scc_rt_alloc_tcb: thread_x64.cc.

/* scc_rt_print(p, n): the n bytes from p, as one out frame on the serial
   port (debug.h, "Serial frames"), and drawn on the screen. On Linux, scc's
   write loop; there is no error to report here. */
KRAKEN_SCC_ABI void SccRtPrint(const uint8_t* p, uint64_t n) {
  SerialFrame(kSerialFrameOut, p, n);
  ScreenChars(reinterpret_cast<const char*>(p), n);
}

/* scc_rt_park (slot 3): thread_x64.cc. Its counts, per CPU (Cpu::
   park_calls, park_spurious), printed when the unit ends: park calls, and
   wakes from the idle wait that found no thread to run (an interrupt whose
   handler unparked nothing; the timer is not armed but in the test builds
   that need a tick, stub_x64.cc). */

/* scc_rt_unpark(t) (slot 4) sets t's permit and, if t is blocked, puts it
   on this CPU's wake list (ThreadUnparkTcb), lock-free, so it may run in an
   interrupt handler (irq_x64.h); t runs at the next scheduling point
   (thread_x64.h). A wake from another CPU would need an IPI (no caller
   does that yet). */
/* The slot window's start and its high-water mark: the end of the last
   slot AllocSlot has handed out (so [0], [1] bound every TCB). AllocSlot
   raises the mark, with a release store, only once the slot's pages are
   mapped and its TCB set up, and slots are handed out in order under one
   lock, so every slot below the mark is mapped and set up.
   SccKabiEntry4 reads both. Telling live threads apart (an exited thread's
   slot passes too) is the slot's live bit, with the thread table. */
extern "C" uint64_t gSlotWindowBounds[2];
uint64_t gSlotWindowBounds[2] = {kSlotWindowBase, kSlotWindowBase};

// Whether a, a ThreadId with its colour stripped, is the TCB of a slot
// AllocSlot has handed out: kTcbPrefix bytes into a slot below the mark.
bool IsSlotTcb(uint64_t a) {
  return a >= gSlotWindowBounds[0] && a < __atomic_load_n(&gSlotWindowBounds[1], __ATOMIC_ACQUIRE) &&
         (a - kSlotWindowBase) % kSlotStride == kTcbPrefix;
}

extern "C" KRAKEN_SCC_ABI void ThreadUnparkTcb(SccTcb* t);  // below

KRAKEN_SCC_ABI void SccRtUnpark(SccTcb* t) {
  uint64_t a = reinterpret_cast<uint64_t>(t) & ~kColourMask;  // any colour (start.h)
  if (!IsSlotTcb(a)) UnitFault(kSccRtUnpark, UnitReturnAddress(), "the thread is not a TCB");
  ThreadUnparkTcb(reinterpret_cast<SccTcb*>(a));
}

/* scc_rt_abort(k): the abort outcome, with scc's abort code k (on Linux,
   the kind's message on standard error and exit status 101): UnitAbort, on
   the kernel stack, so that it needs nothing of the unit's stack headroom. */
[[noreturn]] KRAKEN_SCC_ABI void SccRtAbort(uint64_t k) {
  UnitAbort(k, UnitReturnAddress());
}

// Slot 6, scc_rt_exit_thread: thread_x64.cc.

/* scc_rt_exit_process(status): main's result (on Linux, exit_group, which
   keeps status mod 256). There is no process to return to: send the status
   in an exit frame, the unit's last (debug.h, "Serial frames"), say it in
   text for whoever reads the port, and halt this CPU, with interrupts
   masked. On the kernel stack, as scc_rt_abort. */
[[noreturn]] KRAKEN_SCC_ABI static void ExitOnKernelStack(uint64_t status, uint64_t, uint64_t) {
  disable_interrupts();
  QuiesceHandedOutInterrupts(); ReportHeldMessages(); StopHandedOutInterrupts();  // irq_x64.h; pci_x64.h: masked, taken, held, then off
  StackReport();
  IrqPrintCounts(); KRAKEN_TSC_HOOK(TscReport());  // TSC=1: tsc_x64.h
  ThreadReport(); KRAKEN_DRIVE_REPORT(); KRAKEN_DOM_THREAD_REPORT();
  if (readgsqword(offsetof(Cpu, park_calls)) != 0) {
    DisplayString("park: calls ");
    DisplayUint64(readgsqword(offsetof(Cpu, park_calls)));
    DisplayString(", spurious wakes ");
    DisplayUint64(readgsqword(offsetof(Cpu, park_spurious)));
    DisplayString("\n");
  }
  SerialFrame(kSerialFrameExit, &status, sizeof status);
  DisplayString("scc_rt_exit_process: status ");
  DisplayUint64(status);
  DisplayString("\n");
  HaltUnit();
}

[[noreturn]] KRAKEN_SCC_ABI void SccRtExitProcess(uint64_t status) {
#if defined(KRAKEN_END_HOLD_TEST) && KRAKEN_END_HOLD_TEST
  DevMemEndHoldTest();  // devmem_x64.h: the unit ends in an abort at interrupt time instead
#endif
  KRAKEN_LINE_STOP_TEST_EXIT() RuntimeOnKernelStack(status, 0, 0, &ExitOnKernelStack);
}

// Slots 8, 9 and 10, scc_rt_stack_take, scc_rt_stack_release and
// scc_rt_grow: stack_x64.cc (and runtime.asm for scc_rt_grow's entry).


// Slots 11, 12 and 13, scc_rt_thread_reserve, scc_rt_thread_init and
// scc_rt_spawn: thread_x64.cc.

// Slot 17, scc_rt_rebind: line_x64.cc (SccRtRebind). Slots 18-23, the
// lendable buffers: devmem_x64.cc.

#define KABI(f) reinterpret_cast<const void*>(&f)

#if KRAKEN_GC_DUMP
/* GC_DUMP=1 (build.sh): a safe-point dump (SccDumpSafePoint, gctab_x64.h)
   each time the unit calls scc_rt_alloc or scc_rt_print. Their table slots
   hold a thunk instead of the routine: it saves the argument registers and
   the callee-saved ones, so that the block of words at saved is r15, r14,
   r13, r12, rbp, rbx, r9, r8, rcx, rdx, rsi, rdi and then the routine's
   return address (the unit's call pushed it; the trampoline jumped), calls
   SccGcDumpAtRoutine(saved, %rbp, which), restores the registers and jumps
   to the routine's slot entry (below). The callee-saved registers are where
   a version-2 map keeps the caller's register roots (gctab_x64.h). At the
   routine's entry %rbp is still the calling scc function's frame pointer,
   and the thread is blocked in a routine at that return address (reader
   spec section 3.3 case 2). */
extern "C" KRAKEN_SCC_ABI void SccGcDumpAtRoutine(const uint64_t* saved,
                                                  uint64_t fp, uint64_t which);
extern "C" void SccGcDumpThunkAlloc();
extern "C" void SccGcDumpThunkPrint();
extern "C" const void* const gSccGcDumpNext[2];
extern "C" void SccKabiEntry0();
extern "C" void SccKabiEntry2();
const void* const gSccGcDumpNext[2] = {KABI(SccKabiEntry0), KABI(SccKabiEntry2)};
#define KRAKEN_GC_DUMP_THUNK(name, which, slot, next)                      \
  ".globl " name "\n" name ":\n"                                           \
  KRAKEN_KABI_GUARD(slot)                                                  \
  "  pushq %rdi\n  pushq %rsi\n  pushq %rdx\n"                             \
  "  pushq %rcx\n  pushq %r8\n  pushq %r9\n"                               \
  "  pushq %rbx\n  pushq %rbp\n  pushq %r12\n"                             \
  "  pushq %r13\n  pushq %r14\n  pushq %r15\n"                             \
  "  movq %rsp, %rdi\n  movq %rbp, %rsi\n  movl $" which ", %edx\n"        \
  "  subq $8, %rsp\n  call SccGcDumpAtRoutine\n  addq $8, %rsp\n"          \
  "  popq %r15\n  popq %r14\n  popq %r13\n"                                \
  "  popq %r12\n  popq %rbp\n  popq %rbx\n"                                \
  "  popq %r9\n  popq %r8\n  popq %rcx\n"                                  \
  "  popq %rdx\n  popq %rsi\n  popq %rdi\n"                                \
  "  jmpq *" next "(%rip)\n"
__asm__(".text\n"
        KRAKEN_GC_DUMP_THUNK("SccGcDumpThunkAlloc", "0", 0, "gSccGcDumpNext")
        KRAKEN_GC_DUMP_THUNK("SccGcDumpThunkPrint", "1", 2, "gSccGcDumpNext+8"));
#undef KRAKEN_GC_DUMP_THUNK

extern "C" KRAKEN_SCC_ABI void SccGcDumpAtRoutine(const uint64_t* saved,
                                                  uint64_t fp, uint64_t which) {
  struct Routine {
    const char* name;
    int slot;
    int args;  // runtime_x64.h: alloc (h, k, u), print (pointer, length)
  };
  static const Routine kRoutines[2] = {{"scc_rt_alloc", kSccRtAlloc, 3},
                                       {"scc_rt_print", kSccRtPrint, 2}};
  const Routine& rt = kRoutines[which];
  uint64_t self;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(self));  // SccTcb::self
  const SccTcb* tcb = reinterpret_cast<const SccTcb*>(self);
  static bool entry_done = false;
  if (!entry_done) {
    // Once: the state the kernel enters the unit with (AllocThread: rdi =
    // the TCB, rsp = stack_top - 8, rbp = 0), a thread running at the entry's
    // frameless block entry (spec 3.3 case 1, 3.4 step 1).
    entry_done = true;
    SccGcThreadRegs e = {};
    e.gpr[7] = self;
    e.gpr[4] = tcb->stack_top - 8;
    e.pc = gRawUnitCode.entry;
    DisplayString("gcdump: synthetic: the unit's entry, as the kernel enters "
                  "it\n");
    SccDumpSafePoint(tcb, &e);
  }
  SccGcThreadRegs r = {};
  r.gpr[15] = saved[0];
  r.gpr[14] = saved[1];
  r.gpr[13] = saved[2];
  r.gpr[12] = saved[3];
  r.gpr[3] = saved[5];  // saved[4] is rbp, which fp is
  r.gpr[9] = saved[6];
  r.gpr[8] = saved[7];
  r.gpr[1] = saved[8];
  r.gpr[2] = saved[9];
  r.gpr[6] = saved[10];
  r.gpr[7] = saved[11];
  r.pc = saved[12];
  r.gpr[4] = reinterpret_cast<uint64_t>(saved + 13);  // sp after the return
  r.gpr[5] = fp;
  r.blocked = true;
  r.routine = rt.name;
  r.routine_slot = rt.slot;
  r.routine_args = rt.args;
  DisplayString("gcdump: the unit called ");
  DisplayString(rt.name);
  DisplayString("\n");
  SccDumpSafePoint(tcb, &r);
}
#define KABI_ALLOC KABI(SccGcDumpThunkAlloc)
#define KABI_PRINT KABI(SccGcDumpThunkPrint)
#else
#define KABI_ALLOC KABI(SccKabiEntry0)
#define KABI_PRINT KABI(SccKabiEntry2)
#endif  // KRAKEN_GC_DUMP

#if KRAKEN_GC_VERIFY
/* GC_VERIFY=1 to 5 (build.sh): mark-and-verify at each call of scc_rt_alloc
   and scc_rt_print (gcmark_x64.h). Slots 0 and 2 call the verifier's
   wrappers, which collect and then call SccRtAlloc and SccRtPrint. The
   #line below puts the numbering of the rest of the file back as it was
   without this block, so that the PANIC messages (__LINE__), and with them
   the default image, do not change. */
#include "gcmark_x64.h"  // SccGcVerifyAlloc, SccGcVerifyPrint, SccGcVerifyGrowEntry
#define KABI_TARGET_ALLOC KABI(SccGcVerifyAlloc)
#define KABI_TARGET_PRINT KABI(SccGcVerifyPrint)
#define KABI_GROW KABI(SccGcVerifyGrowEntry)  // and slot 10 (gcmark_x64.h)
#else
#define KABI_TARGET_ALLOC KABI(SccRtAlloc)
#define KABI_TARGET_PRINT KABI(SccRtPrint)
#define KABI_GROW KABI(SccRtGrow)
#endif
#line 318
/* The routines, in SccKabiSlot order, that the slot entries call. */
extern "C" const void* const gSccKabiTarget[kSccKabiSlotCount];
const void* const gSccKabiTarget[kSccKabiSlotCount] = {
    KABI_TARGET_ALLOC,       KABI(SccRtAllocTcb),     KABI_TARGET_PRINT,
    KABI(SccRtPark),         KABI(SccRtUnpark),       KABI(SccRtAbort),
    KABI(SccRtExitThread),   KABI(SccRtExitProcess),  KABI(SccRtStackTake),
    KABI(SccRtStackRelease), KABI(SccRtGrow),         KABI(SccRtThreadReserve),
    KABI(SccRtThreadInit),   KABI(SccRtSpawn),        KABI(SccRtDevmemCreate),
    KABI(SccRtDevmemMap),    KABI(SccRtDevmemUnmap),  KABI(SccRtRebind),
    KABI(SccRtLnTry),        KABI(SccRtLnNew),        KABI(SccRtLend),
    KABI(SccRtLendTry),      KABI(SccRtTakeBack),     KABI(SccRtDevmapO),
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
    KABI(SccRtCounter),      KABI(SccRtDevmemMapRead), KABI(SccRtDomNew),
    KABI(SccRtDomNewHere),   KABI(SccRtDomKill),      KABI(SccRtDomGrow),
    KABI(SccRtDomGive),      KABI(SccRtDomIsdead),    KABI(SccRtDomIsdeadp),
    KABI(SccRtDomMine),      KABI(SccRtDomSpawn),     KABI(SccRtDomBuildEnter),
    KABI(SccRtDomBuildExit), KABI(SccRtDomRefillTry), KABI(SccRtDomHealBarrier),
#if defined(KRAKEN_DOMAINS_OPASS) && KRAKEN_DOMAINS_OPASS
    KABI(SccRtDomPassN),     KABI(SccRtDomAcceptVol), KABI(SccRtDomUnpass),
    KABI(SccRtDomRelease),   KABI(SccRtDomKdecl),     KABI(SccRtDomAcceptOwn),
    KABI(SccRtDomHandback),  KABI(SccRtDomReclaim),   KABI(SccRtLnNewV),
    KABI(SccRtTakeBackV),
#endif
#endif
};
#line 330

/* The slot entries: what the unit's routine table holds. A routine runs on
   this CPU's kernel stack (Cpu.stack_top, gs:0; free while the unit runs,
   as RuntimeOnKernelStack says), never on the unit's: nothing the kernel
   does touches the unit's stack below its stack pointer, its headroom
   included, so only the pages above the stack limit's margin need be
   there (tier 2 commits by the check: stack_x64.h) and the kernel never
   page-faults on them. SccKabiEntry<n>:
   - stores the unit's callee-saved registers (rbx, rbp, r12-r15) and its
     rsp in tcb->gprs, where a stopped thread's registers live (a thread
     blocked in a routine is stopped at its call), and [rsp] is its return
     address (UnitReturnAddress);
   - calls the routine of slot n (gSccKabiTarget) from the kernel stack's
     top, with the unit's argument registers as they were;
   - goes back to the unit's stack and reloads the callee-saved registers
     from tcb->gprs (the routine kept them; a collector may have moved
     what they point at), keeping the results in rax and rdx.
   A routine with stack arguments (spawn's words past the sixth) must read
   them from the unit's stack, tcb->gprs.rsp + 8 on. Slot 10 (scc_rt_grow)
   has its own entry (runtime.asm, SccRtGrow), which does the same. Slots
   16, 20, 22 and 23 have leaf entries (devmem_x64.cc, SccKabiLeaf<n>) that
   go on to these, named SccKabiFull<n> there, for all but a vouched
   buffer's usual case. */
#define KRAKEN_KABI_ENTRY(n) KRAKEN_KABI_ENTRY_NAMED("SccKabiEntry" #n, n)
#define KRAKEN_KABI_ENTRY_NAMED(name, n) \
  KRAKEN_KABI_ENTRY_CALL(name, n, "*gSccKabiTarget+8*" #n "(%rip)")
// Slot 5 (abort) keeps the standard entry without the guard: it never
// returns, so its stores to the TCB and its use of the kernel stack harm
// nothing even in handler context. Slot 4 (unpark) has its own entry below.
#define KRAKEN_KABI_ENTRY_UNGUARDED(n)                                        \
  ".globl SccKabiEntry" #n "\nSccKabiEntry" #n ":\n"                          \
  "  movq %rbx, %fs:184\n  movq %rbp, %fs:208\n  movq %r12, %fs:256\n"        \
  "  movq %r13, %fs:264\n  movq %r14, %fs:272\n  movq %r15, %fs:280\n"        \
  "  movq %rsp, %fs:216\n  movq %gs:0, %rsp\n"                                \
  "  callq *gSccKabiTarget+8*" #n "(%rip)\n"                                  \
  "  ud2\n"
__asm__(".text\n" KRAKEN_KABI_ENTRY(0) KRAKEN_KABI_ENTRY(1) KRAKEN_KABI_ENTRY(2)
        KRAKEN_KABI_ENTRY(3) KRAKEN_KABI_ENTRY_UNGUARDED(5) KRAKEN_KABI_ENTRY(6)
        KRAKEN_KABI_ENTRY(7) KRAKEN_KABI_ENTRY(8) KRAKEN_KABI_ENTRY(9) KRAKEN_KABI_ENTRY(11)
        KRAKEN_KABI_ENTRY(12) KRAKEN_KABI_ENTRY(13) KRAKEN_KABI_ENTRY(14)
        KRAKEN_KABI_ENTRY(15) KRAKEN_KABI_ENTRY_NAMED("SccKabiFull16", 16)
        KRAKEN_KABI_ENTRY(17) KRAKEN_KABI_ENTRY(18) KRAKEN_KABI_ENTRY(19)
        KRAKEN_KABI_ENTRY_NAMED("SccKabiFull20", 20) KRAKEN_KABI_ENTRY(21)
        KRAKEN_KABI_ENTRY_NAMED("SccKabiFull22", 22) KRAKEN_KABI_ENTRY_NAMED("SccKabiFull23", 23));
#undef KRAKEN_KABI_ENTRY
#undef KRAKEN_KABI_ENTRY_NAMED
#undef KRAKEN_KABI_ENTRY_UNGUARDED
static_assert(offsetof(Cpu, stack_top) == 0, "the slot entries read it at gs:0");
static_assert(offsetof(Cpu, isr_stack_top) == 16, "KRAKEN_KABI_GUARD reads it at gs:16");

/* Slot 4's entry (scc_rt_unpark), for thread and handler context alike: no
   access to %fs, no stack switch, nothing on any stack but the caller's
   return address (and, in thread context after a push onto the wake list,
   one word below it: ThreadUnparkTcb). As SccRtUnpark does, it strips t's colour (rdi) and checks
   that it is the TCB of a slot below the high-water mark
   (gSlotWindowBounds): kTcbPrefix bytes into a slot, that is, as the
   window's base is a multiple of kSlotStride, its low 14 bits equal
   kTcbPrefix. Then it stores 1 into t's permit (a plain store is a
   release store on x86-64); else SccRtUnparkRefused ends
   the unit. It uses %r11 as scratch: caller-saved under the routines'
   convention (start.h, KRAKEN_SCC_ABI: sysv), and scc's trampoline has just
   used it for the routine table's address. */
static_assert(~kColourMask == 0xFFFF8FFFFFFFFFFFULL, "SccKabiEntry4's mask");
static_assert(kSlotStride == 0x4000 && kTcbPrefix == 0x100 && kSlotWindowBase % kSlotStride == 0,
              "SccKabiEntry4's test");
#if KRAKEN_UNPARK_SELFTEST
// While set, a refusal is counted and returns to the entry's caller
// (UnparkSelfTest), so that one image can try every refused address.
static bool gUnparkProbe = false;
static uint64_t gUnparkRefusals = 0;
#define KRAKEN_UNPARK_REFUSED_NORETURN
#else
#define KRAKEN_UNPARK_REFUSED_NORETURN [[noreturn]]
#endif
extern "C" KRAKEN_UNPARK_REFUSED_NORETURN KRAKEN_SCC_ABI void SccRtUnparkRefused(uint64_t,
                                                                               uint64_t ret) {
#if KRAKEN_UNPARK_SELFTEST
  if (gUnparkProbe) {
    ++gUnparkRefusals;
    return;  // to the caller of SccKabiEntry4, which jumped here
  }
#endif
  UnitFault(kSccRtUnpark, ret, "the thread is not a TCB");
}
static_assert(offsetof(SccTcb, permit) == 16, "SccKabiEntry4 stores at 16(%rdi)");
__asm__(".text\n.globl SccKabiEntry4\nSccKabiEntry4:\n"
        "  movabsq $0xFFFF8FFFFFFFFFFF, %r11\n  andq %r11, %rdi\n"
        "  cmpq gSlotWindowBounds(%rip), %rdi\n  jb 1f\n"
        "  cmpq gSlotWindowBounds+8(%rip), %rdi\n  jae 1f\n"
        "  movl %edi, %r11d\n  andl $0x3FFF, %r11d\n  cmpl $0x100, %r11d\n  jne 1f\n"
        "  jmp ThreadUnparkTcb\n"
        "1:\n  movq (%rsp), %rsi\n  jmp SccRtUnparkRefused\n");

// SccKabiLeaf24 (runtime_x64.h): runtime only, in no unit's table yet.
__asm__(".text\n.globl SccKabiLeaf24\nSccKabiLeaf24:\n"
        "  rdtsc\n  shlq $32, %rdx\n  orq %rdx, %rax\n  ret\n");

/* ThreadUnparkTcb(t), System V, t a TCB (colour-free, checked): the permit
   and the wake. Lock-free and with nothing on any stack but the return
   address (one word more in thread context after a push, below), so it
   serves slot 4's entry in thread and handler context alike
   (and SccRtUnpark): the permit exchanged with 1 (a full barrier); if it
   was 0 and t is blocked (kThreadBlocked), the unparker that sets t's
   wake_pending from 0 to 1 (compare and swap) pushes t onto this CPU's wake
   list (Cpu::wake_head, a compare-and-swap loop: a handler that interrupts
   it pushes and returns before it goes on), counts the push and sets the
   reschedule flag, and goes on to ThreadWakeKick (stub_x64.cc), which in
   thread context arms the timer to fire at once if it is not armed, so
   that the preemption check sees the wake (thread_x64.h, "Preemption").
   The scheduler drains the list (thread_x64.cc). Uses rax, rcx, rdx and
   r11, caller-saved under System V, and in thread context 8 bytes of the
   caller's stack below its return address (ThreadWakeKick's pushfq). Today every thread and
   every waker is on the boot CPU, so "this CPU's" list is the thread's;
   a wake from another CPU (an IPI) is not done yet. */
static_assert(offsetof(SccTcb, state) == 304 && kThreadBlocked == 5 &&
                  offsetof(SccTcb, wake_next) == 384 && offsetof(SccTcb, wake_pending) == 392,
              "ThreadUnparkTcb's offsets");
static_assert(offsetof(Cpu, wake_head) == 96 && offsetof(Cpu, resched) == 104 &&
                  offsetof(Cpu, wake_pushes) == 128,
              "ThreadUnparkTcb's and the slot entries' %gs offsets");
__asm__(".text\n.globl ThreadUnparkTcb\nThreadUnparkTcb:\n"
        "  movl $1, %eax\n  xchgq %rax, 16(%rdi)\n  testq %rax, %rax\n  jnz 2f\n"
        "  cmpq $5, 304(%rdi)\n  jne 2f\n"
        "  xorl %eax, %eax\n  movl $1, %ecx\n  lock cmpxchgq %rcx, 392(%rdi)\n  jne 2f\n"
        "  movq %gs:96, %rax\n"
        "3:\n  movq %rax, 384(%rdi)\n  lock cmpxchgq %rdi, %gs:96\n  jne 3b\n"
        "  incq %gs:128\n  movq $1, %gs:104\n  jmp ThreadWakeKick\n"
        "2:\n  ret\n");

#if KRAKEN_UNPARK_SELFTEST || KRAKEN_THREAD_SELFTEST == 1
// Slot 4's entry (above), called as the unit calls it: rdi the ThreadId.
using Entry4Fn = KRAKEN_SCC_ABI void (*)(uint64_t);
extern "C" void SccKabiEntry4();
static void CallEntry4(uint64_t id) {
  reinterpret_cast<Entry4Fn>(reinterpret_cast<uintptr_t>(&SccKabiEntry4))(id);
}
#endif

#if KRAKEN_UNPARK_SELFTEST
/* UNPARK_SELFTEST=1 or 2 (build.sh), before t's thread runs: unparks t
   through slot 4's entry and through SccRtUnpark with its ThreadId in each
   of the 8 colours (each must set t's permit), checks the slot test on
   addresses it must take and refuse, prints a line for each and the
   failures, then unparks a heap address (1) or t's TCB address + 8
   (inside its slot) in colour 5 (2), which must end the unit with slot
   4's fault. The slot test runs each refused address through IsSlotTcb
   and through slot 4's entry, whose refusals return here while
   gUnparkProbe is set. */
[[noreturn]] void UnparkSelfTest(SccTcb* t) {
  uint64_t a = reinterpret_cast<uint64_t>(t), fails = 0;
  // The birth stamp: t's ThreadId (main's rdi) has t's good colour, 0 with
  // no collector; each two-colour bad mask gives the third colour.
  constexpr uint64_t kC = uint64_t{1} << kColourShift;
  bool stamp = t->gprs.rdi == (a | GoodColourOf(t->bad_mask)) && GoodColourOf(0) == 0 &&
               GoodColourOf(2 * kC | 4 * kC) == kC && GoodColourOf(kC | 4 * kC) == 2 * kC &&
               GoodColourOf(kC | 2 * kC) == 4 * kC;
  fails += !stamp;
  DisplayString(stamp ? "unpark selftest: birth colour: ok\n" : "unpark selftest: birth colour: BAD\n");
  for (uint64_t c = 0; c < kColours; ++c) {
    uint64_t id = a | c << kColourShift;
    t->permit = 0;
    CallEntry4(id);
    bool entry = __atomic_load_n(&t->permit, __ATOMIC_ACQUIRE) == 1;
    t->permit = 0;
    SccRtUnpark(reinterpret_cast<SccTcb*>(id));
    bool routine = __atomic_load_n(&t->permit, __ATOMIC_ACQUIRE) == 1;
    // t's self (its %fs:0 once it runs) stays the colour-free address.
    bool self = t->self == a;
    fails += !entry + !routine + !self;
    DisplayString("unpark selftest: colour ");
    DisplayUint64(c);
    DisplayString(entry && routine && self ? ": ok\n" : ": BAD\n");
  }
  t->permit = 0;
  uint64_t heap = readgsqword(offsetof(Cpu, small_alloc_slab));
  // t's slot's start, its second word and its object header (a - 8), and
  // a + 8, all in t's slot; a + kSlotStride: the next slot's TCB, past the
  // high-water mark (not handed out).
  const uint64_t slot = a - kTcbPrefix;
  const uint64_t refused[] = {heap, slot, slot + 8, a - 8, a + 8, a + kSlotStride / 2,
                              kSlotWindowBase - kSlotStride + kTcbPrefix,
                              kSlotWindowBase + kSlotWindowBytes + kTcbPrefix, 0,
                              0xFFFF810000000000ULL, a + kSlotStride};
  uint64_t taken = 0;
  for (uint64_t r : refused) taken += IsSlotTcb(r & ~kColourMask) ? 1 : 0;
  taken += IsSlotTcb(a) ? 0 : 1;  // t's own TCB is taken
  // The same addresses through slot 4's entry, in colour 5: each refused,
  // and t's permit untouched.
  gUnparkProbe = true;
  for (uint64_t r : refused) {
    uint64_t before = gUnparkRefusals;
    t->permit = 0;
    CallEntry4(r | uint64_t{5} << kColourShift);
    taken += gUnparkRefusals == before + 1 && t->permit == 0 ? 0 : 1;
  }
  gUnparkProbe = false;
  fails += taken;
  DisplayString(taken == 0 ? "unpark selftest: slot test: ok\n" : "unpark selftest: slot test: BAD\n");
  DisplayString("unpark selftest: done, failures ");
  DisplayUint64(fails);
  DisplayString(KRAKEN_UNPARK_SELFTEST == 1 ? "\nunpark selftest: unpark a heap address\n"
                                            : "\nunpark selftest: unpark an address inside a slot\n");
  CallEntry4(KRAKEN_UNPARK_SELFTEST == 1 ? heap : (a + 8) | uint64_t{5} << kColourShift);
  DisplayString("unpark selftest: the refused unpark returned\n");
  halt_forever();
}
#endif

extern "C" [[noreturn]] KRAKEN_SCC_ABI void SccKabiFromHandler(uint64_t slot, uint64_t ret) {
  UnitFault(slot, ret, "called from an interrupt handler (only unpark and abort may be)");
}
extern "C" void SccKabiEntry0(), SccKabiEntry1(), SccKabiEntry2(), SccKabiEntry3(), SccKabiEntry4(), SccKabiEntry5(),
    SccKabiEntry6(), SccKabiEntry7(), SccKabiEntry8(), SccKabiEntry9(), SccKabiEntry11(),
    SccKabiEntry12(), SccKabiEntry13(), SccKabiEntry14(), SccKabiEntry15(), SccKabiLeaf16(),
    SccKabiEntry17(), SccKabiEntry18(), SccKabiEntry19(), SccKabiLeaf20(), SccKabiEntry21(),
    SccKabiLeaf22(), SccKabiLeaf23();

const void* KabiRoutine(uint64_t n) { return gSccKabiTarget[n]; }

uint64_t UnitReturnAddress() {
  uint64_t self;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(self));  // SccTcb::self
  return *reinterpret_cast<const uint64_t*>(reinterpret_cast<const SccTcb*>(self)->gprs.rsp);
}

/* The kernel's routines, in SccKabiSlot order: what FillUnitKabi copies
   into each unit's table, the slot entries. */
const SccKabi gKabi = {{
    KABI_ALLOC,              KABI(SccKabiEntry1),     KABI_PRINT,
    KABI(SccKabiEntry3),     KABI(SccKabiEntry4),     KABI(SccKabiEntry5),
    KABI(SccKabiEntry6),     KABI(SccKabiEntry7),     KABI(SccKabiEntry8),
    KABI(SccKabiEntry9),     KABI_GROW,               KABI(SccKabiEntry11),
    KABI(SccKabiEntry12),    KABI(SccKabiEntry13),    KABI(SccKabiEntry14),
    KABI(SccKabiEntry15),    KABI(SccKabiLeaf16),     KABI(SccKabiEntry17),
    KABI(SccKabiEntry18),    KABI(SccKabiEntry19),    KABI(SccKabiLeaf20),
    KABI(SccKabiEntry21),    KABI(KRAKEN_KABI_SLOT22), KABI(SccKabiLeaf23),
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
    KABI(SccKabiEntry24),    KABI(SccKabiEntry25),    KABI(SccKabiEntry26),
    KABI(SccKabiEntry27),    KABI(SccKabiEntry28),    KABI(SccKabiEntry29),
    KABI(SccKabiEntry30),    KABI(SccKabiEntry31),    KABI(SccKabiEntry32),
    KABI(SccKabiEntry33),    KABI(SccKabiEntry34),    KABI(SccKabiEntry35),
    KABI(SccKabiEntry36),    KABI(SccKabiEntry37),    KABI(SccKabiEntry38),
#if defined(KRAKEN_DOMAINS_OPASS) && KRAKEN_DOMAINS_OPASS
    KABI(SccKabiEntry39),    KABI(SccKabiEntry40),    KABI(SccKabiEntry41),
    KABI(SccKabiEntry42),    KABI(SccKabiEntry43),    KABI(SccKabiEntry44),
    KABI(SccKabiEntry45),    KABI(SccKabiEntry46),    KABI(SccKabiEntry47),
    KABI(SccKabiLeaf48),
#endif
#endif
}};
#line 567
#undef KABI
#undef KABI_ALLOC
#undef KABI_PRINT

bool CheckUnitKabi(const SccUnitKabi* table) {
  if (table->magic != kSccUnitKabiMagic) {
    DisplayString("raw unit refused: no routine table (magic SCCKABI1) at the "
                  "start of its writable segment\n");
    return false;
  }
  if (table->slot_count != kSccKabiSlotCount && table->slot_count != kSccKabiSlotCountDevmem KRAKEN_KABI_ACCEPT_X64(table->slot_count)) {
    DisplayString("raw unit refused: its routine table uses 0x");
    DisplayUint64(table->slot_count);
    DisplayString(" slots; this kernel needs 0x");
    DisplayUint64(kSccKabiSlotCount);
    DisplayString(" or 0x");
    DisplayUint64(kSccKabiSlotCountDevmem);
    DisplayString(": recompile the unit\n");
    return false;
  }
  for (uint64_t i = 0; i < table->slot_count; ++i) {
    if (table->routine[i] != nullptr) {
      DisplayString("raw unit refused: routine word 0x");
      DisplayUint64(i);
      DisplayString(" of its routine table is not zero in the file\n");
      return false;
    }
  }
  return true;
}

void FillUnitKabi(SccUnitKabi* table) {
  for (uint64_t i = 0; i < table->slot_count; ++i) {
    table->routine[i] = gKabi.routine[i];
  }
}

extern "C" void RuntimeEnterThread();

uint64_t XsaveAreaBytes() {
  uint32_t eax, ebx, ecx, edx;
  __cpuid_count(0xD, 0, eax, ebx, ecx, edx);
  return ebx;
}

/* The XSAVE image a new thread starts from (RuntimeEnterThread's xrstor64).
   With the header's XSTATE_BV (offset 512) zero, XRSTOR puts every enabled
   component in its initial state: for x87 that is FNINIT's (control word
   0x037F, all exceptions masked). MXCSR is the exception: XRSTOR loads it
   from the legacy area whenever SSE or AVX is requested, so it gets its
   reset value 0x1F80 there (all SSE exceptions masked; zero would unmask
   them); RuntimeEnterThread then loads the thread's own MXCSR and control
   word from its TCB. The rest of the area, the header's reserved bytes
   included, must be zero, or XRSTOR faults (Intel SDM vol. 1, 13.8). One
   image, made on first use (the boot CPU, before any thread), never
   written after: it is .bss, so zero but for MXCSR. */
namespace {
constexpr uint64_t kInitialXstateBytes = 16384;
alignas(64) uint8_t gInitialXstate[kInitialXstateBytes];
bool gInitialXstateMade = false;
}  // namespace

const uint8_t* InitialXstate() {
  if (!gInitialXstateMade) {
    uint64_t bytes = XsaveAreaBytes();
    if (bytes < kXsaveLegacyAndHeaderBytes) PANIC("XSAVE area smaller than its legacy area and header");
    if (bytes > kInitialXstateBytes) PANIC("XSAVE area larger than the initial image");
    *reinterpret_cast<uint32_t*>(gInitialXstate + kXsaveMxcsrOffset) = kXsaveMxcsrDefault;
    gInitialXstateMade = true;
  }
  return gInitialXstate;
}

void InitThreadXstate(SccTcb* t) {
  t->xstate = InitialXstate();
  t->mxcsr = kXsaveMxcsrDefault;
  t->fcw = kX87ControlDefault;
}

/* The colour every ThreadId the kernel hands a unit carries (bits 46:44,
   start.h): the good colour of the thread that receives it, so that the new
   ThreadId passes that thread's load barrier like any healed reference and
   compares equal to the ids it has healed. It comes from that thread's bad
   mask (SccTcb::bad_mask, %fs:48), never from a global phase: in the window
   in which the threads flip one by one, a thread not yet flipped still holds
   ids healed under its old mask. A bad mask is two of the three colour bits
   and the good colour the third; a bad mask of 0 (no collector, as now)
   makes every colour pass, and the good colour is then 0. A spawn's ThreadId
   (SccRtAllocTcb, once provided) takes the spawning thread's mask, %fs:48.
   The TCB's own address (self, %fs:0) never carries a colour. */
uint64_t GoodColourOf(uint64_t bad_mask) {
  return bad_mask == 0 ? 0 : ~bad_mask & kColourMask;
}

// The ThreadId of the thread whose TCB is at t (colour-free), for a thread
// whose bad mask is bad_mask: t with that thread's good colour.
uint64_t ThreadIdOf(const SccTcb* t, uint64_t bad_mask) {
  return reinterpret_cast<uint64_t>(t) | GoodColourOf(bad_mask);
}

/* scc's header (length 0) for an object of kind `kind` with n scalar and m
   trace words (Scc/Lower/Obj.lean, header0). */
constexpr uint64_t kHeaderKindPinned = 3;  // HeaderKind.pinned: a runtime block (a TCB)
constexpr uint64_t SccHeader(uint64_t kind, uint64_t n, uint64_t m) {
  return kind | n << kHeaderNShift | m << kHeaderMShift;
}
/* The header of main's TCB object, with length 1, as scc_rt_alloc_tcb
   receives it for a thread with no argument words (Scc/Lower/Term.lean,
   tcbLayout: Tcb.size / 8 scalar words, no trace words) and stores it (k =
   1). */
constexpr uint64_t kMainTcbHeader =
    SccHeader(kHeaderKindPinned, kSccTcbFieldBytes / 8, 0) | uint64_t{1} << kHeaderLenShift;

namespace {
// Slots handed out: slot i is at kSlotWindowBase + i * kSlotStride. Taken in
// order under gSlotLock, with interrupts masked on the CPU that holds it.
uint64_t gSlotsHandedOut = 0;
uint32_t gSlotLock = 0;
constexpr uint64_t kSlotCount = kSlotWindowBytes / kSlotStride;
// Page-table pages one slot's mapping may need at most (a PDPT, a page
// directory and a page table, from AllocatePages: the bump, counted among
// the free pages the reserve is measured against).
constexpr uint64_t kSlotTablePages = 3;

struct SlotLock {
  SlotLock() : rflags(SpinAcquireIrq32(&gSlotLock)) {}
  ~SlotLock() { SpinReleaseIrq32(&gSlotLock, rflags); }
  uint64_t rflags;
};
}  // namespace

uint64_t SlotPages() {
  return (kTcbPrefix + ThreadStackOffset() + sizeof(SccThreadStack) + 4095) / 4096;
}

SccTcb* AllocSlot(uint64_t header, bool unit) {
  // The TCB and the kernel's stack state (stack_x64.h) after the prefix.
  uint64_t pages = SlotPages();
  if (pages * 4096 > kSlotStride) PANIC("a TCB with its stack state does not fit a slot");
  SlotLock lock;
  uint64_t i = gSlotsHandedOut;
  if (i >= kSlotCount) {
    if (unit) return nullptr;
    PANIC("AllocSlot: the slot window is full");
  }
  // All or none: a unit request asks for all its pages before it changes anything.
  if (unit && !PagesAvailableForUnit(pages + kSlotTablePages)) return nullptr;
  uint64_t slot = kSlotWindowBase + i * kSlotStride;
  uint64_t pa[kSlotStride / 4096];
  for (uint64_t k = 0; k < pages; ++k) {
    pa[k] = unit ? PageAllocForUnit() : PageAlloc();
    if (pa[k] == 0) {
      // Only a unit request (PageAlloc PANICs instead): another CPU's
      // cache took pages since the check (page_alloc_x64.h): give back what
      // this took, and refuse.
      if (!unit) PANIC("AllocSlot: no page");
      for (uint64_t j = 0; j < k; ++j) PageFree(pa[j]);
      return nullptr;
    }
  }
  // Mapped in the slot window, in every colour alias (the lower half is
  // mirrored), so every CPU sees them; the pages came zeroed. A slot page
  // is never freed (slots are not reused), so its identity mapping is
  // never handed out again.
  for (uint64_t k = 0; k < pages; ++k) Map4kPage(slot + 4096 * k, pa[k], PageType::kWriteBack);
  auto* t = reinterpret_cast<SccTcb*>(slot + kTcbPrefix);
  reinterpret_cast<uint64_t*>(t)[-1] = header;
  t->self = reinterpret_cast<uint64_t>(t);
  t->state = kThreadAllocated;
  t->saved = kSavedNone;
  t->rq = RqNode{};
  gSlotsHandedOut = i + 1;
  // Only now may unpark take it (IsSlotTcb, SccKabiEntry4).
  __atomic_store_n(&gSlotWindowBounds[1], slot + kSlotStride, __ATOMIC_RELEASE);
  return t;
}

SccTcb* AllocThread(const void* entry, const SccStartBlock* start) {
  // Each thread's TCB is in a slot of the slot window
  // (lower half; AllocSlot), and its first stack is a range of class 0 from
  // the stack pool, in the stack window (upper half, stack_x64.h), as scc's
  // thread_init takes one (the boot thread's stack comes from
  // stackTake). windows_x64.h; start.h, "Placement".
  SccTcb* new_thread = AllocSlot(kMainTcbHeader, false);
  if (reinterpret_cast<uint64_t>(new_thread) % alignof(SccTcb) != 0) {
    PANIC("would allocate a TCB that is not 64-byte aligned");
  }
  uint64_t stack = StackPoolTake(kSccStackBytes);
  if (stack == 0) PANIC("no stack range left for a new thread");
  // scc's stack fields (Scc/IR/Core.lean, Tcb; scc's thread_init): the
  // range is [stack_base, stack_top), and stack_limit leaves kSccTcbHeadroom
  // bytes above stack_base for the paths that run without a stack check.
  new_thread->stack_base = stack;
  new_thread->stack_top = stack + kSccStackBytes;
  new_thread->stack_limit = new_thread->stack_base + kSccTcbHeadroom;
  // Entered as a call (start.h, Entry): rsp = 8 (mod 16), at a return
  // address word, 0, which nothing returns to.
  new_thread->gprs.rsp = new_thread->stack_top - 8;
  *reinterpret_cast<uint64_t*>(new_thread->stack_top - 8) = 0;
  // No collector yet: every colour passes. Once there is one, this must
  // be the current phase's bad mask, set before the stamp below reads it,
  // or main's ThreadId carries a stale colour.
  new_thread->bad_mask = 0;
  new_thread->index = 0;
  new_thread->kabi = nullptr;  // reserved (SccUnitKabi)
  new_thread->rip = reinterpret_cast<uint64_t>(entry);
  // scc_rt_main's arguments (start.h, Entry).
  // main's ThreadId; main receives it, so its own mask gives the colour.
  new_thread->gprs.rdi = ThreadIdOf(new_thread, new_thread->bad_mask);
  new_thread->gprs.rsi = reinterpret_cast<uint64_t>(start);
  InitThreadXstate(new_thread);
  // Its code is the kernel's in the self-tests (thread_x64.h, "Preemption").
  new_thread->kernel_code = InKernelImage(reinterpret_cast<uint64_t>(entry)); KRAKEN_DOM_HOME_ROOT(new_thread);
  *ThreadStackOf(new_thread) = {};
  // Every register is in the TCB: RuntimeEnterThread starts it (EnterThread).
  new_thread->state = kThreadRunnable;
  new_thread->saved = kSavedFull;
  ThreadsAddMain(new_thread);
  DisplayString("thread: TCB ");
  DisplayUint64(reinterpret_cast<uint64_t>(new_thread));
  DisplayString(", stack ");
  DisplayUint64(new_thread->stack_base);
  DisplayString(" - ");
  DisplayUint64(new_thread->stack_top);
  DisplayString("\n");
  return new_thread;
}

void EnterThread(SccTcb* tcb) {
  ThreadsStart();
  wrmsr(kFsBaseMSR, (uint64_t)tcb);
  tcb->rflags = 0x202;
  tcb->state = kThreadRunning;
  tcb->saved = kSavedNone;
  RuntimeEnterThread();
}

#if KRAKEN_THREAD_SELFTEST == 1
/* THREAD_SELFTEST=1 (build.sh), after main's slot and before its thread
   runs: main's TCB is at kTcbPrefix into its slot with main's header; then
   10 000 kernel slots (AllocSlot), each with a different header: each TCB
   at kTcbPrefix into the slot after the previous one (so they are disjoint
   and in order), its header at tcb - 8 and its kernel record set up; the
   high-water mark refuses the next TCB before AllocSlot and takes it after,
   and refuses the slot's start, its second word, tcb + 8 and the next
   slot's TCB; each mapped page of a slot is a page of the page allocator's
   block (a word written through the slot reads back through the page's
   identity address), and the last mapped word came zeroed; every 97th TCB
   is unparked through slot 4's entry and through SccRtUnpark in colour
   i mod 8. Then the page allocator's count grew by exactly the slots'
   pages, and one unit slot (PageAllocForUnit) is handed out with the
   reserve untouched. A line per check, then "threads: slot self-test ok"
   (or FAILED); returns, and the unit runs. */
void ThreadSlotSelfTest(SccTcb* main) {
  constexpr uint64_t kN = 10000;
  constexpr uint64_t kC = uint64_t{1} << kColourShift;
  const uint64_t pages = SlotPages();
  const PageAllocCounts c0 = PageAllocGetCounts();
  DisplayString("threads: slot pages ");
  DisplayUint64(pages);
  DisplayString(", TCB at slot + 0x");
  DisplayUint64(kTcbPrefix);
  DisplayString(", free pages ");
  DisplayUint64(c0.free_pages);
  DisplayString(", reserve ");
  DisplayUint64(c0.reserve_pages);
  DisplayString("\n");
  auto say = [](const char* what, uint64_t bad) {
    DisplayString("threads: ");
    DisplayString(what);
    DisplayString(bad == 0 ? ": ok\n" : ": FAILED\n");
    return bad;
  };
  auto header_of = [](const SccTcb* t) { return reinterpret_cast<const uint64_t*>(t)[-1]; };
  uint64_t fails = 0;
  const uint64_t m = reinterpret_cast<uint64_t>(main);
  fails += say("main's TCB at slot + 256 with its header, runnable",
               !((m - kSlotWindowBase) % kSlotStride == kTcbPrefix && IsSlotTcb(m) &&
                 header_of(main) == kMainTcbHeader && main->self == m &&
                 main->state == kThreadRunnable && main->saved == kSavedFull));
  uint64_t bad_layout = 0, bad_header = 0, bad_mark = 0, bad_pages = 0, bad_unpark = 0;
  uint64_t prev = m;
  for (uint64_t i = 0; i < kN; ++i) {
    const uint64_t next = __atomic_load_n(&gSlotWindowBounds[1], __ATOMIC_ACQUIRE) + kTcbPrefix;
    bad_mark += IsSlotTcb(next) ? 1 : 0;  // not handed out yet
    const uint64_t h = SccHeader(kHeaderKindPinned, kSccTcbFieldBytes / 8 + i % 7, i % 31) |
                       uint64_t{1} << kHeaderLenShift;
    SccTcb* t = AllocSlot(h, false);
    const uint64_t a = reinterpret_cast<uint64_t>(t);
    const uint64_t slot = a - kTcbPrefix;
    bad_layout += a == next && a == prev + kSlotStride && slot % kSlotStride == 0 && t->self == a &&
                          t->state == kThreadAllocated && t->saved == kSavedNone &&
                          t->rq.left == nullptr && t->rq.right == nullptr && t->rq.weight == 0
                      ? 0
                      : 1;
    bad_header += header_of(t) == h ? 0 : 1;
    bad_mark += __atomic_load_n(&gSlotWindowBounds[1], __ATOMIC_ACQUIRE) == slot + kSlotStride &&
                        IsSlotTcb(a) && !IsSlotTcb(slot) && !IsSlotTcb(slot + 8) &&
                        !IsSlotTcb(a + 8) && !IsSlotTcb(a + kSlotStride)
                    ? 0
                    : 1;
    bad_pages += *reinterpret_cast<volatile uint64_t*>(slot + pages * 4096 - 8) == 0 ? 0 : 1;
    for (uint64_t k = 0; k < pages; ++k) {
      const uint64_t va = slot + 4096 * k;
      const uint64_t pa = PhysicalAddressForVirtualAddress(va);
      // The page's last word (never the header), put back as it was.
      volatile uint64_t* w = reinterpret_cast<volatile uint64_t*>(va + 4096 - 8);
      const uint64_t old = *w;
      *w = va ^ 0x5A5A5A5A;
      const bool same = PageAllocOwns(pa) &&
                        *reinterpret_cast<volatile uint64_t*>(pa + 4096 - 8) == (va ^ 0x5A5A5A5A);
      *w = old;
      bad_pages += same ? 0 : 1;
    }
    if (i % 97 == 0) {
      const uint64_t id = a | (i % 8) * kC;
      t->permit = 0;
      CallEntry4(id);
      const bool entry = __atomic_load_n(&t->permit, __ATOMIC_ACQUIRE) == 1;
      t->permit = 0;
      SccRtUnpark(reinterpret_cast<SccTcb*>(id));
      const bool routine = __atomic_load_n(&t->permit, __ATOMIC_ACQUIRE) == 1;
      t->permit = 0;
      bad_unpark += entry && routine ? 0 : 1;
    }
    prev = a;
  }
  fails += say("10000 slots: each TCB at slot + 256, after the previous slot, set up", bad_layout);
  fails += say("10000 slots: each header at tcb - 8", bad_header);
  fails += say("10000 slots: the mark takes a TCB only once handed out, refuses its slot's start, "
               "slot + 8, tcb + 8 and the next TCB",
               bad_mark);
  fails += say("10000 slots: mapped pages of the page allocator's block, zeroed", bad_pages);
  fails += say("10000 slots: unpark through slot 4's entry and the routine, every colour",
               bad_unpark);
  const PageAllocCounts c1 = PageAllocGetCounts();
  fails += say("page allocator: allocs grew by the slots' pages exactly",
               c1.allocs - c0.allocs == kN * pages && c1.frees == c0.frees ? 0 : 1);
  SccTcb* u = AllocSlot(kMainTcbHeader, true);
  const PageAllocCounts c2 = PageAllocGetCounts();
  fails += say("a unit slot: handed out from unit pages, after the others",
               u != nullptr && reinterpret_cast<uint64_t>(u) == prev + kSlotStride &&
                       header_of(u) == kMainTcbHeader && IsSlotTcb(reinterpret_cast<uint64_t>(u)) &&
                       c2.unit_refused == c1.unit_refused && c2.allocs - c1.allocs == pages
                   ? 0
                   : 1);
  DisplayString("threads: slots handed out ");
  DisplayUint64(gSlotsHandedOut);
  DisplayString(", mark ");
  DisplayUint64(gSlotWindowBounds[1]);
  DisplayString(", free pages ");
  DisplayUint64(c2.free_pages);
  DisplayString("\n");
  DisplayString(fails == 0 ? "threads: slot self-test ok\n" : "threads: slot self-test FAILED\n");
}
#endif
