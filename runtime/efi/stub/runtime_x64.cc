/*
 * Kraken EFI stub, x86-64: the host side of scc's raw ABI (runtime_x64.h).
 */
#include "runtime_x64.h"
#include "devmem_x64.h"  // SccRtDevmemCreate, SccRtDevmemMap, SccRtDevmemUnmap
#include "dmar_x64.h"  // PollDmarFaults
#include "irq_x64.h"  // IrqPrintCounts
#include "line_x64.h"  // SccRtRebind
#include "pci_x64.h"  // StopHandedOutBusMastering
#include "stack_x64.h"  // the stack pool, SccRtStackTake, SccRtStackRelease
#include "start.h"  // SccStartBlock, and its layout checks
#include "x64.h"
#include "debug.h"
#include "stub.h"  // halt_forever
#include "windows_x64.h"  // kTcbWindowBase, kTcbWindowLimit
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

/* The end of the unit, after its terminal frame: interrupts masked, bus
   mastering off for the functions handed out (StopHandedOutBusMastering), the
   unit's lendable buffers counted by state (DevMemReportAtEnd: a buffer
   still lent is one the unit did not take back), the faults the IOMMU
   recorded during the unit's run printed (there is no
   fault interrupt, dmar_x64.h; a device write the unit's read-only
   mappings blocked shows only there), the CPU's status mark idle, halted
   for good. Every ending (exit, abort, fault) comes here. */
[[noreturn]] static void HaltUnit() {
  disable_interrupts();
  StopHandedOutBusMastering();
  DevMemReportAtEnd();
  PollDmarFaults("at the unit's end");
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
  if (k >= (uint64_t{1} << kHeaderLenBits) || !HeapCharge(u)) {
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

/* The routines this kernel does not provide yet (threads): a call is a fault (UnitFault: a fault frame with the slot and the
   unit's return address), not a PANIC, so that it is an outcome a harness
   reads and the unit's end is the same as for any other fault. */
#define NotProvided(slot) \
  UnitFault(slot, UnitReturnAddress(), \
            "this kernel does not provide the routine")

[[noreturn]] KRAKEN_SCC_ABI void SccRtAllocTcb() { NotProvided(kSccRtAllocTcb); }

/* scc_rt_print(p, n): the n bytes from p, as one out frame on the serial
   port (debug.h, "Serial frames"), and drawn on the screen. On Linux, scc's
   write loop; there is no error to report here. */
KRAKEN_SCC_ABI void SccRtPrint(const uint8_t* p, uint64_t n) {
  KRAKEN_GAPREC_HOOK(uint64_t gap_t0 = GapRecNow();) SerialFrame(kSerialFrameOut, p, n);
  ScreenChars(reinterpret_cast<const char*>(p), n); KRAKEN_GAPREC_HOOK(GapRecPrint(gap_t0);)
}

/* scc_rt_park() and scc_rt_unpark(t), for threads on one CPU: the TCB's
   permit word (SccTcb::permit, 0 or 1) is the whole state, as on Linux,
   where it is also the futex word (scc's parkF and unparkF,
   Scc/Lower/Runtime.lean). park takes the permit if it is set (exchange
   with 0) and returns; else this CPU halts with interrupts enabled until
   an interrupt, and tries again. The test and the halt run with interrupts
   masked, and STI holds off interrupts until after the instruction that
   follows it (SDM Vol. 2B STI, p. 4-674), so `sti; hlt` cannot lose an
   unpark made by an interrupt handler between them: that interrupt ends
   the HLT. unpark is a release store of 1 into t's permit, so it may run
   in an interrupt handler (irq_x64.h). A wake that finds no permit is a
   spurious wake (an interrupt whose handler unparked nothing; the timer is
   not armed but in the test builds that need a tick, stub_x64.cc); they are
   counted. An unpark from another CPU is seen at this CPU's next interrupt:
   with no timer it would need an IPI (no caller does that yet). */
uint64_t gParkCalls = 0;
uint64_t gParkSpuriousWakes = 0;

KRAKEN_SCC_ABI void SccRtPark() {
  SccTcb* self;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(self));  // SccTcb::self
  uint64_t rflags;
  __asm__ volatile("pushfq; popq %0; cli" : "=r"(rflags)::"memory");
  ++gParkCalls; KRAKEN_GAPREC_HOOK(GapRecParkEntry();)
  while (__atomic_exchange_n(&self->permit, 0, __ATOMIC_ACQUIRE) == 0) {
    __asm__ volatile("sti; hlt; cli" ::: "memory");
    if (__atomic_load_n(&self->permit, __ATOMIC_RELAXED) == 0) ++gParkSpuriousWakes;
  }
  KRAKEN_GAPREC_HOOK(GapRecWake();) if (rflags & 0x200) __asm__ volatile("sti" ::: "memory");
}

KRAKEN_SCC_ABI void SccRtUnpark(SccTcb* t) {
  uint64_t a = reinterpret_cast<uint64_t>(t);
  if (a < kTcbWindowBase || a >= kTcbWindowLimit || a % 8 != 0) {
    UnitFault(kSccRtUnpark, UnitReturnAddress(), "the thread is not a TCB");
  }
  __atomic_store_n(&t->permit, 1, __ATOMIC_RELEASE); KRAKEN_GAPREC_HOOK(GapRecUnpark();)
}

/* scc_rt_abort(k): the abort outcome, with scc's abort code k (on Linux,
   the kind's message on standard error and exit status 101): UnitAbort, on
   the kernel stack, so that it needs nothing of the unit's stack headroom. */
[[noreturn]] KRAKEN_SCC_ABI void SccRtAbort(uint64_t k) {
  UnitAbort(k, UnitReturnAddress());
}

[[noreturn]] KRAKEN_SCC_ABI void SccRtExitThread() { NotProvided(kSccRtExitThread); }

/* scc_rt_exit_process(status): main's result (on Linux, exit_group, which
   keeps status mod 256). There is no process to return to: send the status
   in an exit frame, the unit's last (debug.h, "Serial frames"), say it in
   text for whoever reads the port, and halt this CPU, with interrupts
   masked. On the kernel stack, as scc_rt_abort. */
[[noreturn]] KRAKEN_SCC_ABI static void ExitOnKernelStack(uint64_t status, uint64_t, uint64_t) {
  disable_interrupts();
  QuiesceHandedOutInterrupts();  // irq_x64.h: the last messages taken, then masked again
  StackReport();
  IrqPrintCounts(); KRAKEN_TSC_HOOK(TscReport()); KRAKEN_GAPREC_HOOK(GapRecReport());  // TSC=1: tsc_x64.h; GAP_REC=1: gaprec_x64.h
  if (gParkCalls != 0) {
    DisplayString("park: calls ");
    DisplayUint64(gParkCalls);
    DisplayString(", spurious wakes ");
    DisplayUint64(gParkSpuriousWakes);
    DisplayString("\n");
  }
  SerialFrame(kSerialFrameExit, &status, sizeof status);
  DisplayString("scc_rt_exit_process: status ");
  DisplayUint64(status);
  DisplayString("\n");
  HaltUnit();
}

[[noreturn]] KRAKEN_SCC_ABI void SccRtExitProcess(uint64_t status) {
  RuntimeOnKernelStack(status, 0, 0, &ExitOnKernelStack);
}

// Slots 8, 9 and 10, scc_rt_stack_take, scc_rt_stack_release and
// scc_rt_grow: stack_x64.cc (and runtime.asm for scc_rt_grow's entry).


[[noreturn]] KRAKEN_SCC_ABI void SccRtThreadReserve() { NotProvided(kSccRtThreadReserve); }

[[noreturn]] KRAKEN_SCC_ABI void SccRtThreadInit() { NotProvided(kSccRtThreadInit); }

[[noreturn]] KRAKEN_SCC_ABI void SccRtSpawn() { NotProvided(kSccRtSpawn); }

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
};

/* The slot entries: what the unit's routine table holds. A routine runs on
   this CPU's kernel stack (Cpu.stack_top, gs:0; free while the unit runs,
   as RuntimeOnKernelStack says), never on the unit's: nothing the kernel
   does touches the unit's stack, its headroom included, so the stack's
   pages need not be there (tier 2 commits them on touch) and the kernel
   never page-faults on them. SccKabiEntry<n>:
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
   return address. It checks that t (rdi) is an 8-aligned address in the TCB
   window, as SccRtUnpark does, and stores 1 into t's permit (a plain store
   is a release store on x86-64); else SccRtUnparkRefused ends the unit. */
extern "C" const uint64_t gTcbWindowBounds[2];
const uint64_t gTcbWindowBounds[2] = {kTcbWindowBase, kTcbWindowLimit};
extern "C" [[noreturn]] KRAKEN_SCC_ABI void SccRtUnparkRefused(uint64_t, uint64_t ret) {
  UnitFault(kSccRtUnpark, ret, "the thread is not a TCB");
}
static_assert(offsetof(SccTcb, permit) == 16, "SccKabiEntry4 stores at 16(%rdi)");
__asm__(".text\n.globl SccKabiEntry4\nSccKabiEntry4:\n"
        "  cmpq gTcbWindowBounds(%rip), %rdi\n  jb 1f\n"
        "  cmpq gTcbWindowBounds+8(%rip), %rdi\n  jae 1f\n"
        "  testq $7, %rdi\n  jnz 1f\n"
        KRAKEN_GAPREC_ASM_4 "  movq $1, 16(%rdi)\n  ret\n"
        "1:\n  movq (%rsp), %rsi\n  jmp SccRtUnparkRefused\n");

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
    KABI(SccKabiEntry21),    KABI(SccKabiLeaf22),     KABI(SccKabiLeaf23),
}};
#undef KABI
#undef KABI_ALLOC
#undef KABI_PRINT

bool CheckUnitKabi(const SccUnitKabi* table) {
  if (table->magic != kSccUnitKabiMagic) {
    DisplayString("raw unit refused: no routine table (magic SCCKABI1) at the "
                  "start of its writable segment\n");
    return false;
  }
  if (table->slot_count != kSccKabiSlotCount && table->slot_count != kSccKabiSlotCountDevmem) {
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
   them). The rest of the area, the header's reserved bytes included, must be
   zero, or XRSTOR faults (Intel SDM vol. 1, 13.8). */
constexpr uint32_t kXsaveMxcsrDefault = 0x1F80;  // MXCSR's reset value
constexpr uint64_t kXsaveMxcsrOffset = 24;       // in the legacy (FXSAVE) area
constexpr uint64_t kXsaveLegacyAndHeaderBytes = 512 + 64;

static void InitXsave(uint8_t* area, uint64_t bytes) {
  // TODO: this should not be necessary if the thread slab is zeroed
  for (uint64_t i = 0; i < bytes; ++i) area[i] = 0;
  *reinterpret_cast<uint32_t*>(area + kXsaveMxcsrOffset) = kXsaveMxcsrDefault;
}

SccTcb* AllocThread(const void* entry, const SccStartBlock* start) {
  // Each thread's TCB (with its XSAVE area) takes whole pages of the CPU's
  // thread slab, in the TCB window, and its first stack is a range of class
  // 0 from the stack pool, in the stack window (stack_x64.h), as scc's
  // thread_init takes one (spec 3.4: the boot thread's stack comes from
  // stackTake). Both windows are in the upper half (windows_x64.h; start.h,
  // "Placement"), so the TCB and every stack address are above 2^47.
  uint64_t xsave_bytes = XsaveAreaBytes();
  if (xsave_bytes < kXsaveLegacyAndHeaderBytes) {
    PANIC("XSAVE area smaller than its legacy area and header");
  }
  // The TCB, its XSAVE area and the kernel's stack state (stack_x64.h).
  uint64_t tcb_bytes = ThreadStackOffset() + sizeof(SccThreadStack);
  uint64_t slot_bytes = (tcb_bytes + 4095) & ~uint64_t{4095};
  uint64_t thread_base = readgsqword(offsetof(Cpu, thread_slab));
  uint64_t thread_limit = readgsqword(offsetof(Cpu, thread_slab_limit));
  if (thread_base + slot_bytes > thread_limit) {
    PANIC("not enough room to alloc thread");
  }
  SccTcb* new_thread = (SccTcb*)thread_base;
  if (thread_base % alignof(SccTcb) != 0) {
    PANIC("would allocate a TCB that is not 64-byte aligned");
  }
  uint64_t stack = StackPoolTake(kSccStackBytes);
  if (stack == 0) PANIC("no stack range left for a new thread");
  writegsqword(offsetof(Cpu, thread_slab), thread_base + slot_bytes);
  new_thread->self = reinterpret_cast<uint64_t>(new_thread);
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
  new_thread->index = 0;
  new_thread->kabi = nullptr;  // reserved (SccUnitKabi)
  new_thread->rip = reinterpret_cast<uint64_t>(entry);
  // scc_rt_main's arguments (start.h, Entry).
  new_thread->gprs.rdi = reinterpret_cast<uint64_t>(new_thread);
  new_thread->gprs.rsi = reinterpret_cast<uint64_t>(start);
  InitXsave(new_thread->xsave, xsave_bytes);
  *ThreadStackOf(new_thread) = {};
  DisplayString("thread: TCB ");
  DisplayUint64(thread_base);
  DisplayString(", stack ");
  DisplayUint64(new_thread->stack_base);
  DisplayString(" - ");
  DisplayUint64(new_thread->stack_top);
  DisplayString("\n");
  return new_thread;
}

void EnterThread(SccTcb* tcb) {
  wrmsr(kFsBaseMSR, (uint64_t)tcb);
  tcb->rflags = 0x202;
  RuntimeEnterThread();
}
