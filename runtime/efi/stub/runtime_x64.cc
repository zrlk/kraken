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
#include "x64_mmu.h"  // Map4kPage, UnitTablesTake
#include "ord_x64.h"  // SpinAcquireIrq32, SpinReleaseIrq32: the slot lock
#include "heap_x64.h"  // KRAKEN_HEAP_END
#include "zero_x64.h"  // the zero wait: ZeroRefillEnter/Exit, ZeroPlace*, ZeroWaitAlloc, ZeroReport
#include "heap_budget_x64.h"  // the heap budget: per-CPU allowances
#include "gc_driver_x64.h"  // GC_RECLAIM: the collection driver's raise and the end's stop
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

/* The heap budget in MiB (build.sh, HEAP_MB): below 2^22 MiB, so that S and L
   fit the lower bump's 2^44 (one object's regions: SccRtAlloc). */
#if !defined(KRAKEN_HEAP_MB)
#error "build with runtime/efi/build.sh: it says what the heap budget is"
#endif
static_assert(KRAKEN_HEAP_MB >= 1 && KRAKEN_HEAP_MB < (1 << 22));

static_assert(offsetof(Cpu, alloc_block) == 0x30 && offsetof(AllocBlock, cur) == 0 && offsetof(AllocBlock, lim) == 8,
              "SccRtAllocFast's gs offset and block words");
static_assert(kHeaderNShift == 8 && kHeaderNBits == 14 && kHeaderMShift == 22 && kHeaderMBits == 14 && kHeaderLenShift == 36 && kHeaderLenBits == 28, "SccRtAllocFast's header fields");
static_assert((uint64_t{KRAKEN_HEAP_MB} << 20 >> 4) < uint64_t{1} << 59, "SccRtAllocFast: u >= 2^59 never fits a slab"); static_assert(offsetof(Cpu, index) == 36, "the CPU index the assembler reads at gs:36 (entry.asm, line_selftest)");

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
  disable_interrupts(); KRAKEN_UNIT_STOP()  // thread_x64.h: the other CPUs stopped first
  // Every ending stops the handed-out functions' interrupts (pci_x64.h); at
  // an exit QuiesceHandedOutInterrupts did it already and this does nothing.
  StopHandedOutInterrupts();
  StopHandedOutBusMastering();
  // Step 1 of the teardown order. A second end (a fault in the end) finds
  // it done already, which is not an error here.
  (void)TeardownAdvance(&gTeardown, TeardownStep::kBusMasteringOff);
  DevMemReportAtEnd(); RseqReport();  // the restart windows' counts (below), before the bump line
  HeapBudgetReport();  // heap_budget_x64.h: the budget's counts, in images with rounds
  PollDmarFaults("at the unit's end");
  ReportRamTypes();  // x64_mmu.h: every CPU's RAM type check, on the last page
  KRAKEN_SIDEMAP_REPORT() BumpReport();  // sidemap_x64.h: each slot; x64_mmu.h: the bump's use, the evidence for its cap, last (qemu_smoke's early exit ends its wait on this line)
  DebugSetIdleStatus();
  halt_forever();
}

/* UnitFault's work, on the kernel stack. */
[[noreturn]] KRAKEN_SCC_ABI static void FaultOnKernelStack(uint64_t slot, uint64_t ret,
                                                           uint64_t why) {
  disable_interrupts(); KRAKEN_UNIT_STOP()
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

#if defined(KRAKEN_LOS) && KRAKEN_LOS
void HeapCpuLosReport();  // below: the large-object report, at the abort's end as at the exit's
#define KRAKEN_LOS_ABORT_REPORT() HeapCpuLosReport();
#else
#define KRAKEN_LOS_ABORT_REPORT()
#endif

/* A refusal's cause (stack_x64.h, AbortCause, without kCauseAfterWait): its
   name and what refused, for the cause line. */
static const char* AbortCauseName(uint64_t c, const char** text) {
  switch (c) {
    case kCauseHeapCount: *text = "an element count of 2^lenBits or more"; return "heap.count";
    case kCauseHeapRegion4g: *text = "an object region of 4 GiB or more"; return "heap.region_4g";
    case kCauseHeapBudget: *text = "the heap budget refused"; return "heap.budget";
    case kCauseHeapNoGroup: *text = "S has no free group for a block"; return "heap.no_group";
    case kCauseHeapNoRun: *text = "S has no run for the object"; return "heap.no_run";
    case kCauseHeapRescanCapped: *text = "this CPU's search stopped at the rescan cap"; return "heap.rescan_capped";
    case kCauseHeapDomShort: *text = "the domain's room is short"; return "heap.dom_short";
    case kCauseHeapDomGroup: *text = "the domain's group refused"; return "heap.dom_group";
    case kCauseHeapDomRetries: *text = "every admission round lost to a racing admission"; return "heap.dom_retries";
    case kCauseHeapLTooBig: *text = "a large object of more pages than L's promise"; return "heap.l_too_big";
    case kCauseStackCap: *text = "the stack would pass its cap"; return "stack.cap";
    case kCauseStackPoolWindow: *text = "the stack pool's addresses are used up"; return "stack.pool_window";
    case kCauseStackPoolTable: *text = "a stack pool table page refused"; return "stack.pool_table";
    case kCauseStackPoolPages: *text = "a stack range's pages or page tables refused"; return "stack.pool_pages";
    case kCauseStackWindowFull: *text = "the stack window is full"; return "stack.window_full";
    case kCauseStackT2Pages: *text = "a stack commit's pages or page tables refused"; return "stack.t2_pages";
    case kCauseStackDomShort: *text = "the domain refused the stack charge"; return "stack.dom_short";
    case kCauseStackNoMemTest: *text = "STACK_NEG=no_mem refuses every take"; return "stack.no_mem_test";
    case kCauseStackNoPool: *text = "the stack pool is not set up"; return "stack.no_pool";
    case kCauseStackDomRetries: *text = "every admission round lost to a racing admission"; return "stack.dom_retries";
    case kCauseStackResTable: *text = "a reservation table page refused"; return "stack.res_table";
    case kCauseThreadsSlotWindow: *text = "the slot window is full"; return "threads.slot_window";
    case kCauseThreadsSlotTables: *text = "a slot chunk's page tables refused"; return "threads.slot_tables";
    case kCauseThreadsSlotPages: *text = "no pages outside the reserve for a slot"; return "threads.slot_pages";
    case kCauseThreadsDomShort: *text = "the domain refused the slot charge"; return "threads.dom_short";
    case kCauseThreadsReserveCapTest: *text = "THREAD_NEG=reserve_cap's 1024th reserve"; return "threads.reserve_cap_test";
    case kCauseThreadsSpawnCheck: *text = "scc_rt_spawn refused the TCB or its stack top"; return "threads.spawn_check";
    case kCauseThreadsDomRetries: *text = "every admission round lost to a racing admission"; return "threads.dom_retries";
    default: *text = "raised by the unit"; return "none";
  }
}

/* UnitAbort's work, on the kernel stack: k, the unit's return address and
   the refusal's cause (0: none). The frame is k then the cause, 8 bytes each
   (debug.h); the code line is scc's, then the cause line. */
[[noreturn]] KRAKEN_SCC_ABI static void AbortOnKernelStack(uint64_t k, uint64_t ret, uint64_t cause) {
  const char* message = AbortMessage(k);
  if (message == nullptr) {
    FaultOnKernelStack(kSccRtAbort, ret,
                       reinterpret_cast<uint64_t>("the abort code is none of 1 to 6"));
  }
  disable_interrupts(); KRAKEN_UNIT_STOP()
  StackReport();
  const uint64_t frame[2] = {k, cause};
  SerialFrame(kSerialFrameAbort, frame, sizeof frame);
  DisplayString("scc_rt_abort: code ");
  DisplayUint64(k);
  DisplayString(": ");
  DisplayString(message);
  DisplayString("\nscc_rt_abort: cause ");
  const char* text = nullptr;
  const char* name = AbortCauseName(cause & ~uint64_t{kCauseAfterWait}, &text);
  DisplayUint64(cause);
  DisplayString(" ");
  DisplayString(name);
  if ((cause & kCauseAfterWait) != 0) DisplayString("+wait");
  DisplayString(": ");
  DisplayString(text);
  if ((cause & kCauseAfterWait) != 0) DisplayString(", after a settled wait");
  DisplayString("\n"); KRAKEN_RECLAIM_ABORT_REPORT() KRAKEN_LOS_ABORT_REPORT() KRAKEN_FRAG_REPORT()
  HaltUnit();
}

/* The abort outcome with scc's abort code k, for a routine the unit called
   from return address ret: an abort frame with k and the cause, the message
   and the cause in text, and the unit ends (a code scc never passes is a
   fault); on the kernel stack. The cause is this thread's last refusal's
   (stack_x64.h, AbortCause), read only for the kernel's classes and reported
   only when its class is k: one load, on the abort path. */
[[noreturn]] void UnitAbort(uint64_t k, uint64_t ret) {
  uint64_t cause = 0;
  if (k == kAbortHeap || k == kAbortStack || k == kAbortThreads) {
    cause = ThisAbortCause();
    if ((cause >> 8) != k) cause = 0;
  }
  RuntimeOnKernelStack(k, ret, cause, &AbortOnKernelStack);
}

/* Where an object whose cursor move is `need` bytes (its size) goes, on this
   CPU (heap_x64.h; interrupts masked): 0 when the CPU's block now holds it
   within its allowance (as it was, or after a refill: a new allowance in the
   block, or the block retired and the next group taken, which only an object
   of at most kRunThreshold does); a run's base for a larger object that the
   block does not hold; 1 for the heap abort (the budget refused, room below
   need on a clean sum, or S has no free group); 2 when the block's words are
   not within its kernel bounds and the allowance end (the caller's
   UnitFault, after its interrupts are back); 4 when the refill found no
   zero group but a dirty one, and 5 when this thread holds a run still
   being zeroed (both: the caller's zero wait, ZeroWaitAlloc, after its
   interrupts are back; a held run, once finished, is this place's run).
   fl is the caller's flags at its IrqSaveCli: in a collecting image
   (KRAKEN_COLLECTING, build.sh) a refill by kernel code that had interrupts
   on is a named PANIC (kernel-code threads): it may hold
   unit objects the collector cannot see. */
#if defined(KRAKEN_COLLECTING) && KRAKEN_COLLECTING
#define KRAKEN_KC_REFILL_CHECK(fl) \
  if (((fl) & kRflagsIf) != 0 && \
      reinterpret_cast<const SccTcb*>(readgsqword(offsetof(Cpu, current)))->kernel_code != 0) \
    PANIC("heap: kernel code allocated from the unit heap with interrupts on (a refill in a collecting image)");
#else
#define KRAKEN_KC_REFILL_CHECK(fl) (void)(fl);
#endif
static uint64_t Place(uint64_t need, uint64_t fl, uint64_t* why) {
  AllocBlock* b = reinterpret_cast<AllocBlock*>(readgsqword(offsetof(Cpu, alloc_block)));
  const uint64_t start = readgsqword(offsetof(Cpu, block_start)), end = readgsqword(offsetof(Cpu, block_end));
  const uint64_t cur = OrdLoad64(&b->cur), lim = KRAKEN_MARK_PLACE_LIM(b, start, end, cur);  // each read once
  if (start == 0 ? (cur != 0 || lim != 0) : (!HeapBlockOk(start, cur, lim, end) || lim != HeapBudgetEnd())) {
    return 2;
  }
  if (const uint64_t held = ZeroPlaceHeld(need)) return held;  // a run held from a zero wait, before any refill
  KRAKEN_HEAL_MARK_PLACE(); if (need <= lim - cur) return 0;  // the mark-mode heal: this CPU's TAMS record (heal_mark_x64.h)
  KRAKEN_KC_REFILL_CHECK(fl)
  // A refusal is 1; with GC_RECLAIM, 3 if this CPU's search was refused at the rescan cap.
  KRAKEN_ALLOC_WAIT_MARK()
  if (need > kRunThreshold) {
    const uint64_t run = HeapCpuRun(need, why);
    return run != 0 ? ZeroPlaceRun(run) : ZeroPlaceShort() ? 4 : KRAKEN_ALLOC_WAIT_REFUSAL();
  }
  return HeapCpuNewBlock(need, why) ? 0 : ZeroPlaceShort() ? 4 : KRAKEN_ALLOC_WAIT_REFUSAL();
}

bool HeapCpuNewBlock(uint64_t need, uint64_t* why) {
  if (need == 0 || need > kBlockBytes) return false;  // a block never holds it
  const uint64_t fl = IrqSaveCli();
  const ZeroMark zm = ZeroRefillEnter();
  AllocBlock* b = reinterpret_cast<AllocBlock*>(readgsqword(offsetof(Cpu, alloc_block)));
  const uint32_t cpu = ThisCpuIndex();
  const uint64_t start = readgsqword(offsetof(Cpu, block_start)), end = readgsqword(offsetof(Cpu, block_end));
  HeapBudgetGiveBack();  // lim := cur, the allowance left back to this CPU's word
  const uint64_t cur = OrdLoad64(&b->cur);
  bool ok = false;
  uint64_t cause = kCauseHeapBudget;
  if (start != 0 && cur >= start && cur <= end && need <= end - cur) {
    // The block holds it: a new allowance in the same block.
    const uint64_t a = HeapBudgetTake(need, end - cur);
    if (a != 0) {
      HeapBudgetSetEnd(cur + a);
      AllocLimSet(b, cur + a); KRAKEN_MARK_RECLAMP(b)
      ok = true;
    }
  } else if (const uint64_t a = HeapBudgetTake(need, kBlockBytes)) {
    // The budget first, so that a refusal keeps the block; then the next group.
    if (start != 0) { HeapBudgetNoteGroup(start, cur - start); KRAKEN_ALLOC_COUNT_RETIRE(cur - start) HeapRetire(cpu, start, cur, end, need); KRAKEN_RETAKE_RETIRE(start, cpu) }  // cur - start: the block's charge (every allowance given back above)
    const uint64_t g = HeapTakeBlock(cpu); KRAKEN_RETAKE_TAKE(g, cpu)  // GC_RECLAIM: a released group's retake
    KRAKEN_DOM_BLOCK_NEW(cur, g);  // DOMAINS: lim := min(old limit, g) here, maybe below cur until :216-217 (masked)
    // Bounds first, then the words (only this CPU reads either).
    writegsqword(offsetof(Cpu, block_start), g);
    writegsqword(offsetof(Cpu, block_end), g == 0 ? 0 : g + kBlockBytes);
    HeapBudgetSetEnd(g == 0 ? 0 : g + a);
    OrdStore64(&b->cur, g);
    AllocLimSet(b, g == 0 ? 0 : g + a); KRAKEN_MARK_RECLAMP(b) KRAKEN_MARK_NEW_GROUP(g, kBlockBytes)
    if (g == 0) {
      HeapBudgetRefund(a);
      cause = kCauseHeapNoGroup;
    }
    ok = g != 0;
  }
  ZeroRefillExit(zm, 0, need);
  IrqRestore(fl);
  if (!ok && why != nullptr) *why = cause;
  return ok;
}

uint64_t HeapCpuRun(uint64_t need, uint64_t* why) {
  const uint64_t fl = IrqSaveCli();
  const ZeroMark zm = ZeroRefillEnter();
  uint64_t run = 0;
  const bool budget = HeapBudgetTake(need, need) != 0;
  if (budget) {  // exactly need: a run keeps no allowance
    run = HeapAllocRun(ThisCpuIndex(), need); KRAKEN_MARK_NEW_GROUP(run, need) if (run != 0) HeapBudgetNoteGroup(run, need);  // exactly need was charged
    if (run == 0) HeapBudgetRefund(need); KRAKEN_FRAG_RUN_S(run, need)
  } KRAKEN_FRAG_RUN_ELSE(need)
  ZeroRefillExit(zm, run, need);
  IrqRestore(fl);
  if (run == 0 && why != nullptr) *why = budget ? kCauseHeapNoRun : kCauseHeapBudget;
  return run;
}

extern "C" char SccRtAllocFastEnd[];  // alloc_fast_x64.asm: one past SccRtAllocFast
void HeapPreemptGuard(uint64_t kernel_code, uint64_t rip) {
  if (kernel_code != 0 && rip >= reinterpret_cast<uint64_t>(&SccRtAllocFast) &&
      rip < reinterpret_cast<uint64_t>(SccRtAllocFastEnd)) {
    PANIC("heap: a kernel-code thread to be preempted inside SccRtAllocFast (a bump in flight)");
  }
}

/* scc_rt_alloc(h, k, u): an object of k elements with header h (length 0),
   as scc's allocator lays it out (Scc/Lower/Runtime.lean, allocF): the k*m
   trace words, the header h | k << len, then the k*n scalar words; the
   result is the base, the first scalar word. Bump-allocated from the current
   CPU's block (Cpu::alloc_block; Place takes the next group, or a run for a
   large object), never freed, and zeroed, as scc requires. The cursor moves
   by the object's 16-rounded bytes, a DOMAINS image charges them, and u, the
   source units, is the contract's check only (scc's own allocator moves its
   arena's cursor by 16u, allocF), and the block's lim is the end of the
   CPU's allowance of the budget (heap_budget_x64.h). As in scc's allocator,
   k >= 2^lenBits is the heap abort (UnitAbort, code 2), and so are an object
   whose scalar or trace region takes 4 GiB or more (with its line: a
   locative's offset word holds two 32-bit byte offsets, Scc/LAYOUT.md), the
   budget refusing (early by at most the allowances other CPUs hold, never
   late) and S having no free group for the next block or a run. scc promises
   that an object takes at most 16 bytes per source unit; one that takes
   more breaks the routine's contract (UnitFault). Per CPU and not atomic:
   nothing else bumps this CPU's block (a unit thread in kernel code is not
   preempted, ThreadPreemptCheck). The place is found before a DOMAINS
   image's domain charge, so a refused charge may leave a taken group or run
   behind; the unit ends there. */
#if defined(KRAKEN_LOS) && KRAKEN_LOS
/* LOS=1 (heap_x64.h, L): an object of 2 MiB or more is a large object, SccRtAlloc's other
   path, entered before its masked window. In order: the heap budget (p x 2 MiB, masked, refunded on
   every later failure), the domain's charge in a DOMAINS image (DomLosCharge), the take (HeapLosAlloc,
   interrupts on: the pop and the map of zeroed frames), then the header, the charge words (the charging
   CPU in gLosCpu for the release's credit, the record in gDomLos; both 0 at a take, a PANIC otherwise),
   the publication and the colour at birth. A take L cannot serve yet (no ready frame or free slot)
   refunds both charges and waits for L's zeroer (thread_x64.cc, WaitLos; LosZeroerWaitFor raises it),
   then retries the whole call; nothing is taken before the wait, so the routine blocks only at its
   entry (thread_x64.h).
   The budget refused raises the collector (GcRaise) and takes the allocation wait as a refused place
   does; more than L can ever hold, or a refused domain charge, is the abort. Nothing switches between
   the take and the publication: a unit thread at a kernel rip is not preempted (thread_x64.h). */
namespace {
constexpr uint64_t kLosThreshold = kHeapPageBytes;  // T_L
uint32_t gLosCpu[kLosFrames];  // the charging CPU + 1, by a large object's first 2 MiB page in L (0: none)
uint64_t gLosStallMax = 0, gLosStallClass = 0, gLosStallCpu = 0;  // the worst take-to-publish stretch
uint64_t gLosCharged = 0, gLosCredited = 0;  // budget bytes charged at publications and credited at releases (Xadd64)
uint64_t gLosParkedOnce = 0;  // 1 once a refused take printed the in-flight park line (Cas64; never a second line)
#if defined(KRAKEN_LOS_PARK_TEST) && KRAKEN_LOS_PARK_TEST
// LOS_PARK_TEST=1 (build.sh, a test build): the last large object published (its base, 0 once taken back), which the
// next HeapCpuLos releases before its take. A plain LOS image has no collector, so this is the park rows' only supply of
// released frames; sound only for a unit whose one allocating thread drops each large object before its next
// (runtime/efi/units/los/lq). One word, never more: nothing grows with the work done.
uint64_t gLosParkPrev = 0;
#endif
}  // namespace
uint64_t HeapCpuLosRelease(uint64_t base);  // below
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
void DomRecordRefund(uint64_t rec, uint64_t bytes);  // domain_x64.h: a refused or parked take's charge back
#endif
uint64_t WaitLosEpoch();                                         // thread_x64.cc
void WaitLos(uint64_t h, uint64_t k, uint64_t u, uint64_t epoch);  // thread_x64.cc: never returns; kernel code PANICs

// A short take's numbers before its PANIC (interrupts on, no lock held): the class and the one hold's counts.
static void LosShortNumbers(uint64_t p, const LosShortAt& at) {
  DisplayString("los: short take: pages ");
  DisplayUint64(p);
  DisplayString(", class ");
  DisplayUint64(LosLog2Up(p));
  DisplayString("; retired ");
  DisplayUint64(at.retired);
  DisplayString(", reaping ");
  DisplayUint64(at.reaping);
  DisplayString(", free ");
  DisplayUint64(at.free_top);
  DisplayString(", unused from ");
  DisplayUint64(at.unused_from);
  DisplayString(" of ");
  DisplayUint64(at.slots);
  DisplayString("; ready ");
  DisplayUint64(at.ready);
  DisplayString(", mapped ");
  DisplayUint64(at.mapped);
  DisplayString(", held ");
  DisplayUint64(at.held);
  DisplayString(", dirty ");
  DisplayUint64(at.dirty);
  DisplayString(", zeroing ");
  DisplayUint64(at.zeroing);
  DisplayString("\n");
}

static uint64_t HeapCpuLos(uint64_t h, uint64_t k, uint64_t u, uint64_t bytes, uint64_t trace_bytes, uint64_t ret) {
  const uint64_t p = (bytes + kHeapPageBytes - 1) / kHeapPageBytes, charge = p * kHeapPageBytes;
  if (p > kLosPromise) {  // never coverable: before any charge
    RecordAbortCause(kCauseHeapLTooBig);
    UnitAbort(kAbortHeap, ret);
  }
#if defined(KRAKEN_LOS_PARK_TEST) && KRAKEN_LOS_PARK_TEST
  if (const uint64_t prev = Xchg64(&gLosParkPrev, 0); prev != 0) HeapCpuLosRelease(prev);  // before the take
#endif
  uint64_t fl = IrqSaveCli();
  uint64_t got = HeapBudgetTake(charge, charge);
  IrqRestore(fl);
  if (got == 0 && HeapBudgetRound()) {  // the budget refused: every CPU's allowance back, then once more
    fl = IrqSaveCli();
    got = HeapBudgetTake(charge, charge);
    IrqRestore(fl);
  }
  // The charging CPU, read after the take: a unit thread at a kernel rip does not move (thread_x64.h :51-59),
  // the round's interrupts-on stretch included, so it is the CPU whose word the take charged.
  const uint32_t cpu = ThisCpuIndex();
  if (got == 0) {
    RecordAbortCause(kCauseHeapBudget);  // before the wait: its settled retry adds kCauseAfterWait
    KRAKEN_GC_REFUSED_RAISE(true)  // the collector asked for, before the wait
    KRAKEN_ALLOC_WAIT_REFUSED(1, charge, h, k, u)
    UnitAbort(kAbortHeap, ret);
  }
  auto refund = [&]() {
    fl = IrqSaveCli();
    HeapBudgetRefund(charge);  // this CPU's: a unit thread at a kernel rip does not move (thread_x64.h :51-59)
    IrqRestore(fl);
  };
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  uint64_t rec = 0;
  if (const uint32_t why = DomLosCharge(charge, &rec); why != kDomAdmitOk) {
    refund();
#if KRAKEN_DOM_WAIT
    if (why == kDomAdmitShortBudget) DomWaitRefused(kDomWaitSlotL, h, k, u, charge, kAbortHeap, ret);  // L's wait
#endif
    DomChargeRefused(why, kAbortHeap, ret);
  }
#endif
  const uint64_t epoch = WaitLosEpoch();  // before the take: a pass after it wakes the wait below
  const uint64_t t0 = rdtsc();
  uint64_t tag = 0;
  LosShort why = kLosTaken;
  LosShortAt at;  // written by a short take only; read only then
  const uint64_t base = HeapLosAlloc(bytes, &tag, &why, &at);
  if (base == 0) {
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS && !(defined(KRAKEN_LOS_NEG_park_charged) && KRAKEN_LOS_NEG_park_charged)
    DomRecordRefund(rec, charge);  // a parked thread holds no charge (LOS_NEG=park_charged keeps it)
#endif
    refund();
    // A short take never aborts (it waits, or PANICs below), so only kLosTooBig (0 bytes) names a cause here.
    if (why == kLosTooBig) RecordAbortCause(kCauseHeapLTooBig);
    // The in-flight park line, once a boot (the report lines print only at the unit's end, so a unit that
    // hangs in its wait is judged by this one): interrupts on, no lock held.
    if (why != kLosTooBig && Cas64(&gLosParkedOnce, 0, 1) == 0) {  // Cas64 returns the old word
      DisplayString("los wait: parked (class ");
      DisplayUint64(LosLog2Up(p));
      DisplayString(", epoch ");
      DisplayUint64(epoch);
      DisplayString(")\n");
    }
    // A short take waits with no cap: the charge it passed leaves every class below half its slots and L's
    // frames at least p short of P (the budget charges before the take and credits after the retire), so what
    // it lacks is on its way. Each decision reads only the counts of the one hold where its pop failed
    // (LosShortAt); the tag, read after, only chooses what the zeroer waits for. VA: a Retired slot (the zeroer
    // reaps it once its tag passes) or a Reaping one (its reaper frees it and wakes L's waiters). Frames: held
    // (the same reap), dirty or being zeroed (the zeroers' pass, then the wake). Nothing on its way means the
    // budget's promise is broken: the numbers, then the PANIC.
    if (why == kLosShortVa) {
      if (at.retired + at.reaping == 0) {
        LosShortNumbers(p, at);
        PANIC("los: a class short with no retired or reaping slot");
      }
      LosZeroerWaitFor(tag);
      WaitLos(h, k, u, epoch);
    } else if (why == kLosShortReady) {
      if (at.held + at.dirty + at.zeroing == 0) {
        LosShortNumbers(p, at);
        PANIC("los: ready frames short with none held, dirty or zeroing");
      }
      LosZeroerWaitFor(tag);
      WaitLos(h, k, u, epoch);
    }
    UnitAbort(kAbortHeap, ret);  // only kLosTooBig: both short arms wait (WaitLos never returns) or PANIC
  }
  uint64_t* const words = reinterpret_cast<uint64_t*>(base);
  const uint64_t hdr = base + trace_bytes;
  words[trace_bytes / 8] = h | (k << kHeaderLenShift);  // the frames are zero: only the header is written
  const uint64_t i = (base - HeapLBase()) / kHeapPageBytes;
  // The charge words before the publication: a release wins Live -> Held only after it, so it reads them set.
  if (OrdLoad32(&gLosCpu[i]) != 0) PANIC("los: a large object's charging CPU already set at its take");
  OrdStore32(&gLosCpu[i], cpu + 1);
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  DomLosTaken(i, rec);
#endif
  HeapLosPublish(base, hdr);
  Xadd64(&gLosCharged, charge);
  const uint64_t t1 = rdtsc();
#if defined(KRAKEN_LOS_PARK_TEST) && KRAKEN_LOS_PARK_TEST
  OrdStore64(&gLosParkPrev, base);  // after the publication: the release's Live -> Held needs it Live
#endif
  for (uint64_t m = OrdLoad64(&gLosStallMax); t1 - t0 > m; m = OrdLoad64(&gLosStallMax)) {
    if (Cas64(&gLosStallMax, m, t1 - t0) == m) {  // this take's stall is now the max; else re-read and retry
      OrdStore64(&gLosStallClass, LosLog2Up(p));
      OrdStore64(&gLosStallCpu, cpu);
      break;
    }
  }
  KRAKEN_ALLOC_PLACE(charge, u)  // young to the heal by its publication (HeapLosPublish); the marker's L arm handles it
  return KRAKEN_COLOUR_BIRTH(hdr + 8);
}

/* A large object's release (the collector's, after it found the object unreached). HeapLosHold wins
   Live -> Held; while the slot is Held nobody else can take it, so its charge words are this release's
   alone: the charging CPU read and cleared, then the domain's refund (refund, then clear). Only then
   HeapLosRetire, from which the slot may be reaped and taken again on any CPU (its new owner sets the
   words before its publication), and last the budget's credit to the CPU that charged it (release before
   credit). A won release always finds the CPU set (HeapCpuLos sets it before the publication). */
uint64_t HeapCpuLosRelease(uint64_t base) {
  const uint64_t i = (base - HeapLBase()) / kHeapPageBytes;
  const uint64_t bytes = HeapLosHold(base);
  if (bytes == 0) return 0;
#if defined(KRAKEN_LOS_NEG_words_late) && KRAKEN_LOS_NEG_words_late
  // LOS_NEG=words_late (with LOS_PARK_TEST): the old order, the retire before the words, with its window
  // forced: the slot reaped at once, so the next take (LIFO: this slot) meets the words still set. The reap
  // wait has no bound: a tag that never passes ends the row at smoke's timeout with no PANIC, not as required.
  HeapLosRetire(base);
  for (HeapLosReap(); HeapLosReadyCounts().held != 0; HeapLosReap()) TlbLaggards(HeapLosPendingTag(kLosClasses));
  return bytes;
#endif
  const uint32_t c = OrdLoad32(&gLosCpu[i]);
  if (c == 0) PANIC("los: a large object's release with no charging CPU");
  OrdStore32(&gLosCpu[i], 0);
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  DomLosRefund(i, bytes);
#endif
#if !(defined(KRAKEN_LOS_NEG_held_leak) && KRAKEN_LOS_NEG_held_leak)  // LOS_NEG=held_leak: Held for good, credited
  HeapLosRetire(base);
#endif
  const uint64_t fl = IrqSaveCli();  // the credit counts on this CPU's own words, as HeapReclaimGroup's
  HeapBudgetCreditBytes(c - 1, bytes);
  IrqRestore(fl);
  Xadd64(&gLosCredited, bytes);
  return bytes;
}

void WaitLosCounts(uint64_t out[5]);  // thread_x64.cc

void HeapCpuLosReport() {
  const HeapLosCounts n = HeapLosCountsOf();
  DisplayString("los: allocs ");
  DisplayUint64(n.allocs);
  DisplayString(", releases ");
  DisplayUint64(n.releases);
  DisplayString(", worst per-CPU stall ");
  DisplayUint64(OrdLoad64(&gLosStallMax));
  DisplayString(" ticks (class ");
  DisplayUint64(OrdLoad64(&gLosStallClass));
  DisplayString(", cpu ");
  DisplayUint64(OrdLoad64(&gLosStallCpu));
  DisplayString("), budget charged ");
  DisplayUint64(OrdLoad64(&gLosCharged));
  DisplayString(", credited ");
  DisplayUint64(OrdLoad64(&gLosCredited));
  DisplayString("\n");
  uint64_t zw = 0, zt = 0;
  LosZeroerSpin(&zw, &zt);
  DisplayString("los zeroer: tag waits ");
  DisplayUint64(zw);
  DisplayString(", worst spin ");
  DisplayUint64(zt);
  DisplayString(" ticks\n");
  uint64_t w[5];
  WaitLosCounts(w);
  DisplayString("los wait: waits ");
  DisplayUint64(w[0]);
  DisplayString(", wakes ");
  DisplayUint64(w[1]);
  DisplayString(", bumps ");
  DisplayUint64(w[2]);
  DisplayString(", locked ");
  DisplayUint64(w[3]);
  DisplayString(", most woken ");
  DisplayUint64(w[4]);
  DisplayString("\n");
}
#define KRAKEN_LOS_ROUTE(bytes, trace_bytes) \
  if ((bytes) >= kLosThreshold) return HeapCpuLos(h, k, u, bytes, trace_bytes, ret);
#else
#define KRAKEN_LOS_ROUTE(bytes, trace_bytes)
#endif

// R30_NEG (test builds; build.sh): round_any_refusal runs the round before a
// domain refusal too; retry_place_only skips the retry's domain charge, so the
// retried object is bumped uncharged (DOM_ALLOC_AUDIT must end the run).
#if defined(KRAKEN_R30_NEG_round_any_refusal)
#define KRAKEN_R30_ROUND_ON(heap_refused) true
#else
#define KRAKEN_R30_ROUND_ON(heap_refused) (heap_refused)
#endif
#if defined(KRAKEN_R30_NEG_retry_place_only)
#define KRAKEN_R30_RETRY_CHARGE(h, k, u) true
#else
#define KRAKEN_R30_RETRY_CHARGE(h, k, u) KRAKEN_DOM_ALLOC_CHARGE(h, k, u)
#endif
extern "C" KRAKEN_SCC_ABI uint64_t SccRtAlloc(uint64_t h, uint64_t k, uint64_t u) {
  uint64_t ret = UnitReturnAddress();
  // u >= 2^59: 16u does not fit, and no block or run holds it.
  if (k >= (uint64_t{1} << kHeaderLenBits) || u >= (uint64_t{1} << 59)) {
    RecordAbortCause(kCauseHeapCount);
    UnitAbort(kAbortHeap, ret);
  }
  uint64_t n = (h >> kHeaderNShift) & ((uint64_t{1} << kHeaderNBits) - 1);
  uint64_t m = (h >> kHeaderMShift) & ((uint64_t{1} << kHeaderMBits) - 1);
  // k < 2^28 and n, m < 2^14, so 8kn and 8km are below 2^45; before the place and the budget.
  if (8 * k * n >= (uint64_t{1} << 32) || 8 * k * m >= (uint64_t{1} << 32)) {
    DisplayString("scc_rt_alloc: an object region of 4 GiB or more is refused\n");
    RecordAbortCause(kCauseHeapRegion4g);
    UnitAbort(kAbortHeap, ret);
  }
  uint64_t trace_bytes = 8 * k * m;
  uint64_t bytes = (8 * (1 + k * (n + m)) + 15) & ~uint64_t{15};
  if (bytes > 16 * u) {  // u < 2^59, so 16 * u fits
    UnitFault(kSccRtAlloc, ret, "the object takes more than 16 bytes per source unit");
  }
  KRAKEN_LOS_ROUTE(bytes, trace_bytes)  // LOS=1: 2 MiB and up is a large object (HeapCpuLos)
  const uint64_t take = bytes;  // the cursor's move: the object's 16-rounded size
  // Interrupts masked from the place to the bump: a kernel-code caller, which
  // may be preempted anywhere, then has no bump in flight at a switch or at a
  // round's give-back (heap_budget_x64.h). The object's bytes are its own after.
  uint64_t fl = IrqSaveCli();
  uint64_t why = 0;  // the place's refusal cause (HeapCpuNewBlock, HeapCpuRun)
  // The place and its two exits: a block out of its bounds faults, and the
  // zero wait blocks at this call (SccRtAlloc runs again when woken).
  const auto place = [&]() {
    why = 0;
    const uint64_t r = Place(take, fl, &why);
    if (r == 2) {
      IrqRestore(fl);
      UnitFault(kSccRtAlloc, ret, "the allocation block is not within its bounds");
    }
    if (r == 4 || r == 5) {
      IrqRestore(fl);
      ZeroWaitAlloc(h, k, u);
    }
    return r;
  };
  uint64_t run = place();
  // A heap refusal first runs one round (every CPU's allowance back,
  // HeapBudgetRound) and then the masked section once more, place and domain
  // charge; a refusal after it is the refusal below. A domain refusal runs no
  // round: the heap had room.
  bool charged = !KRAKEN_ALLOC_WAIT_PLACE_REFUSED(run) && KRAKEN_DOM_ALLOC_CHARGE(h, k, u);
  if (!charged && KRAKEN_R30_ROUND_ON(KRAKEN_ALLOC_WAIT_PLACE_REFUSED(run))) {
    IrqRestore(fl);
    const bool round = HeapBudgetRound();
    fl = IrqSaveCli();
    if (round) {
      run = place();
      charged = !KRAKEN_ALLOC_WAIT_PLACE_REFUSED(run) && KRAKEN_R30_RETRY_CHARGE(h, k, u);
    }
  }
  if (!charged) {  // a charge refusal stores its own cause (Refill)
    if (KRAKEN_ALLOC_WAIT_PLACE_REFUSED(run)) RecordAbortCause(run == 3 ? uint64_t{kCauseHeapRescanCapped} : why);  // before the wait: its retry stores again
    KRAKEN_GC_REFUSED_RAISE(KRAKEN_ALLOC_WAIT_PLACE_REFUSED(run))  // the collector asked for, before the wait
    IrqRestore(fl); KRAKEN_ALLOC_WAIT_REFUSED(run, take, h, k, u)
    if (!KRAKEN_ALLOC_WAIT_PLACE_REFUSED(run)) {  // the domain refused: the wait, a run placed for it given back first
      KRAKEN_DOM_WAIT_RUN_BACK(run)
      KRAKEN_DOM_WAIT_REFUSED(take, h, k, u, ret)
    }
    UnitAbort(kAbortHeap, ret);
  }
  uint64_t* words;
  if (run != 0) {
    KRAKEN_MARK_IRQ_RESTORE(fl);
    words = reinterpret_cast<uint64_t*>(run); KRAKEN_ALLOC_COUNT_SLOW(take, true)  // whole zero groups of its own
  } else {
    AllocBlock* b = reinterpret_cast<AllocBlock*>(readgsqword(offsetof(Cpu, alloc_block)));
    const uint64_t cur = OrdLoad64(&b->cur);
    OrdStore64(&b->cur, cur + take); KRAKEN_ALLOC_COUNT_SLOW(take, false)
    KRAKEN_MARK_IRQ_RESTORE(fl);
    words = reinterpret_cast<uint64_t*>(cur);
    for (uint64_t i = 0; i < bytes / 8; ++i) words[i] = 0;
  }
  words[trace_bytes / 8] = h | (k << kHeaderLenShift); KRAKEN_MARK_BIRTH(reinterpret_cast<uint64_t>(words) + trace_bytes + 8, fl) KRAKEN_ALLOC_PLACE(take, u)
  return KRAKEN_COLOUR_BIRTH(reinterpret_cast<uint64_t>(words) + trace_bytes + 8);
}

// Slot 1, scc_rt_alloc_tcb: thread_x64.cc.

/* scc_rt_print(p, n): the n bytes from p, as one out frame on the serial
   port and drawn on the screen (debug.h: "Serial frames", the HID mailbox). On Linux, scc's
   write loop; there is no error to report here. */
KRAKEN_SCC_ABI void SccRtPrint(const uint8_t* p, uint64_t n) {
  KRAKEN_KABI_SEEN(kSccRtPrint, reinterpret_cast<uint64_t>(p)) KRAKEN_HID_MBOX_TAP(p, n) SerialFrame(kSerialFrameOut, p, n);
  KRAKEN_HID_MBOX_SHOWN(p, n) ScreenChars(reinterpret_cast<const char*>(p), n);
}

/* scc_rt_park (slot 3): thread_x64.cc. Its counts, per CPU (Cpu::
   park_calls, park_spurious), printed when the unit ends: park calls, and
   wakes from the idle wait that found no thread to run (an interrupt whose
   handler unparked nothing; the timer is not armed but in the test builds
   that need a tick, stub_x64.cc). */

/* scc_rt_unpark(t) (slot 4) sets t's permit and, if t is blocked, puts it
   on this CPU's wake list (ThreadUnparkTcb), lock-free, so it may run in an
   interrupt handler (irq_x64.h); t runs at the next scheduling point
   (thread_x64.h). A wake from another CPU would need an IPI (SMP; no caller
   does that yet). */
/* The slot window's start and its high-water mark: the end of the last
   chunk of slots AllocSlot's refills have taken (so [0], [1] bound every
   TCB). A refill raises the mark (SlotChunkPublish) only once the chunk's
   pages are mapped, and chunks are taken in order under one lock, so every
   slot below the mark is mapped and zero-filled. A slot below the mark is a
   TCB once SlotPublish has stored its state, last: a slot a CPU's cache
   still holds reads state 0. The readers are NASM: IsSlotTcb (ord_x64.asm),
   slot 4's entry and SccRtUnpark (smp_ord_x64.asm). Each loads the mark
   with one MOV, then the state, and only then the TCB's other words, so
   they are read after both (reads are not reordered with other reads, Intel
   SDM Vol. 3A 11.2.2). [0] is never written. Telling live threads apart (an exited thread's
   slot passes too) is the slot's live bit, with the thread table (slots are never reused). */
extern "C" uint64_t gSlotWindowBounds[2];
uint64_t gSlotWindowBounds[2] = {kSlotWindowBase, kSlotWindowBase};

/* IsSlotTcb and SccRtUnpark (runtime_x64.h) are NASM. SccRtUnpark's
   refusal jumps to SccRtUnparkFault (below), which ends the unit as slot
   4's refusal does. SccRtUnpark and slot 4's entry share one slot test
   (smp_ord_x64.asm, SLOT_TEST) and then jump to ThreadUnparkTcb, so the
   mark load and the TCB's accesses are one NASM chain with no call; the
   slot test's constants are checked below (static_assert). */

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
  disable_interrupts(); KRAKEN_UNIT_STOP_CLAIM() KRAKEN_HEAP_END()  // heap_x64.h: HEAP_SELFTEST's end rows, whose fills wait for the zeroers too
  QuiesceHandedOutInterrupts(); ReportHeldMessages(); StopHandedOutInterrupts(); KRAKEN_UNIT_STOP_ROUND()  // irq_x64.h; pci_x64.h: masked, taken, held, then off
  StackReport();
  ZeroReport();  // zero_x64.h: after the stop round, every zeroer stopped at a point
  IrqPrintCounts(); KRAKEN_TSC_HOOK(TscReport());  // TSC=1: tsc_x64.h
  ThreadReport(); KRAKEN_DRIVE_REPORT(); KRAKEN_DT_REPORT() KRAKEN_PHASE_REPORT() KRAKEN_DOM_THREAD_REPORT(); KRAKEN_HEAL_DRILL_REPORT()
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  HeapCpuLosReport();
#endif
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
  KRAKEN_GC_DRIVER_END(status)  // GC_RECLAIM: the collection driver stopped first (gc_driver_x64.h)
#if defined(KRAKEN_END_HOLD_TEST) && KRAKEN_END_HOLD_TEST
  DevMemEndHoldTest();  // devmem_x64.h: the unit ends in an abort at interrupt time instead
#endif
  KRAKEN_HID_MBOX_EXIT() KRAKEN_TLB_PRE_EXIT() KRAKEN_LINE_STOP_TEST_EXIT() RuntimeOnKernelStack(status, 0, 0, &ExitOnKernelStack);  // stack_x64.h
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
   rule for a thread blocked in a routine). */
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
  KRAKEN_ENTRY_ONCE_DECL
  if (KRAKEN_ENTRY_ONCE_TEST) {
    // Once: the state the kernel enters the unit with (AllocThread: rdi =
    // the TCB, rsp = stack_top - 8, rbp = 0), a thread running at the entry's
    // frameless block entry (the reader's frameless-entry case).
    KRAKEN_ENTRY_ONCE_SET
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
   wrappers, which collect and then call SccRtAlloc and SccRtPrint. */
#include "gcmark_x64.h"  // SccGcVerifyAlloc, SccGcVerifyPrint, SccGcVerifyGrowEntry
#define KABI_TARGET_ALLOC KABI(SccGcVerifyAlloc)
#define KABI_TARGET_PRINT KABI(SccGcVerifyPrint)
#define KABI_GROW KABI(SccGcVerifyGrowEntry)  // and slot 10 (gcmark_x64.h)
#else
#define KABI_TARGET_ALLOC KABI(KRAKEN_KABI_ALLOC_TARGET)  // dom_alloc_x64.h
#define KABI_TARGET_PRINT KABI(SccRtPrint)
#define KABI_GROW KABI(SccRtGrow)
#endif
/* TIMER K1-K3: slots 49-54 numbered in every image (runtime_x64.h). An
   image without the domain slots (24-38) or the pass slots (39-48) fills
   them with entries whose routine ends the unit with a fault frame naming
   the slot (SccRtAbsent<n>), so that numbering stays global; so does an
   image without KRAKEN_ALARM_SLOTS (build.sh: only the test images that
   call them, until scc emits their callers) for 49-54, and one without
   DOMAINS for 52. */
// Slots 24-38 without DOMAINS: absent-slot fault entries, but for slot 38 under COLOURS=1, the
// E11 bridge (the heal leaf for every unit, count mode only). slot38_bridge_x64.h defines
// KRAKEN_ABSENT_DOM (the absent ones) and KRAKEN_SLOT38_BRIDGE (slot 38's word in gSccKabiTarget
// and gKabi, or nothing). A header, and this block keeps the six lines it replaced, so that no
// line below moves (UnitFault and PANIC report __LINE__).
#include "slot38_bridge_x64.h"
#if defined(KRAKEN_ALARM_SLOTS) && KRAKEN_ALARM_SLOTS && defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
#define KRAKEN_ABSENT_ALARM(X) X(49) X(50)
#define KABI_ALARM_SLOTS \
  KABI(SccRtAbsent49), KABI(SccRtAbsent50), KABI(SccRtHomeCore), KABI(SccRtAlarmRegister), KABI(SccRtSpawnFlags), \
      KABI(SccRtAlarmRearm),
#elif defined(KRAKEN_ALARM_SLOTS) && KRAKEN_ALARM_SLOTS
#define KRAKEN_ABSENT_ALARM(X) X(49) X(50) X(52)
#define KABI_ALARM_SLOTS \
  KABI(SccRtAbsent49), KABI(SccRtAbsent50), KABI(SccRtHomeCore), KABI(SccRtAbsent52), KABI(SccRtSpawnFlags), \
      KABI(SccRtAlarmRearm),
#else
#define KRAKEN_ABSENT_ALARM(X) X(49) X(50) X(51) X(52) X(53) X(54)
#define KABI_ALARM_SLOTS \
  KABI(SccRtAbsent49), KABI(SccRtAbsent50), KABI(SccRtAbsent51), KABI(SccRtAbsent52), KABI(SccRtAbsent53), \
      KABI(SccRtAbsent54),
#endif
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS && defined(KRAKEN_DOMAINS_OPASS) && KRAKEN_DOMAINS_OPASS
#define KRAKEN_ABSENT_PASS(X)
#else
#define KRAKEN_ABSENT_PASS(X) X(39) X(40) X(41) X(42) X(43) X(44) X(45) X(46) X(47) X(48)
#endif
#define KRAKEN_ABSENT_DECL(n) [[noreturn]] KRAKEN_SCC_ABI void SccRtAbsent##n(); void SccKabiEntry##n();
#define KRAKEN_ABSENT_TARGET(n) KABI(SccRtAbsent##n),
#define KRAKEN_ABSENT_SLOT(n) KABI(SccKabiEntry##n),
#define KRAKEN_ABSENT_ENTRY(n) KRAKEN_KABI_ENTRY_CALL("SccKabiEntry" #n, n, "*gSccKabiTarget+8*" #n "(%rip)")
extern "C" {
KRAKEN_ABSENT_DOM(KRAKEN_ABSENT_DECL)
KRAKEN_ABSENT_PASS(KRAKEN_ABSENT_DECL)
KRAKEN_ABSENT_ALARM(KRAKEN_ABSENT_DECL)
void SccKabiEntry49(), SccKabiEntry50(), SccKabiEntry51(), SccKabiEntry52(), SccKabiEntry53(), SccKabiEntry54();
}
/* The routines, in SccKabiSlot order, that the slot entries call. */
extern "C" const void* const gSccKabiTarget[kSccKabiSlotCount];
const void* const gSccKabiTarget[kSccKabiSlotCount] = {
    KABI_TARGET_ALLOC,       KABI(SccRtAllocTcb),     KABI_TARGET_PRINT,
    KABI(SccRtPark),         KABI(SccRtUnpark),       KABI(SccRtAbort),
    KABI(SccRtExitThreadEntry), KABI(SccRtExitProcess),  KABI(SccRtStackTake),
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
    KRAKEN_ABSENT_DOM(KRAKEN_ABSENT_TARGET) KRAKEN_SLOT38_BRIDGE KRAKEN_ABSENT_PASS(KRAKEN_ABSENT_TARGET)
    KABI_ALARM_SLOTS
};
#define KRAKEN_ABSENT_DEF(n)                                                 \
  extern "C" [[noreturn]] KRAKEN_SCC_ABI void SccRtAbsent##n() {             \
    UnitFault(n, UnitReturnAddress(), "slot " #n " is not provided by this kernel"); \
  }
KRAKEN_ABSENT_DOM(KRAKEN_ABSENT_DEF)
KRAKEN_ABSENT_PASS(KRAKEN_ABSENT_DEF)
KRAKEN_ABSENT_ALARM(KRAKEN_ABSENT_DEF)
#undef KRAKEN_ABSENT_DEF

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
static_assert(~kColourMask == 0xFFFF8FFFFFFFFFFFULL, "smp_ord_x64.asm SLOT_TEST, ord_x64.asm IsSlotTcb: the mask");
static_assert(kSlotStride == 0x4000 && kTcbPrefix == 0x100 && kSlotWindowBase % kSlotStride == 0,
              "smp_ord_x64.asm SLOT_TEST, ord_x64.asm IsSlotTcb: the slot test");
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
// SccRtUnpark's refusal (smp_ord_x64.asm jumps here): as before the fold,
// the unit's fault with the unit's return address.
extern "C" KRAKEN_UNPARK_REFUSED_NORETURN KRAKEN_SCC_ABI void SccRtUnparkFault() {
#if KRAKEN_UNPARK_SELFTEST
  if (gUnparkProbe) {
    ++gUnparkRefusals;
    return;  // to SccRtUnpark's caller, as SccRtUnpark jumped here
  }
#endif
  UnitFault(kSccRtUnpark, UnitReturnAddress(), "the thread is not a TCB");
}

// SccKabiLeaf24 (runtime_x64.h): runtime only, in no unit's table yet.
__asm__(".text\n.globl SccKabiLeaf24\nSccKabiLeaf24:\n"
        "  rdtsc\n  shlq $32, %rdx\n  orq %rdx, %rax\n  ret\n");

// ThreadUnparkTcb (smp_ord_x64.asm): the permit and the wake. Its offsets:
static_assert(offsetof(SccTcb, state) == 304 && kThreadBlocked == 5 &&
                  offsetof(SccTcb, wake_next) == 384 && offsetof(SccTcb, remote_link) == 392,
              "ThreadUnparkTcb's offsets");
static_assert(offsetof(Cpu, wake_head) == 96 && offsetof(Cpu, resched) == 104 &&
                  offsetof(Cpu, wake_pushes) == 128,
              "ThreadUnparkTcb's and the slot entries' %gs offsets");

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
  // The birth stamp: t's ThreadId (main's rdi) is t's address with t's good
  // colour (ThreadIdOf), and so is its id word; each two-colour bad mask gives
  // the third colour as the good one.
  constexpr uint64_t kC = uint64_t{1} << kColourShift;
  bool stamp = t->gprs.rdi == (a | GoodColourOf(t->bad_mask)) && t->tid == t->gprs.rdi && GoodColourOf(0) == 0 &&
               GoodColourOf(2 * kC | 4 * kC) == kC && GoodColourOf(kC | 4 * kC) == 2 * kC &&
               GoodColourOf(kC | 2 * kC) == 4 * kC;
  fails += !stamp;
  DisplayString(stamp ? "unpark selftest: birth colour: ok\n" : "unpark selftest: birth colour: BAD\n");
  for (uint64_t c = 0; c < kColours; ++c) {
    uint64_t id = a | c << kColourShift;
    t->permit = 0;
    CallEntry4(id);
    bool entry = OrdLoad64(&t->permit) == 1;
    t->permit = 0;
    SccRtUnpark(reinterpret_cast<SccTcb*>(id));
    bool routine = OrdLoad64(&t->permit) == 1;
    // t's self (its %fs:0 once it runs) stays the colour-free address.
    bool self = t->self == a;
    fails += !entry + !routine + !self;
    DisplayString("unpark selftest: colour ");
    DisplayUint64(c);
    DisplayString(entry && routine && self ? ": ok\n" : ": BAD\n");
  }
  t->permit = 0;
  uint64_t heap = HeapSBase();  // an address in S (heap_x64.h), never a slot
  // t's slot's start, its second word and its object header (a - 8), and
  // a + 8, all in t's slot; next: the mark's TCB (a + kSlotStride may be a kernel thread's).
  const uint64_t slot = a - kTcbPrefix;
  const uint64_t next = OrdLoad64(&gSlotWindowBounds[1]) + kTcbPrefix;
  const uint64_t refused[] = {heap, slot, slot + 8, a - 8, a + 8, a + kSlotStride / 2,
                              kSlotWindowBase - kSlotStride + kTcbPrefix,
                              kSlotWindowBase + kSlotWindowBytes + kTcbPrefix, 0,
                              0xFFFF810000000000ULL, next};
  uint64_t taken = 0;
  for (uint64_t r : refused) taken += IsSlotTcb(r & ~kColourMask) ? 1 : 0;
  taken += IsSlotTcb(a) ? 0 : 1;  // t's own TCB is taken
  // The same addresses through slot 4's entry and through SccRtUnpark, in
  // colour 5: each refused, and t's permit untouched.
  gUnparkProbe = true;
  for (uint64_t r : refused) {
    uint64_t before = gUnparkRefusals;
    t->permit = 0;
    CallEntry4(r | uint64_t{5} << kColourShift);
    SccRtUnpark(reinterpret_cast<SccTcb*>(r | uint64_t{5} << kColourShift));
    taken += gUnparkRefusals == before + 2 && t->permit == 0 ? 0 : 1;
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
    KABI(SccKabiEntry36),    KABI(SccKabiEntry37),    KABI(SccKabiLeaf38),  // heal_x64.cc's leaf
#if defined(KRAKEN_DOMAINS_OPASS) && KRAKEN_DOMAINS_OPASS
    KABI(SccKabiEntry39),    KABI(SccKabiEntry40),    KABI(SccKabiEntry41),
    KABI(SccKabiEntry42),    KABI(SccKabiEntry43),    KABI(SccKabiEntry44),
    KABI(SccKabiEntry45),    KABI(SccKabiEntry46),    KABI(SccKabiEntry47),
    KABI(SccKabiLeaf48),
#endif
#endif
    KRAKEN_ABSENT_DOM(KRAKEN_ABSENT_SLOT) KRAKEN_SLOT38_BRIDGE KRAKEN_ABSENT_PASS(KRAKEN_ABSENT_SLOT)
    KABI(SccKabiEntry49),    KABI(SccKabiEntry50),    KABI(SccKabiEntry51),
    KABI(SccKabiEntry52),    KABI(SccKabiEntry53),    KABI(SccKabiEntry54),
}};
static_assert(kSccRtHomeCore == 51 && kSccRtSpawnFlags == 53 && kSccRtAlarmRearm == 54 && kSccKabiSlotCount == 55,
              "the timer slots are 49-54, the last");
// The slot entries 49-54 and the absent slots': every one guarded.
__asm__(".text\n" KRAKEN_ABSENT_DOM(KRAKEN_ABSENT_ENTRY) KRAKEN_ABSENT_PASS(KRAKEN_ABSENT_ENTRY)
        KRAKEN_KABI_ENTRY_CALL("SccKabiEntry49", 49, "*gSccKabiTarget+8*49(%rip)")
        KRAKEN_KABI_ENTRY_CALL("SccKabiEntry50", 50, "*gSccKabiTarget+8*50(%rip)")
        KRAKEN_KABI_ENTRY_CALL("SccKabiEntry51", 51, "*gSccKabiTarget+8*51(%rip)")
        KRAKEN_KABI_ENTRY_CALL("SccKabiEntry52", 52, "*gSccKabiTarget+8*52(%rip)")
        KRAKEN_KABI_ENTRY_CALL("SccKabiEntry53", 53, "*gSccKabiTarget+8*53(%rip)")
        KRAKEN_KABI_ENTRY_CALL("SccKabiEntry54", 54, "*gSccKabiTarget+8*54(%rip)"));
#undef KRAKEN_ABSENT_DECL
#undef KRAKEN_ABSENT_TARGET
#undef KRAKEN_ABSENT_SLOT
#undef KRAKEN_ABSENT_ENTRY
#undef KABI
#undef KABI_ALLOC
#undef KABI_PRINT

bool CheckUnitKabi(const SccUnitKabi* table) { KRAKEN_KABI_RECLAIM_REFUSE(table) KRAKEN_KABI_GS_REFUSE(table)
  if (!KRAKEN_KABI_MAGIC_OK(table)) {
    DisplayString("raw unit refused: no routine table (magic " KRAKEN_KABI_MAGICS ") at the "
                  "start of its writable segment\n");
    return false;
  }
  if (KRAKEN_KABI_COUNT_REFUSED(table->slot_count)) {
    DisplayString("raw unit refused: its routine table uses 0x");
    DisplayUint64(table->slot_count);
    DisplayString(" slots; this kernel needs 0x");
    DisplayUint64(kSccKabiSlotCount);
    if (KRAKEN_KABI_COUNT_DEVMEM) DisplayString(" or 0x");
    if (KRAKEN_KABI_COUNT_DEVMEM) DisplayUint64(kSccKabiSlotCountDevmem);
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

/* A thread's good colour (bits 46:44, start.h), from its bad mask
   (SccTcb::bad_mask, %fs:48), never from a global phase: in the window in
   which the threads flip one by one, a thread not yet flipped still holds
   references healed under its old mask. A bad mask is two of the three
   colour bits and the good colour the third; a bad mask of 0 (no collector)
   makes every colour pass, and the good colour is then 0. A new heap
   reference takes it (ColourAtBirth, runtime_x64.h), and so does a ThreadId
   (ThreadIdOf). */
uint64_t GoodColourOf(uint64_t bad_mask) {
  return bad_mask == 0 ? 0 : ~bad_mask & kColourMask;
}

/* The ThreadId of the thread whose TCB is at t, for a thread whose bad
   mask is bad_mask: the TCB's address with that thread's good colour. A
   ThreadId is a reference to its slot, traced like a heap reference: it
   passes its holder's barrier, is healed and recoloured as one, and keeps
   the slot from reuse while reachable. Copies of one id may differ in
   colour, so the compiler compares ids without colour (ifeq, a cell's cas).
   The TCB's own address (self, %fs:0) never carries a colour; `current`
   reads the id word (tid, ThreadMaskSet). */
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

extern "C" uint32_t gCpuCount;  // stub_x64.cc: the CPUs started

namespace {
// Slots handed out to the caches: slot i is at kSlotWindowBase + i *
// kSlotStride. Taken in order, in chunks, under gSlotLock, with interrupts
// masked on the CPU that holds it.
uint64_t gSlotsHandedOut = 0;
uint32_t gSlotLock = 0;
constexpr uint64_t kSlotCount = kSlotWindowBytes / kSlotStride;
// Page-table pages one slot's mapping may need at most (a PDPT, a page
// directory and a page table). They come from the page pool: a unit's
// request takes them first (UnitTablesTake) or is refused.
constexpr uint64_t kSlotTablePages = 3;
// A refill's most slots (K), and the table pages a chunk of them may need
// (it may cross one boundary of each table level).
constexpr uint64_t kSlotChunk = 64;
constexpr uint64_t kChunkTablePages = 2 * kSlotTablePages;
constexpr uint64_t kNoSlot = ~uint64_t{0};
static_assert(kSlotCount <= (uint64_t{1} << 32), "a slot index fits 32 bits");

struct SlotLock {
  SlotLock() : rflags(SpinAcquireIrq32(&gSlotLock)) {}
  ~SlotLock() { SpinReleaseIrq32(&gSlotLock, rflags); }
  uint64_t rflags;
};
struct IrqOff {
  IrqOff() : flags(IrqSaveCli()) {}
  ~IrqOff() { IrqRestore(flags); }
  uint64_t flags;
};

/* A CPU's slot cache, on its own line: range packs the slots it holds,
   [next, end), next in bits 0-31 and end in 32-63. Its owner pops from next
   and another CPU takes one from end (SlotSteal), each by LOCK CMPXCHG of
   the whole word, so the two never hand out one slot twice; only the owner
   refills it, and only when it is empty (no steal writes an empty word),
   with a plain store. Slot indices only grow, so a stale word never matches
   again. Every slot in a cache was paid for as a unit request (its pages
   came from PageAllocForUnit), so a unit spawn never pops a slot whose
   pages came from the reserve. The counts are the owner's (plain). */
struct alignas(64) SlotCache {
  uint64_t range;
  uint64_t refills, steals, refusals, cached_at_refusal;
};
SlotCache gSlotCache[kMaxCpus];

uint64_t SlotPop(SlotCache& c) {
  uint64_t r = OrdLoad64(&c.range);
  while ((r & 0xFFFFFFFF) < (r >> 32)) {
    const uint64_t o = Cas64(&c.range, r, r + 1);
    if (o == r) return r & 0xFFFFFFFF;
    r = o;
  }
  return kNoSlot;
}

uint64_t SlotSteal(SlotCache& c) {
  uint64_t r = OrdLoad64(&c.range);
  while ((r & 0xFFFFFFFF) < (r >> 32)) {
    const uint64_t o = Cas64(&c.range, r, r - (uint64_t{1} << 32));
    if (o == r) return (r >> 32) - 1;
    r = o;
  }
  return kNoSlot;
}

// The slots every cache holds now (a sum of the words read one by one).
uint64_t SlotCachedSum() {
  uint64_t n = 0;
  for (SlotCache& c : gSlotCache) {
    const uint64_t r = OrdLoad64(&c.range);
    n += (r >> 32) - (r & 0xFFFFFFFF);
  }
  return n;
}

/* A refill's slot count: K while memory is plentiful, tapered to at most
   the unit room over 4 N pages (N the CPUs started) once it is not, so the
   caches together hold at most about a quarter of the room left at their
   refills; 0 when not even one slot's pages and tables are unit room. */
uint64_t SlotRefillCount(uint64_t pages) {
  const uint64_t n = gCpuCount > 1 ? gCpuCount : 1;
  uint64_t k = kSlotChunk;
  while (k > 1 && !PagesAvailableForUnit(4 * n * k * pages)) k /= 2;
  while (k > 0 && !PagesAvailableForUnit(k * pages + kChunkTablePages)) k /= 2;
  return k;
}

/* The refill's slot count once its chunk's page tables are the unit's: k,
   clamped to the window as map_chunk clamps it, if UnitTablesTake
   (x64_mmu.h) found or took every table [first, first + k) needs; 0 if they
   were refused (no refill: the request steals, or a unit's is refused).
   Under gSlotLock, first being gSlotsHandedOut (the slot pages' takes run
   under it too, SlotPagesTake). */
uint64_t SlotRefillTables(uint64_t first, uint64_t k) {
  if (k > kSlotCount - first) k = kSlotCount - first;
  return k != 0 && UnitTablesTake(kSlotWindowBase + first * kSlotStride, k * kSlotStride, 0) ? k : 0;
}

// One slot's pages: unit pages, or, for `reserve`, the kernel's (which may
// use the reserve). All or none: a page the cache race refused gives back
// the ones taken.
bool SlotPagesTake(uint64_t* pa, uint64_t pages, bool reserve) {
  for (uint64_t k = 0; k < pages; ++k) {
    pa[k] = reserve ? PageAlloc() : PageAllocForUnit();
    if (pa[k] == 0) {
      for (uint64_t j = 0; j < k; ++j) PageFree(pa[j]);
      return false;
    }
  }
  return true;
}
}  // namespace

uint64_t SlotPages() {
  return (kTcbPrefix + ThreadStackOffset() + sizeof(SccThreadStack) + 4095) / 4096;
}

SccTcb* AllocSlot(uint64_t header, bool unit) {
  // The TCB and the kernel's stack state (stack_x64.h) after the prefix.
  uint64_t pages = SlotPages();
  if (pages * 4096 > kSlotStride) PANIC("a TCB with its stack state does not fit a slot");
  KRAKEN_SPAWN_LAT_SPIN();  // SPAWN_LAT=slot_spin only (runtime_x64.h)
  IrqOff off;               // the pop and the publication on one CPU
  const uint32_t me = ThisCpuIndex();
  SlotCache& c = gSlotCache[me];
  uint64_t i = SlotPop(c);
  if (i == kNoSlot) {
    SlotLock lock;
    // Map `want` slots from gSlotsHandedOut on and raise the mark past them:
    // the number mapped (a page race may stop it early). The pages came
    // zeroed. A slot page is never freed (slots are not reused), so its
    // identity mapping is never handed out again. scc's coverage check
    // assumes this (LvbCoverX64, the spawn contract): a new thread's
    // checkpoint word (SccTcb::ckpt) is 0, below every flipped generation, so
    // the thread is checkpointed before its first instruction: its spawn
    // words are recoloured and its bad mask set. A slot handed out again
    // must reset that word.
    auto map_chunk = [&](uint64_t want, bool reserve) -> uint64_t {
      const uint64_t first = gSlotsHandedOut;
      if (want > kSlotCount - first) want = kSlotCount - first;
      uint64_t made = 0;
      for (; made < want; ++made) {
        const uint64_t slot = kSlotWindowBase + (first + made) * kSlotStride;
        uint64_t pa[kSlotStride / 4096];
        if (!SlotPagesTake(pa, pages, reserve)) break;
        for (uint64_t k = 0; k < pages; ++k) Map4kPage(slot + 4096 * k, pa[k], PageType::kWriteBack);
      }
      if (made != 0) {
        gSlotsHandedOut = first + made;  // read only under gSlotLock
        SlotChunkPublish(kSlotWindowBase + (first + made) * kSlotStride);
      }
      return made;
    };
    uint64_t refused = kCauseThreadsSlotWindow;  // why a unit request finds no slot (below)
    if (gSlotsHandedOut >= kSlotCount) {
      if (!unit) PANIC("AllocSlot: the slot window is full");
    } else if (const uint64_t first = gSlotsHandedOut, want = SlotRefillCount(pages), tables = SlotRefillTables(first, want),
               made = map_chunk(tables, false);
               made != 0) {
      // This cache's new chunk, the first slot for this request.
      OrdStore64(&c.range, (first + made) << 32 | (first + 1));
      ++c.refills;
      i = first;
    } else {
      refused = want != 0 && tables == 0 ? kCauseThreadsSlotTables : kCauseThreadsSlotPages;
    }
    // No unit room for a refill: one slot from another CPU's cache. Under the
    // lock no refill completes meanwhile, so a refusal below means every cache
    // was empty when this pass read it.
#if !(defined(KRAKEN_SLOT_NEG) && KRAKEN_SLOT_NEG == 1)  // SLOT_NEG=no_steal: skipped
    for (uint32_t j = 0; i == kNoSlot && j < kMaxCpus; ++j) {
      if (j != me) i = SlotSteal(gSlotCache[j]);
      if (i != kNoSlot) ++c.steals;
    }
#endif
    if (i == kNoSlot) {
      ++c.refusals;
      const uint64_t held = SlotCachedSum();
      if (held > c.cached_at_refusal) c.cached_at_refusal = held;
      if (unit) {
        RecordAbortCause(refused);  // read only by the unit's abort that follows (thread_x64.cc, SccRtAllocTcb)
        return nullptr;
      }
      // A kernel request: one slot whose pages, and page tables, may come from the reserve, never cached.
      const uint64_t first = gSlotsHandedOut;
      if (first >= kSlotCount) PANIC("AllocSlot: the slot window is full");
      if (!KernelTablesTake(kSlotWindowBase + first * kSlotStride, kSlotStride)) PANIC("AllocSlot: no page tables");
      if (map_chunk(1, true) == 0) PANIC("AllocSlot: no page");
      i = first;
    }
  }
  auto* t = reinterpret_cast<SccTcb*>(kSlotWindowBase + i * kSlotStride + kTcbPrefix);
  // The TCB's words, then its state: only now may the slot test take it.
  // SlotPublish (smp_ord_x64.asm) stores the header at t - 8, self, saved =
  // kSavedNone and rq = {}, then state = kThreadAllocated, all plain stores
  // in that order, so a CPU that loads the mark, then the nonzero state, and
  // then reads t sees them (the slot test, then ThreadUnparkTcb). Every
  // other word of the TCB and its stack state is the pages' zero fill.
  SlotPublish(t, header);
  return t;
}

/* The slot caches' counts (SLOT_EXHAUST and SPAWN_LAT images print them). */
void SlotCacheCounts(uint64_t* refills, uint64_t* steals, uint64_t* refusals, uint64_t* cached_at_refusal,
                     uint64_t* cached_now, uint64_t* handed_out) {
  *refills = *steals = *refusals = *cached_at_refusal = 0;
  for (const SlotCache& c : gSlotCache) {
    *refills += c.refills;
    *steals += c.steals;
    *refusals += c.refusals;
    if (c.cached_at_refusal > *cached_at_refusal) *cached_at_refusal = c.cached_at_refusal;
  }
  *cached_now = SlotCachedSum();
  *handed_out = gSlotsHandedOut;
}

/* The first slot this CPU's cache holds and has not published, or 0 (the
   slot self-test's probe: the slot test must refuse it). */
uint64_t SlotCachePeek() {
  const uint64_t r = OrdLoad64(&gSlotCache[ThisCpuIndex()].range);
  return (r & 0xFFFFFFFF) < (r >> 32) ? kSlotWindowBase + (r & 0xFFFFFFFF) * kSlotStride + kTcbPrefix : 0;
}

SccTcb* AllocThread(const void* entry, const SccStartBlock* start) {
  // Each thread's TCB is in a slot of the slot window
  // (lower half; AllocSlot), and its first stack is a range of class 0 from
  // the stack pool, in the stack window (upper half, stack_x64.h), as scc's
  // thread_init takes one (the boot thread's stack comes from scc's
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
  // The initial bad mask (windows_x64.h): 0, every colour passing, without
  // COLOURS. Once phases flip, this must be the current phase's, or main's
  // first heap references carry a stale colour.
  ThreadMaskSet(new_thread, kInitialBadMask);
  new_thread->index = 0;
  new_thread->kabi = nullptr;  // reserved (SccUnitKabi)
  new_thread->rip = reinterpret_cast<uint64_t>(entry);
  // scc_rt_main's arguments (start.h, Entry).
  // main's ThreadId at its own good colour: its id word (TID_NEG=unwritten
  // leaves the word 0, not this).
  new_thread->gprs.rdi = ThreadIdOf(new_thread, new_thread->bad_mask);
  new_thread->gprs.rsi = reinterpret_cast<uint64_t>(start);
  InitThreadXstate(new_thread);
  // Its code is the kernel's in the self-tests (thread_x64.h, "Preemption").
  new_thread->kernel_code = InKernelImage(reinterpret_cast<uint64_t>(entry)); KRAKEN_DOM_HOME_ROOT(new_thread);
  *ThreadStackOf(new_thread) = {};
  // Every register is in the TCB: RuntimeEnterThread starts it (EnterThread).
  new_thread->state = kThreadRunnable;
  new_thread->saved = kSavedFull;
  ThreadsAddMain(new_thread); StackTrimmerStart(); KRAKEN_LOS_ZEROER_START()  // rule L's trimmer and L's zeroer, homed here (the boot CPU)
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
  wrmsr(kFsBaseMSR, (uint64_t)tcb); tcb->alloc_blk = readgsqword(offsetof(Cpu, alloc_block));
  tcb->rflags = 0x202;
  tcb->state = kThreadRunning;
  tcb->saved = kSavedNone;
  RuntimeEnterThread();
}

#if KRAKEN_THREAD_SELFTEST == 1
/* THREAD_SELFTEST=1 (build.sh), after main's slot and before its thread
   runs: main's TCB is at kTcbPrefix into its slot with main's header; then
   10 000 kernel slots (AllocSlot), each with a different header: each TCB
   at kTcbPrefix into a slot above the previous one (this CPU's cache hands
   out slots in order, and a refill's chunk lies above every slot handed out
   before it), its header at tcb - 8 and its kernel record set up; the
   high-water mark refuses the next TCB before AllocSlot and takes it after,
   and refuses the slot's start, its second word and tcb + 8; the next slot
   the cache holds, mapped and below the mark, is refused until published;
   each mapped page of a slot is a page of the page allocator's block (a
   word written through the slot reads back through the page's identity
   address), and the last mapped word came zeroed; every 97th TCB is
   unparked through slot 4's entry and through SccRtUnpark in colour i mod
   8. Then the page allocator's count grew by exactly the pages of the slots
   handed out to caches, and one unit slot (PageAllocForUnit) is handed out
   with the reserve untouched. A line per check, then "threads: slot
   self-test ok" (or FAILED); returns, and the unit runs. */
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
  uint64_t probes = 0, bad_probe = 0, chunks = 0;
  const uint64_t handed0 = gSlotsHandedOut, cached0 = SlotCachedSum();
  // The previous TCB this loop took (0 before the first): this CPU's cache hands out slots in order, and a
  // refill's chunk lies above every slot handed out before it.
  uint64_t prev = 0;
  for (uint64_t i = 0; i < kN; ++i) {
    const uint64_t next = OrdLoad64(&gSlotWindowBounds[1]) + kTcbPrefix;
    bad_mark += IsSlotTcb(next) ? 1 : 0;  // not handed out yet
    const uint64_t h = SccHeader(kHeaderKindPinned, kSccTcbFieldBytes / 8 + i % 7, i % 31) |
                       uint64_t{1} << kHeaderLenShift;
    SccTcb* t = AllocSlot(h, false);
    const uint64_t a = reinterpret_cast<uint64_t>(t);
    const uint64_t slot = a - kTcbPrefix;
    chunks += prev != 0 && a != prev + kSlotStride ? 1 : 0;
    bad_layout += (prev == 0 || a > prev) && slot % kSlotStride == 0 && t->self == a &&
                          t->state == kThreadAllocated && t->saved == kSavedNone &&
                          t->rq.left == nullptr && t->rq.right == nullptr && t->rq.weight == 0
                      ? 0
                      : 1;
    bad_header += header_of(t) == h ? 0 : 1;
    bad_mark += OrdLoad64(&gSlotWindowBounds[1]) >= slot + kSlotStride &&
                        IsSlotTcb(a) && !IsSlotTcb(slot) && !IsSlotTcb(slot + 8) &&
                        !IsSlotTcb(a + 8)
                    ? 0
                    : 1;
    // The next slot this CPU's cache holds: mapped, below the mark, not published, so not a TCB.
    if (const uint64_t q = SlotCachePeek(); q != 0) {
      ++probes;
      bad_probe += q < OrdLoad64(&gSlotWindowBounds[1]) && !IsSlotTcb(q) ? 0 : 1;
    }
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
      const bool entry = OrdLoad64(&t->permit) == 1;
      t->permit = 0;
      SccRtUnpark(reinterpret_cast<SccTcb*>(id));
      const bool routine = OrdLoad64(&t->permit) == 1;
      t->permit = 0;
      bad_unpark += entry && routine ? 0 : 1;
    }
    prev = a;
  }
  fails += say("10000 slots: each TCB at slot + 256, below the mark, after the previous slot, set up", bad_layout);
  fails += say("10000 slots: each header at tcb - 8", bad_header);
  fails += say("10000 slots: the mark takes a TCB only once handed out, refuses its slot's start, "
               "slot + 8 and tcb + 8",
               bad_mark);
  DisplayString("threads: slot cache probes ");
  DisplayUint64(probes);
  DisplayString(", chunks after the first ");
  DisplayUint64(chunks);
  DisplayString("\n");
  fails += say("10000 slots: a slot the cache holds, below the mark, is not a TCB until published",
               probes != 0 ? bad_probe : 1);
  fails += say("10000 slots: mapped pages of the page allocator's block, zeroed", bad_pages);
  fails += say("10000 slots: unpark through slot 4's entry and the routine, every colour",
               bad_unpark);
  const PageAllocCounts c1 = PageAllocGetCounts();
  const uint64_t handed1 = gSlotsHandedOut;
  DisplayString("threads: allocs ");
  DisplayUint64(c1.allocs - c0.allocs);
  DisplayString(", frees ");
  DisplayUint64(c1.frees - c0.frees);
  DisplayString(", handed out ");
  DisplayUint64(handed1 - handed0);
  DisplayString(", cached before ");
  DisplayUint64(cached0);
  DisplayString(", after ");
  DisplayUint64(SlotCachedSum());
  DisplayString("\n");
  fails += say("page allocator: allocs grew by the pages of the slots handed out to caches exactly",
               c1.allocs - c0.allocs == (handed1 - handed0) * pages &&
                       cached0 + (handed1 - handed0) - SlotCachedSum() == kN &&
                       c1.frees == c0.frees
                   ? 0
                   : 1);
  SccTcb* u = AllocSlot(kMainTcbHeader, true);
  const PageAllocCounts c2 = PageAllocGetCounts();
  fails += say("a unit slot: handed out from unit pages, after the others",
               u != nullptr && reinterpret_cast<uint64_t>(u) > prev &&
                       header_of(u) == kMainTcbHeader && IsSlotTcb(reinterpret_cast<uint64_t>(u)) &&
                       c2.unit_refused == c1.unit_refused &&
                       c2.allocs - c1.allocs == (gSlotsHandedOut - handed1) * pages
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

/* ---------------------------------------------------------------------- */
/* The routine table of a unit that is not a domain unit (its GC maps are version 2, or version 3
   with F bit 0 clear) in a DOMAINS image: gKabi with every slot that a non-DOMAINS image built
   with the same other knobs leaves absent (38 excepted, as under the E11 bridge, slot38_bridge_x64.h)
   replaced by that slot's fault entry. The entries and the list of their slots are trusted
   (kabi_nodom_x64.cc, KabiNoDomEntry); this fill is not, as gKabi and 7a (dom_unit_x64.cc) are
   not. The trusted reach check (gctab_x64.cc, SccGcReachCheck) runs after the table is made
   read-only and refuses the unit unless every listed slot holds its fault entry. Appended here so
   that no line above moves. */
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
const void* KabiNoDomRoutine(uint64_t i) {
#if defined(KRAKEN_KABI_NODOM_NEG) && KRAKEN_KABI_NODOM_NEG == 1
  // KABI_NODOM_NEG=leave26 (build.sh, test only): slot 26 keeps gKabi's routine, so the reach
  // check must refuse a non-domain unit.
  if (i == 26) return gKabi.routine[i];
#endif
  if (const void* e = KabiNoDomEntry(i)) return e;
  return i < kSccKabiSlotCount ? gKabi.routine[i] : nullptr;
}

void KabiTableIdentityReadOnly(uint64_t table_virtual_address) {
  SetPageReadOnlyNoExecute(PhysicalAddressForVirtualAddress(table_virtual_address));
}
#endif  // KRAKEN_DOMAINS

void FillUnitKabiFor(SccUnitKabi* table, bool dom) {
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  if (!dom) {
    for (uint64_t i = 0; i < table->slot_count; ++i) table->routine[i] = KabiNoDomRoutine(i);
    return;
  }
#endif
  (void)dom;
  FillUnitKabi(table);
}

#if defined(KRAKEN_SPAWN_LAT) && KRAKEN_SPAWN_LAT == 2
#include "stat_x64.h"  // StatCpu, StatSum: the spins, per CPU
namespace {
struct alignas(64) SpawnLatStat { uint64_t spins, spare[7]; };
SpawnLatStat gSpawnLatStat[kMaxCpus];  // Xadd64 on the spinning CPU's block (no lock held)
}  // namespace
uint64_t SpawnLatSpins() { return StatSum(gSpawnLatStat, &SpawnLatStat::spins); }
// At AllocSlot's entry, before the cache pop: a fixed spin, counted.
void SpawnLatSpin() {
  for (const uint64_t s0 = rdtsc(); rdtsc() - s0 < kSpawnLatSpinTicks;) cpu_relax();
  Xadd64(&gSpawnLatStat[StatCpu()].spins, 1);
}
#endif

uint64_t HeapReclaimGroup(uint64_t base) {
  const uint64_t fl = IrqSaveCli();
  const uint64_t n = HeapReleaseGroup(ThisCpuIndex(), base);
  if (n != 0) HeapBudgetCreditGroup(base);  // strictly after the release (locked CASes, then the locked add)
  IrqRestore(fl);
  return n;
}

#if defined(KRAKEN_COLOUR_ALLOC_FAST) && KRAKEN_COLOUR_ALLOC_FAST
static_assert(offsetof(SccTcb, bad_mask) == 0x30 && kColourMask == 0x0000700000000000ULL,
              "SccRtAllocFast's colour at birth (alloc_fast_x64.asm, COLOURS=1): %fs:30h and the mask");
#endif

#if defined(KRAKEN_COLOUR_ALLOC_FAST) && KRAKEN_COLOUR_ALLOC_FAST
/* SccRtAllocFast under COLOURS=1: where the bytes went, with no instruction added to the fast path. The slow
   path counts its calls and bytes (block or run); a retired block's bytes (cur - start, every
   allowance given back) are summed at the retire, and the live blocks' at the report. Block bytes
   past the slow path's are the fast path's. */
namespace {
uint64_t gAllocSlowCalls, gAllocSlowBlockBytes, gAllocRunBytes, gAllocRetiredBytes;
}  // namespace
void AllocCountSlow(uint64_t take, bool run) {
  Xadd64(&gAllocSlowCalls, 1);
  Xadd64(run ? &gAllocRunBytes : &gAllocSlowBlockBytes, take);
}
void AllocCountRetire(uint64_t bytes) { Xadd64(&gAllocRetiredBytes, bytes); }
extern Cpu gCpus[kMaxCpus];  // stub_x64.cc
void AllocReport() {
  uint64_t live = 0;  // a report, not a check: other CPUs' words read without a lock
  for (uint32_t j = 0; j < kMaxCpus; ++j) {
    const AllocBlock* b = gCpus[j].alloc_block;
    const uint64_t start = reinterpret_cast<uint64_t>(gCpus[j].block_start);
    if (b == nullptr || start == 0) continue;
    const uint64_t cur = OrdLoad64(&b->cur);
    if (cur >= start && cur <= start + kBlockBytes) live += cur - start;
  }
  DisplayString("alloc: fast colours, slow calls ");
  DisplayUint64(OrdLoad64(&gAllocSlowCalls));
  DisplayString(", slow block bytes ");
  DisplayUint64(OrdLoad64(&gAllocSlowBlockBytes));
  DisplayString(", run bytes ");
  DisplayUint64(OrdLoad64(&gAllocRunBytes));
  DisplayString(", block bytes ");
  DisplayUint64(OrdLoad64(&gAllocRetiredBytes) + live);
  DisplayString("\n");
}
#endif

#if defined(KRAKEN_ALLOC_PLACE_COUNT) && KRAKEN_ALLOC_PLACE_COUNT
uint64_t gAllocPlace[3] = {};  // C linkage from runtime_x64.h: alloc_fast_x64.asm adds to it
void AllocPlaceReport() {  // a report, not a check: read without a lock
  DisplayString("alloc place: objects ");
  DisplayUint64(OrdLoad64(&gAllocPlace[0]));
  DisplayString(", bytes placed ");
  DisplayUint64(OrdLoad64(&gAllocPlace[1]));
  DisplayString(", units ");
  DisplayUint64(OrdLoad64(&gAllocPlace[2]));
  DisplayString("\n");
}
#endif

/* SetupHeap's line (stub_x64.cc), once, before the APs start: the budget and
   the per-object bound SccRtAlloc keeps. */
void HeapLimitLine(uint64_t heap_bytes) {
  DisplayString("heap: HEAP_MB ");
  DisplayUint64(heap_bytes >> 20);
  DisplayString(" MiB; an object's scalar and trace regions below 4 GiB each\n");
}

/* The interrupt entries' window counts (entry.asm, RSEQ_REWIND/SLOW/KWIN; Cpu's rseq line), summed over the CPUs
   at the unit's end, after the stop round: entries in the allocation routine's window [.s, .c) (each sent to its
   exit, but none under RSEQ_NEG=no_kernel_window), kind-1 entries rewound (none rewound under no_kind1), the
   table's rewinds (kind 0 and 1), the CR8 passes and their overruns (entry.asm's streak), and, in test images
   (KRAKEN_RSEQ_ENTRIES, build.sh), the entries with the TSC span since the table's install, in microseconds when
   the rate is known (else TSC ticks). One line, printed when the unit has a table or the image counts entries;
   all numbers hex. */
extern Cpu gCpus[kMaxCpus];        // stub_x64.cc
extern "C" uint32_t gCpuCount;     // stub_x64.cc: the CPUs started
extern uint64_t gTicksPerUsec;     // stub_x64.cc
extern "C" uint64_t gRseqN;        // rseq_load_x64.cc (rseq_x64.h)
uint64_t gRseqReportT0;  // stub_x64.cc: the TSC when the unit's table was installed
/* The in-flight audit (alloc_fast_x64.asm, after SccRtAllocFast's commit; test images with KRAKEN_RSEQ_ENTRIES): commits
   that left cur above lim, i.e. bumps decided on a lim an interrupt lowered inside the window. */
extern "C" uint64_t gAllocInflight;
uint64_t gAllocInflight = 0;
void RseqReport() {
#if defined(KRAKEN_RSEQ_ENTRIES) && KRAKEN_RSEQ_ENTRIES
  constexpr bool kEntries = true;
#else
  constexpr bool kEntries = false;
#endif
  if (!kEntries && OrdLoad64(&gRseqN) == 0) return;
  uint64_t kw = 0, k1 = 0, rw = 0, fb = 0, ov = 0, n = 0;
  for (uint32_t i = 0; i < gCpuCount; ++i) {
    kw += OrdLoad64(&gCpus[i].rseq_kwin), k1 += OrdLoad64(&gCpus[i].rseq_k1);
    rw += OrdLoad64(&gCpus[i].rseq_rewinds), n += OrdLoad64(&gCpus[i].rseq_entries);
    fb += OrdLoad64(&gCpus[i].rseq_fb), ov += OrdLoad64(&gCpus[i].rseq_fb_overrun);
  }
  const uint64_t t = rdtsc() - gRseqReportT0;
  DisplayString("rseq: kernel window ");
  DisplayUint64(kw);
  DisplayString("; kind-1 ");
  DisplayUint64(k1);
  DisplayString("; table rewinds ");
  DisplayUint64(rw);
  DisplayString("; passes ");
  DisplayUint64(fb);
  DisplayString(", overruns ");
  DisplayUint64(ov);
  if (kEntries) {
    DisplayString("; interrupt entries ");
    DisplayUint64(n);
    DisplayString(" in ");
    DisplayUint64(gTicksPerUsec != 0 ? t / gTicksPerUsec : t);
    DisplayString(gTicksPerUsec != 0 ? " us" : " ticks");
    DisplayString("; in-flight bumps ");
    DisplayUint64(OrdLoad64(&gAllocInflight));
  }
  DisplayString(" (hex)\n");
}

/* UnitTrap (runtime_x64.h): the unit's end for a CPU exception its own instruction raised. Called by TrapStub
   on the exception IST (or DriveStop on IST 1) once this CPU holds the end's claim. The words go to this CPU's
   record, then the work runs on the kernel stack (as UnitFault's), so a bad unit rsp is never used: a kind-6
   frame (vector, error, rip, cr2), one scc_rt_trap line with the context (the running thread's stack, a line
   handler on IST 1, or other: an overrun or a garbage rsp), for a page fault the address's stack description,
   then HaltUnit. The context is read through gs (this CPU's current thread and its line record), never through
   FS, which the unit may have changed. */
namespace {
uint64_t gUnitTrapWords[kMaxCpus][6];  // vector, error, rip, cr2, rsp, the context word's index
const char* const kUnitTrapWhere[3] = {"thread", "line handler", "other"};
uint64_t UnitTrapWhere(uint64_t rsp) {
#if defined(KRAKEN_UNIT_TRAP_NEG) && KRAKEN_UNIT_TRAP_NEG == 2
  const SccTcb* t;  // UNIT_TRAP_NEG=fs_tcb: the thread through FS (the FS test must then fail)
  __asm__ volatile("movq %%fs:0, %0" : "=r"(t));
#else
  const SccTcb* t = reinterpret_cast<const SccTcb*>(readgsqword(offsetof(Cpu, current)));
#endif
  if (t != nullptr && rsp >= t->stack_base && rsp < t->stack_top) return 0;
  const uint64_t ist1_top = readgsqword(offsetof(Cpu, isr_stack_top));
  const uint64_t idx = ThisCpuIndex();
  if (rsp < ist1_top && rsp >= ist1_top - gIsrStackBytes && idx < kHealCpus &&
      OrdLoad64(&gLineCpu[idx * (kLineCpuStride / 8) + kLineCpuSlot / 8]) != 0) {
    return 1;
  }
  return 2;
}
[[noreturn]] KRAKEN_SCC_ABI void UnitTrapOnKernelStack(uint64_t idx, uint64_t, uint64_t) {
  disable_interrupts(); KRAKEN_UNIT_STOP()
  const uint64_t* w = gUnitTrapWords[idx];
  SerialFrame(kSerialFrameUnitTrap, w, 4 * sizeof(uint64_t));
  DisplayString("scc_rt_trap: vector ");
  DisplayUint64(w[0]);
  DisplayString(" error ");
  DisplayUint64(w[1]);
  DisplayString(" rip ");
  DisplayUint64(w[2]);
  DisplayString(" cr2 ");
  DisplayUint64(w[3]);
  DisplayString(" rsp ");
  DisplayUint64(w[4]);
  DisplayString(" (");
  DisplayString(kUnitTrapWhere[w[5]]);
  DisplayString("): the unit's instruction raised a CPU exception\n");
  if (const char* where = w[0] == 14 ? StackFaultWhere(w[3]) : nullptr) {
    DisplayString("scc_rt_trap: the address is ");
    DisplayString(where);
    DisplayString("\n");
  }
  HaltUnit();
}
}  // namespace

[[noreturn]] void UnitTrap(uint64_t vector, uint64_t error, uint64_t rip, uint64_t cr2, uint64_t rsp) {
  const uint64_t idx = ThisCpuIndex();
  uint64_t* w = gUnitTrapWords[idx];
  w[0] = vector;
  w[1] = error;
  w[2] = rip;
  w[3] = cr2;
  w[4] = rsp;
  w[5] = UnitTrapWhere(rsp);
  RuntimeOnKernelStack(idx, 0, 0, &UnitTrapOnKernelStack);
}
