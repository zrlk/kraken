/*
 * x86-64 helpers for the Kraken EFI stub (stub_x64.cc and any other x64
 * code): port I/O, the time-stamp counter, and CPUID (clang's <cpuid.h>:
 * __cpuid). Inline asm and builtins, since the stub has no MSVC intrinsics
 * (__inbyte, __outbyte, __rdtsc, __readcr0, __writecr0, __readcr3, __writecr3,
 * __readcr4, __writecr4, __readmsr, __writemsr).
 */
#ifndef KRAKEN_EFI_X64_H_
#define KRAKEN_EFI_X64_H_

#include <cpuid.h>      // clang's own header: __cpuid
#include <stddef.h>     // clang's own header: offsetof
#include <stdint.h>     // clang's own header
#include <x86intrin.h>  // clang's own header: _mm_pause, _wbinvd

#include "ord_cpu_x64.h"  // WriteCr0, WriteCr3, WriteCr4, InvlpgAt

#include "sched_eevdf.h"  // RqQueue: the run queue

static inline uint8_t inb(uint16_t port) {
  uint8_t v;
  __asm__ volatile("inb %w1, %b0" : "=a"(v) : "Nd"(port));
  return v;
}

static inline void outb(uint16_t port, uint8_t v) {
  __asm__ volatile("outb %b0, %w1" : : "a"(v), "Nd"(port));
}

static inline uint64_t rdtsc() { return __builtin_ia32_rdtsc(); }

// Control registers (MSVC: __readcr0, __writecr0, __readcr3, __writecr3,
// __readcr4, __writecr4). volatile: they change behind the compiler's back.
// Writing one changes how memory behaves (paging, caching, write protection,
// the TLB), hence the memory clobber.
static inline uint64_t readcr0() {
  uint64_t v;
  __asm__ volatile("mov %%cr0, %0" : "=r"(v));
  return v;
}

static inline void writecr0(uint64_t v) { WriteCr0(v); }  // ord_x64.asm

// Flushes the TLB entry for the page holding p (MSVC: __invlpg).
static inline void invlpg(void* p) { InvlpgAt(p); }  // ord_x64.asm

// RFLAGS; IF is bit 9 (SDM 2.3).
static inline uint64_t readrflags() {
  uint64_t v;
  __asm__ volatile("pushfq; popq %0" : "=r"(v) : : "memory");
  return v;
}
constexpr uint64_t kRflagsIf = 1ULL << 9;

static inline uint64_t readcr3() {
  uint64_t v;
  __asm__ volatile("mov %%cr3, %0" : "=r"(v));
  return v;
}

// Writing CR3 also flushes the TLB entries that are not global.
static inline void writecr3(uint64_t v) { WriteCr3(v); }  // ord_x64.asm

static inline uint64_t readcr4() {
  uint64_t v;
  __asm__ volatile("mov %%cr4, %0" : "=r"(v));
  return v;
}

static inline void writecr4(uint64_t v) { WriteCr4(v); }  // ord_x64.asm

constexpr uint64_t kCr0Wp = 1ULL << 16;  // supervisor writes obey read-only pages
constexpr uint32_t kMsrEfer = 0xC0000080;  // IA32_EFER
constexpr uint64_t kEferNxe = 1ULL << 11;  // execute-disable (bit 63 of an entry) enabled
extern bool gHaveNx;  // the CPU has NX (CheckW16): NXE is set and entries may have bit 63
// The execute-disable bit of a page-table entry (kPteXd, x64_mmu.h) when the
// CPU has NX, else 0: with NXE clear, bit 63 is reserved and an entry that
// has it faults on every access (SDM Vol. 3A 4.5). Every XD writer uses this.
static inline uint64_t kPteXdIfNx() { return gHaveNx ? uint64_t{1} << 63 : 0; }
constexpr uint64_t kCr0Nw = 1ULL << 29;  // not write-through
constexpr uint64_t kCr0Cd = 1ULL << 30;  // cache disable
constexpr uint64_t kCr4Tsd = 1ULL << 2;     // rdtsc faults above CPL 0 (units run at CPL 0)
constexpr uint64_t kCr4Pge = 1ULL << 7;     // global pages
constexpr uint64_t kCr4La57 = 1ULL << 12;   // 5-level paging
constexpr uint64_t kCr4Pcide = 1ULL << 17;  // process-context identifiers

// Model-specific registers (MSVC: __readmsr, __writemsr): the MSR number in
// ECX, the value split across EDX:EAX. volatile, and a memory clobber on the
// write: MSRs change behind the compiler's back, and writing one (the APIC
// base, EFER, PAT) can change how memory behaves.
static inline uint64_t rdmsr(uint32_t msr) {
  uint32_t lo, hi;
  __asm__ volatile("rdmsr" : "=a"(lo), "=d"(hi) : "c"(msr));
  return (static_cast<uint64_t>(hi) << 32) | lo;
}

static inline void wrmsr(uint32_t msr, uint64_t v) {
  __asm__ volatile("wrmsr"
                   :
                   : "c"(msr), "a"(static_cast<uint32_t>(v)),
                     "d"(static_cast<uint32_t>(v >> 32))
                   : "memory");
}

// Reads the 64-bit value `offset` bytes from the GS base, as MSVC's
// __readgsqword (its signature, without the reserved leading underscores).
// With the GS base set to a CPU's own record (kGsBaseMSR, as CpuEntryPoint
// does), this reads a field of the current CPU's record.
// volatile and a memory clobber: the GS base changes behind the compiler's
// back (wrmsr), and the record may have been written through an ordinary
// pointer, which the compiler would otherwise not order before this read.
static inline uint64_t readgsqword(uint32_t offset) {
  uint64_t v;
  __asm__ volatile("movq %%gs:(%1), %0"
                   : "=r"(v)
                   : "r"(static_cast<uint64_t>(offset))
                   : "memory");
  return v;
}

// Writes the 64-bit `value` `offset` bytes from the GS base, as MSVC's
// __writegsqword (its signature, without the leading underscores): a field
// of the current CPU's record, as readgsqword reads it. volatile and a
// memory clobber, as there: the record may also be read through an ordinary
// pointer, which the compiler would otherwise not order after this write.
static inline void writegsqword(uint32_t offset, uint64_t value) {
  __asm__ volatile("movq %1, %%gs:(%0)"
                   :
                   : "r"(static_cast<uint64_t>(offset)), "r"(value)
                   : "memory");
}

// The 32-bit value `offset` bytes from the GS base (a uint32_t field of the
// current CPU's record): as readgsqword, which would also read the next 4
// bytes.
static inline uint32_t readgsdword(uint32_t offset) {
  uint32_t v;
  __asm__ volatile("movl %%gs:(%1), %0"
                   : "=r"(v)
                   : "r"(static_cast<uint64_t>(offset))
                   : "memory");
  return v;
}

constexpr int kApicBaseMsr = 0x1B;

// IA32_PAT (SDM 14.12.2): eight memory types, entry i in byte i. The value
// every CPU runs with is the power-up value (SDM Table 14-12: WB WT UC- UC
// WB WT UC- UC) with entry 5 changed from WT (0x04) to WC (0x01): a leaf
// entry with PAT=1, PCD=0, PWT=1 maps write-combining. The firmware may
// have loaded another value: ProgramPat (stub_x64.cc) reads it and refuses
// if a live mapping selects any entry whose type would change, so no
// existing mapping changes type. Entry 5 rather than Linux's WC entry 1:
// with the power-up layout, entries 0 to 3 are what the firmware's page
// tables (PAT bits clear) and Map4kPage and Map2MPage (PCD and PWT only;
// PageType offers entries 0 and 3) select, so changing entry 1 would refuse to start, or, without the
// check, silently change the type of those mappings. ap_entry.asm loads
// the same value on each AP.
constexpr uint32_t kPatMsr = 0x277;
// The values of IA32_PAT after power-up or reset (SDM Table 14-12): PA0..PA7
// = WB, WT, UC-, UC, WB, WT, UC-, UC. The stub maps device registers with
// PCD = 1, PWT = 1 and PAT = 0, which selects PA3: UC, whatever the MTRRs
// say for the range (14.12.3, Table 14-7); kKrakenPat keeps PA3.
constexpr uint64_t kPatPowerUp = 0x0007040600070406ULL;
constexpr uint64_t kKrakenPat = 0x0007010600070406ULL;
// The BSP's IA32_PAT as the firmware left it, read by ProgramPat before it
// loads kKrakenPat (0 before then); the board check shows it.
extern uint64_t gFirmwarePat;
constexpr unsigned kPatWcIndex = 5;
constexpr uint64_t kApicBaseMsrEnable = 0x800;
constexpr uint32_t kLapicVersion = ((0x0030) >> 2);
constexpr uint32_t kLapicErrorStatus = ((0x280) >> 2);
constexpr uint32_t kLapicInterruptCommand0 = ((0x300) >> 2);
constexpr uint32_t kLapicInterruptCommand1 = ((0x310) >> 2);

struct __attribute__((packed)) LocalApicVersion {
  uint64_t version : 8;
  uint64_t zero_0 : 8;
  uint64_t max_lvt_entry : 8;
  uint64_t supports_eoi_broadcast_suppression : 1;
  uint64_t zero_1 : 7;
};

#pragma pack(push, 1)
struct InterruptDescriptor64 {
  uint16_t offset_1;  // offset bits 0..15
  uint16_t selector;  // a code segment selector in GDT or LDT
  uint8_t
      ist;  // bits 0..2 holds Interrupt Stack Table offset, rest of bits zero.
  uint8_t type_attributes;  // gate type, dpl, and p fields
  uint16_t offset_2;        // offset bits 16..31
  uint32_t offset_3;        // offset bits 32..63
  uint32_t zero;            // reserved
};

struct InterruptDescriptorTableRegister64 {
  uint16_t limit;
  uint64_t base;
};

struct TaskStateSegmentPointerPair {
  uint32_t low;
  uint32_t high;
};
struct TaskStateSegment {
  uint32_t zero_0;
  TaskStateSegmentPointerPair rsp[3];
  uint32_t zero_1;
  uint32_t zero_2;
  TaskStateSegmentPointerPair ist[7];
  uint32_t zero_3;
  uint32_t zero_4;
  uint16_t zero_5;
  uint16_t iopb;
};
static_assert(offsetof(TaskStateSegment, zero_3) == 0x5c);
static_assert(offsetof(TaskStateSegment, zero_1) == 0x1c);
#pragma pack(pop)

constexpr uint32_t kLapicSpuriousVector = ((0x0F0) >> 2);
constexpr uint32_t kLapicLvtTimer = ((0x320) >> 2);
/// @brief Performance counter interrupt on overflow or "ToPA PMI"
constexpr uint32_t kLapicLvtPerfCtr = ((0x340) >> 2);
/// @brief Interrupt signalled on LINT0
constexpr uint32_t kLapicLvtLint0 = ((0x350) >> 2);
/// @brief Interrupt signalled on LINT1
constexpr uint32_t kLapicLvtLint1 = ((0x360) >> 2);
/// @brief Internal LAPIC error
constexpr uint32_t kLapicLvtError = ((0x370) >> 2);
/// @brief Task priority.
constexpr uint32_t kLapicTaskPriority = ((0x80) >> 2);
/// @brief Logical destination register.
constexpr uint32_t kLapicLogicalDestination = ((0xd0) >> 2);
/// @brief Destination format register.
constexpr uint32_t kLapicDestinationFormat = ((0xe0) >> 2);
/// @brief End of interrupt register.
constexpr uint32_t kLapicEndOfInterrupt = ((0xB0) >> 2);
/// @brief Interrupt request register, bits 0-31 (vector v: word
/// kLapicIrr0 + 4 * (v / 32), bit v % 32; the eight words are 16 bytes apart).
constexpr uint32_t kLapicIrr0 = ((0x200) >> 2);
/// @brief Timer initial count.
constexpr uint32_t kLapicTimerInitialCount = ((0x380) >> 2);

constexpr uint32_t kLapicDisable = 0x10000;
constexpr uint32_t kLapicNmi = (4 << 8);
constexpr uint32_t kLapicSwEnable = 0x100;
constexpr uint32_t kLapicTimerDivide = ((0x3e0) >> 2);

constexpr uint32_t kGsBaseMSR = 0xC0000101;
constexpr uint32_t kKernelGsBaseMSR = 0xC0000102;
constexpr uint32_t kFsBaseMSR = 0xC0000100;

/* One entry of a CPU's deadline queue (thread_x64.h, "The deadline
   queue"): a TSC deadline, the queue's link, and what runs when it expires
   (in the timer interrupt, interrupts masked; null: nothing, as for the
   slice and its retry, whose work is the preemption check that follows).
   Owned by its user; queued at most once. */
struct TimerEntry {
  uint64_t deadline;
  TimerEntry* next;
  void (*fire)(TimerEntry*);
  uint64_t queued;  // 0, or the head of the queue it is in (timer_queue_x64.h)
  uint64_t arg;
};

// IA32_APIC_BASE bit 10, EXTD: the local APIC is in x2APIC mode (SDM Vol. 3A
// 13.12.1). The firmware's choice is kept: x2APIC to xAPIC through
// IA32_APIC_BASE is a #GP (13.12.5), and nothing here enables x2APIC.
constexpr uint64_t kApicExtd = uint64_t{1} << 10;

// The local APIC's registers, through one table chosen once at boot
// (ApicModeInit, first in Handoff, before the first AP starts; not written after):
// the xAPIC set (memory-mapped, at Cpu::lapic) or the x2APIC set (MSRs
// 800h-8FFh, SDM Vol. 3A 13.12.1.2). reg is the register's xAPIC MMIO
// offset divided by 4 (the kLapic* constants); in x2APIC mode the MSR is
// 800h + reg / 4. lapic is the CPU's mapping of its xAPIC page
// (Cpu::lapic), mapped in both modes and accessed only by the xAPIC set.
// Each member's instructions are NASM routines (ord_x64.asm,
// smp_ord_x64.asm), or C++ over them (stub_x64.cc).
struct ApicOps {
  uint32_t (KRAKEN_SCC_ABI* read)(volatile uint32_t* lapic, uint32_t reg);
  void (KRAKEN_SCC_ABI* write)(volatile uint32_t* lapic, uint32_t reg, uint32_t value);
  // An IPI: destination dest (an APIC id; 0 with a shorthand), low word
  // low (vector, delivery mode, shorthand). This CPU's earlier stores are
  // globally visible first (MFENCE; LFENCE in the routine).
  void (KRAKEN_SCC_ABI* ipi)(volatile uint32_t* lapic, uint32_t dest, uint32_t low);
  // INIT, then STARTUP twice, to the CPU with APIC id dest (WakeupAPs).
  void (KRAKEN_SCC_ABI* startup)(volatile uint32_t* lapic, uint32_t dest);
  // The LVT timer entry that enables TSC-deadline mode, ordered before a
  // later WRMSR of IA32_TSC_DEADLINE (SDM Vol. 3A 13.5.4.1).
  void (KRAKEN_SCC_ABI* lvt_tsc_deadline)(volatile uint32_t* lapic, uint32_t value);
  // DFR and LDR (flat, logical id 1): xAPIC only. In x2APIC mode there is
  // no DFR and the LDR is read-only (13.12.2); this does nothing.
  void (KRAKEN_SCC_ABI* reset_logical)(volatile uint32_t* lapic);
};
extern ApicOps gApic;
// EXTD as the BSP found it (ApicModeInit, stub_x64.cc); every AP must match.
extern "C" bool gX2apic;
// This CPU's APIC id, all 32 bits in x2APIC mode (stub_x64.cc).
uint32_t ThisApicId();
static inline uint32_t ApicRead(volatile uint32_t* lapic, uint32_t reg) { return gApic.read(lapic, reg); }
static inline void ApicWrite(volatile uint32_t* lapic, uint32_t reg, uint32_t value) {
  gApic.write(lapic, reg, value);
}

/// The most CPUs: gCpus and every per-CPU table have this many entries,
/// by dense index (Cpu::index).
constexpr uint32_t kMaxCpus = 256;

/* CPU_CAP=N (build.sh; 1 to kMaxCpus): at most N CPUs are brought up, the boot CPU included.
   SetupApLapics (stub_x64.cc) skips the rest of the MADT's processors exactly as it skips one beyond
   kMaxCpus (no index, never started), printing KRAKEN_CPU_LIMIT_SKIPPED. Unset: the limit is kMaxCpus
   and the text the old one, so the image is unchanged. CPU_CAP_NEG=ignore (a test build): the cap is
   built but not applied, so a --cpu-cap row must FAIL. */
#if defined(KRAKEN_CPU_CAP)
static_assert(KRAKEN_CPU_CAP >= 1 && KRAKEN_CPU_CAP <= kMaxCpus, "CPU_CAP: 1 to kMaxCpus");
#if defined(KRAKEN_CPU_CAP_NEG) && KRAKEN_CPU_CAP_NEG
#define KRAKEN_CPU_LIMIT kMaxCpus
#else
#define KRAKEN_CPU_LIMIT KRAKEN_CPU_CAP
#endif
#define KRAKEN_CPU_LIMIT_SKIPPED "cpu: above CPU_CAP; skipped: "
#else
#define KRAKEN_CPU_LIMIT kMaxCpus
#define KRAKEN_CPU_LIMIT_SKIPPED "cpu: more than kMaxCpus CPUs; skipped: "
#endif

/* A CPU's allocation block (Cpu::alloc_block): cur, the next free byte, and
   lim, one past the last; [cur, lim) is zero. One cache line each, so that
   no other CPU's writes share it. */
struct alignas(64) AllocBlock {
  uint64_t cur, lim;
  uint64_t spare[6];
};
static_assert(sizeof(AllocBlock) == 64, "one line per block");

struct Cpu {
  /// The top of this cpu's kernel stack.
  uint64_t stack_top;
  /// This cpu's task state segment.
  uint16_t tss;
  /// The top of this cpu's interrupt stack.
  uint64_t isr_stack_top;
  /// The virtual address of this cpu's lapic.
  volatile uint32_t* lapic;
  /// Whether this cpu is the BSP.
  bool is_bsp;
  /// This cpu's dense index, 0 for the BSP, then the
  /// MADT's order: the index into gCpus and every per-CPU table, and the
  /// CPU a line or a run queue names. (Was cpu_id, the MADT processor id,
  /// which nothing read; the field keeps its offset, 36, so the test
  /// records devmem_selftest_x64.cc makes still cover it.)
  uint32_t index;
  /// This cpu's (initial xAPIC) APIC id: for interrupt destinations only,
  /// never an index.
  uint32_t lapic_id;
  /// This cpu's allocation block (stub_x64.cc, gAllocBlocks: one cache
  /// line per CPU, lower-half shared memory): its cur and lim are the one
  /// cursor every allocator bumps (alloc_fast_x64.asm's fast path, SccRtAlloc).
  /// Later unit code bumps it too, so the kernel checks it against the
  /// bounds below before it trusts it (HeapBlockOk).
  struct AllocBlock* alloc_block;
  /// The block's kernel bounds: [block_start, block_end), the group of S the
  /// CPU holds (heap_x64.h); both 0 until its first allocation takes one.
  /// Written by this CPU only; not unit-visible.
  uint8_t* block_end;
  uint8_t* block_start;
  /// The scheduler's per-CPU state (thread_x64.h). Touched with interrupts
  /// masked on this CPU, but for wake_head, resched and wake_pushes, which
  /// unpark changes from thread or handler context (runtime_x64.cc,
  /// SccKabiEntry4); their offsets are fixed (static_asserts there).
  /// The thread running on this CPU, or null.
  struct SccTcb* current;
  /// The spin locks this CPU's running code holds that were taken with
  /// interrupts enabled (the counted routines, smp_ord_x64.asm, change it
  /// through %gs inside the routine). Its offset, 80, is fixed
  /// (smp_ord_x64.asm, static_asserts in smp_ord_x64.h); the word at 88 after
  /// it is a zero word.
  int64_t lock_depth;
  /// Zero. Kept so that no offset after it moves: the remote wake list
  /// that was here (wake_remote) is on the remote line, below hand_remote.
  uint64_t reserved88;
  /// Threads homed on this CPU and unparked here while blocked: a stack
  /// (LIFO), linked through SccTcb::wake_next, which this CPU's unparks
  /// push onto and its scheduler takes whole, interrupts masked.
  struct SccTcb* wake_head;
  /// Nonzero once a thread is on the wake list: the next scheduling point
  /// (a routine's return, park, exit, the idle loop) drains it.
  uint64_t resched;
  /// Counts: park calls, wakes from the idle wait that found nothing to
  /// run, pushes onto the wake list.
  uint64_t park_calls;
  uint64_t park_spurious;
  uint64_t wake_pushes;
  /// Preemption (thread_x64.h, "Preemption"), with interrupts masked on
  /// this CPU. The running thread's slice ends at this TSC value (set when
  /// it starts to run with another runnable); the one-shot timer is armed
  /// for it (nonzero) or not (0).
  uint64_t slice_end;
  uint64_t timer_armed;
  /// Set by ThreadPreemptCheck at an interrupt's end when the interrupted
  /// thread is to be preempted, with the save area it takes; read and
  /// cleared by the interrupt stub's tail (entry.asm), which saves the
  /// thread there. Offsets fixed (static_asserts in thread_x64.cc).
  uint64_t preempt_pending;
  uint8_t* preempt_area;
  /// The save-area pool: free areas, linked through the word 64 bytes
  /// below each (thread_x64.cc).
  uint8_t* save_free;
  /// Counts: preemptions at a slice's end and for a wake, preemptions
  /// skipped for want of a save area, save areas made, and those held by
  /// preempted threads now.
  uint64_t preempt_slice;
  uint64_t preempt_wake;
  uint64_t preempt_no_area;
  uint64_t save_areas;
  uint64_t save_held;
  /// The deadline queue (thread_x64.h), earliest first, equal deadlines in
  /// insertion order; the one-shot timer is armed for its head (tickless:
  /// disarmed when it is empty). With interrupts masked on this CPU. The
  /// slice's end and its retry are two of its entries; dl_fired counts the
  /// entries that expired.
  TimerEntry* dl_head;
  TimerEntry slice_entry;
  TimerEntry retry_entry;
  uint64_t dl_fired;
  /// Bounded parks (PARK_BOUND_US; thread_x64.h): this CPU's parked
  /// threads in park order, so in deadline order (linked through their
  /// TCBs' kernel_spare words), the deadline-queue entry for the oldest,
  /// and the parks a bound ended with no permit.
  struct SccTcb* bound_head;
  struct SccTcb* bound_tail;
  TimerEntry bound_entry;
  uint64_t bound_returns;
  /// The run queue (thread_x64.h, "Scheduling"; sched_eevdf.h): its members
  /// are the runnable threads, the running one and the delayed ones.
  RqQueue rq;
  /// Decisions that would switch (RqWouldSwitch) but found the interrupted
  /// code not preemptable: in a routine or with interrupts masked (the
  /// reschedule flag set), or kernel code on the thread's stack (retried).
  uint64_t rq_switch_resched, rq_switch_retry;
  /// smp_x64.cc. Per vector (0 the wake, 1 the call), counts: sent from
  /// here, not sent from here (found pending), taken here. reserved_ipi is
  /// zero: the pending words that were here are on the remote line, so
  /// that no offset after them moves.
  uint64_t reserved_ipi[2], ipi_sent[2], ipi_suppressed[2], ipi_taken[2];
  /// The calls waiting for this CPU's handler (a lock-free stack).
  struct SmpCall* call_head;
  /// The last round this CPU ran; nonzero once it is in the scheduler.
  uint64_t round_seen, smp_joined;
  /// Unparks made from an interrupt handler on this CPU of threads homed on
  /// another CPU (thread_x64.cc, ThreadUnparkRemote), interrupts masked.
  uint64_t cross_handler_wakes;
  /// The unit-end stop (smp_x64.cc, UnitStopRound). stop_pending: set by
  /// this CPU's call vector once the unit's end is claimed (this CPU's,
  /// interrupts masked); stop_acked: set once by this CPU when it stops for
  /// good (OrdStore64; the ending CPU reads it with OrdLoad64): where it
  /// acked (kStopAck*, thread_x64.h).
  uint64_t stop_pending, stop_acked;
  /// Spawn placement (thread_x64.cc, SpawnTarget), this CPU's own words,
  /// interrupts masked: the CPU its last scan for an idle CPU ended at, and
  /// the spawns it placed on another CPU.
  uint32_t spawn_scan;
  uint64_t spawns_remote;
  /// Runnable threads handed to this CPU from another (a spawn placed
  /// here): a lock-free stack linked through SccTcb::wake_next, pushed by
  /// any CPU (HandPushRemote), taken whole only by this CPU, after its wake
  /// IPI's pending word is cleared (IpiPendingClearThenTake2).
  /// The remote line: hand_remote, wake_remote and ipi_pending are the words
  /// other CPUs write at event rate (a spawn's hand-over, an unpark's push,
  /// an IPI's pending exchange); no word this CPU writes for itself shares
  /// the line (static_asserts in thread_x64.cc).
  alignas(64) struct SccTcb* hand_remote;
  /// Threads homed on this CPU that another CPU unparked: a lock-free
  /// stack of claimed requests, linked through SccTcb::remote_link, that
  /// only this CPU takes.
  struct SccTcb* wake_remote;
  /// smp_x64.cc. Per vector (0 the wake, 1 the call): the pending word
  /// senders set (SendIpi's exchange) and this CPU's handler clears.
  uint64_t ipi_pending[2];
  /// 1 while this CPU is in its idle wait (its own OrdStore32 before the
  /// wait), 0 once it leaves it (its own store) or once a spawner took it
  /// (Xchg32 returned 1). Placement only: no wake depends on it. A line of
  /// its own: other CPUs exchange it; tlb_seen shares it.
  alignas(64) uint32_t idle;
  /// Rule L (ord_x64.asm, "Rule L"): bits 0-62 the last retire generation
  /// (gTlbGen) this CPU flushed its TLB for; bit 63 set while it is in its
  /// idle wait. Written only by this CPU (the gates, the idle entry's BTS and
  /// exit's XCHG, ord_x64.asm/entry.asm/runtime.asm, TLB_SEEN); read by
  /// TlbAllFlushedSince and TlbFlushedRaise (smp_x64.cc) on any CPU. In idle's line's padding,
  /// so that no offset after it moves; the TLB_SELFTEST row checks its
  /// offset against TLB_SEEN.
  uint64_t tlb_seen;
  /// TLB_NEG=off8's word (entry.asm, TLB_SEEN at 784): kept free.
  uint64_t tlb_seen_off8;
  /// The registry IrqDispatch reads for this CPU and the vector space it
  /// belongs to (irq_x64.h, IrqSpace). Written at boot, before the CPU runs
  /// (IrqSpacesInit, then IrqSpacesSplit); read on every interrupt, in a line every interrupt reads already
  /// (tlb_seen). entry.asm's IRQ_TABLE (static_assert in irq_x64.cc).
  struct IrqVector* irq_table;
  struct IrqSpace* irq_space;
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  /// DOMAINS (thread_x64.cc, Reap): set when a reap on this CPU took the live-thread count to 0
  /// (the unit's end is due); acted on at this CPU's next pick (DomEndDue: SccRtExitProcess(0)).
  /// Written and read only by this CPU, interrupts masked. In idle's line's padding (read at every
  /// pick, on a line this CPU's interrupts and idle wait already touch), so that Cpu stays 1024 bytes.
  uint64_t end_due;
#endif
  /// Rebinds from this CPU whose line stayed on its owner because this CPU
  /// had no device vector free (line_x64.cc, LineRebindSmp; reported by
  /// IrqPrintCounts when not 0). Written only by this CPU's threads (a
  /// thread runs only on its home CPU). In idle's line's padding, as end_due.
  uint64_t line_moves_full;
  /// A remote kill's kick (DOMAINS; thread_x64.cc, KillKicks): set to 1 by
  /// a killer (Xchg64) before its call IPI when this CPU runs a victim; read
  /// by this CPU's call vector after the IPI's pending word is cleared
  /// (IpiPendingClearThenLoad), and taken back to 0 there (Xchg64).
  alignas(64) uint64_t kill_kick;
  /// Restartable sequences (rseq_x64.h; entry.asm, RSEQ_REWIND and the
  /// fallback pass), this CPU's own words, written with interrupts masked
  /// on this CPU only (the interrupt entries, the pass, the 0xF0 stub,
  /// ThreadTimerArm's guard reads rseq_fb_act). Two lines of their own at a
  /// fixed offset (896), the same in every build: the assembler's offsets
  /// (entry.asm, ord_x64.asm RSEQ_*) are checked by RSEQ_SELFTEST's layout
  /// line. rseq_fb_r/rseq_fb_c: the window (R, C) of the current streak;
  /// rseq_fb_n: its interrupt-caused rewinds in a row; rseq_fb_due: a pass
  /// is due at this interrupt's iretq, for rseq_fb_t (the TCB); rseq_fb_act:
  /// a pass is live (CR8 raised, the LVT timer on 0xF0); rseq_fb_l: the
  /// pass length in microseconds (2, doubled at each overrun up to 8).
  /// Counts: rewinds at interrupt entry, passes, overruns, passes skipped
  /// (no one-shot timer mode), rewinds at a drive's #DB (want 0). 992:
  /// reserved for the CPU mask word (cpuword_r1's bad_mask, read by
  /// restricted code at gs:992, IR.Cpu.badMask). Then: entries whose rip
  /// was in the allocation routine's window [.s, .c) (SccRtAllocFast,
  /// gAllocFastWin), each sent to the window's exit (no_kernel_window:
  /// none is); kind-1 entries rewound (allocation blocks; RSEQ_NEG=no_kind1:
  /// counted, none is); and, in test images (KRAKEN_RSEQ_ENTRIES), every
  /// interrupt entry through RSEQ_REWIND (the report's rate).
  alignas(64) uint64_t rseq_fb_r;
  uint64_t rseq_fb_c, rseq_fb_n, rseq_fb_due, rseq_fb_t, rseq_fb_act, rseq_fb_l;
  uint64_t rseq_rewinds;
  alignas(64) uint64_t rseq_fb;
  uint64_t rseq_fb_overrun, rseq_fb_skipped, rseq_drive_hits;
  uint64_t cpu_word_992;                          // reserved (see above)
  uint64_t rseq_kwin, rseq_k1, rseq_entries;      // 1000-1016: the rest of the line
#if KRAKEN_DRIVE_POLICY
  /// The drive (DRIVE_POLICY, build.sh; thread_x64.h, "The drive"), with
  /// interrupts masked on this CPU. Last, so that no offset above moves.
  /// drive_active: a drive is live: DR0/DR1 hold its stops and DR7 is
  /// drive_dr7 while the thread runs; every interrupt entry clears DR7 and
  /// its exit sets it again (entry.asm). It is 0 at every switch
  /// (asserted in Resume and at the switch-outs). Offsets fixed for the
  /// assembler text (static_asserts in thread_x64.cc), on a line of their
  /// own after the restartable sequences' (1024).
  alignas(64) uint64_t drive_active;
  uint64_t drive_dr7;
  uint64_t drive_routine_end;  // drives a full routine entry ended
  /// The re-drive: queued while a drive is live; when it has fired
  /// (no longer queued) the next interrupt end computes the stops again.
  TimerEntry drive_redrive;
  /// Counts: drives started, ended at a stop (#DB), re-drives, re-drives
  /// that found the thread at a safe point, preemptions at a safe point
  /// with no drive, blocks with no successor (preempted mid-block), the
  /// trampolines (not driven), refused lookups, stops with no save area;
  /// and drives a switch out ended.
  uint64_t drive_starts, drive_stops, drive_redrives, drive_redrive_at_sp, drive_at_sp;
  uint64_t drive_none, drive_tramp, drive_refused, drive_no_area;
  uint64_t drive_switch_end;  // drives a switch out ended (DriveEndAtSwitchOut)
  /// in-cycle. drive_sp_pending: the preemption under way leaves the thread
  /// at a listed safe point (ThreadPreempted copies it to at_safe_point).
  /// drive_mid: the live drive began at a mid-block dispatch (Resume).
  /// drive_cycle_armed, drive_cycle: unused since the in-cycle policy went (0).
  uint64_t drive_sp_pending, drive_mid, drive_cycle_armed;
  TimerEntry drive_cycle;
  /// Counts: mid-block dispatches driven and their stops; preemptions saved
  /// with at_safe_point and those the check found not at one; preemptions
  /// outside a cycle and cycle windows (unused, 0); re-drives
  /// queued again from kernel code.
  uint64_t drive_mid_starts, drive_mid_stops, drive_sp_saves, drive_sp_bad;
  uint64_t drive_off_cycle, drive_cycle_windows, drive_relinks;
  /// Drive stops dropped because they lie in a restartable window (rseq_x64.h).
  uint64_t drive_rseq_drops;
#if KRAKEN_DRIVE_C3
  /// DRIVE_STEP (thread_x64.cc, the TF single-step). drive_step: a
  /// TF single-step is live on this CPU (the thread's RFLAGS.TF is set, in
  /// the #DB or interrupt frame or, before its dispatch, in its TCB);
  /// drive_step_n: its steps so far (bounded by DRIVE_STEP_MAX);
  /// drive_step_stop: the preemption under way is a step's stop (it
  /// must leave at_safe_point clear; checked at the save).
  uint64_t drive_step, drive_step_n, drive_step_stop;
  /// Counts: steps begun (at a drive's start, at a mid-block dispatch),
  /// single-step #DBs, steps ended at a listed safe point, handed to the
  /// breakpoints, ended at DRIVE_STEP_MAX, ended by a refused lookup;
  /// refusals on a driver's CPU; kernel instructions stepped (the
  /// first after a trampoline's jmp); steps a switch out ended; step
  /// stops saved with at_safe_point set (want 0).
  uint64_t drive_step_starts, drive_step_mid, drive_steps, drive_step_stops, drive_step_handoffs;
  uint64_t drive_step_max, drive_step_lookup_refused, drive_step_refuse, drive_step_kernel;
  uint64_t drive_step_switch_end, drive_step_sp_set;
  /// #DB causes (DR6): single-step (BS), an enabled breakpoint (its DR6.Bn
  /// with the drive's DR7 bit), both in one #DB, and DR6.Bn bits of
  /// breakpoints not enabled (SDM Vol. 3B 19.2.3: they may be set).
  uint64_t drive_db_bs, drive_db_bp, drive_db_both, drive_db_stale;
  /// Spawned children checked at their entry (a listed safe
  /// point, at_safe_point set) and those that were not; drive stops at
  /// morestack's ret label (ms_ret); resumptions at an armed address given
  /// RF (SDM Vol. 3B 19.3.1.1).
  uint64_t drive_child_ok, drive_child_bad, drive_ms_ret_stops, drive_rf;
  /// A window's commit and fail target are armed in place of a step
  /// (drive_rseq_over, until their #DB); windows stepped over so far.
  uint64_t drive_rseq_over, drive_rseq_overs;
#if KRAKEN_SCHED_DRIVE
  /// SCHED_DRIVE: the blocks left in the running thread's slice, the slice
  /// lengths' generator (xorshift64, from SCHED_DRIVE_SEED), the watchdog
  /// (a deadline-queue entry every 100 ms: no stop and no switch since its
  /// last fire while a drive is live sets sched_wd_fired; the interrupt end
  /// stops the system if it interrupted unit code, else clears it) and its
  /// last progress count.
  uint64_t sched_left, sched_rng, sched_wd_fired, sched_wd_seen;
  TimerEntry sched_wd;
  /// Counts: slices ended at a stop, stops the drive went on from (blocks),
  /// drives started at an interrupt end, dispatches and routine returns
  /// armed, places with no stop to arm (a block with no successor, a
  /// thread's last ret, a trampoline), watchdog checks.
  uint64_t sched_slices, sched_blocks, sched_starts, sched_dispatch_arms, sched_return_arms;
  uint64_t sched_unarmed, sched_wd_checks;
  /// Watchdog marks found at an interrupt end outside unit code (not judged).
  uint64_t sched_wd_kernel_skips;
#endif
#endif
#endif
#if defined(KRAKEN_PHASE_HS) && KRAKEN_PHASE_HS
  /// PHASE_HS (phase_x64.h): the generation this CPU acknowledged last. Written only
  /// by this CPU with interrupts masked (OrdStore64, phase_x64.cc); read by
  /// OrdLoad64. Last, on a line of its own, so that no offset above moves.
  alignas(64) uint64_t phase_ack;
  /// The generation for which this CPU's running thread must still be
  /// checkpointed (0: none). Set in the round's function, cleared at the switch-out, on this
  /// CPU, interrupts masked (OrdStore64); read by the flipper's wait (OrdLoad64).
  uint64_t ckpt_pending;
  /// No longer written (0, null) since the in-cycle policy went: the latest generation this CPU put off
  /// acknowledging (the CPU is pending while it exceeds phase_ack), its mid-block
  /// residue still to drive to a stop, and the residue thread it runs now (or
  /// null). All written only by this CPU, interrupts masked; phase_defer_gen is
  /// also read by the flipper (OrdLoad64).
  uint64_t phase_defer_gen, residue_n;
  const void* residue_cur;
  /// PhaseFlip's progress bound (phase_x64.cc, the file's end): the progress clock (TSC
  /// ticks of service while armed or pending, at most a slice per event), the last event's TSC, the
  /// queued count at the start, the joins and the dispatch count at the last start or reset, the
  /// dispatch count, and this CPU's tick (thread_x64.cc, PhaseTickLink). Written only by this CPU,
  /// interrupts masked; all but wd_last and wd_tick also read by the flipper (OrdLoad64).
  uint64_t wd_p, wd_last, wd_q0, wd_j0, wd_disp0, wd_disp;
  TimerEntry wd_tick;
#endif
};
static_assert(offsetof(Cpu, index) == 36 && offsetof(Cpu, lapic_id) == 40, "the fields keep their offsets");
static_assert(offsetof(Cpu, line_moves_full) / 64 == offsetof(Cpu, idle) / 64,
              "end_due and line_moves_full sit in idle's line's padding: a word added at Cpu's end re-strides gCpus");
#if !KRAKEN_DRIVE_POLICY && !(defined(KRAKEN_PHASE_HS) && KRAKEN_PHASE_HS)
// The product configurations (the default and DOMAINS images) keep Cpu at 1024 bytes, so gCpus[index] is a
// shift (InterruptStub, ThreadPreemptCheck); a word past 1024 would make it an imul at every such site with no
// other sign. The DRIVE_POLICY and PHASE_HS test tails are larger by design and are not checked. The holes
// (padding before each alignas(64) line) are listed by clang's -Xclang -fdump-record-layouts on this header.
static_assert(sizeof(Cpu) == 1024,
              "Cpu must stay 1024 bytes in product images: put a new word in a hole (-fdump-record-layouts)");
#endif

// The current CPU's dense index (Cpu::index).
static inline uint32_t ThisCpuIndex() { return readgsdword(offsetof(Cpu, index)); }

// Rule L (smp_x64.cc): true iff every joined CPU is idle (tlb_seen bit 63)
// or has flushed for generation g or later (bits 0-62 >= g). Plain loads
// (OrdLoad64), one per joined CPU, at most kMaxCpus; for an allocator
// before it re-binds a range retired with tag g (TlbRetire).
bool TlbAllFlushedSince(uint64_t g);
// Rule L's flushed-through word (smp_x64.cc): TlbAllFlushedSince(T) holds for every
// T <= TlbFlushedThrough(), now and at every later time (it only grows). TlbFlushedRaise
// loads the generation first, then walks the joined CPUs as TlbAllFlushedSince does, and
// raises the word to the least generation a non-idle one has flushed for (at most the
// generation loaded); it returns the word after. No lock; at most kMaxCpus loads and a
// compare-and-swap per raise. For an allocator that tests a tag under its own lock: a
// load and a compare there, the walk outside it.
uint64_t TlbFlushedRaise();
uint64_t TlbFlushedThrough();
// Rule L's bound (smp_x64.cc): the wake interrupt (SendIpi(j, 0)) once to
// each joined CPU j that is not idle (tlb_seen bit 63 clear) and has not
// flushed for generation g (bits 0-62 < g); that interrupt's end gates
// (ThreadPreemptCheck), so a CPU running one thread with no tick passes g
// within one delivery plus its longest masked stretch. For a waiter on tag
// g, after its own gate; in any context SendIpi allows. Returns the wakes
// sent (none to a CPU with a wake pending: that one's end gates as well).
uint32_t TlbLaggards(uint64_t g);

// One aligned 16-byte load of the pair at a (movdqa: single-copy atomic on
// every CPU the stub runs on, which boot checks), its words into *lo (a)
// and *hi (a + 8). a must be 16-byte aligned. ord_x64.asm, assembled in the
// images that use it (build.sh, KRAKEN_LOAD16: DOMAINS_K6, DOM_SELFTEST=6, LINE_PLACE_TEST).
extern "C" KRAKEN_SCC_ABI void Load16(uint64_t a, uint64_t* lo, uint64_t* hi);

// Whether the BSP has released the APs into the scheduler (smp_x64.cc,
// SmpBspBarrier's go); false throughout setup. Any CPU (OrdLoad64).
bool SmpApsReleased();

#endif  // KRAKEN_EFI_X64_H_
