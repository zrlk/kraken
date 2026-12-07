/*
 * Kraken EFI stub, x86-64: the host side of scc's raw ABI (`scc --host raw`,
 * Scc/Lower/Raw.lean), which a raw unit such as RawUnit (stub_x64.cc)
 * expects of the kernel that enters it.
 *
 * A raw unit reaches its thread control block (TCB) through the %fs base,
 * and the kernel's routines through its own routine table (SccUnitKabi):
 * each routine's trampoline in the unit jumps through the table's routine
 * word for slot n, which the kernel fills when it loads the unit. The TCB
 * layout and the slot order are scc's (Scc/IR/Core.lean, namespace Tcb),
 * checked below by offset; they never change order.
 *
 * Calling convention: a raw unit is System V x86-64 code (arguments in %rdi,
 * %rsi, %rdx, %rcx, %r8, %r9; results in %rax, %rdx, ...). This stub is
 * built for the MinGW target, whose default is the Microsoft x64 convention,
 * so every routine put in an SccKabi table must be declared KRAKEN_SCC_ABI.
 */
#ifndef KRAKEN_EFI_RUNTIME_X64_H_
#define KRAKEN_EFI_RUNTIME_X64_H_

#include <stddef.h>  // clang's own header: offsetof
#include <stdint.h>  // clang's own header

#define KRAKEN_SCC_ABI __attribute__((sysv_abi))

/* The kernel routine table's slots (scc: `enum scc_kabi_slot`,
   Tcb.kabiSlots). What the repository states about a routine's arguments is
   noted; for the others scc's C prototypes are not in this repository. */
enum SccKabiSlot : uint32_t {
  kSccRtAlloc = 0,           // hello1.s: (257, 2, 3) -> pointer to the block
  kSccRtAllocTcb = 1,
  kSccRtPrint = 2,           // hello1.s: (pointer, length in bytes)
  kSccRtPark = 3,
  kSccRtUnpark = 4,
  kSccRtAbort = 5,
  kSccRtExitThread = 6,      // () after the thread stores exited := 1
  kSccRtExitProcess = 7,     // (status: scc_rt_main's result); no return
  kSccRtStackTake = 8,
  kSccRtStackRelease = 9,
  kSccRtGrow = 10,
  kSccRtThreadReserve = 11,  // -> the new thread's index (SccTcb::index)
  kSccRtThreadInit = 12,
  kSccRtSpawn = 13,          // (child TCB, stack top, entry, arg, words...)
                             // -> negative if the thread was not created
  // Device memory (devmem_x64.h). Slots 14-16 are these three: the next
  // free slots after spawn.
  kSccRtDevmemCreate = 14,   // (device handle, bytes, alignment) -> the
                             // memory's address, 0 on failure
  kSccRtDevmemMap = 15,      // (device handle, address) -> bus word, 0 on
                             // failure
  kSccRtDevmemUnmap = 16,    // (device handle, bus word); a pair that names
                             // no live mapping changes nothing
  // Interrupt-line binding: one slot.
  kSccRtRebind = 17,         // (slot, line, code, env) -> the old (code, env)
  // Lendable device buffers (WeakCore's lend routines). k is a cell count
  // (8-byte cells); the runtime knows each buffer's length.
  kSccRtLnTry = 18,          // (device handle, k) -> status: 0 = refused
  kSccRtLnNew = 19,          // (device handle, k) -> the cells' address,
                             // zeroed, the word below it left for scc's
                             // array header; never 0 (aborts instead)
  kSccRtLend = 20,           // (device handle, cells' address) -> bus word;
                             // aborts unless the address starts a buffer
                             // ln_new made
  kSccRtLendTry = 21,        // (device handle, k) -> status: 0 = refused
  kSccRtTakeBack = 22,       // (token, k) -> the cells' address
  kSccRtDevmapO = 23,        // (device handle, cells' address) -> read-only
                             // bus word, or 0
  kSccKabiSlotCount = 24,
};

/* The slot count of the units made before slots 17-23 (14-16 the last):
   the loader accepts it too, and fills only those 17 slots, so such a unit
   cannot reach the later routines. Numbering is append-only: a slot's
   meaning never changes. */
constexpr uint64_t kSccKabiSlotCountDevmem = 17;

/* The kernel's routines in slot order (scc: `struct scc_kabi`): one
   KRAKEN_SCC_ABI routine per slot, which the loader copies into each unit's
   table (FillUnitKabi). The slots hold addresses rather than one function
   type because the routines' signatures differ. */
struct SccKabi {
  const void* routine[kSccKabiSlotCount];
};
static_assert(sizeof(SccKabi) == 8 * kSccKabiSlotCount);

/* The routine table inside the unit (Scc/Emit/Kabi.lean). Each unit carries
   its own table and each trampoline reaches its slot RIP-relative
   (`jmp *scc_kabi_<n>(%rip)`, the label scc_kabi_<n> naming routine[n]), so
   no thread or interrupt path needs the TCB to find a routine.

   Layout: a section `.scc_kabi`, 4 KiB aligned and 4 KiB long, the first
   thing in the unit's writable segment: at the granule after `.rodata`,
   before `.data` (Scc/Test/elf/raw.ld). Word 0 is the magic "SCCKABI1" (the
   bytes S C C K A B I 1 in memory order), word 1 the number of slots the
   unit uses, both written by the compiler; words 2.. are the routine
   addresses in SccKabiSlot order, zero in the file.

   What the kernel does with a unit in this form: it finds the table at the
   start of the unit's writable segment; it refuses the unit unless word 0
   is the magic, word 1 is the number of slots it has (scc gives every
   x86-64 unit all of them, Tcb.kabiSlotsX64): 24, or 17 for a unit from
   before slots 17-23; and those slots' routine words are zero
   (CheckUnitKabi). So a unit from an older compiler (14 slots, from before
   the device-memory slots) is refused; it
   writes routine[0 .. slot_count) before the unit's
   first instruction (FillUnitKabi); it may then map the table's page
   read-only. Compiled code never writes the table. The TCB's kabi word is
   reserved: units in this form never read it. The kernel needs a writable
   copy of the table to fill it, so the loader copies the unit's writable
   segment out of the image (stub_x64.cc). */
constexpr uint64_t kSccUnitKabiMagic = 0x314942414b434353ull;  // "SCCKABI1"
constexpr uint64_t kSccUnitKabiAlign = 4096;
struct SccUnitKabi {
  uint64_t magic;       // kSccUnitKabiMagic
  uint64_t slot_count;  // kSccKabiSlotCount, or kSccKabiSlotCountDevmem
  const void* routine[];
};
static_assert(offsetof(SccUnitKabi, slot_count) == 8);
static_assert(offsetof(SccUnitKabi, routine) == 16);
static_assert(16 + 8 * kSccKabiSlotCount <= kSccUnitKabiAlign);

/* Whether `table`, the first kSccUnitKabiAlign bytes of a unit's writable
   segment as in the file, is a routine table this kernel can fill: the
   magic, kSccKabiSlotCount or kSccKabiSlotCountDevmem slots, and those
   slots' routine words zero.
   If not, says why (DisplayString) and returns false. */
bool CheckUnitKabi(const SccUnitKabi* table);
/* Writes the kernel's routines into a table CheckUnitKabi accepted:
   routine[0 .. slot_count). */
void FillUnitKabi(SccUnitKabi* table);

/* The heap counter (R6.8): one per image, in scc's 16-byte cells, shared by
   scc_rt_alloc and device-memory creation. In a raw unit the counter is the
   kernel's: scc drops its own runtime data, scc_rt_heap_use with it, and
   calls the kernel's scc_rt_alloc. The budget is HEAP_MB MiB (build.sh) as
   cells, scc's heapCells = heapBytes / 16. scc_rt_alloc adds its source
   units u, as scc's allocator does, and stops the stub (scc's heap abort) if
   that crosses the budget. HeapCharge is creation's: it adds `cells` only if
   the total stays within the budget, and otherwise adds nothing and returns
   false, so a refused creation charges nothing. Any CPU; atomic. */
bool HeapCharge(uint64_t cells);
uint64_t HeapUse();     // cells charged so far
uint64_t HeapBudget();  // the budget in cells
// Sets the budget, for the device-memory self-test, which lowers it to just
// above the use and then puts it back.
void HeapSetBudget(uint64_t cells);

/* scc's abort codes the kernel itself takes (Scc/IR/Core.lean,
   AbortKind.code). */
constexpr uint64_t kAbortHeap = 2;
constexpr uint64_t kAbortStack = 3;
/* The abort outcome with scc's abort code k, for a routine the unit called
   from return address ret: an abort frame, scc's message, and the unit ends
   (on the kernel stack). */
[[noreturn]] void UnitAbort(uint64_t k, uint64_t ret);
/* A broken routine contract or a routine this kernel does not provide, at
   `slot`, called from the unit's return address ret: a fault frame, a line
   saying why, and the unit ends (on the kernel stack). */
[[noreturn]] void UnitFault(uint64_t slot, uint64_t ret, const char* why);

/* The unit's return address of the routine call in progress: every
   routine is entered through its slot's entry (runtime_x64.cc,
   SccKabiEntry), which stores the unit's rsp at the call in
   tcb->gprs.rsp, and the word there is the return address (the
   trampoline jumps). Only for routines the unit called. */
uint64_t UnitReturnAddress();

/* The routine slot n's entry calls (runtime_x64.cc, gSccKabiTarget): for
   the kernel's own tests, which call routines without a unit thread. */
const void* KabiRoutine(uint64_t n);
/* The kernel's routine table (runtime_x64.cc): the slot entries. */
extern const SccKabi gKabi;

/* Bytes of stack below stack_limit for the paths that run without a stack
   check (the abort routine; the grow routine and what it calls), scc's
   Tcb.headroom: stack_limit is stack_base + kSccTcbHeadroom. */
constexpr uint64_t kSccTcbHeadroom = 4096;

struct GprBlock {
  uint64_t rax;
  uint64_t rdx;
  uint64_t rcx;
  uint64_t rbx;
  uint64_t rsi;
  uint64_t rdi;
  uint64_t rbp;
  uint64_t rsp;
  uint64_t r8;
  uint64_t r9;
  uint64_t r10;
  uint64_t r11;
  uint64_t r12;
  uint64_t r13;
  uint64_t r14;
  uint64_t r15;
};

/* scc's Tcb.size and maxSpawnArgs (Scc/IR/Core.lean): compiled code uses the
   TCB's first kSccTcbFieldBytes bytes and, in a spawned thread, up to
   kSccMaxSpawnArgs scalar argument words right after them (Term.tcbLayout;
   pointer argument words go below the object header, at negative offsets).
   Nothing in compiled code touches the TCB beyond kSccTcbCompilerBytes. */
constexpr uint64_t kSccTcbFieldBytes = 104;
constexpr uint64_t kSccMaxSpawnArgs = 6;
constexpr uint64_t kSccTcbCompilerBytes = kSccTcbFieldBytes + 8 * kSccMaxSpawnArgs;

/* A thread's TCB (scc: Tcb). The %fs base holds its address; a raw unit's
   ThreadId is that address. Its first part is scc's (the fields, then the
   argument words); the rest is this kernel's: the saved registers and, last,
   the XSAVE area, whose size depends on the CPU and XCR0 (XsaveAreaBytes), so
   a TCB takes sizeof(SccTcb) + XsaveAreaBytes() bytes. The offsets here are
   repeated in runtime.asm (thread_*); keep the two in step. */
struct SccTcb {
  uint64_t self;         // the TCB's own address (%fs:0)
  uint64_t stack_limit;  // lowest address the stack may use (%fs:8)
  uint64_t permit;       // park permit, 0 or 1
  uint64_t exited;       // set to 1 (release store) when the thread finishes
  uint64_t stack_base;   // lowest address of the current stack range
  uint64_t stack_top;    // one past the highest address of that range
  uint64_t bad_mask;     // reserved for the loaded-value barrier; 0
  uint64_t index;        // 0 for the main thread
  uint64_t depth;        // unused; 0
  uint64_t alloc_blk;    // platform-owned; not used by any code yet (0)
  uint64_t rseq_desc;    // platform-owned; not used by any code yet (0)
  uint64_t ckpt;         // kernel-owned; not used by any code yet (0)
  const SccKabi* kabi;   // reserved: no unit reads it (SccUnitKabi); left
                         // null (%fs:96)
  uint64_t args[kSccMaxSpawnArgs];  // a spawned thread's scalar argument
                                    // words (%fs:104 + 8*i)
  uint64_t kernel_reserved;         // padding; free for the kernel
  union {                           // saved general-purpose registers
    uint64_t gpr[16];
    GprBlock gprs;
  };
  uint64_t rip;
  uint64_t rflags;
  alignas(64) uint8_t xsave[];      // XSAVE area (standard format),
                                    // XsaveAreaBytes() long
};
static_assert(offsetof(SccTcb, self) == 0);
static_assert(offsetof(SccTcb, stack_limit) == 8);
static_assert(offsetof(SccTcb, permit) == 16);
static_assert(offsetof(SccTcb, exited) == 24);
static_assert(offsetof(SccTcb, stack_base) == 32);
static_assert(offsetof(SccTcb, stack_top) == 40);
static_assert(offsetof(SccTcb, bad_mask) == 48);
static_assert(offsetof(SccTcb, index) == 56);
static_assert(offsetof(SccTcb, depth) == 64);
static_assert(offsetof(SccTcb, alloc_blk) == 72);
static_assert(offsetof(SccTcb, rseq_desc) == 80);
static_assert(offsetof(SccTcb, ckpt) == 88);
static_assert(offsetof(SccTcb, kabi) == 96);

static_assert(offsetof(SccTcb, args) == kSccTcbFieldBytes);
// The kernel's part must not overlap the argument words.
static_assert(offsetof(SccTcb, kernel_reserved) >= kSccTcbCompilerBytes);

// runtime.asm's thread_gpr_block, thread_rip, thread_rflags, thread_xsave.
static_assert(offsetof(SccTcb, gpr) == 160);
// The slot entries (runtime_x64.cc, SccKabiEntry) and SccRtGrow
// (runtime.asm) store these at %fs offsets.
static_assert(offsetof(SccTcb, gprs.rbx) == 184 && offsetof(SccTcb, gprs.rbp) == 208 &&
              offsetof(SccTcb, gprs.rsp) == 216 && offsetof(SccTcb, gprs.r12) == 256 &&
              offsetof(SccTcb, gprs.r13) == 264 && offsetof(SccTcb, gprs.r14) == 272 &&
              offsetof(SccTcb, gprs.r15) == 280);
static_assert(offsetof(SccTcb, rip) == 288);
static_assert(offsetof(SccTcb, rflags) == 296);
static_assert(offsetof(SccTcb, xsave) == 320);
// XSAVE/XRSTOR fault on an area that is not 64-byte aligned, so a TCB must
// be too (AllocThread).
static_assert(offsetof(SccTcb, xsave) % 64 == 0);
static_assert(alignof(SccTcb) == 64);
static_assert(sizeof(SccTcb) == 320);

/* Bytes of the XSAVE area for the components enabled in XCR0 (CPUID leaf
   0xD, subleaf 0, EBX). */
uint64_t XsaveAreaBytes();

struct SccStartBlock;  // start.h

/* A new thread on this CPU that starts at entry (a unit's scc_rt_main) with
   %rdi = its TCB and %rsi = start, the start block (start.h, Entry). */
SccTcb* AllocThread(const void* entry, const SccStartBlock* start);
void EnterThread(SccTcb* tcb);

/* scc_rt_unpark(t) (slot 4, runtime_x64.cc): sets t's park permit with a
   release store; the kernel may call it from an interrupt handler. */
KRAKEN_SCC_ABI void SccRtUnpark(SccTcb* t);

/* Handler context: a unit's code running as an interrupt handler (an scc
   handler bound to a line), on this CPU's interrupt stack (IST 1). Its rsp
   lies in [isr_stack_top - gIsrStackBytes, isr_stack_top), read through
   %gs (Cpu::isr_stack_top); thread code never runs there. In handler
   context the interrupted thread's TCB (%fs) and the CPU's kernel stack
   (gs:0) may be in use (the thread may be parked inside scc_rt_park on that
   stack), so a routine must neither store to the TCB nor switch to the
   kernel stack. Slot 4 (unpark) has an entry that does neither; slot 5
   (abort) ends the unit and never returns, so it may. The leaf entries of
   slots 16, 20, 22 and 23 (devmem_x64.cc) do neither either, but handlers
   may not lend or take back yet, so they keep the guard. Every other slot's
   entry starts with KRAKEN_KABI_GUARD(n): in handler context it ends the
   unit with a fault frame naming slot n (SccKabiFromHandler), before any
   store and before any stack switch. It uses only r11 (no argument
   register, and free at a call under System V). */
extern "C" const uint64_t gIsrStackBytes;  // stub_x64.cc: IST 1's size
#define KRAKEN_KABI_GUARD(n)                                            \
  "  movq %gs:16, %r11\n  cmpq %r11, %rsp\n  jae 1f\n"                  \
  "  subq gIsrStackBytes(%rip), %r11\n  cmpq %r11, %rsp\n  jb 1f\n"     \
  "  movl $" #n ", %edi\n  movq (%rsp), %rsi\n  jmp SccKabiFromHandler\n" \
  "1:\n"
/* A slot's full entry (runtime_x64.cc, SccKabiEntry), as assembler text:
   the symbol `name`, slot n's guard, the unit's callee-saved registers and
   rsp into the TCB, the kernel stack, `callq target`, and back. */
#define KRAKEN_KABI_ENTRY_CALL(name, n, target)                               \
  ".globl " name "\n" name ":\n"                                              \
  KRAKEN_KABI_GUARD(n)                                                        \
  "  movq %rbx, %fs:184\n  movq %rbp, %fs:208\n  movq %r12, %fs:256\n"        \
  "  movq %r13, %fs:264\n  movq %r14, %fs:272\n  movq %r15, %fs:280\n"        \
  "  movq %rsp, %fs:216\n  movq %gs:0, %rsp\n"                                \
  "  callq " target "\n"                                                      \
  "  movq %fs:216, %rsp\n"                                                    \
  "  movq %fs:184, %rbx\n  movq %fs:208, %rbp\n  movq %fs:256, %r12\n"        \
  "  movq %fs:264, %r13\n  movq %fs:272, %r14\n  movq %fs:280, %r15\n"        \
  "  ret\n"
/* The guard's fault: slot n was called from handler context, at the
   unit's return address ret. Never returns. */
extern "C" [[noreturn]] KRAKEN_SCC_ABI void SccKabiFromHandler(uint64_t slot, uint64_t ret);

#endif  // KRAKEN_EFI_RUNTIME_X64_H_
