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

#include "sched_eevdf.h"  // RqNode: a TCB's run-queue words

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
  kSccRtDevmemUnmap = 16,    // (device handle, the buffer's reference: its
                             // base, which is its bus word); a pair that
                             // names no live mapping changes nothing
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
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  // DOMAINS (a paired change with scc's raw ABI): the x86-64
  // domain units' slots 24-38 (scc: Tcb.kabiSlotsDomExtra). 24, 25, 37 and
  // 38 are slots this kernel does not provide yet: their routines end the
  // unit with a fault frame naming the slot (dom_k10_x64.cc). The others
  // are the K10 handle routines (dom_k10_x64.h) in scc's raw ABI.
  kSccRtCounter = 24,        // (not provided: fault)
  kSccRtDevmemMapRead = 25,  // (not provided: fault)
  kSccRtDomNew = 26,         // (h, strict, bytes) -> {1, handle} | {0, why}
  kSccRtDomNewHere = 27,     // (strict, bytes) -> {1, handle} | {0, why}
  kSccRtDomKill = 28,        // (h) -> rax ignored
  kSccRtDomGrow = 29,        // (h, n) -> 0 ok, 1 else
  kSccRtDomGive = 30,        // (h_M, h_B) -> 0 ok, 1 else
  kSccRtDomIsdead = 31,      // (h) -> 1 DEAD, 0 not
  kSccRtDomIsdeadp = 32,     // (name, target) -> 1 DEAD, 0 not
  kSccRtDomMine = 33,        // (p) -> {ACTING's name, p}
  kSccRtDomSpawn = 34,       // (h, entry, w0, w1, w2) -> 0 started, 1 else
  kSccRtDomBuildEnter = 35,  // (h, n) -> 0 ok, 1 else
  kSccRtDomBuildExit = 36,   // (h, p) -> {D's name | 0, p}
  kSccRtDomRefillTry = 37,   // not provided: fault
  kSccRtDomHealBarrier = 38, // (kind, base, disp, w0, w1): heal_x64.h's leaf
#if defined(KRAKEN_DOMAINS_OPASS) && KRAKEN_DOMAINS_OPASS
  // The pass routines (build.sh DOMAINS_OPASS=1; devmem_x64.h, the pass
  // states): a lendable buffer passed from its owner's driver to a consumer
  // domain and back (devmem_x64.cc). 47 and 48 are ln_new and take_back
  // for vouched devices and buffers; 19 and 22 then serve enforced ones only
  // (devmem_x64.h, the lend-mode split).
  kSccRtDomPassN = 39,       // dom_pass_n
  kSccRtDomAcceptVol = 40,   // dom_accept_vol
  kSccRtDomUnpass = 41,      // dom_unpass
  kSccRtDomRelease = 42,     // dom_release
  kSccRtDomKdecl = 43,       // dom_kdecl
  kSccRtDomAcceptOwn = 44,   // dom_accept_own
  kSccRtDomHandback = 45,    // dom_handback
  kSccRtDomReclaim = 46,     // dom_reclaim
  kSccRtLnNewV = 47,         // ln_new_v
  kSccRtTakeBackV = 48,      // take_back_v
#endif
#endif
  // TIMER K1-K3, numbered in every image: numbering is
  // global and append-only, so they follow the pass slots; an image
  // without DOMAINS (24-38) or the pass slots (39-48) fills those with
  // entries that end the unit with a fault frame naming the slot, and an
  // image without KRAKEN_ALARM_SLOTS fills 49-54 so (runtime_x64.cc).
  // 49 and 50 are such entries in every image: their routines were
  // withdrawn (alarm_rearm, 54, replaces both); the numbers stay taken.
  kSccRtHomeCore = 51,       // () -> the caller's home core (dense index)
  kSccRtAlarmRegister = 52,  // DOMAINS: (h_T) -> 0, or -1; else not provided
  kSccRtSpawnFlags = 53,     // (tcb, flags, core) -> 0, or -1 refused
  kSccRtAlarmRearm = 54,     // (d_us or kAlarmNone) -> the elapsed us, or -1 refused
  kSccKabiSlotCount = 55,
};
/* The image's count before the timer slots, still accepted (its units
   reach no timer slot). */
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS && defined(KRAKEN_DOMAINS_OPASS) && KRAKEN_DOMAINS_OPASS
constexpr uint64_t kSccKabiSlotCountPreTimer = 49;
#elif defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
constexpr uint64_t kSccKabiSlotCountPreTimer = 39;
#else
constexpr uint64_t kSccKabiSlotCountPreTimer = 24;
#endif

/* The slot count of the units made before slots 17-23 (14-16 the last):
   the loader accepts it too, and fills only those 17 slots, so such a unit
   cannot reach the later routines. Numbering is append-only: a slot's
   meaning never changes. */
constexpr uint64_t kSccKabiSlotCountDevmem = 17;
/* A pair result is {rax, rdx} (the domain slots, and slot 38's heal leaf with or without DOMAINS). */
struct SccRtPair {
  uint64_t a;
  uint64_t b;
};
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
/* DOMAINS: the x86-64 units without domain slots (24) are accepted too
   (CheckUnitKabi, KRAKEN_KABI_ACCEPT_X64). Which units may use 39 is the
   loader's .scc_dom test (K7b 7a), in the same paired event. */
constexpr uint64_t kSccKabiSlotCountX64 = 24;
/* The domain units' count without the pass slots (24-38 the last). */
constexpr uint64_t kSccKabiSlotCountDom = 39;
#if defined(KRAKEN_DOMAINS_OPASS) && KRAKEN_DOMAINS_OPASS
/* DOMAINS_OPASS: a domain unit of 39 slots is accepted too, and filled
   only up to its count, so it cannot reach slots 39-48. */
#define KRAKEN_KABI_ACCEPT_X64(c) && (c) != kSccKabiSlotCountX64 && (c) != kSccKabiSlotCountDom && (c) != kSccKabiSlotCountPreTimer
#else
static_assert(kSccKabiSlotCountPreTimer == kSccKabiSlotCountDom);
#define KRAKEN_KABI_ACCEPT_X64(c) && (c) != kSccKabiSlotCountX64 && (c) != kSccKabiSlotCountPreTimer
#endif
/* The domain slots' routines (dom_k10_x64.cc) and slot entries (the same
   file, KRAKEN_KABI_ENTRY_CALL through gSccKabiTarget). */
extern "C" {
[[noreturn]] KRAKEN_SCC_ABI void SccRtCounter();
[[noreturn]] KRAKEN_SCC_ABI void SccRtDevmemMapRead();
KRAKEN_SCC_ABI SccRtPair SccRtDomNew(uint64_t h, uint64_t strict, uint64_t bytes);
KRAKEN_SCC_ABI SccRtPair SccRtDomNewHere(uint64_t strict, uint64_t bytes);
KRAKEN_SCC_ABI uint64_t SccRtDomKill(uint64_t h);
KRAKEN_SCC_ABI uint64_t SccRtDomGrow(uint64_t h, uint64_t n);
KRAKEN_SCC_ABI uint64_t SccRtDomGive(uint64_t h_m, uint64_t h_b);
KRAKEN_SCC_ABI uint64_t SccRtDomIsdead(uint64_t h);
KRAKEN_SCC_ABI uint64_t SccRtDomIsdeadp(uint64_t name, uint64_t target);
KRAKEN_SCC_ABI SccRtPair SccRtDomMine(uint64_t p);
KRAKEN_SCC_ABI uint64_t SccRtDomSpawn(uint64_t h, uint64_t entry, uint64_t w0, uint64_t w1, uint64_t w2);
KRAKEN_SCC_ABI uint64_t SccRtDomBuildEnter(uint64_t h, uint64_t n);
KRAKEN_SCC_ABI SccRtPair SccRtDomBuildExit(uint64_t h, uint64_t p);
[[noreturn]] KRAKEN_SCC_ABI void SccRtDomRefillTry();
[[noreturn]] KRAKEN_SCC_ABI void SccRtDomHealBarrier();
void SccKabiEntry24(), SccKabiEntry25(), SccKabiEntry26(), SccKabiEntry27(), SccKabiEntry28(),
    SccKabiEntry29(), SccKabiEntry30(), SccKabiEntry31(), SccKabiEntry32(), SccKabiEntry33(),
    SccKabiEntry34(), SccKabiEntry35(), SccKabiEntry36(), SccKabiEntry37(), SccKabiEntry38(), SccKabiLeaf38();
#if defined(KRAKEN_DOMAINS_OPASS) && KRAKEN_DOMAINS_OPASS
KRAKEN_SCC_ABI uint64_t SccRtDomPassN(uint64_t h, uint64_t q, uint64_t nbytes);  // q, or 0
KRAKEN_SCC_ABI uint64_t SccRtDomAcceptVol(uint64_t w, uint64_t nbytes);           // w, or 0
KRAKEN_SCC_ABI uint64_t SccRtDomUnpass(uint64_t w, uint64_t nbytes);              // 0 ok, 1 else
KRAKEN_SCC_ABI uint64_t SccRtDomRelease(uint64_t q);                              // 0; faults
KRAKEN_SCC_ABI uint64_t SccRtDomKdecl(uint64_t dev, uint64_t h, uint64_t cap);    // 0 ok, 1 else
KRAKEN_SCC_ABI uint64_t SccRtDomAcceptOwn(uint64_t w, uint64_t nbytes);           // w, or 0
KRAKEN_SCC_ABI uint64_t SccRtDomHandback(uint64_t q);                             // 0; faults
KRAKEN_SCC_ABI uint64_t SccRtDomReclaim(uint64_t q, uint64_t nbytes);             // q, or 0
KRAKEN_SCC_ABI uint64_t SccRtLnNewV(uint64_t dev, uint64_t k);         // the cells; faults
KRAKEN_SCC_ABI uint64_t SccRtTakeBackV(uint64_t token, uint64_t k);    // the cells; faults
void SccKabiEntry39(), SccKabiEntry40(), SccKabiEntry41(), SccKabiEntry42(), SccKabiEntry43(),
    SccKabiEntry44(), SccKabiEntry45(), SccKabiEntry46(), SccKabiEntry47();
#endif
}
#else
#define KRAKEN_KABI_ACCEPT_X64(c) && (c) != kSccKabiSlotCountPreTimer
#endif

/* TIMER K1-K3, slots 51-54 (thread_x64.cc; slot
   52 dom_k10_x64.cc), provided only with KRAKEN_ALARM_SLOTS (build.sh: the
   test images that call them) until scc emits their callers; without it
   each is absent (runtime_x64.cc), and 49-50 are absent in every image.
   home_core(): the caller's home core (Cpu::index). spawn_flags(tcb,
   flags, core): on a TCB still in kThreadInit, before its spawn:
   kSpawnMayArm grants may-arm (its own word), kSpawnCore asks for home core
   `core` (spawn_on: refused unless a CPU in the scheduler; the
   spawn places a child so pinned there, with no placement scan); -1 if refused. With DOMAINS only the timer domain's threads may
   give either flag, on TCBs their domain made (alarm_register's word).
   alarm_rearm(d_us) (slot 54), on the caller's home with interrupts
   masked, one step: -1, changing nothing, unless the thread holds may-arm
   and d_us is kAlarmNone or at most kAlarmMaxUs; else the pending alarm
   taken out whatever its deadline; the thread's clock read: its origin
   (the TSC at its first rearm) and the microseconds the rearms returned so
   far, S; the return e, the whole microseconds since the origin less S,
   at most kAlarmCapUs, added to S; unless d_us is kAlarmNone, the alarm
   armed for the first timer interrupt at or after the origin plus
   (S before the call + d_us) microseconds, rounded up to a tick. So the
   returns never sum to more than the time since the origin, and fall
   short of it by under 1 us after a return below kAlarmCapUs. */
constexpr uint64_t kAlarmMaxUs = uint64_t{1} << 32;
constexpr uint64_t kAlarmNone = ~uint64_t{0};
#if defined(KRAKEN_ALARM_TEST_CAP) && KRAKEN_ALARM_TEST_CAP
constexpr uint64_t kAlarmCapUs = 1000;  // ALARM_TEST_CAP=1 (build.sh): the saturation self-test's image only
#else
constexpr uint64_t kAlarmCapUs = uint64_t{1} << 32;
#endif
constexpr uint64_t kSpawnMayArm = 1, kSpawnCore = 2;
extern "C" {
KRAKEN_SCC_ABI uint64_t SccRtHomeCore();
KRAKEN_SCC_ABI int64_t SccRtSpawnFlags(uint64_t tcb, uint64_t flags, uint64_t core);
KRAKEN_SCC_ABI int64_t SccRtAlarmRearm(uint64_t d_us);
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
/* alarm_register(h_T) (slot 52): the timer domain's name, set once by a
   root thread; -1 for root's own handle, a word that is no handle, a
   caller whose HOME is not root, or a second call. */
KRAKEN_SCC_ABI int64_t SccRtAlarmRegister(uint64_t h);
#endif
}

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
   before `.data` (Scc/Test/rtl/board/raw.ld). Word 0 is the magic "SCCKABI1" (the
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

/* The heap budget: HEAP_MB MiB (build.sh) of objects, scc's heapBytes, with
   no counter. scc_rt_alloc moves its CPU's block cursor by the object's
   16-rounded bytes (scc's allocator moves its arena's by 16 per source unit;
   in a raw unit scc drops its own runtime data and calls scc_rt_alloc), within
   the CPU's allowance (heap_budget_x64.h: per-CPU charge words summed at each
   refill). A refill the budget refuses is scc's heap abort, early by at most
   the allowances other CPUs hold, never late; so is S having no free group. Device memory
   has its own budget, the pool (DEVMEM_POOL_MB, devmem_x64.h). */
/* This CPU's next block (heap_x64.h): retires the current one (for an object
   taking `need` bytes; HeapRetire counts a retire with room for it), takes
   the next group and publishes it in Cpu's bounds and the AllocBlock. False
   (no block now) when S has no free group. SccRtAlloc's refill; the
   self-tests. */
bool HeapCpuNewBlock(uint64_t need, uint64_t* why = nullptr);  // why: the AbortCause of a refusal
/* scc_rt_alloc (slot 0) in images without DOMAINS: alloc_fast_x64.asm's
   SccRtAllocFast, scc_rt_alloc's usual case with no call (the checks, the
   bump, the zeroing and the header), which goes on to the C++ SccRtAlloc
   (runtime_x64.cc) for every other case before it writes anything. With DOMAINS the slot is SccRtAlloc itself (the domain's
   admission first: dom_alloc_x64.h). */
extern "C" KRAKEN_SCC_ABI uint64_t SccRtAlloc(uint64_t h, uint64_t k, uint64_t u);
extern "C" KRAKEN_SCC_ABI uint64_t SccRtAllocFast(uint64_t h, uint64_t k, uint64_t u);

/* scc's abort codes the kernel itself takes (Scc/IR/Core.lean,
   AbortKind.code). */
constexpr uint64_t kAbortHeap = 2;
constexpr uint64_t kAbortStack = 3;
/* The abort outcome with scc's abort code k, for a routine the unit called
   from return address ret: an abort frame (k, then the refusal's cause:
   stack_x64.h, AbortCause), scc's message, the cause's line, and the unit
   ends (on the kernel stack). */
[[noreturn]] void UnitAbort(uint64_t k, uint64_t ret);
/* A broken routine contract or a routine this kernel does not provide, at
   `slot`, called from the unit's return address ret: a fault frame, a line
   saying why, and the unit ends (on the kernel stack). */
[[noreturn]] void UnitFault(uint64_t slot, uint64_t ret, const char* why);
/* UNIT_CHECKS (build.sh; a test build, which UNPARK_SELFTEST and
   HEDGE_SELFTEST set): the unpark/spawn checks certified code can never trip
   (the no-hedge rule) are kept: slot 4's slot test
   (smp_ord_x64.asm, SccKabiEntry4), alloc_tcb's, thread_init's and
   spawn's (thread_x64.cc). Off, none of them is compiled. */
#if defined(KRAKEN_UNIT_CHECKS) && KRAKEN_UNIT_CHECKS
inline constexpr bool kUnitChecks = true;
#else
inline constexpr bool kUnitChecks = false;
#endif

#if KRAKEN_UNPARK_SELFTEST
/* UNPARK_SELFTEST (build.sh): the unpark self-test on t, before its thread
   runs; ends the unit (runtime_x64.cc). */
[[noreturn]] void UnparkSelfTest(struct SccTcb* t);
#endif
#if KRAKEN_ALLOC_SELFTEST
/* ALLOC_SELFTEST=1 (build.sh): the allocation fast path's self-test, at
   boot before the unit's thread runs (alloc_selftest_x64.cc). */
void AllocSelfTest();
#define KRAKEN_ALLOC_SELFTEST_RUN() AllocSelfTest()
#else
#define KRAKEN_ALLOC_SELFTEST_RUN()
#endif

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
   Right after them is ACTING (the acting domain: the
   domain a thread acts as; scc's own/mine/new read it, Tcb.acting), the
   last word of the compiler-visible prefix (TCB v2: 152 -> 160 bytes, one
   word; no earlier offset moves). Nothing in compiled code touches the TCB
   beyond kSccTcbCompilerBytes. */
constexpr uint64_t kSccTcbFieldBytes = 104;
constexpr uint64_t kSccMaxSpawnArgs = 6;
constexpr uint64_t kSccTcbActing = kSccTcbFieldBytes + 8 * kSccMaxSpawnArgs;  // 152
constexpr uint64_t kSccTcbCompilerBytes = kSccTcbActing + 8;                 // 160

/* A thread's state in the kernel (the AArch64 twin's ThreadState,
   thread_a64.h). */
enum ThreadState : uint64_t {
  kThreadAllocated = 1,  // its slot is handed out (AllocSlot)
  kThreadInit = 2,       // its stack is taken
  kThreadRunnable = 3,   // on a run queue
  kThreadRunning = 4,
  kThreadBlocked = 5,    // parked without a permit
  kThreadExited = 6, kThreadKilled = 7,  // 7: DOMAINS K5, reaped (the lazy reap, thread_x64.cc)
};

/* How a thread that is not running was left, so how it resumes. */
enum SavedContext : uint32_t {
  kSavedNone = 0,       // running, or never run and not yet set up
  kSavedAtCall = 1,     // inside a routine call: the slot entry saved its
                        // callee-saved registers and rsp; it resumes at
                        // the routine's return
  kSavedFull = 2,       // a new thread: every register in the TCB, its
                        // extended state the initial image;
                        // RuntimeEnterThread starts it
  kSavedAtYield = 3,    // as kSavedAtCall, but the routine had returned
                        // (a yield at its return, thread_x64.h): its
                        // results (rax, rdx, rcx) are in the TCB too
  kSavedPreempted = 4,  // preempted in thread code at an interrupt's end
                        // (thread_x64.h, "Preemption"): every register in
                        // the TCB, its extended state in a save area
                        // (SccTcb::xstate); RuntimeEnterThread resumes it
};

/* A thread's TCB (scc: Tcb). The %fs base holds its address; a raw unit's
   ThreadId is that address. It lies kTcbPrefix bytes into its slot
   (windows_x64.h), below it its object header (tcb - 8). Its first part is
   scc's (the fields, then the argument words); the rest is this kernel's:
   the saved registers and the kernel's record of the thread. A TCB holds
   no XSAVE area: a cooperative switch needs no vector state (every vector
   register is caller-saved at a call) and keeps only MXCSR and the x87
   control word, in the TCB; a preempted thread's extended state is in a
   save area of its CPU's pool while it is preempted (thread_x64.h,
   "Preemption"), so a TCB takes sizeof(SccTcb) bytes. The offsets here are
   repeated in runtime.asm (thread_*); keep the two in step. */
struct alignas(64) SccTcb {
  uint64_t self;         // the TCB's own address (%fs:0)
  uint64_t stack_limit;  // lowest address the stack may use (%fs:8)
  uint64_t permit;       // park permit, 0 or 1
  uint64_t exited;       // set to 1 (release store) when the thread finishes
  uint64_t stack_base;   // lowest address of the current stack range
  uint64_t stack_top;    // one past the highest address of that range
  uint64_t bad_mask;     // reserved for the loaded-value barrier; 0
  uint64_t index;        // 0 for the main thread
  uint64_t tid;          // the thread's ThreadId at its good colour, which
                         // `current` reads (%fs:64): ThreadMaskSet keeps it
  uint64_t alloc_blk;    // this CPU's AllocBlock (%fs:72), set at every switch-in
  uint64_t rseq_desc;    // platform-owned; not used by any code yet (0)
  uint64_t ckpt;         // kernel-owned; PHASE_HS (phase_x64.h): the generation the
                         // thread was last flipped to; else unused (0)
  const SccKabi* kabi;   // reserved: no unit reads it (SccUnitKabi); left
                         // null (%fs:96)
  uint64_t args[kSccMaxSpawnArgs];  // a spawned thread's scalar argument
                                    // words (%fs:104 + 8*i)
  uint64_t acting;                  // ACTING: 0 = acting as HOME;
                                    // else the name word of the domain a
                                    // build runs as (DOMAINS K10); only
                                    // the kernel writes it
  union {                           // saved general-purpose registers
    uint64_t gpr[16];
    GprBlock gprs;
  };
  uint64_t rip;
  uint64_t rflags;
  // The kernel's record of the thread; compiled code never touches it.
  ThreadState state;
  SavedContext saved;               // how it resumes (when not running)
  uint32_t cpu_home;                // the CPU (dense index) that alone
                                    // makes it runnable: its wakes go to
                                    // that CPU's lists; set at its spawn
  RqNode rq;                        // its run-queue words (sched_eevdf.h;
                                    // weight 0 until it first joins)
  SccTcb* wake_next;                // its CPU's wake list (Cpu::wake_head)
  uint64_t remote_link;             // 0, or a remote unpark's request:
                                    // claimed (lock cmpxchg 0 -> 1) by the
                                    // unparker, then next | 1 on its home's
                                    // remote list (TCBs sit at multiples
                                    // of 64); cleared (xchg) by the home
                                    // when it applies the request
  const uint8_t* xstate;            // the XSAVE image (standard format)
                                    // RuntimeEnterThread restores: the
                                    // initial image (InitialXstate) for a
                                    // new thread, its save area while
                                    // preempted; stale otherwise
  uint32_t mxcsr;                   // MXCSR and the x87 control word
  uint16_t fcw;                     // while not running (all but a
                                    // preempted thread load them from here)
  uint16_t kernel_code;             // 1: the thread started in the kernel's
                                    // image (a kernel-made or self-test
                                    // thread), so it may be preempted
                                    // there (thread_x64.h)
  uint64_t kernel_spare[4];         // free for the kernel; 0
  // TCB v2 (X24): appended, so no offset above moves.
  uint64_t home;                    // HOME: the name word of the thread's
                                    // domain (DOMAINS images; 0 otherwise)
  uint64_t drive_flags;             // bit 0: at_safe_point (DRIVE_POLICY,
                                    // thread_x64.cc, "The drive"); moved
                                    // out of the compiler-visible prefix
                                    // (kept out of scc's view)
  uint64_t kernel_spare2[6];        // free for the kernel; 0
};
static_assert(offsetof(SccTcb, self) == 0);
static_assert(offsetof(SccTcb, stack_limit) == 8);
static_assert(offsetof(SccTcb, permit) == 16);
static_assert(offsetof(SccTcb, exited) == 24);
static_assert(offsetof(SccTcb, stack_base) == 32);
static_assert(offsetof(SccTcb, stack_top) == 40);
static_assert(offsetof(SccTcb, bad_mask) == 48);
static_assert(offsetof(SccTcb, index) == 56);
static_assert(offsetof(SccTcb, tid) == 64);
static_assert(offsetof(SccTcb, alloc_blk) == 72);
static_assert(offsetof(SccTcb, rseq_desc) == 80);
static_assert(offsetof(SccTcb, ckpt) == 88);
static_assert(offsetof(SccTcb, kabi) == 96);

static_assert(offsetof(SccTcb, args) == kSccTcbFieldBytes);
// ACTING is the word right after the argument words, the prefix's last;
// the kernel's part must not overlap the prefix.
static_assert(offsetof(SccTcb, acting) == kSccTcbActing && kSccTcbActing == 152 &&
              kSccTcbCompilerBytes == 160);
static_assert(offsetof(SccTcb, gpr) >= kSccTcbCompilerBytes);

// runtime.asm's thread_gpr_block, thread_rip, thread_rflags, thread_xstate,
// thread_mxcsr, thread_fcw.
static_assert(offsetof(SccTcb, gpr) == 160);
// The slot entries (runtime_x64.cc, SccKabiEntry) and SccRtGrow
// (runtime.asm) store these at %fs offsets.
static_assert(offsetof(SccTcb, gprs.rbx) == 184 && offsetof(SccTcb, gprs.rbp) == 208 &&
              offsetof(SccTcb, gprs.rsp) == 216 && offsetof(SccTcb, gprs.r12) == 256 &&
              offsetof(SccTcb, gprs.r13) == 264 && offsetof(SccTcb, gprs.r14) == 272 &&
              offsetof(SccTcb, gprs.r15) == 280);
static_assert(offsetof(SccTcb, rip) == 288);
static_assert(offsetof(SccTcb, rflags) == 296);
static_assert(offsetof(SccTcb, state) == 304 && offsetof(SccTcb, saved) == 312 &&
              offsetof(SccTcb, cpu_home) == 316 && offsetof(SccTcb, rq) == 320 && offsetof(SccTcb, wake_next) == 384 &&
              offsetof(SccTcb, remote_link) == 392);
static_assert(offsetof(SccTcb, xstate) == 400 && offsetof(SccTcb, mxcsr) == 408 &&
              offsetof(SccTcb, fcw) == 412 && offsetof(SccTcb, kernel_code) == 414);
// A TCB lies at a multiple of 64 (AllocSlot: kTcbPrefix is a multiple of 64,
// a slot of 4096), so the kernel's stack state after it does too.
static_assert(alignof(SccTcb) == 64);
static_assert(offsetof(SccTcb, kernel_spare) == 416 && offsetof(SccTcb, home) == 448 &&
              offsetof(SccTcb, drive_flags) == 456);
static_assert(offsetof(SccTcb, drive_flags) >= kSccTcbCompilerBytes, "at_safe_point is kernel-only");
static_assert(sizeof(SccTcb) == 512);

/* Bytes of the XSAVE area for the components enabled in XCR0 (CPUID leaf
   0xD, subleaf 0, EBX). */
uint64_t XsaveAreaBytes();
/* The XSAVE area's legacy part: MXCSR at offset 24 (and the x87 control
   word at 0), MXCSR's and the control word's reset values, and the legacy
   part with the header. */
constexpr uint32_t kXsaveMxcsrDefault = 0x1F80;  // MXCSR's reset value
constexpr uint16_t kX87ControlDefault = 0x037F;  // FNINIT's control word
constexpr uint64_t kXsaveMxcsrOffset = 24;       // in the legacy (FXSAVE) area
constexpr uint64_t kXsaveLegacyAndHeaderBytes = 512 + 64;
/* The XSAVE image every new thread starts from (runtime_x64.cc): made once,
   read-only after, shared by all threads. */
const uint8_t* InitialXstate();
/* A new thread's extended state: the initial image, MXCSR's and the x87
   control word's reset values. */
void InitThreadXstate(struct SccTcb* t);
/* The colour of the ThreadIds a thread whose bad mask is bad_mask receives,
   and the ThreadId of the thread whose TCB is t for it (runtime_x64.cc). */
uint64_t GoodColourOf(uint64_t bad_mask);
uint64_t ThreadIdOf(const SccTcb* t, uint64_t bad_mask);
/* Sets t's bad mask and, with it, t's id word (SccTcb::tid) to the
   ThreadId at the mask's good colour, so that `current` (a load of tid)
   passes t's own barrier. Every write of a thread's bad mask goes through
   here but SpawnPublish's, which copies the mask alloc_tcb set (and the
   child, its checkpoint word 0, is checkpointed here before it runs).
   TID_NEG=unwritten (a test build) sets the mask only: the id word stays
   0, while main's rdi and alloc_tcb's result are still the ThreadId, so
   `current` alone is wrong. */
inline void ThreadMaskSet(SccTcb* t, uint64_t mask) {
  t->bad_mask = mask;
#if !(defined(KRAKEN_TID_NEG) && KRAKEN_TID_NEG == 1)
  t->tid = ThreadIdOf(t, mask);
#endif
}

struct SccStartBlock;  // start.h

/* A slot of the slot window (windows_x64.h), set up: popped from this
   CPU's slot cache (runtime_x64.cc), whose slots' pages were taken from the
   page allocator as unit requests, zeroed, mapped (every CPU sees them) and
   put below the high-water mark (gSlotWindowBounds) at the refill; then the
   object header `header` at tcb - 8, the kernel's record (saved
   kSavedNone, no links) and self, and last its state kThreadAllocated, so
   unpark takes the TCB only once it is set up. An empty cache refills under
   the slot lock, or takes one slot from another CPU's cache. Returns the
   TCB. A unit request (`unit`) returns nullptr, with nothing changed, when
   no cache holds a slot and a refill's pages would enter the reserve or the
   window is full; a kernel request then takes one slot whose pages may come
   from the reserve (never cached), and PANICs when none is left. Any CPU;
   not from an interrupt handler. */
SccTcb* AllocSlot(uint64_t header, bool unit);
/* AllocSlot's publication of t (smp_ord_x64.asm): the header at t - 8,
   self, saved and rq, then last the state, in that order, all plain stores
   (smp_ord_x64.h checks the offsets). SlotChunkPublish (smp_ord_x64.asm),
   the refill's: the high-water mark := mark, one plain store, after the
   slots below it are mapped; the only writer of the mark. */
extern "C" KRAKEN_SCC_ABI void SlotPublish(SccTcb* t, uint64_t header);
extern "C" KRAKEN_SCC_ABI void SlotChunkPublish(uint64_t mark);
/* The slot caches' counts, summed over the CPUs (cached_at_refusal: the most
   slots the caches held when a refusal read them), the slots they hold now
   and the slots handed out to them (runtime_x64.cc; test reports). */
void SlotCacheCounts(uint64_t* refills, uint64_t* steals, uint64_t* refusals, uint64_t* cached_at_refusal,
                     uint64_t* cached_now, uint64_t* handed_out);
/* The first slot's TCB address this CPU's cache holds unpublished, or 0. */
uint64_t SlotCachePeek();
/* Whether a, a ThreadId with its colour stripped, is the TCB of a slot
   AllocSlot has handed out: kTcbPrefix bytes into a slot below the mark,
   with a nonzero state (published; ord_x64.asm; the mark is loaded with one
   MOV, then the state). */
extern "C" KRAKEN_SCC_ABI bool IsSlotTcb(uint64_t a);
/* Pages a slot has mapped: the prefix, the TCB and the kernel's stack
   state, rounded up. */
uint64_t SlotPages();

/* A new thread on this CPU that starts at entry (a unit's scc_rt_main) with
   %rdi = its TCB and %rsi = start, the start block (start.h, Entry): a
   kernel slot (AllocSlot) whose header is that of the TCB object scc's
   spawn makes for a thread with no argument words. */
SccTcb* AllocThread(const void* entry, const SccStartBlock* start);
/* Whether a lies in the kernel's own image, as loaded (stub_x64.cc). */
bool InKernelImage(uint64_t a);
#if KRAKEN_THREAD_SELFTEST == 1
/* THREAD_SELFTEST=1 (build.sh): after main's slot (main is its TCB), hands
   out 10 000 kernel slots and one unit slot and checks their layout, prints
   a line per check, and returns (runtime_x64.cc). */
void ThreadSlotSelfTest(SccTcb* main);
#endif
void EnterThread(SccTcb* tcb);

/* scc_rt_unpark(t) (slot 4, runtime_x64.cc): sets t's park permit with a
   release store; the kernel may call it from an interrupt handler. */
extern "C" KRAKEN_SCC_ABI void SccRtUnpark(SccTcb* t);  // smp_ord_x64.asm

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
/* SccKabiLeaf24 (runtime_x64.cc): the body planned for `counter` (slot 24,
   counter's planned ABI), a leaf like slot 4's entry:
   rdtsc into rax as one 64-bit value; writes no memory, no %fs, switches no
   stack, uses only rax and rdx (both caller-saved under System V), so it is
   handler-safe with no guard. RUNTIME ONLY until the 26-slot migration
   lands with the cw3 regeneration: it is in no unit's table
   (kSccKabiSlotCount stays 24), so no unit can reach it; kernel threads and
   the timer self-test (TIMER_SELFTEST, build.sh) call it directly. */
extern "C" KRAKEN_SCC_ABI uint64_t SccKabiLeaf24();
#define KRAKEN_KABI_GUARD(n)                                            \
  "  movq %gs:16, %r11\n  cmpq %r11, %rsp\n  jae 1f\n"                  \
  "  subq gIsrStackBytes(%rip), %r11\n  cmpq %r11, %rsp\n  jb 1f\n"     \
  "  movl $" #n ", %edi\n  movq (%rsp), %rsi\n  jmp SccKabiFromHandler\n" \
  "1:\n"
/* The rule for every routine that can block (thread_x64.h): it blocks only
   at its entry, before it changes anything, since a thread that blocks
   keeps no kernel frame (one kernel stack per CPU) and resumes at its
   routine's return; what is left to do then (park: take the permit) is
   the scheduler's. */
/* A slot's full entry (runtime_x64.cc, SccKabiEntry), as assembler text:
   the symbol `name`, slot n's guard, the unit's callee-saved registers and
   rsp into the TCB, the kernel stack, `callq target`, and back. If this
   CPU's reschedule flag is set when the routine returns (Cpu::resched, at
   gs:104: a blocked thread was unparked, thread_x64.h), the results (rax,
   rdx, rcx) go into the TCB's register block and ThreadYieldAtReturn may
   run another thread first; this thread then resumes with them there. */
extern "C" void ThreadYieldAtReturn();
/* DRIVE_POLICY (thread_x64.cc, "The drive"): a full routine's entry ends a
   live drive, on the kernel stack before the call: drive_active (KRAKEN_GS_DRIVE_ACTIVE)
   0, then DR7 0, with interrupts masked between (an interrupt between the
   two would find no drive and leave DR7 armed in its handler), the
   reschedule flag (gs:104) set so that the routine's return yields, at a
   safe point, and the count (drive_routine_end). Only r11 and the kernel stack. The
   re-drive entry stays queued and finds no drive when it fires.
   THREAD_NEG=drive_no_end (KRAKEN_THREAD_NEG=6), a negative control, sets
   only the reschedule flag: the drive stays live into the routine and its
   return's yield, so that switch out must end it instead
   (DriveEndAtSwitchOut, counted as a switch end). */
/* drive_active's %gs offset, and drive_routine_end's 16 past it (static_assert in
   thread_x64.cc): the drive's fields come last in Cpu (x64.h), after the SMP ones. */
#define KRAKEN_DRIVE_ACTIVE_OFF 1024
#define KRAKEN_GS_DRIVE_ACTIVE "%gs:1024"
#define KRAKEN_GS_DRIVE_ROUTINE_END "%gs:1040"
#if KRAKEN_DRIVE_POLICY && KRAKEN_THREAD_NEG == 6
#define KRAKEN_DRIVE_END_AT_ENTRY                                             \
  "  cmpq $0, " KRAKEN_GS_DRIVE_ACTIVE "\n  je 4f\n  movq $1, %gs:104\n4:\n"
#elif KRAKEN_SCHED_DRIVE
/* SCHED_DRIVE: the reschedule flag at EVERY full routine entry, so
   that every return goes through ThreadYieldAtReturn, which arms the next
   stops when it returns into unit code (DriveYieldStays3). */
#define KRAKEN_DRIVE_END_AT_ENTRY                                             \
  "  movq $1, %gs:104\n  cmpq $0, " KRAKEN_GS_DRIVE_ACTIVE "\n  je 4f\n  pushfq\n  cli\n"         \
  "  movq $0, " KRAKEN_GS_DRIVE_ACTIVE "\n  xorl %r11d, %r11d\n  movq %r11, %dr7\n"              \
  "  incq " KRAKEN_GS_DRIVE_ROUTINE_END "\n  popfq\n4:\n"
#elif KRAKEN_DRIVE_POLICY
#define KRAKEN_DRIVE_END_AT_ENTRY                                             \
  "  cmpq $0, " KRAKEN_GS_DRIVE_ACTIVE "\n  je 4f\n  pushfq\n  cli\n  movq $0, " KRAKEN_GS_DRIVE_ACTIVE "\n"          \
  "  xorl %r11d, %r11d\n  movq %r11, %dr7\n  movq $1, %gs:104\n"              \
  "  incq " KRAKEN_GS_DRIVE_ROUTINE_END "\n  popfq\n4:\n"
#else
#define KRAKEN_DRIVE_END_AT_ENTRY ""
#endif
#define KRAKEN_KABI_ENTRY_CALL(name, n, target)                               \
  ".globl " name "\n" name ":\n"                                              \
  KRAKEN_KABI_GUARD(n)                                                        \
  "  movq %rbx, %fs:184\n  movq %rbp, %fs:208\n  movq %r12, %fs:256\n"        \
  "  movq %r13, %fs:264\n  movq %r14, %fs:272\n  movq %r15, %fs:280\n"        \
  "  movq %rsp, %fs:216\n  movq %gs:0, %rsp\n"                                \
  KRAKEN_DRIVE_END_AT_ENTRY KRAKEN_KABI_COLOUR(n)                              \
  "  callq " target "\n"                                                      \
  "  cmpq $0, %gs:104\n  jne 2f\n"                                           \
  "3:\n  movq %fs:216, %rsp\n"                                               \
  "  movq %fs:184, %rbx\n  movq %fs:208, %rbp\n  movq %fs:256, %r12\n"        \
  "  movq %fs:264, %r13\n  movq %fs:272, %r14\n  movq %fs:280, %r15\n"        \
  "  ret\n"                                                                   \
  "2:\n  movq %rax, %fs:160\n  movq %rdx, %fs:168\n  movq %rcx, %fs:176\n"     \
  "  callq ThreadYieldAtReturn\n"                                             \
  "  movq %fs:160, %rax\n  movq %fs:168, %rdx\n  movq %fs:176, %rcx\n"        \
  "  jmp 3b\n"
/* The guard's fault: slot n was called from handler context, at the
   unit's return address ret. Never returns. */
extern "C" [[noreturn]] KRAKEN_SCC_ABI void SccKabiFromHandler(uint64_t slot, uint64_t ret);

#include "dom_alloc_x64.h"  // DOMAINS K4: the allocation hooks (none without DOMAINS)
#include "windows_x64.h"    // kColourMask, kInitialBadMask, KRAKEN_IRM

/* COLOURS=1 (build.sh, KRAKEN_COLOURS): reference colours (start.h,
   "Placement"; windows_x64.h, kColourMask) from birth, stripped at entry.
   Every macro here is empty, or the identity, without COLOURS, so that an
   image built without it is the same as before.
   - Colour at birth: a routine that hands a thread a new heap
     reference ORs in that thread's good colour (GoodColourOf of its bad
     mask, %fs:48). scc_rt_alloc's result is the only such reference (the
     domain allocator only charges). A ThreadId is traced like one: it
     carries the receiving thread's good colour (runtime_x64.cc, ThreadIdOf).
     COLOUR_NEG=alloc0 (a test build) leaves it uncoloured.
   - Strip at entry: a full slot entry, on the kernel stack, strips the
     colour of each argument register its slot lists as a heap reference
     (KRAKEN_KABI_REFS_<n>, a mask of rdi, rsi, rdx, rcx, r8, r9 as bits 0
     to 5), when the word is a lower-half one (an upper-half word is not a
     coloured reference and stays as it is). Arguments that the routine
     stores as roots (spawn's words, rebind's environment) or hands back
     (mine's p) are not listed: they keep their colour.
   - Device addresses never carry a colour: a full entry ends the
     unit with slot n's fault, "coloured device address", when an argument
     register its slot lists in KRAKEN_KABI_DC_<n> is a lower-half word with
     a colour. Only r11 and the argument register itself are touched. The
     leaf entries of slots 16, 20, 22 and 23 never take a coloured word:
     the lend pool lies below 2^44, so a coloured q, bus or token fails
     their pool test, and a coloured dev fails their compare with the word
     the buffer was made for, and both go on to the full entry. Slot 16's
     second argument is the buffer's reference (its base, which the identity
     mapping makes its bus word too): its full entry strips the colour, and
     a colourless word passes unchanged. */
#define KRAKEN_KABI_REFS_0 0
#define KRAKEN_KABI_REFS_1 0
#define KRAKEN_KABI_REFS_2 1   /* print(p, n): p */
#define KRAKEN_KABI_REFS_3 0
#define KRAKEN_KABI_REFS_4 1   /* unpark(t): its own entry strips t */
#define KRAKEN_KABI_REFS_5 0
#define KRAKEN_KABI_REFS_6 0
#define KRAKEN_KABI_REFS_7 0
#define KRAKEN_KABI_REFS_8 0
#define KRAKEN_KABI_REFS_9 0
#define KRAKEN_KABI_REFS_10 0
#define KRAKEN_KABI_REFS_11 0
#define KRAKEN_KABI_REFS_12 1  /* thread_init(tcb): the ThreadId */
#define KRAKEN_KABI_REFS_13 1  /* spawn(tcb, ...): the ThreadId; arg and the words are stored */
#define KRAKEN_KABI_REFS_14 0
#define KRAKEN_KABI_REFS_15 0
#define KRAKEN_KABI_REFS_16 2  /* devmem_unmap(dev, ref): the buffer's reference, stripped */
#define KRAKEN_KABI_REFS_17 0  /* rebind: the environment is stored as a root */
#define KRAKEN_KABI_REFS_18 0
#define KRAKEN_KABI_REFS_19 0
#define KRAKEN_KABI_REFS_20 0
#define KRAKEN_KABI_REFS_21 0
#define KRAKEN_KABI_REFS_22 0
#define KRAKEN_KABI_REFS_23 0
#define KRAKEN_KABI_REFS_24 0
#define KRAKEN_KABI_REFS_25 0
/* 26-36: bit k: argument k is a handle (coloured; stripped here); a name
   never is. Without DOMAINS these slots fault and their rows strip nothing.
   The handles of 39 (dom_pass_n), 43 (kdecl) and 52 (alarm_register) are
   not listed: they arrive coloured and decode through DomRecordOfHandle,
   which strips the colour itself (domain_x64.cc). */
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
#define KRAKEN_KABI_H1 1
#define KRAKEN_KABI_H3 3
#else
#define KRAKEN_KABI_H1 0
#define KRAKEN_KABI_H3 0
#endif
#define KRAKEN_KABI_REFS_26 KRAKEN_KABI_H1
#define KRAKEN_KABI_REFS_27 0
#define KRAKEN_KABI_REFS_28 KRAKEN_KABI_H1
#define KRAKEN_KABI_REFS_29 KRAKEN_KABI_H1
#define KRAKEN_KABI_REFS_30 KRAKEN_KABI_H3
#define KRAKEN_KABI_REFS_31 KRAKEN_KABI_H1
#define KRAKEN_KABI_REFS_32 0
#define KRAKEN_KABI_REFS_33 0  /* mine(p): p is handed back as it came */
#define KRAKEN_KABI_REFS_34 KRAKEN_KABI_H1  /* dom spawn: h stripped; the words are stored as they came */
#define KRAKEN_KABI_REFS_35 KRAKEN_KABI_H1
#define KRAKEN_KABI_REFS_36 KRAKEN_KABI_H1  /* build_exit: h stripped; p keeps its colour */
#define KRAKEN_KABI_REFS_37 0
#define KRAKEN_KABI_REFS_38 0
#define KRAKEN_KABI_REFS_39 0  /* 39-48 (DOMAINS_OPASS): no heap reference or ThreadId argument; 39, 43: a handle, see 26-36 */
#define KRAKEN_KABI_REFS_40 0
#define KRAKEN_KABI_REFS_41 0
#define KRAKEN_KABI_REFS_42 0
#define KRAKEN_KABI_REFS_43 0
#define KRAKEN_KABI_REFS_44 0
#define KRAKEN_KABI_REFS_45 0
#define KRAKEN_KABI_REFS_46 0
#define KRAKEN_KABI_REFS_47 0
#define KRAKEN_KABI_REFS_48 0
#define KRAKEN_KABI_REFS_49 0  /* 49, 50: no routine */
#define KRAKEN_KABI_REFS_50 0
#define KRAKEN_KABI_REFS_51 0
#define KRAKEN_KABI_REFS_52 0  /* alarm_register(h_T): a handle, decoded stripped (see 26-36) */
#define KRAKEN_KABI_REFS_53 1  /* spawn_flags(tcb, flags, core): the ThreadId */
#define KRAKEN_KABI_REFS_54 0
#define KRAKEN_KABI_DC_0 0
#define KRAKEN_KABI_DC_1 0
#define KRAKEN_KABI_DC_2 0
#define KRAKEN_KABI_DC_3 0
#define KRAKEN_KABI_DC_4 0
#define KRAKEN_KABI_DC_5 0
#define KRAKEN_KABI_DC_6 0
#define KRAKEN_KABI_DC_7 0
#define KRAKEN_KABI_DC_8 0
#define KRAKEN_KABI_DC_9 0
#define KRAKEN_KABI_DC_10 0
#define KRAKEN_KABI_DC_11 0
#define KRAKEN_KABI_DC_12 0
#define KRAKEN_KABI_DC_13 0
#define KRAKEN_KABI_DC_14 1    /* devmem_create(dev, bytes, align) */
#define KRAKEN_KABI_DC_15 3    /* devmem_map(dev, base) */
#define KRAKEN_KABI_DC_16 1    /* devmem_unmap(dev, ref): ref is in REFS_16 */
#define KRAKEN_KABI_DC_17 0
#define KRAKEN_KABI_DC_18 1    /* ln_try(dev, k) */
#define KRAKEN_KABI_DC_19 1    /* ln_new(dev, k) */
#define KRAKEN_KABI_DC_20 3    /* lend(dev, q) */
#define KRAKEN_KABI_DC_21 1    /* lend_try(dev, k) */
#define KRAKEN_KABI_DC_22 1    /* take_back(token, k) */
#define KRAKEN_KABI_DC_23 3    /* devmap_o(dev, q) */
#define KRAKEN_KABI_DC_24 0
#define KRAKEN_KABI_DC_25 0
#define KRAKEN_KABI_DC_26 0
#define KRAKEN_KABI_DC_27 0
#define KRAKEN_KABI_DC_28 0
#define KRAKEN_KABI_DC_29 0
#define KRAKEN_KABI_DC_30 0
#define KRAKEN_KABI_DC_31 0
#define KRAKEN_KABI_DC_32 0
#define KRAKEN_KABI_DC_33 0
#define KRAKEN_KABI_DC_34 0
#define KRAKEN_KABI_DC_35 0
#define KRAKEN_KABI_DC_36 0
#define KRAKEN_KABI_DC_37 0
#define KRAKEN_KABI_DC_38 0
#define KRAKEN_KABI_DC_39 0
#define KRAKEN_KABI_DC_40 0
#define KRAKEN_KABI_DC_41 0
#define KRAKEN_KABI_DC_42 0
#define KRAKEN_KABI_DC_43 1    /* dom_kdecl(dev, h, cap) */
#define KRAKEN_KABI_DC_44 0
#define KRAKEN_KABI_DC_45 0
#define KRAKEN_KABI_DC_46 0
#define KRAKEN_KABI_DC_47 1    /* ln_new_v(dev, k), as ln_new */
#define KRAKEN_KABI_DC_48 1    /* take_back_v(token, k), as take_back */
#define KRAKEN_KABI_DC_49 0
#define KRAKEN_KABI_DC_50 0
#define KRAKEN_KABI_DC_51 0
#define KRAKEN_KABI_DC_52 0
#define KRAKEN_KABI_DC_53 0
#define KRAKEN_KABI_DC_54 0
/* KABI_COLOUR_NEG=n (a test build, with KABI_COLOUR_SELFTEST): slot n's
   entry keeps its argument's colour, so the self-test must fail there. */
#if defined(KRAKEN_KABI_COLOUR_NEG) && KRAKEN_KABI_COLOUR_NEG == 2
#undef KRAKEN_KABI_REFS_2
#define KRAKEN_KABI_REFS_2 0
#elif defined(KRAKEN_KABI_COLOUR_NEG) && KRAKEN_KABI_COLOUR_NEG == 12
#undef KRAKEN_KABI_REFS_12
#define KRAKEN_KABI_REFS_12 0
#elif defined(KRAKEN_KABI_COLOUR_NEG) && KRAKEN_KABI_COLOUR_NEG == 13
#undef KRAKEN_KABI_REFS_13
#define KRAKEN_KABI_REFS_13 0
#elif defined(KRAKEN_KABI_COLOUR_NEG) && KRAKEN_KABI_COLOUR_NEG == 16
#undef KRAKEN_KABI_REFS_16
#define KRAKEN_KABI_REFS_16 0
#endif
#define KRAKEN_KABI_REFS_LIST                                                  \
  KRAKEN_KABI_REFS_0, KRAKEN_KABI_REFS_1, KRAKEN_KABI_REFS_2, KRAKEN_KABI_REFS_3, \
  KRAKEN_KABI_REFS_4, KRAKEN_KABI_REFS_5, KRAKEN_KABI_REFS_6, KRAKEN_KABI_REFS_7, \
  KRAKEN_KABI_REFS_8, KRAKEN_KABI_REFS_9, KRAKEN_KABI_REFS_10, KRAKEN_KABI_REFS_11, \
  KRAKEN_KABI_REFS_12, KRAKEN_KABI_REFS_13, KRAKEN_KABI_REFS_14, KRAKEN_KABI_REFS_15, \
  KRAKEN_KABI_REFS_16, KRAKEN_KABI_REFS_17, KRAKEN_KABI_REFS_18, KRAKEN_KABI_REFS_19, \
  KRAKEN_KABI_REFS_20, KRAKEN_KABI_REFS_21, KRAKEN_KABI_REFS_22, KRAKEN_KABI_REFS_23
#define KRAKEN_KABI_REFS_LIST_DOM                                              \
  KRAKEN_KABI_REFS_24, KRAKEN_KABI_REFS_25, KRAKEN_KABI_REFS_26, KRAKEN_KABI_REFS_27, \
  KRAKEN_KABI_REFS_28, KRAKEN_KABI_REFS_29, KRAKEN_KABI_REFS_30, KRAKEN_KABI_REFS_31, \
  KRAKEN_KABI_REFS_32, KRAKEN_KABI_REFS_33, KRAKEN_KABI_REFS_34, KRAKEN_KABI_REFS_35, \
  KRAKEN_KABI_REFS_36, KRAKEN_KABI_REFS_37, KRAKEN_KABI_REFS_38
#define KRAKEN_KABI_REFS_LIST_REST                                             \
  KRAKEN_KABI_REFS_39, KRAKEN_KABI_REFS_40, KRAKEN_KABI_REFS_41, KRAKEN_KABI_REFS_42, \
  KRAKEN_KABI_REFS_43, KRAKEN_KABI_REFS_44, KRAKEN_KABI_REFS_45, KRAKEN_KABI_REFS_46, \
  KRAKEN_KABI_REFS_47, KRAKEN_KABI_REFS_48, KRAKEN_KABI_REFS_49, KRAKEN_KABI_REFS_50, \
  KRAKEN_KABI_REFS_51, KRAKEN_KABI_REFS_52, KRAKEN_KABI_REFS_53, KRAKEN_KABI_REFS_54
#if defined(KRAKEN_COLOURS) && KRAKEN_COLOURS
/* The tables the entries are built from, one entry per slot of the routine
   table (kSccKabiSlotCount in every image: a slot this image does not
   provide has an entry that faults, and its row strips nothing). */
constexpr uint8_t kKabiRefArgs[] = {
    KRAKEN_KABI_REFS_LIST, KRAKEN_KABI_REFS_LIST_DOM, KRAKEN_KABI_REFS_LIST_REST,
};
/* The device-address table, built the same way. Every slot of the routine
   table needs both KRAKEN_KABI_REFS_<n> and KRAKEN_KABI_DC_<n>: a missing
   one is an undeclared name in its list, so the build fails (a new slot
   adds its two macros and its list entries).
   A register is never both a heap reference and a device address. */
#define KRAKEN_KABI_DC_LIST                                                    \
  KRAKEN_KABI_DC_0, KRAKEN_KABI_DC_1, KRAKEN_KABI_DC_2, KRAKEN_KABI_DC_3,       \
  KRAKEN_KABI_DC_4, KRAKEN_KABI_DC_5, KRAKEN_KABI_DC_6, KRAKEN_KABI_DC_7,       \
  KRAKEN_KABI_DC_8, KRAKEN_KABI_DC_9, KRAKEN_KABI_DC_10, KRAKEN_KABI_DC_11,     \
  KRAKEN_KABI_DC_12, KRAKEN_KABI_DC_13, KRAKEN_KABI_DC_14, KRAKEN_KABI_DC_15,   \
  KRAKEN_KABI_DC_16, KRAKEN_KABI_DC_17, KRAKEN_KABI_DC_18, KRAKEN_KABI_DC_19,   \
  KRAKEN_KABI_DC_20, KRAKEN_KABI_DC_21, KRAKEN_KABI_DC_22, KRAKEN_KABI_DC_23
#define KRAKEN_KABI_DC_LIST_DOM                                                \
  KRAKEN_KABI_DC_24, KRAKEN_KABI_DC_25, KRAKEN_KABI_DC_26, KRAKEN_KABI_DC_27,   \
  KRAKEN_KABI_DC_28, KRAKEN_KABI_DC_29, KRAKEN_KABI_DC_30, KRAKEN_KABI_DC_31,   \
  KRAKEN_KABI_DC_32, KRAKEN_KABI_DC_33, KRAKEN_KABI_DC_34, KRAKEN_KABI_DC_35,   \
  KRAKEN_KABI_DC_36, KRAKEN_KABI_DC_37, KRAKEN_KABI_DC_38
#define KRAKEN_KABI_DC_LIST_REST                                               \
  KRAKEN_KABI_DC_39, KRAKEN_KABI_DC_40, KRAKEN_KABI_DC_41, KRAKEN_KABI_DC_42,   \
  KRAKEN_KABI_DC_43, KRAKEN_KABI_DC_44, KRAKEN_KABI_DC_45, KRAKEN_KABI_DC_46,   \
  KRAKEN_KABI_DC_47, KRAKEN_KABI_DC_48, KRAKEN_KABI_DC_49, KRAKEN_KABI_DC_50,   \
  KRAKEN_KABI_DC_51, KRAKEN_KABI_DC_52, KRAKEN_KABI_DC_53, KRAKEN_KABI_DC_54
constexpr uint8_t kKabiDcArgs[] = {
    KRAKEN_KABI_DC_LIST, KRAKEN_KABI_DC_LIST_DOM, KRAKEN_KABI_DC_LIST_REST,
};
constexpr bool KabiTablesDisjoint() {
  for (uint64_t i = 0; i < kSccKabiSlotCount; ++i) {
    if ((kKabiRefArgs[i] & kKabiDcArgs[i]) != 0 || kKabiRefArgs[i] > 63 || kKabiDcArgs[i] > 63) return false;
  }
  return true;
}
static_assert(sizeof(kKabiRefArgs) == kSccKabiSlotCount && sizeof(kKabiDcArgs) == kSccKabiSlotCount && KabiTablesDisjoint(),
              "one entry per slot in each table; a register is a heap reference or a device address, not both");
#define KRAKEN_COLOUR_STR_(x) #x
#define KRAKEN_COLOUR_STR(x) KRAKEN_COLOUR_STR_(x)
#define KRAKEN_KABI_STRIP_ONE(m, bit, r)                                       \
  ".if ((" KRAKEN_COLOUR_STR(m) ") >> " #bit ") & 1\n"                          \
  "  movq %" r ", %r11\n  shrq $47, %r11\n  jnz 5f\n"                          \
  "  movabsq $0xFFFF8FFFFFFFFFFF, %r11\n  andq %r11, %" r "\n5:\n.endif\n"
#define KRAKEN_KABI_DC_ONE(m, bit, r, n)                                       \
  ".if ((" KRAKEN_COLOUR_STR(m) ") >> " #bit ") & 1\n"                          \
  "  movq %" r ", %r11\n  shrq $44, %r11\n  jz 6f\n  cmpq $7, %r11\n  ja 6f\n"  \
  "  movl $" #n ", %edi\n  callq SccKabiColouredDevice\n6:\n.endif\n"
#define KRAKEN_KABI_COLOUR_V(refs, dc, n)                                      \
  KRAKEN_KABI_DC_ONE(dc, 0, "rdi", n) KRAKEN_KABI_DC_ONE(dc, 1, "rsi", n)       \
  KRAKEN_KABI_DC_ONE(dc, 2, "rdx", n) KRAKEN_KABI_DC_ONE(dc, 3, "rcx", n)       \
  KRAKEN_KABI_DC_ONE(dc, 4, "r8", n) KRAKEN_KABI_DC_ONE(dc, 5, "r9", n)         \
  KRAKEN_KABI_STRIP_ONE(refs, 0, "rdi") KRAKEN_KABI_STRIP_ONE(refs, 1, "rsi")   \
  KRAKEN_KABI_STRIP_ONE(refs, 2, "rdx") KRAKEN_KABI_STRIP_ONE(refs, 3, "rcx")   \
  KRAKEN_KABI_STRIP_ONE(refs, 4, "r8") KRAKEN_KABI_STRIP_ONE(refs, 5, "r9")
#define KRAKEN_KABI_COLOUR(n) KRAKEN_KABI_COLOUR_V(KRAKEN_KABI_REFS_##n, KRAKEN_KABI_DC_##n, n)
/* The fault a full entry takes for a coloured device address (colours_x64.cc):
   slot's fault frame at the unit's return address. Never returns. */
extern "C" [[noreturn]] KRAKEN_SCC_ABI void SccKabiColouredDevice(uint64_t slot);
/* Colour at birth: a with the good colour of the running thread (%fs:48, its bad mask). */
inline uint64_t ColourAtBirth(uint64_t a) {
  uint64_t m;
  __asm__ volatile("movq %%fs:48, %0" : "=r"(m));
  return a | GoodColourOf(m);
}
#if defined(KRAKEN_COLOUR_NEG) && KRAKEN_COLOUR_NEG == 1
#define KRAKEN_COLOUR_BIRTH(a) (a)  /* COLOUR_NEG=alloc0 */
#else
#define KRAKEN_COLOUR_BIRTH(a) (ColourAtBirth(a) | KRAKEN_COLOUR_BIRTH_BAD)  /* _BAD: COLOUR_NEG=alloc_bad, below */
#endif
/* A thread the kernel makes on its own (KernelSpawn) starts with the
   initial bad mask, set explicitly rather than read from its zeroed slot. */
void ColourInitMask(SccTcb* t);  // colours_x64.cc: t's bad mask := kInitialBadMask (before t is published)
#define KRAKEN_COLOUR_INIT_MASK(t) ColourInitMask(t);
#if defined(KRAKEN_GC_VERIFY) && KRAKEN_GC_VERIFY
/* Rule BD5 (c) at dispatch (colours_x64.cc): the incoming thread's good
   colour is its CPU's phase (the current one; the previous one is allowed
   only while a handshake is open: PHASE_COLOURS, whose c4 rule takes its
   place, colours_x64.cc). PANICs otherwise. */
void PhaseCheckDispatch(SccTcb* t);
void PhaseThreadsCount(uint64_t* checked, uint64_t* bad, uint64_t* dispatches);
#define KRAKEN_COLOUR_BD5(t) PhaseCheckDispatch(t);
/* The idle invariant (colours_x64.cc): between sti and hlt at idle no %fs
   reader runs, and %fs is still the TCB that last ran here; nothing may
   move it while the CPU waits. The fs base is read before the wait and
   checked after it; a change PANICs. */
uint64_t IdleFsBefore();
void IdleFsAfter(uint64_t before);
void IdleFsReport();
#define KRAKEN_COLOUR_IDLE_BEFORE() uint64_t idle_fs = IdleFsBefore();
#define KRAKEN_COLOUR_IDLE_AFTER() IdleFsAfter(idle_fs);
#define KRAKEN_COLOUR_IDLE_REPORT() IdleFsReport();
/* The colour1 check (gcmark_x64.cc): raw, a reference word the walk found
   (a root or a trace word), must carry exactly one colour bit if it is a
   heap base or a ThreadId, and none otherwise. */
void SccGcColour1(uint64_t raw);
#define KRAKEN_GC_COLOUR1(raw) SccGcColour1(raw);
void SccGcColour1Summary();
#define KRAKEN_GC_COLOUR1_SUMMARY() SccGcColour1Summary();
#endif
#else
#define KRAKEN_KABI_COLOUR(n) ""
#define KRAKEN_COLOUR_BIRTH(a) (a)
#define KRAKEN_COLOUR_INIT_MASK(t)
#endif
#if (defined(KRAKEN_COLOURS) && KRAKEN_COLOURS) || (defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS)
#include "heal_ord_x64.h"  // HealLoad64, HealStore64: the phase word's accesses
/* The phase word (colours_x64.cc under COLOURS=1, else heal_x64.cc): bits
   44-46 the current good colour, bits 40-42 the previous one (0 until the
   first flip), bits 0-39 the cycle count, bit 63 (kPhaseOpen) set while a
   heal cycle's descriptor is published (heal_x64.h, HealCycleBegin). A
   current colour of 0 is NO_CYCLE; under COLOURS=1 the word starts at the
   first good colour (1 << 44, every thread's from birth) and only the drill
   flips it, through PhasePublish. Release-published, acquire-read. One
   publisher at a time: the thread that runs HealCycleBegin, PhasePublish
   and HealCycleEnd, never two at once. */
extern uint64_t gGcPhase;
constexpr uint64_t kPhasePrevShift = 40;
constexpr uint64_t kPhasePrevMask = uint64_t{7} << kPhasePrevShift;
constexpr uint64_t kPhaseCycleMask = (uint64_t{1} << kPhasePrevShift) - 1;
constexpr uint64_t kPhaseOpen = uint64_t{1} << 63;
// The four fields are disjoint (heal_x64.cc asserts it): the cycle count below bit 40, the
// colours above it, the open bit none of the three.
constexpr uint64_t kPhaseBoot = uint64_t{1} << kColourShift;  // the first good colour, cycle 0
inline uint64_t PhaseGood() { return HealLoad64(&gGcPhase) & kColourMask; }
inline uint64_t PhasePrevGood() {
  return (HealLoad64(&gGcPhase) & kPhasePrevMask) << (kColourShift - kPhasePrevShift);
}
inline uint64_t PhaseCycle() { return HealLoad64(&gGcPhase) & kPhaseCycleMask; }
inline bool PhaseOpen() { return (HealLoad64(&gGcPhase) & kPhaseOpen) != 0; }
/* The next cycle with good colour good (one bit of kColourMask): the
   current colour becomes the previous one; the open bit is kept (a flip
   inside an open heal cycle leaves it open). One publisher at a time. */
inline void PhasePublish(uint64_t good) {
  uint64_t p = HealLoad64(&gGcPhase);
  uint64_t next = (good & kColourMask) | ((p & kColourMask) >> (kColourShift - kPhasePrevShift)) |
                  (((p & kPhaseCycleMask) + 1) & kPhaseCycleMask) | (p & kPhaseOpen);
  HealStore64(&gGcPhase, next);
}
#endif
#ifndef KRAKEN_COLOUR_BD5
#define KRAKEN_COLOUR_BD5(t)
#define KRAKEN_COLOUR_IDLE_BEFORE()
#define KRAKEN_COLOUR_IDLE_AFTER()
#define KRAKEN_COLOUR_IDLE_REPORT()
#endif
#ifndef KRAKEN_GC_COLOUR1
#define KRAKEN_GC_COLOUR1(raw)
#endif
#ifndef KRAKEN_GC_COLOUR1_SUMMARY
#define KRAKEN_GC_COLOUR1_SUMMARY()
#endif
/* IRM_NEG=gcmark_scan (a test build, COLOURS=1 GC_VERIFY=1): the
   conservative scan of gcmark_x64.cc keeps the colour, so the base test's
   strip-before-compare check must PANIC. */
#if defined(KRAKEN_IRM_NEG) && KRAKEN_IRM_NEG == 1
#define KRAKEN_IRM_SCAN(v) (v)
#else
#define KRAKEN_IRM_SCAN(v) KRAKEN_IRM(v)
#endif
/* KABI_COLOUR_SELFTEST=1 or 2 (build.sh; colour_selftest_x64.cc): the main
   thread is the self-test, which calls each slot that lists an argument
   with the argument in colour 0 and in colour 7; each listed routine
   records the word it received (gKabiSeen), which must be the colour-free
   one. 2 then lends a coloured device address, which must end the unit
   with slot 20's fault. */
#if defined(KRAKEN_KABI_COLOUR_SELFTEST) && KRAKEN_KABI_COLOUR_SELFTEST
extern "C" uint64_t gKabiSeen[64];
#define KRAKEN_KABI_SEEN(slot, v) gKabiSeen[slot] = (v);
KRAKEN_SCC_ABI void KabiColourSelfTestMain(uint64_t id, const SccStartBlock* start);
#define KRAKEN_COLOUR_MAIN_ENTRY(e) reinterpret_cast<const void*>(&KabiColourSelfTestMain)
#elif defined(KRAKEN_HEAL_SELFTEST) && KRAKEN_HEAL_SELFTEST
/* HEAL_SELFTEST=1 (build.sh; COLOURS=1, DOMAINS=0; heal_raw_selftest_x64.cc):
   the main thread is the non-DOMAINS heal leaf's self-test. */
KRAKEN_SCC_ABI void HealRawSelfTestMain(uint64_t id, const SccStartBlock* start);
#define KRAKEN_KABI_SEEN(slot, v)
#define KRAKEN_COLOUR_MAIN_ENTRY(e) reinterpret_cast<const void*>(&HealRawSelfTestMain)
#else
#define KRAKEN_KABI_SEEN(slot, v)
#define KRAKEN_COLOUR_MAIN_ENTRY(e) (e)
#endif

/* LoadRawUnit's fill (stub_x64.cc): FillUnitKabi for a domain unit (dom: a version-3 unit with F
   bit 0 set; a version-2 unit is not one); for any other unit in a DOMAINS image, gKabi with every
   slot that a non-DOMAINS image leaves absent (38 excepted) replaced by an entry whose routine ends the
   unit with a fault frame naming the slot (KabiNoDomRoutine, runtime_x64.cc). Without DOMAINS it
   is FillUnitKabi. */
void FillUnitKabiFor(SccUnitKabi* table, bool dom);
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
/* Slot i's routine word in a non-domain unit's table in this DOMAINS image. */
const void* KabiNoDomRoutine(uint64_t i);
/* Slot i's fault entry for a non-domain unit (kabi_nodom_x64.cc, trusted), or nullptr when slot i
   is not one such a unit may not reach. */
const void* KabiNoDomEntry(uint64_t i);
/* LoadRawUnit, right after the table's window page is made read-only: the identity mapping of the
   table's physical page (the loader filled it through that mapping) made read-only and
   execute-disable as well (SetPageReadOnlyNoExecute: the firmware's large page around it split
   first, the rest of the leaf kept). The reach check (gctab_x64.cc) requires it read-only. */
void KabiTableIdentityReadOnly(uint64_t table_virtual_address);
#define KRAKEN_KABI_RO_IDENTITY(va) KabiTableIdentityReadOnly(va);
#else
#define KRAKEN_KABI_RO_IDENTITY(va)
#endif


/* COLOUR_NEG=alloc_bad (a test build, COLOURS=1, scc's loaded-value barrier row c4n1): scc_rt_alloc's
   result also carries colour 2 (bit 45), a bad colour under kInitialBadMask, so a compiled unit's first
   barrier on that word takes its heal stub, and slot 38 faults (no cycle is published). 0 otherwise. */
#if defined(KRAKEN_COLOUR_NEG) && KRAKEN_COLOUR_NEG == 3
#define KRAKEN_COLOUR_BIRTH_BAD (uint64_t{2} << kColourShift)
#else
#define KRAKEN_COLOUR_BIRTH_BAD uint64_t{0}
#endif

/* SPAWN_LAT=slot_spin (build.sh; stub/thread_selftest_x64.cc): the spawn-
   latency row's control. AllocSlot spins kSpawnLatSpinTicks at its entry,
   before the cache pop and with no lock held, and counts each spin per CPU
   (SpawnLatSpins, runtime_x64.cc, at its end). */
#if defined(KRAKEN_SPAWN_LAT) && KRAKEN_SPAWN_LAT == 2
// 2^20 ticks: well above a TCG alloc_tcb (~45k ticks), so the check that
// every a-phase alloc_tcb took at least this tells hook from noise.
constexpr uint64_t kSpawnLatSpinTicks = uint64_t{1} << 20;
uint64_t SpawnLatSpins();  // the spins, summed over the CPUs
void SpawnLatSpin();
#define KRAKEN_SPAWN_LAT_SPIN() SpawnLatSpin()
#else
#define KRAKEN_SPAWN_LAT_SPIN()
#endif

/* LVB_RAW_TEST=1 (build.sh, a test kernel, -lvbrawtest): CheckUnitKabi also accepts a test unit's
   routine table, whose magic is "SCCKABT1" (scc --gc lvb --host raw --lvb-raw-test, held to the gate's
   test-unit rule; a product unit's is "SCCKABV1", at the end of this file). Every other kernel refuses
   such a unit as one with no routine table, so a test unit runs only on a kernel built for tests. */
#if defined(KRAKEN_LVB_RAW_TEST) && KRAKEN_LVB_RAW_TEST
constexpr uint64_t kSccUnitKabiMagicTest = 0x315442414b434353ull;  // "SCCKABT1"
#define KRAKEN_KABI_MAGIC_OK(t) ((t)->magic == kSccUnitKabiMagic || (t)->magic == kSccUnitKabiMagicTest)
#else
#define KRAKEN_KABI_MAGIC_OK(t) ((t)->magic == kSccUnitKabiMagic)
#endif

/* The per-CPU blocks' budget, at the end so that no PANIC line above moves.
   HeapCpuRun: a run for an object above kRunThreshold, the budget charged
   exactly need first (heap_budget_x64.h), then HeapAllocRun; 0 (the heap
   abort) if either refuses, with nothing kept. HeapPreemptGuard: at a
   preemption (thread_x64.cc), a kernel-code thread with rip inside
   SccRtAllocFast has a bump in flight, which the give-back at the switch
   would race: a PANIC. HeapBudgetGiveBack: heap_budget_x64.h (the switch and
   the idle sites call it). */
uint64_t HeapCpuRun(uint64_t need, uint64_t* why = nullptr);  // why: the AbortCause of a refusal
void HeapPreemptGuard(uint64_t kernel_code, uint64_t rip);
/* The interrupt entries' restart counts at the unit's end (runtime_x64.cc), and the TSC they are timed from
   (stub_x64.cc, set when the unit's table is installed). */
void RseqReport();
extern uint64_t gRseqReportT0;
void HeapBudgetGiveBack();
/* At setup (stub_x64.cc, SetupHeap; untrusted): a warning line when HEAP_MB is
   below 4 blocks per CPU. The heap still runs: the budget is the allowances,
   not S's groups. */
void HeapBudgetWarn(uint64_t heap_bytes, uint32_t cpus);

/* A retired block's group or a whole run that nothing refers to, back to
   free and its charge back to its owner's word: HeapReleaseGroup, then (only
   if it freed) HeapBudgetCreditGroup, interrupts masked. The groups freed,
   0 if refused. */
uint64_t HeapReclaimGroup(uint64_t base);

/* SccRtAllocFast under COLOURS=1 (runtime_x64.cc, at the end): the allocation counts, hooks on existing lines. */
#if defined(KRAKEN_COLOUR_ALLOC_FAST) && KRAKEN_COLOUR_ALLOC_FAST
void AllocCountSlow(uint64_t take, bool run);
void AllocCountRetire(uint64_t bytes);
void AllocReport();
#define KRAKEN_ALLOC_COUNT_SLOW(take, run) AllocCountSlow(take, run);
#define KRAKEN_ALLOC_COUNT_RETIRE(bytes) AllocCountRetire(bytes);
#define KRAKEN_ALLOC_REPORT() AllocReport();
#else
#define KRAKEN_ALLOC_COUNT_SLOW(take, run)
#define KRAKEN_ALLOC_COUNT_RETIRE(bytes)
#define KRAKEN_ALLOC_REPORT()
#endif

/* ALLOC_PLACE_COUNT (runtime_x64.cc, at the end; a report build): every object counted where it is
   placed, SccRtAllocFast's hit (alloc_fast_x64.asm) and SccRtAlloc: the objects, the bytes charged for them
   (the block cursor's move; for a run its charge, not the run's extent) and their source units, as
   locked adds to one array; PhaseReport prints them. Objects that scc's --inline-alloc places in the
   unit's own code are not counted. Hooks on existing lines. */
#if defined(KRAKEN_ALLOC_PLACE_COUNT) && KRAKEN_ALLOC_PLACE_COUNT
extern "C" uint64_t gAllocPlace[3];  // objects, bytes placed, source units
void AllocPlaceReport();
#define KRAKEN_ALLOC_PLACE(take, u) Xadd64(&gAllocPlace[0], 1); Xadd64(&gAllocPlace[1], take); Xadd64(&gAllocPlace[2], u);
#define KRAKEN_ALLOC_PLACE_REPORT() AllocPlaceReport();
#else
#define KRAKEN_ALLOC_PLACE(take, u)
#define KRAKEN_ALLOC_PLACE_REPORT()
#endif

/* UNIT_LVB_ONLY (build.sh, derived: GC_RECLAIM=1 or GC_RECLAIM_TEST=1, or HEAL_MARK; at the end, a hook on
   an existing line of runtime_x64.cc, so that no line above moves): the image releases unit memory or its
   marker recolours it, so every heap load of the unit must go through the loaded-value barrier. Such a
   kernel accepts only units with the barrier: the product magic SCCKABV1, and the test magic SCCKABT1 only
   when it is also built for tests (LVB_RAW_TEST=1). CheckUnitKabi refuses a unit without the barrier (magic
   SCCKABI1) with its own line, since nothing else keeps such an image from running one. The kernel
   self-tests that replace the unit's main (HEAL_SELFTEST, KABI_COLOUR_SELFTEST) are the only marker images
   with HEAL_MARK and without it (DOM_SELFTEST=7's HEAL_MARK image has no marker); the self-tests that load
   SCCKABI1 tables (DOM_SELFTEST, DEVMEM_SELFTEST) never meet it. */
#if ((defined(KRAKEN_GC_RECLAIM_TEST) && KRAKEN_GC_RECLAIM_TEST) || (defined(KRAKEN_GC_RECLAIM) && KRAKEN_GC_RECLAIM)) && \
    !(defined(KRAKEN_UNIT_LVB_ONLY) && KRAKEN_UNIT_LVB_ONLY)
#error "KRAKEN_GC_RECLAIM and KRAKEN_GC_RECLAIM_TEST need KRAKEN_UNIT_LVB_ONLY (build.sh derives it)"
#endif
#if (defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK) && (defined(KRAKEN_MARKER) && KRAKEN_MARKER) && \
    !(defined(KRAKEN_UNIT_LVB_ONLY) && KRAKEN_UNIT_LVB_ONLY) && \
    !(defined(KRAKEN_HEAL_SELFTEST) && KRAKEN_HEAL_SELFTEST) && !(defined(KRAKEN_KABI_COLOUR_SELFTEST) && KRAKEN_KABI_COLOUR_SELFTEST)
#error "the marker's HEAL_MARK image needs KRAKEN_UNIT_LVB_ONLY unless a kernel self-test replaces the unit's main"
#endif
#if defined(KRAKEN_UNIT_LVB_ONLY) && KRAKEN_UNIT_LVB_ONLY && \
    ((defined(KRAKEN_HEAL_SELFTEST) && KRAKEN_HEAL_SELFTEST) || (defined(KRAKEN_KABI_COLOUR_SELFTEST) && KRAKEN_KABI_COLOUR_SELFTEST) || \
     (defined(KRAKEN_DOM_SELFTEST) && KRAKEN_DOM_SELFTEST) || (defined(KRAKEN_DEVMEM_SELFTEST) && KRAKEN_DEVMEM_SELFTEST))
#error "KRAKEN_UNIT_LVB_ONLY: not with HEAL_SELFTEST, KABI_COLOUR_SELFTEST, DOM_SELFTEST or DEVMEM_SELFTEST"
#endif

/* The product unit's routine-table magic "SCCKABV1" (scc --gc lvb --host raw, without --lvb-raw-test): a
   collector-on unit with the loaded-value barrier, which scc's gate holds to the product rule (no reference
   to scc_lvb_heal or scc_lvb_check_cas). Gate-checked, not certified, and the kernel compares only the word:
   the magic is the producer's claim. Which magics CheckUnitKabi accepts (KRAKEN_KABI_MAGIC_OK, replacing
   the definitions above; KRAKEN_KABI_MAGICS names them in its refusal lines):
     default kernel: SCCKABI1 or SCCKABV1;  LVB_RAW_TEST: also SCCKABT1;
     UNIT_LVB_ONLY: SCCKABV1, and SCCKABT1 under LVB_RAW_TEST; it refuses SCCKABI1 with its own line. */
constexpr uint64_t kSccUnitKabiMagicProduct = 0x315642414b434353ull;  // "SCCKABV1"
#undef KRAKEN_KABI_MAGIC_OK
#if defined(KRAKEN_UNIT_LVB_ONLY) && KRAKEN_UNIT_LVB_ONLY && defined(KRAKEN_LVB_RAW_TEST) && KRAKEN_LVB_RAW_TEST
#define KRAKEN_KABI_MAGIC_OK(t) ((t)->magic == kSccUnitKabiMagicProduct || (t)->magic == kSccUnitKabiMagicTest)
#define KRAKEN_KABI_MAGICS "SCCKABV1 or SCCKABT1"
#elif defined(KRAKEN_UNIT_LVB_ONLY) && KRAKEN_UNIT_LVB_ONLY
#define KRAKEN_KABI_MAGIC_OK(t) ((t)->magic == kSccUnitKabiMagicProduct)
#define KRAKEN_KABI_MAGICS "SCCKABV1"
#elif defined(KRAKEN_LVB_RAW_TEST) && KRAKEN_LVB_RAW_TEST
#define KRAKEN_KABI_MAGIC_OK(t) \
  ((t)->magic == kSccUnitKabiMagic || (t)->magic == kSccUnitKabiMagicProduct || (t)->magic == kSccUnitKabiMagicTest)
#define KRAKEN_KABI_MAGICS "SCCKABI1, SCCKABV1 or SCCKABT1"
#else
#define KRAKEN_KABI_MAGIC_OK(t) ((t)->magic == kSccUnitKabiMagic || (t)->magic == kSccUnitKabiMagicProduct)
#define KRAKEN_KABI_MAGICS "SCCKABI1 or SCCKABV1"
#endif
#if defined(KRAKEN_UNIT_LVB_ONLY) && KRAKEN_UNIT_LVB_ONLY
#define KRAKEN_KABI_RECLAIM_REFUSE(t)                                                                        \
  if ((t)->magic == kSccUnitKabiMagic) {                                                                     \
    DisplayString("raw unit refused: an image that releases or recolours unit memory runs only units with "  \
                  "the loaded-value barrier (magic " KRAKEN_KABI_MAGICS "), not SCCKABI1\n");               \
    return false;                                                                                            \
  }
#else
#define KRAKEN_KABI_RECLAIM_REFUSE(t)
#endif
/* Which routine-table slot counts CheckUnitKabi accepts (KRAKEN_KABI_COUNT_REFUSED; KRAKEN_KABI_COUNT_DEVMEM
   says whether its refusal line names kSccKabiSlotCountDevmem too). The collecting release image (UNIT_LVB_ONLY
   without LVB_RAW_TEST) accepts exactly kSccKabiSlotCount (55), the product form scc emits: any other count, 17,
   24 or 39 among them, is refused with the count line. Every other kernel, LVB_RAW_TEST's test images included
   (their test units: scc-dom's are 39), also accepts the older counts (kSccKabiSlotCountDevmem, ACCEPT_X64). */
#if defined(KRAKEN_UNIT_LVB_ONLY) && KRAKEN_UNIT_LVB_ONLY && !(defined(KRAKEN_LVB_RAW_TEST) && KRAKEN_LVB_RAW_TEST)
#define KRAKEN_KABI_COUNT_REFUSED(c) ((c) != kSccKabiSlotCount)
#define KRAKEN_KABI_COUNT_DEVMEM 0
#else
#define KRAKEN_KABI_COUNT_REFUSED(c) ((c) != kSccKabiSlotCount && (c) != kSccKabiSlotCountDevmem KRAKEN_KABI_ACCEPT_X64(c))
#define KRAKEN_KABI_COUNT_DEVMEM 1
#endif

/* The heap's boot line (runtime_x64.cc; SetupHeap, stub_x64.cc): HEAP_MB in MiB
   and the per-object bound, one object's scalar and trace regions each below
   4 GiB (SccRtAlloc refuses a larger one with its line). */
void HeapLimitLine(uint64_t heap_bytes);

/* Unit traps: a CPU exception raised by the unit's own instruction ends the unit (UnitTrap, runtime_x64.cc), not the
   CPU. TrapStub (stub_x64.cc), once its claim won (KRAKEN_TRAP_STOP_CLAIM), routes an exception whose rip is in the
   unit's code (SccPcInUnitCode; rip - 1 for the trap-class #DB and #BP) and whose cs is the kernel's (0x08: units run
   at CPL 0) to UnitTrap; everything else keeps TrapStub's path. cs is read from the CPU's frame on the exception IST
   (TrapFrameCs: its top, recorded per CPU at setup, gExceptionIstTop; the frame's rip must be the rip TrapStub was
   given, else 0, no route). DriveStop (thread_x64.cc) routes a #DB it did not arm the same way. UNIT_TRAP_NEG=no_route
   (build.sh, a test knob) compiles both routes out; UNIT_TRAP_NEG=fs_tcb reads the trap line's context through %fs:0
   instead of this CPU's current thread (the FS test's negative control). */
extern "C" uint64_t gExceptionIstTop[];  // stub_x64.cc: each CPU's exception IST top (kExceptionIst)
bool UnitTrapIs(uint64_t vector, uint64_t rip, uint64_t cs);  // stub_x64.cc
uint64_t TrapFrameCs(uint64_t rip);  // stub_x64.cc: 0 when the frame is not the one TrapStub was given
[[noreturn]] void UnitTrap(uint64_t vector, uint64_t error, uint64_t rip, uint64_t cr2, uint64_t rsp);
uint64_t UnitTrapCr2();  // stub_x64.cc
#if defined(KRAKEN_UNIT_TRAP_NEG) && KRAKEN_UNIT_TRAP_NEG == 1
#define KRAKEN_UNIT_TRAP_ROUTE(vector, error, rip, cr2, rsp)
#define KRAKEN_UNIT_TRAP_DB(frame, dr6)
#else
#define KRAKEN_UNIT_TRAP_ROUTE(vector, error, rip, cr2, rsp) \
  if (trap_claimed_ && UnitTrapIs(vector, rip, TrapFrameCs(rip))) UnitTrap(vector, error, rip, cr2, rsp);
/* DriveStop's refusal: neither drive breakpoint hit (dr6 bits 0-1) and no single step (BS, bit 14), so an
   icebp or another #DB the drive did not arm; a unit rip and cs 0x08 end the unit as TrapStub would. */
#define KRAKEN_UNIT_TRAP_DB(frame, dr6)                                                              \
  if (((dr6) & 0x4003) == 0 && UnitTrapIs(1, (frame)[0], (frame)[1]) &&                              \
      TrapStopClaim(1, 0, (frame)[0], UnitTrapCr2(), (frame)[3]))                                    \
    UnitTrap(1, 0, (frame)[0], UnitTrapCr2(), (frame)[3]);
#endif

/* UNIT_TRAP_LATE (build.sh; UNIT_STOP_TEST=4 only): CPU 2's late trap is a `ud2` in the unit's text (UnitTrapUd2,
   stub_x64.cc), reached by a jump from the test's kernel thread, so a unit-rip trap on a CPU that lost the end's
   claim is shown to take the loser's path (TrapStopClaim acks it), never UnitTrap. */
/* UNIT_TRAP_LINE (build.sh; LINE_SELFTEST=1 only): the self-test's first bind names that `ud2` as the line's handler,
   so the handler's own instruction traps on IST 1 with this CPU's line record set (the trap line's context: `line
   handler`). */
uint64_t UnitTrapUd2();
/* UNIT_TRAP_STK (build.sh; THREAD_SELFTEST=4 only): the tier-2 probe thread, first thing, moves rsp to 8 bytes above
   its reservation's low end (the guard page; stack_base is a page higher) and jumps to a `push rbp` in the unit's text,
   whose store hits the guard page (vector 14, cr2 on the guard page, context `other`). */
uint64_t UnitTrapPushRbp();
#if defined(KRAKEN_UNIT_TRAP_STK) && KRAKEN_UNIT_TRAP_STK
#define KRAKEN_UNIT_TRAP_STK_JUMP(reserve_lo) \
  if (const uint64_t ut_push_ = UnitTrapPushRbp()) \
    __asm__ volatile("movq %0, %%rsp\n\tjmp *%1" : : "r"((reserve_lo) + 8), "r"(ut_push_) : "memory");
#else
#define KRAKEN_UNIT_TRAP_STK_JUMP(reserve_lo)
#endif
#if defined(KRAKEN_UNIT_TRAP_LATE) && KRAKEN_UNIT_TRAP_LATE
#define KRAKEN_UNIT_TRAP_LATE_JUMP() \
  if (const uint64_t ut_ud2_ = UnitTrapUd2()) __asm__ volatile("jmp *%0" : : "r"(ut_ud2_));
#else
#define KRAKEN_UNIT_TRAP_LATE_JUMP()
#endif
#if defined(KRAKEN_UNIT_TRAP_LINE) && KRAKEN_UNIT_TRAP_LINE
#define KRAKEN_UNIT_TRAP_LINE_CODE(code) \
  if (const uint64_t ut_ud2_ = UnitTrapUd2()) (code) = ut_ud2_;
#else
#define KRAKEN_UNIT_TRAP_LINE_CODE(code)
#endif

/* The gs form's magics: a unit whose line handlers read the CPU's mask word at %gs:992 (x64.h, Cpu::bad_mask)
   instead of the thread's at %fs:48 carries "SCCKABV2" (product) or "SCCKABT2" (test, --lvb-raw-test), and only a
   kernel that keeps that word runs one: the heal's mark mode with PHASE_HS=1, where PhaseAckLocal writes it and the
   dispatch checks it (phase_x64.h, KRAKEN_PHASE_CPU_MASK), and not CPU_MASK_NEG, which never writes it. SCCKABT2
   also needs LVB_RAW_TEST, as SCCKABT1 does. Such a kernel's KRAKEN_KABI_MAGIC_OK and KRAKEN_KABI_MAGICS (above) are replaced
   here, arm for arm with the gs magics added. Every other kernel keeps the definitions above, so it refuses a gs
   unit with the routine-table line, as every kernel before this rule does; a CPU_MASK_NEG image refuses one with
   its own line (KRAKEN_KABI_GS_REFUSE, in CheckUnitKabi), so its row never runs gs code on an unwritten word. */
constexpr uint64_t kSccUnitKabiMagicProductGs = 0x325642414b434353ull;  // "SCCKABV2"
constexpr uint64_t kSccUnitKabiMagicTestGs = 0x325442414b434353ull;     // "SCCKABT2"
#if defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK && defined(KRAKEN_PHASE_HS) && KRAKEN_PHASE_HS && \
    !(defined(KRAKEN_CPU_MASK_NEG) && KRAKEN_CPU_MASK_NEG)
#undef KRAKEN_KABI_MAGIC_OK
#undef KRAKEN_KABI_MAGICS
#if defined(KRAKEN_UNIT_LVB_ONLY) && KRAKEN_UNIT_LVB_ONLY && defined(KRAKEN_LVB_RAW_TEST) && KRAKEN_LVB_RAW_TEST
#define KRAKEN_KABI_MAGIC_OK(t)                                                                                \
  ((t)->magic == kSccUnitKabiMagicProduct || (t)->magic == kSccUnitKabiMagicTest ||                            \
   (t)->magic == kSccUnitKabiMagicProductGs || (t)->magic == kSccUnitKabiMagicTestGs)
#define KRAKEN_KABI_MAGICS "SCCKABV1, SCCKABT1, SCCKABV2 or SCCKABT2"
#elif defined(KRAKEN_UNIT_LVB_ONLY) && KRAKEN_UNIT_LVB_ONLY
#define KRAKEN_KABI_MAGIC_OK(t) ((t)->magic == kSccUnitKabiMagicProduct || (t)->magic == kSccUnitKabiMagicProductGs)
#define KRAKEN_KABI_MAGICS "SCCKABV1 or SCCKABV2"
#elif defined(KRAKEN_LVB_RAW_TEST) && KRAKEN_LVB_RAW_TEST
#define KRAKEN_KABI_MAGIC_OK(t)                                                                                \
  ((t)->magic == kSccUnitKabiMagic || (t)->magic == kSccUnitKabiMagicProduct ||                                \
   (t)->magic == kSccUnitKabiMagicTest || (t)->magic == kSccUnitKabiMagicProductGs ||                          \
   (t)->magic == kSccUnitKabiMagicTestGs)
#define KRAKEN_KABI_MAGICS "SCCKABI1, SCCKABV1, SCCKABT1, SCCKABV2 or SCCKABT2"
#else
#define KRAKEN_KABI_MAGIC_OK(t) \
  ((t)->magic == kSccUnitKabiMagic || (t)->magic == kSccUnitKabiMagicProduct || (t)->magic == kSccUnitKabiMagicProductGs)
#define KRAKEN_KABI_MAGICS "SCCKABI1, SCCKABV1 or SCCKABV2"
#endif
#endif
#if defined(KRAKEN_CPU_MASK_NEG) && KRAKEN_CPU_MASK_NEG
#define KRAKEN_KABI_GS_REFUSE(t)                                                                               \
  if ((t)->magic == kSccUnitKabiMagicProductGs || (t)->magic == kSccUnitKabiMagicTestGs) {                     \
    DisplayString("raw unit refused: this image does not keep the CPU's mask word (CPU_MASK_NEG), which a "    \
                  "unit with magic SCCKABV2 or SCCKABT2 reads\n");                                             \
    return false;                                                                                              \
  }
#else
#define KRAKEN_KABI_GS_REFUSE(t)
#endif

#endif  // KRAKEN_EFI_RUNTIME_X64_H_
