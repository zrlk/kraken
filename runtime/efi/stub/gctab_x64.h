/*
 * Kraken EFI stub, x86-64: a reader of scc's GC tables (maps format version
 * 2, with save words and derived pairs; older tables are refused) in the
 * raw unit the stub loads, and two functions built on it: the next safe
 * points from a pc, and a debug dump of a stopped thread's roots.
 *
 * The format is the one scc serialises (Scc/Cert/MapsSer.lean) and the
 * reader spec describes ("Reader spec: the scc GC tables, format version 1",
 * v2.4; section numbers below are that document's). The structs and the
 * lookup, kind choice, walk, drive and morestack test follow the spec's C
 * (sections 3.6, 3.7, 4.3, 7); where this code differs, the comment at the
 * function says so. Every address word in the tables is relative (spec
 * section 0): descriptor words to their own address, the other keys to
 * scc_text_start; nothing here is relocated.
 *
 * What finds the tables. The spec's step 1 (section 1) reads the granule
 * word at the end of the pc's 64 KiB granule. Every raw unit has them:
 * `scc --host raw` always runs the granule pass, so the text is whole
 * granules with a word at the end of each. The loader refuses a unit whose
 * executable range is not whole granules, reads the descriptor from the
 * first granule's word and records it with the range (SccUnitCode); the
 * reader reads the word at pc's granule, which must name the recorded
 * descriptor.
 *
 * x86-64 only: the raw runtime runs x86-64 units only.
 */
#ifndef KRAKEN_EFI_GCTAB_X64_H_
#define KRAKEN_EFI_GCTAB_X64_H_

#include <stddef.h>  // clang's own header
#include <stdint.h>  // clang's own header

struct SccTcb;  // runtime_x64.h

/* ----------------------------------------------------------------------
 * The bytes (spec sections 2-4). Little-endian 8-byte words.
 * -------------------------------------------------------------------- */

constexpr uint64_t kSccGcGranule = 0x10000;               // G, 64 KiB
constexpr uint64_t kSccGcMagic = 0x3153444347434353ull;   // "SCCGCDS1"
/* The descriptor version this reader reads (scc's Scc.Cert.Maps.descVersion).
   Version 2: the maps at a function's symbol and stack check list every
   tagged parameter, the stack parameters as slots 16 + 8j from the frame
   record (at the frameless symbol, from the record the prologue will build,
   sp - 8), and the grow stub's call lists the same parameters. Version 1
   tables listed no stack parameter at the symbol and only the parameters
   live on entry at the grow stub's call: refused (kSccGcOldTables). */
constexpr uint64_t kSccGcDescVersion = 2;

/* scc_gc_desc (section 2): words 2-9 are relative to the word's own
   address; 0 in words 7-9 means absent. */
struct SccGcDesc {
  uint64_t magic;       // kSccGcMagic
  uint64_t version;     // kSccGcDescVersion
  int64_t text_start;   // scc_text_start - &text_start
  int64_t text_end;     // scc_text_end - &text_end
  int64_t maps;         // scc_gc_maps - &maps
  int64_t succs;        // scc_gc_succs - &succs
  int64_t rseq;         // scc_gc_rseq - &rseq
  int64_t stackmap;     // scc_stackmap - &stackmap, or 0
  int64_t ms_start;     // scc_rt_morestack - &ms_start, or 0
  int64_t ms_ret;       // morestack's ret label - &ms_ret, or 0
};
static_assert(sizeof(SccGcDesc) == 80);

enum SccGcKind : uint64_t {
  kSccGcBlockEntry = 0,
  kSccGcCall = 1,
  kSccGcRet = 2,
  // 3, a restartable sequence's start, is not emitted in version 1; a
  // version-1 reader refuses it (section 3.5).
};
constexpr uint64_t kSccGcKindMask = 0xff;
constexpr uint64_t kSccGcFramelessBit = uint64_t{1} << 8;

/* One root map entry (section 3, and the sixth word of maps version 2). */
struct SccGcMapEntry {
  uint64_t pt;          // the safe point minus scc_text_start
  uint64_t kind;        // SccGcKind, plus kSccGcFramelessBit
  uint64_t n_roots;
  uint64_t first_root;  // index into the root words
  uint64_t n_derived;   // derived pairs
  uint64_t n_saves;     // save words
};
static_assert(sizeof(SccGcMapEntry) == 48);

/* Maps version 2 (the register-roots design, format v2): the same header
   and root words, 6-word entries. An entry's words, from first_root, are
   its n_roots root words (section 3.2), then n_derived derived pairs (two
   root words each: where the derived address is, where its base is; both
   heap-tagged, and the base word equal to one of the entry's heap root
   words), then n_saves save words. A save word 64*off + n says that this
   frame's prologue saved callee-saved register n (rbx 3, r12-r15 12-15) in
   the slot at byte offset off from fp, so that slot holds the caller's
   value of n. At a call entry (kind 1) of a suspended frame the register
   roots whose register is callee-saved apply, read where the walk says the
   caller's register is (gcroots_x64.h); the other register roots name
   caller-saved registers, which hold the call's results and nothing the
   frame keeps across the call: ignored. */
constexpr uint64_t kSccGcMaxSaves = 5;

/* scc_gc_maps: the header, n_entries entries sorted by pt (non-strictly:
   a call's return address carries a call and a block-entry entry, section
   3.1), then n_roots root words. */
struct SccGcMaps {
  uint64_t version;    // 2
  uint64_t n_entries;  // N
  uint64_t n_roots;    // R
  SccGcMapEntry entries[];
};
static_assert(sizeof(SccGcMaps) == 24);

/* One block's successors (section 4). */
struct SccGcSuccsEntry {
  uint64_t blk;         // a block entry minus scc_text_start
  uint64_t n_next;      // 0, 1 or 2
  uint64_t first_next;  // index into the successor words
};
static_assert(sizeof(SccGcSuccsEntry) == 24);

/* scc_gc_succs: the header, n_entries entries strictly sorted by blk, then
   n_next successor words (safe points minus scc_text_start). */
struct SccGcSuccs {
  uint64_t n_entries;  // M
  uint64_t n_next;     // K
  SccGcSuccsEntry entries[];
};
static_assert(sizeof(SccGcSuccs) == 16);

/* The absolute view of a unit's descriptor (section 2, scc_gc_unit). */
struct SccGcUnit {
  const SccGcDesc* desc;
  uint64_t text_start, text_end;
  const SccGcMaps* maps;
  const SccGcSuccs* succs;
  uint64_t ms_start, ms_ret;  // 0 without stack growth
};

/* ----------------------------------------------------------------------
 * The loaded unit (stub_x64.cc, LoadRawUnit)
 * -------------------------------------------------------------------- */

/* What the loader records about the raw unit it mapped: the executable
   range [code_lo, code_hi) (base + p_vaddr to base + p_vaddr + p_filesz of
   its one PF_X segment; whole granules), its descriptor, named by the
   first granule's word, and its entry point. desc is null when no unit is
   loaded. */
struct SccUnitCode {
  uint64_t code_lo, code_hi;
  const SccGcDesc* desc;
  uint64_t entry;
};
extern SccUnitCode gRawUnitCode;

/* Whether pc lies in the executable range of the raw unit the stub loaded,
   from the loader's record only (no read of the unit's memory). This is the
   precondition of spec section 1 (the kernel range-checks a pc against the
   text it loaded before it reads anything at an address computed from it).
   Necessary but not sufficient for SccNextSafePoints: the unit's routine
   trampolines (scc_kabi_start .. scc_kabi_end) lie inside the executable
   range but are not drive targets (spec v2.4 section 4.1). */
bool SccPcInUnitCode(uint64_t pc);

/* ----------------------------------------------------------------------
 * The reader
 * -------------------------------------------------------------------- */

/* Fills u for a pc in the loaded unit (spec section 1 steps 2-4 and
   scc_gc_find_desc, section 3.6). Returns 0, or:
   kSccGcNotInUnit: SccPcInUnitCode(pc) is false (nothing was read);
   kSccGcOldTables: tables from an older compiler: the descriptor's version
   is 1 (kSccGcDescVersion), or the maps' version is not 2;
   kSccGcRefused: a wrong magic or descriptor version (it must be
   kSccGcDescVersion), a granule word that does not
   name the recorded descriptor, or pc outside the descriptor's text. */
constexpr int kSccGcNotInUnit = -1;
constexpr int kSccGcRefused = -2;
constexpr int kSccGcNoBlock = -3;
constexpr int kSccGcCapTooSmall = -4;
constexpr int kSccGcOldTables = -5;
int SccGcFindUnit(uint64_t pc, SccGcUnit* u);

/* Whether addr is the key (pt) of some root map entry, of any kind. */
bool SccGcIsMapKey(const SccGcUnit* u, uint64_t addr);

/* ----------------------------------------------------------------------
 * The next safe points from a pc
 *
 * SccNextSafePoints(pc, out, cap) answers, for a thread whose pc is pc,
 * where it must be stopped so that its stack can be traced: the addresses
 * at which the kernel would set breakpoints by the drive rule (spec
 * sections 4.2 and 4.3, scc_gc_drive), or pc itself. Precisely, in order:
 *
 * 1. pc not in the loaded unit's code (SccPcInUnitCode), or the tables
 *    refused (section 3.5): kSccGcNotInUnit / kSccGcRefused.
 * 2. pc in morestack's body [ms_start, ms_ret): {ms_ret}, the one
 *    breakpoint of the two-step rule (section 7, test (a)). pc == ms_ret:
 *    {ms_ret}, a safe point (its rootless, frameless ret entry).
 * 3. pc is a safe point for a thread running at pc (a block-entry or ret
 *    entry at pc, section 3.3 case 1): {pc}. The thread can be traced where
 *    it stands.
 * 4. Otherwise pc lies in the block that starts at the largest block entry
 *    <= pc (section 4.1), and the answer is that block's successors
 *    (section 4): the fall-through and branch-target block entries, the
 *    return address of the block's call (a call's safe point is keyed at
 *    its return address), the block's ret label, a tail jump's target
 *    entry. These are exactly the safe points reachable from pc without
 *    passing another one. A grow stub's return address (a call-only entry)
 *    can be among them; the drive rule drives on from there (section 3.3
 *    case 1), so it is a stopping point but not a checkpoint.
 *    No block entry <= pc: kSccGcNoBlock. In a raw unit that is the routine
 *    trampolines, which lie before every block entry (v2.4 section 4.1).
 *    A block with no successors (a trap, or a call after fp was zeroed):
 *    returns 0, nowhere to stop (section 4.1, nNext = 0).
 *
 * Returns the number of addresses written to out[0 ..), at most 2, or a
 * negative code; kSccGcCapTooSmall if cap is less than what is needed.
 *
 * What "next" does not cover:
 * - Morestack's tests (b) and (c) (section 7) need the thread's sp and fp,
 *   which a pc alone does not give: a thread in scc_rt_grow or
 *   scc_rt_stack_release called from morestack is driven to ms_ret only by
 *   SccNextSafePointsForThread.
 * - A pc in a stub after its function's last block (grow, overflow or
 *   abort stub) gets that block's successors, as the spec's C does
 *   (section 4.3, "Limit of the C"); grow stubs return to their own
 *   call-only entry, the others never return.
 * - A call: from a block that calls, the next safe point is the call's
 *   return address, so the whole callee runs first; the drive rule then
 *   relies on re-driving from a pc inside the callee (section 4.2,
 *   latency). The call instruction is not a stopping point (review F1,
 *   deferred).
 * -------------------------------------------------------------------- */
int SccNextSafePoints(uint64_t pc, uint64_t* out, int cap);

/* SccNextSafePoints for a stopped thread whose saved %rbp is fp and %rsp is
   sp, with all three tests of section 7 (a: pc in morestack's body; b: at a
   frameless safe point, the return address at [sp]; c: a return address in
   the frame chain from fp), so a thread inside morestack's dynamic extent
   gets {ms_ret}. Reads the thread's stack. */
int SccNextSafePointsForThread(uint64_t pc, uint64_t fp, uint64_t sp,
                               uint64_t* out, int cap);

/* ----------------------------------------------------------------------
 * The safe-point dump (debug)
 * -------------------------------------------------------------------- */

/* A stopped thread's registers, in the register numbering of root words
   (spec section 3.2: rax 0, rcx 1, rdx 2, rbx 3, rsp 4, rbp 5, rsi 6, rdi 7,
   r8-r15 8-15), its pc, and whether it is blocked in a routine at return
   address pc (section 3.3 case 2). gpr[4] is the stack pointer, gpr[5] the
   frame pointer. */
struct SccGcThreadRegs {
  uint64_t gpr[16];
  uint64_t pc;
  bool blocked;
  // For a blocked thread: the routine it is in, its routine-table slot
  // (SccKabiSlot), and how many argument registers (rdi, rsi, rdx, rcx, r8,
  // r9) gpr holds as they were at the routine's entry; 0 when not known.
  const char* routine;
  int routine_slot;
  int routine_args;
};

/* The registers the kernel saved in tcb (SccTcb::gprs, rip) in root-word
   order, for a thread preempted while running (blocked = false). */
void SccGcRegsFromTcb(const SccTcb* tcb, SccGcThreadRegs* r);

/* Prints, on lines starting "gcdump: ", the roots of the thread whose TCB is
   tcb and whose registers are r, if it is at a safe point: for this frame
   and then each caller frame up the walk of the root iterator
   (gcroots_x64.h; sections 3.4 and 3.7), until the chain ends (fp = 0),
   the frame's pc (absolute, and as an offset in the text), the map entry's
   kind and frameless bit, and every root: the register or frame slot, its
   address, its value, and its tag (heap reference or stack address). For a
   stack address, where in the thread's stack [stack_base, stack_top) it
   points and the word there; for a heap reference, the object header (at
   the reference minus 8) when the reference lies in what this CPU's
   allocator has handed out. It also prints each
   frame's save words, a callee-saved register root found in a callee's
   save slot, and each derived pair (with its offset from its base).
   Refuses (prints the iterator's reason, returns -1) what the iterator
   refuses: a pc that is not a safe point, a thread inside morestack's
   dynamic extent (section 7: drive it to ms_ret first), a frame pointer
   outside the thread's stack, and every refusal of section 3.5. Returns the
   number of frames printed otherwise.
   For a thread blocked in a routine (section 3.3 case 2) the routine's own
   references are the kernel's (platform section 3.3); r->routine_args
   argument registers are printed after the frames, as values the tables do
   not describe. */
int SccDumpSafePoint(const SccTcb* tcb, const SccGcThreadRegs* r);

/* The boot self-check of the tables and the functions above, for the loaded
   unit: every byte address of the text through SccNextSafePoints, every
   address returned checked to be a map key inside the text, and
   SccPcInUnitCode checked: true at every pc of the text, false at a kernel
   address (its own) and just outside the executable range. Prints a
   summary on lines starting "gc tables: " (kept under 120 characters each,
   so four lines); returns whether it passed. */
bool SccGcSelfCheck();

/* ----------------------------------------------------------------------
 * The reader's internals, for the root walk (gcroots_x64.h)
 * -------------------------------------------------------------------- */

/* Which entry applies at a pc (spec section 3.3): the thread's own pc when
   it runs there (case 1), the return address of a thread blocked in a
   routine (case 2), or a caller frame's return address (section 3.4). */
enum SccGcChooseCtx { kSccGcAtOwnPc, kSccGcBlockedInRoutine, kSccGcCallerFrame };

/* scc_gc_choose (section 3.3): 1 with *e set (*slots_only for a call
   entry: its slot roots apply and, in version 2, its callee-saved register
   roots; its other register roots are not read), 0 if there is none, or
   kSccGcRefused (section 3.5, and for version 2 the checks of
   SccGcMapEntry's comment: the words fit in the root words, at most
   kSccGcMaxSaves save words, each of a distinct callee-saved register at an
   8-aligned offset, none in a frameless entry; each derived pair heap-tagged
   with its base among the entry's heap roots; no stack-tagged callee-saved
   register root in a call entry). */
int SccGcChooseEntry(const SccGcUnit* u, uint64_t pc, SccGcChooseCtx ctx,
                     const SccGcMapEntry** e, bool* slots_only);

/* Morestack's tests (a)-(c) of section 7: 1 inside its dynamic extent, 0
   not, kSccGcRefused. */
int SccGcInMorestack(const SccGcUnit* u, uint64_t pc, uint64_t fp, uint64_t sp);

/* The root words of the unit's maps (section 3.2); an entry's roots are
   [first_root, first_root + n_roots), then its derived pairs and its save
   words. */
const int64_t* SccGcRootWords(const SccGcUnit* u);

/* Whether root-word register n is callee-saved (rbx, r12-r15). */
bool SccGcCalleeSaved(int64_t n);

/* A save word 64*off + n decoded. */
void SccGcDecodeSave(int64_t w, int64_t* reg, int64_t* off);

/* One root word decoded (section 3.2): a frame slot at byte offset off
   from the frame pointer, or register reg (root-word numbering; reg_ok
   false for a number the spec does not define); tag 0 a heap reference,
   1 a stack address. */
struct SccGcRootWord {
  bool is_slot;
  int tag;
  int64_t reg;
  int64_t off;
  bool reg_ok;
};
void SccGcDecodeRoot(int64_t w, SccGcRootWord* out);

#if KRAKEN_SCHED_DRIVE
/* SCHED_DRIVE (thread_x64.cc, "The drive's TF single-step"): the safe points a
   thread stopped at the safe point pc (with %rsp sp) reaches next without
   passing another, so that the drive goes on from a stop. A block entry:
   its block's successors (section 4), as SccNextSafePoints gives for a pc
   inside the block. A ret entry: the return address at [sp] when it lies in
   the unit's code and is a safe point for a thread at it; when it is not
   (a return entry listed only for the frame walk, e.g. morestack's caller
   in the grow stub), SccNextSafePoints' answer for a thread at it; none
   when it is outside the unit's code (a thread's first frame returns to
   0).
   Returns the count (at most 2), 0 for none, or a negative code
   (kSccGcRefused also when pc is not a safe point for a thread at pc). */
int SccBlockSuccessors(uint64_t pc, uint64_t sp, uint64_t* out, int cap);
#endif

#endif  // KRAKEN_EFI_GCTAB_X64_H_
