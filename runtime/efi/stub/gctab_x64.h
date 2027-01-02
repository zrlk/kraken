/*
 * Kraken EFI stub, x86-64: a reader of scc's GC tables (maps format version
 * 2, with save words and derived pairs; older tables are refused) in the
 * raw unit the stub loads, and two functions built on it: the next safe
 * points from a pc, and a debug dump of a stopped thread's roots.
 *
 * The format is the one scc serialises (Scc/Cert/MapsSer.lean) and the
 * reader here reads ("the scc GC tables", format version 1, extended in
 * version 2 with save words and derived pairs). The structs and the
 * lookup, kind choice, walk, drive and morestack test follow the format's
 * reference C; where this code differs, the comment at the
 * function says so. Every address word in the tables is relative
 * (SCC_REL): descriptor words to their own address, the other keys to
 * scc_text_start; nothing here is relocated.
 *
 * What finds the tables. The lookup's first step reads the granule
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
 * The bytes. Little-endian 8-byte words.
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

/* scc_gc_desc: words 2-9 are relative to the word's own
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
  // version-1 reader refuses it.
};
constexpr uint64_t kSccGcKindMask = 0xff;
constexpr uint64_t kSccGcFramelessBit = uint64_t{1} << 8;

/* One root map entry (and the sixth word of maps version 2). */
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
   its n_roots root words, then n_derived derived pairs (two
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
   3.1), then n_roots root words.
   Maps version 3 (collector-aware tables): the header has a fourth word F,
   the flags (bit 0: a domain unit; every other bit is refused), and each
   entry has two more words after the six above: n_pairs and n_handles
   (n_handles must be 0). An entry's pair records follow its save words,
   2 words each: the name word (a root word, with bit 0 set when the name is
   in scope) and the target word (a heap root word: bit 0 clear). A unit
   whose F has bit 0 clear has no pair record. The struct is the version-2
   view: the reader indexes entries through SccGcUnit::entries and
   entry_words (gctab_x64.cc), and the first three header words and an
   entry's first six words mean the same in both versions. */
struct SccGcMaps {
  uint64_t version;    // 2 or 3
  uint64_t n_entries;  // N
  uint64_t n_roots;    // R
  SccGcMapEntry entries[];  // version 2 only (see above)
};
static_assert(sizeof(SccGcMaps) == 24);

/* One block's successors. */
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

/* The absolute view of a unit's descriptor (scc_gc_unit). The trusted
   reader fills every field (gctab_x64.cc asserts their offsets). */
struct SccGcUnit {
  const SccGcDesc* desc;
  uint64_t text_start, text_end;
  const SccGcMaps* maps;
  const SccGcSuccs* succs;
  uint64_t ms_start, ms_ret;  // 0 without stack growth
  const uint64_t* entries;    // entry 0 (after the 3- or 4-word header)
  uint64_t entry_words;       // 6 (maps version 2) or 8 (version 3)
  uint64_t flags;             // F (0 in version 2)
};

/* ----------------------------------------------------------------------
 * The loaded unit (stub_x64.cc, LoadRawUnit)
 * -------------------------------------------------------------------- */

/* What the loader records about the raw unit it mapped: the executable
   range [code_lo, code_hi) (base + p_vaddr to base + p_vaddr + p_filesz of
   its one PF_X segment; whole granules), its descriptor, named by the
   first granule's word, its entry point and its routine table (whose slot
   words morestack's load-time rules decode trampolines against). desc is
   null when no unit is loaded. */
struct SccUnitCode {
  uint64_t code_lo, code_hi;
  const SccGcDesc* desc;
  uint64_t entry;
  uint64_t kabi;  // its routine table (SccUnitKabi), as mapped
};
extern SccUnitCode gRawUnitCode;

/* Whether pc lies in the executable range of the raw unit the stub loaded,
   from the loader's record only (no read of the unit's memory). This is the
   precondition of the lookup (the kernel range-checks a pc against the
   text it loaded before it reads anything at an address computed from it).
   Necessary but not sufficient for SccNextSafePoints: the unit's routine
   trampolines (scc_kabi_start .. scc_kabi_end) lie inside the executable
   range but are not drive targets). */
bool SccPcInUnitCode(uint64_t pc);

/* ----------------------------------------------------------------------
 * The reader
 * -------------------------------------------------------------------- */

/* Fills u for a pc in the loaded unit (the lookup's steps 2-4 and
   scc_gc_find_desc). Returns 0, or:
   kSccGcNotInUnit: SccPcInUnitCode(pc) is false (nothing was read);
   kSccGcOldTables: tables from an older compiler: the descriptor's version
   is 1 (kSccGcDescVersion), or the maps' version is 1;
   kSccGcRefused: a wrong magic or descriptor version (it must be
   kSccGcDescVersion), a granule word that does not
   name the recorded descriptor, a descriptor that SccGcLoadMaps did not
   accept at load, a maps version other than 1, 2 or 3, version-3 flags
   with a bit other than bit 0, a version-2 unit in a marking image, or pc
   outside the descriptor's text. */
constexpr int kSccGcNotInUnit = -1;
constexpr int kSccGcRefused = -2;
constexpr int kSccGcNoBlock = -3;
constexpr int kSccGcCapTooSmall = -4;
constexpr int kSccGcOldTables = -5;
int SccGcFindUnit(uint64_t pc, SccGcUnit* u);

/* The load pass (LoadRawUnit, after RseqLoad and before the unit's routine
   table is filled): first the extent rule, every table desc names inside
   the read-only segment [ro_lo, ro_hi) that holds desc (the loader's, as
   RseqLoad's): the maps (header, entries, root words), the successor
   table, the stack map if named, and morestack's labels inside the text;
   then every page of [ro_lo, ro_hi) read-only at every mapping the kernel
   keeps (CR0.WP set; present and not writable at the unit window and at
   the identity address of its physical page, every colour alias of each
   giving the same leaf: LoadRawUnit makes it so), so that the bound holds
   after load; then the descriptor's text inside the executable segment
   [code_lo, code_hi), and every page of that segment read-only at the
   identity address of its physical page (present at the unit window, whose
   leaf is UNIT_PERMS's; CR0.WP set; the identity leaf present, mapping that
   page, not writable and, when EFER.NXE is set, execute-disable, every
   colour alias giving the same leaf: LoadRawUnit makes it so), so that no
   kernel store through that alias changes the text; then reads desc's
   maps header as SccGcFindUnit does, then checks every entry once (the
   checks SccGcChooseEntry makes lazily, plus version 3's: F bit 0 clear
   means no pair record, n_handles 0, the pair records inside the root
   words, each target word heap-tagged). nullptr
   on success, with *maps_version (2 or 3) and *flags (F; 0 in version 2)
   set, and desc recorded: SccGcFindUnit refuses every other descriptor.
   Otherwise the refusal's text; nothing is recorded, so a unit loaded
   without the pass has no GC tables. In a marking image (KRAKEN_GC_MARKER)
   a version-2 unit is refused. */
const char* SccGcLoadMaps(const SccGcDesc* desc, uint64_t ro_lo, uint64_t ro_hi, uint64_t code_lo, uint64_t code_hi,
                          uint64_t* maps_version, uint64_t* flags);
/* The reach check (LoadRawUnit, after the unit's routine table is filled and made read-only). For
   the descriptor SccGcLoadMaps accepted, in a DOMAINS image, when its maps are version 3 with F
   bit 0 clear (not a domain unit): CR0.WP set; the table's page mapped present and read-only at the
   unit window and at the identity address of its physical page, every colour alias of each giving
   the same leaf; every slot below its slot_count that a non-domain unit may not reach
   (KabiNoDomEntry, kabi_nodom_x64.cc) holding exactly its fault entry; and every word from
   slot_count to kSccKabiSlotCount zero. nullptr on success (and when no descriptor
   was accepted), with the pass recorded: SccGcFindUnit refuses the accepted descriptor until it
   is. Otherwise the refusal's text. */
const char* SccGcReachCheck();
/* LoadRawUnit's call (stub_x64.cc). GC_LOADMAPS_NEG=skip (build.sh, test only) drops the call,
   as a loader that skips it would: the unit's descriptor is then never accepted, so the
   self-check refuses it and every lookup over it is refused. */
#if defined(KRAKEN_GC_LOADMAPS_NEG) && KRAKEN_GC_LOADMAPS_NEG
#define KRAKEN_GC_LOADMAPS(desc, lo, hi, clo, chi, mv, f)                               \
  ((void)(desc), (void)(lo), (void)(hi), (void)(clo), (void)(chi), *(mv) = 0, *(f) = 0, \
   static_cast<const char*>(nullptr))
#else
#define KRAKEN_GC_LOADMAPS(desc, lo, hi, clo, chi, mv, f) SccGcLoadMaps(desc, lo, hi, clo, chi, mv, f)
#endif

/* Entry x's pair records (version 3): *n records of 2 words from *words;
   0 and nullptr in version 2. x is an entry of u that SccGcChooseEntry
   returned, or any entry of the accepted unit (so its words passed the
   checks). Returns 0, or kSccGcRefused (with 0 and nullptr) when a record
   names a register that is not one of x64's 16 general registers: the load
   pass admits 0-31 there, and a consumer must not use such an entry's
   records (it must treat the entry as refused, never as having no pairs).
   In a DOMAINS image every entry of a version-2 unit is refused the same
   way: its maps have no pair records, but it may reach domain routines.
   The only way a consumer reads pair records. */
int SccGcEntryPairs(const SccGcUnit* u, const SccGcMapEntry* x, uint64_t* n,
                    const int64_t** words);

/* Whether addr is the key (pt) of some root map entry, of any kind. */
bool SccGcIsMapKey(const SccGcUnit* u, uint64_t addr);

/* ----------------------------------------------------------------------
 * The next safe points from a pc
 *
 * SccNextSafePoints(pc, out, cap) answers, for a thread whose pc is pc,
 * where it must be stopped so that its stack can be traced: the addresses
 * at which the kernel would set breakpoints by the drive rule
 * (scc_gc_drive), or pc itself. Precisely, in order:
 *
 * 1. pc not in the loaded unit's code (SccPcInUnitCode), or the tables
 *    refused (malformed): kSccGcNotInUnit / kSccGcRefused.
 * 2. pc in morestack's body [ms_start, ms_ret): {ms_ret}, the one
 *    breakpoint of the two-step rule (morestack test (a)). pc == ms_ret:
 *    {ms_ret}, a safe point (its rootless, frameless ret entry).
 * 3. pc is a safe point for a thread running at pc (a block-entry or ret
 *    entry at pc, the running-thread case): {pc}. The thread can be traced where
 *    it stands.
 * 4. Otherwise pc lies in the block that starts at the largest block entry
 *    <= pc, and the answer is that block's successors
 *    (the succs table): the fall-through and branch-target block entries, the
 *    return address of the block's call (a call's safe point is keyed at
 *    its return address), the block's ret label, a tail jump's target
 *    entry. These are exactly the safe points reachable from pc without
 *    passing another one. A grow stub's return address (a call-only entry)
 *    can be among them; the drive rule drives on from there (as for a
 *    running thread), so it is a stopping point but not a checkpoint.
 *    No block entry <= pc: kSccGcNoBlock. In a raw unit that is the routine
 *    trampolines, which lie before every block entry.
 *    A block with no successors (a trap, or a call after fp was zeroed):
 *    returns 0, nowhere to stop (nNext = 0).
 *
 * Returns the number of addresses written to out[0 ..), at most 2, or a
 * negative code; kSccGcCapTooSmall if cap is less than what is needed.
 *
 * What "next" does not cover:
 * - Morestack's tests (b) and (c) need the thread's sp and fp,
 *   which a pc alone does not give: a thread in scc_rt_grow or
 *   scc_rt_stack_release called from morestack is driven to ms_ret only by
 *   SccNextSafePointsForThread.
 * - A pc in a stub after its function's last block (grow, overflow or
 *   abort stub) gets that block's successors, as the reference C does
 *   (a known limit of that C); grow stubs return to their own
 *   call-only entry, the others never return.
 * - A call: from a block that calls, the next safe point is the call's
 *   return address, so the whole callee runs first. The call instruction
 *   is not a stopping point. The drive (thread_x64.cc, the call-target
 *   stop) also arms a direct callee's entry when that entry is a safe
 *   point by itself; this reader is unchanged and judges every stop.
 * -------------------------------------------------------------------- */
int SccNextSafePoints(uint64_t pc, uint64_t* out, int cap);

/* SccNextSafePoints for a stopped thread whose saved %rbp is fp and %rsp is
   sp, with morestack tests (a: pc in morestack's body) and (b: at a
   frameless safe point, the return address at [sp]), so a thread inside
   morestack's dynamic extent gets {ms_ret}. Reads at most [sp]. Test (c), a
   return address in the frame chain from fp, is not needed for the units
   this reader admits: SccGcSelfCheck refuses a unit whose morestack is not
   the template calling exactly the slot-10 and slot-9 trampolines, or whose
   calls at call map keys are not direct calls to a function's symbol, a
   trampoline or morestack's start (gctab_x64.cc, MorestackRefusal). fp is
   read only by MSTEST (build.sh, a test build), which runs (c) as well and
   PANICs if it finds a frame. */
int SccNextSafePointsForThread(uint64_t pc, uint64_t fp, uint64_t sp,
                               uint64_t* out, int cap);

/* ----------------------------------------------------------------------
 * The safe-point dump (debug)
 * -------------------------------------------------------------------- */

/* A stopped thread's registers, in the register numbering of root words
   (rax 0, rcx 1, rdx 2, rbx 3, rsp 4, rbp 5, rsi 6, rdi 7,
   r8-r15 8-15), its pc, and whether it is blocked in a routine at return
   address pc (the blocked case). gpr[4] is the stack pointer, gpr[5] the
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
   (gcroots_x64.h), until the chain ends (fp = 0),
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
   dynamic extent (drive it to ms_ret first), a frame pointer
   outside the thread's stack, and every malformed-table refusal. Returns the
   number of frames printed otherwise.
   For a thread blocked in a routine the routine's own
   references are the kernel's; r->routine_args
   argument registers are printed after the frames, as values the tables do
   not describe. */
int SccDumpSafePoint(const SccTcb* tcb, const SccGcThreadRegs* r);

/* The boot self-check of the tables and the functions above, for the loaded
   unit: every byte address of the text through SccNextSafePoints, every
   address returned checked to be a map key inside the text, and
   SccPcInUnitCode checked: true at every pc of the text, false at a kernel
   address (its own) and just outside the executable range. First, for a
   unit with stack growth, morestack's load-time rules (gctab_x64.cc,
   MorestackRefusal: the template, its two callees, the direct calls at call
   map keys, the bounds): a unit that fails one is refused, with the line
   "gc tables: self-check FAILED: morestack is not the template (<rule>)".
   Prints a summary on lines starting "gc tables: " (kept under 120
   characters each, so five lines); returns whether it passed. */
bool SccGcSelfCheck();

#if defined(KRAKEN_MSTEST) && KRAKEN_MSTEST
/* MSTEST: prints "mstest: walks N, found 0, deepest D", the walks of test (c)
   SccNextSafePointsForThread and SccGcInMorestack ran (a found frame PANICs)
   and the deepest chain one read, then why the walks stopped (fp 0, fp not
   8-aligned, the 4096 bound) and the calls not walked ((a) or (b) answered 1,
   or refused). */
void SccGcMsTestReport();
#endif

/* ----------------------------------------------------------------------
 * The reader's internals, for the root walk (gcroots_x64.h)
 * -------------------------------------------------------------------- */

/* Which entry applies at a pc: the thread's own pc when
   it runs there (case 1), the return address of a thread blocked in a
   routine (case 2), or a caller frame's return address. */
enum SccGcChooseCtx { kSccGcAtOwnPc, kSccGcBlockedInRoutine, kSccGcCallerFrame };

/* scc_gc_choose: 1 with *e set (*slots_only for a call
   entry: its slot roots apply and, in version 2, its callee-saved register
   roots; its other register roots are not read), 0 if there is none, or
   kSccGcRefused (a malformed entry, and for version 2 the checks of
   SccGcMapEntry's comment: the words fit in the root words, at most
   kSccGcMaxSaves save words, each of a distinct callee-saved register at an
   8-aligned offset, none in a frameless entry; each derived pair heap-tagged
   with its base among the entry's heap roots; no stack-tagged callee-saved
   register root in a call entry). */
int SccGcChooseEntry(const SccGcUnit* u, uint64_t pc, SccGcChooseCtx ctx,
                     const SccGcMapEntry** e, bool* slots_only);

/* Morestack's tests (a) and (b), as SccNextSafePointsForThread runs them
   ((c) is not needed for an admitted unit; MSTEST runs it too): 1 inside its
   dynamic extent, 0 not, kSccGcRefused. */
int SccGcInMorestack(const SccGcUnit* u, uint64_t pc, uint64_t fp, uint64_t sp);

/* The root words of the unit's maps; an entry's roots are
   [first_root, first_root + n_roots), then its derived pairs and its save
   words. */
const int64_t* SccGcRootWords(const SccGcUnit* u);

/* Whether root-word register n is callee-saved (rbx, r12-r15). */
bool SccGcCalleeSaved(int64_t n);

/* A save word 64*off + n decoded. */
void SccGcDecodeSave(int64_t w, int64_t* reg, int64_t* off);

/* One root word decoded: a frame slot at byte offset off
   from the frame pointer, or register reg (root-word numbering; reg_ok
   false for a number the format does not define); tag 0 a heap reference,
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
   its block's successors, as SccNextSafePoints gives for a pc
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
