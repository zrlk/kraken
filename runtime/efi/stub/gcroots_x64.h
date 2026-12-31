/*
 * Kraken EFI stub, x86-64: the roots of a stopped thread, as a sequence of
 * root locations, for the collector (gcmark_x64.h) and the safe-point dump
 * (SccDumpSafePoint, gctab_x64.h).
 *
 * A root location is a word that holds a root: where it is, what kind of
 * place that is, and what the tables say the word holds. The collector
 * reads the word through `where` (and a moving collector would write the
 * new address back through it). The walk is the tables reader's walk:
 * the thread's own safe point, then every caller frame up
 * the frame-pointer chain.
 *
 * The walk streams frames: the iterator holds only the frame being listed,
 * so there is no limit on the number of frames. It can also be done in
 * pieces (a partial walk): with a frame budget set, SccGcRootsNext stops
 * between two frames with kSccGcRootsPaused, SccGcRootsResumePoint gives
 * where the walk stands (the next caller frame's fp and return address, its
 * index, and where each register's value lives, rl[]), and
 * SccGcRootsBeginAt continues from there, maybe in a later pause of the
 * thread. An rl[] entry is a word's address or kSccGcRlDone: that
 * register's value for the frames above was already dealt with (by
 * whoever set it), so a callee-saved register root that resolves to it is
 * returned with rl_done set and no `where`.
 *
 * Not done yet (later stages of the incremental thread scan): nothing here
 * keeps the thread from returning into frames not yet walked between two
 * pieces (the frontier lock and its watchpoint on the return-address slot),
 * and no boundary log records values the thread changes there. A caller
 * that resumes a walk must keep the thread stopped in between, as
 * GC_VERIFY=4 (gcmark_x64.h) does.
 *
 * Kinds:
 * - kSccGcRootSlot: a frame slot, fp + off.
 * - kSccGcRootReg: a register. `where` is reg_loc[reg] (below): for the
 *   thread's own frame, the register's word in the block of saved
 *   registers; for a suspended frame (maps version 2), the word that holds
 *   the value the frame has in that callee-saved register, which is a
 *   callee's save slot or, if no callee saved it, the saved block. The
 *   thread gets its registers back from the block when it resumes, and a
 *   callee gets its caller's from its save slot when it returns.
 * - kSccGcRootVector: a vector-register lane (thread's own frame only).
 *   No vector registers are saved for the walk, so `where` is null.
 * - kSccGcRootRoutineArg: for a thread blocked in a routine, an argument
 *   register that holds a reference the routine was given (scc_rt_print's
 *   pointer). The tables do not describe these (the routine's own
 *   references are the kernel's): the routine's
 *   signature does (SccGcRoutineRefArgs). They come first, before frame 0's
 *   roots; `where` is the argument register's word in the saved block, and
 *   frame is -1. A routine argument may be an address inside an object (a
 *   slice), not a base.
 * - kSccGcRootDerived (maps version 2): a derived pair. `where` is the
 *   derived address's location, `base_where` its base's, which is also one
 *   of the frame's heap roots. A moving collector sets
 *   *where += new base - old base before it rewrites the base.
 */
#ifndef KRAKEN_EFI_GCROOTS_X64_H_
#define KRAKEN_EFI_GCROOTS_X64_H_

#include <stddef.h>  // clang's own header
#include <stdint.h>  // clang's own header

#include "gctab_x64.h"

enum SccGcRootKind {
  kSccGcRootSlot = 0,
  kSccGcRootReg = 1,
  kSccGcRootRoutineArg = 2,
  kSccGcRootDerived = 3,
  kSccGcRootVector = 4,
};

/* The argument registers (0 rdi, 1 rsi, 2 rdx, 3 rcx, 4 r8, 5 r9) that
   hold references at the entry of the routine in table slot `slot`, as a
   bit mask: scc_rt_print's argument 0. */
uint32_t SccGcRoutineRefArgs(int slot);

struct SccGcRootLoc {
  SccGcRootKind kind;
  int tag;               // 0 a heap reference, 1 a stack address
  uint64_t* where;       // the word that holds the root (null for a vector)
  uint64_t* base_where;  // kSccGcRootDerived: the base's word
  int frame;             // 0 for the thread's own safe point, then callers;
                         // -1 for a routine argument
  uint64_t pc;           // the frame's pc (the key of the entry used)
  uint64_t fp;           // the frame's frame pointer
  int64_t reg;           // a register, a vector lane (root-word numbering)
  int64_t off;           // a slot: its offset from the frame's base
                         // (SccGcFrame::base: fp, or sp - 8 if frameless)
  bool frameless;        // the frame's entry is frameless (its slots are
                         // the incoming stack parameters, from sp - 8)
  // kSccGcRootDerived: the base's place, as reg and off are the derived's.
  bool base_is_slot;
  int64_t base_reg, base_off;
  // A callee-saved register root (or a derived pair with such a part) of a
  // suspended frame whose rl[] entry is kSccGcRlDone: where (or
  // base_where) is null for that part.
  bool rl_done;
};

/* One frame of the walk: its pc (the entry's key), its frame pointer, the
   entry used, whether it is a call entry (slots_only, gctab_x64.h), and the
   base its slot roots are relative to (descriptor version 2): fp,
   except at a frameless entry of the thread's own pc (the function's
   symbol, before the prologue built the frame record), where it is sp - 8,
   the record the prologue will build. There the only slot roots are the
   incoming stack parameters, at 16 + 8j (sp + 8 + 8j). Only the thread's
   own frame can be frameless: a frameless call entry is refused. */
struct SccGcFrame {
  uint64_t pc, fp;
  const SccGcMapEntry* entry;
  bool slots_only;
  uint64_t base;
};

/* An rl[] entry: the register's value was dealt with already. */
#define kSccGcRlDone (static_cast<uint64_t*>(nullptr))

/* Where a partial walk stands, between two frames: the next frame is the
   caller frame whose record is at fp, at return address ra, and it is
   frame number `frame` of the walk; rl[n] is where register n's value, as
   that frame sees it, lives (or kSccGcRlDone). */
struct SccGcResume {
  uint64_t fp, ra;
  int64_t frame;
  uint64_t* rl[16];
};

/* The iterator's state. Use: SccGcRootsBegin (or SccGcRootsBeginAt), then
   SccGcRootsNext until it returns 0 (done), kSccGcRootsPaused (the frame
   budget is spent) or a negative code (a refusal; `error` says why). The
   frame being listed is `cur`; n_frames counts the frames entered, from
   the first frame's index. The thread must stay stopped meanwhile. */
struct SccGcRootIter {
  const SccTcb* tcb;
  SccGcThreadRegs* regs;
  SccGcUnit unit;
  // The routine arguments still to list (bits of SccGcRoutineRefArgs).
  uint32_t routine_args;
  // The frame being listed (null between frames), the next root word and
  // derived pair of its entry, and whether its frame event was returned.
  const SccGcMapEntry* entry;
  bool slots_only, own_frame, frame_told;
  uint64_t next_root, next_pair;
  // Where the walk continues after this frame.
  uint64_t up_fp, up_ra;
  // Where each register's value, as the frame being listed sees it, lives:
  // starts at the thread's saved-register block (regs->gpr). After a
  // frame's roots, each of its save words (version 2) moves reg_loc[n] to
  // the save slot, so that a caller's callee-saved register root resolves
  // to the word that holds it.
  uint64_t* reg_loc[16];
  // The frame budget of this piece (0: none), and the frames this piece
  // has entered. Set budget after SccGcRootsBegin(At).
  int64_t budget, piece_frames;
  // Whether the next caller frame is the one blocked in a routine (spec
  // 3.3 case 2: its return address is regs->pc).
  bool blocked_next;
  // A negative control (GC_VERIFY=3): when set, save words are not applied.
  bool ignore_saves;
  // A one-entry cache of the last caller-frame lookup (return address ->
  // entry), used when pc_cache is set: a deep recursion repeats one return
  // address, and the lookup is a binary search over the unit's entries.
  // Set by the caller before SccGcRootsBegin; measured by GC_VERIFY.
  bool pc_cache;
  uint64_t cache_ra;
  const SccGcMapEntry* cache_entry;
  bool cache_slots_only;
  bool done;
  const char* error;
  int64_t n_frames;
  SccGcFrame cur;
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  // The frame's pair records (maps version 3; SccGcEntryPairs), checked when its frame event is
  // returned, and whether this walk reads them: SccGcRootsBegin(At) clears reads_pairs and only
  // SccGcRootsBeginPairs sets it (below).
  bool reads_pairs;
  uint64_t n_frame_pairs;
  const int64_t* frame_pair_words;
#endif
};

constexpr int kSccGcWalkRefused = -10;
// SccGcRootsNext: a new frame begins (cur, number n_frames - 1); *loc not
// set.
constexpr int kSccGcRootsFrame = 2;
// SccGcRootsNext: the frame budget is spent; the walk stands between two
// frames (SccGcRootsResumePoint). Calling SccGcRootsNext again goes on with
// a new budget of the same size.
constexpr int kSccGcRootsPaused = 3;

/* Starts the walk of the thread whose TCB is tcb and whose registers are
   regs (stopped at a safe point: running at a block-entry or ret entry, or
   blocked in a routine, regs->blocked). Returns 0, or kSccGcWalkRefused
   with it->error set: pc not in the unit or not a safe point, inside
   morestack's dynamic extent, malformed tables, sp or fp
   outside the stack. */
int SccGcRootsBegin(SccGcRootIter* it, const SccTcb* tcb,
                    SccGcThreadRegs* regs);

/* Starts a partial walk at `at` (from SccGcRootsResumePoint of an earlier
   piece of the walk of the same stopped thread, maybe changed: an rl[]
   entry may be kSccGcRlDone). regs is the thread's register block, as for
   SccGcRootsBegin; only its routine fields are not used. Returns 0, or
   kSccGcWalkRefused (the return address is not in the unit's code, or the
   unit's tables). */
int SccGcRootsBeginAt(SccGcRootIter* it, const SccTcb* tcb,
                      SccGcThreadRegs* regs, const SccGcResume* at);

/* Where the walk stands after kSccGcRootsPaused. */
void SccGcRootsResumePoint(const SccGcRootIter* it, SccGcResume* out);

/* The next event: 1 with *loc set (a root), kSccGcRootsFrame (a frame
   begins, before its roots), 0 at the end of the chain (fp = 0), or
   kSccGcWalkRefused with it->error set (a frame pointer, slot or save slot
   outside the thread's stack, a return address with no call entry, a
   register the format does not define, a derived pair in a register the walk
   does not read), or kSccGcRootsPaused. */
int SccGcRootsNext(SccGcRootIter* it, SccGcRootLoc* loc);

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
/* Frame pairs (DOMAINS): a domain pointer's (name, target) words in a frame, from the entry's pair
   records (maps version 3), which the gate recomputes. They are not root locations (no
   SccGcRootKind: the safe-point dump's switch in the trusted gctab_x64.cc lists every kind), but a
   per-frame list beside them.
   - The walk checks a frame's records when it returns the frame's event (kSccGcRootsFrame), before
     any of its roots: SccGcEntryPairs refusing (a version-2 unit in a DOMAINS image, a register
     outside the sixteen), a word Resolve refuses, a pair with one word in a register the walk does
     not read (a call entry's caller-saved register), a vector word, or a word whose register was
     dealt with already: the walk is refused. A pair with both words in registers the walk does
     not read is skipped, as a call entry's ordinary result roots are.
   - A frame with pairs in a walk that does not read them is refused ("frame pairs, and this walk
     does not read them"): a consumer that does not begin with SccGcRootsBeginPairs fails closed,
     never under-marks. SccGcRootsBegin and SccGcRootsBeginAt clear reads_pairs themselves (an
     iterator on the stack may hold anything), so the only way to read pairs is
     SccGcRootsBeginPairs. A partial walk (BeginAt) never reads them.
   - SccGcRootsFramePair resolves record i of the frame being listed, again (the same Resolve on the
     same state, so the same answer): only between the frame's event and its first root, before the
     frame's save words move reg_loc. Read every pair then; asked anywhere else it refuses the walk.
   - A pair name's bit 0 is SCOPED (the root word's tag bit; a pair record never carries a stack
     address). A target's bit 0 is clear (gctab_x64.cc's load pass). */
struct SccGcPairLoc {
  uint64_t* name_where;    // the name word (a slot, or the word a register's value lives in)
  uint64_t* target_where;  // the target word
  bool scoped;             // the name word's bit 0 in the record
  bool skipped;            // both words in registers a call entry does not read: nothing to read
  int64_t name_reg, name_off, target_reg, target_off;  // as SccGcRootLoc's reg and off
};
int SccGcRootsBeginPairs(SccGcRootIter* it, const SccTcb* tcb, SccGcThreadRegs* regs);
/* The frame being listed's pair records (0 between frames). */
uint64_t SccGcRootsFramePairCount(const SccGcRootIter* it);
/* Record i of the frame being listed: 1 with *out set, or kSccGcWalkRefused. */
int SccGcRootsFramePair(SccGcRootIter* it, uint64_t i, SccGcPairLoc* out);
#endif

#endif  // KRAKEN_EFI_GCROOTS_X64_H_
