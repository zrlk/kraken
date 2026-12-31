/*
 * Kraken EFI stub, x86-64: the root locations of a stopped thread
 * (gcroots_x64.h).
 */
#include "gcroots_x64.h"

#include "runtime_x64.h"  // SccTcb, kSccRtPrint

uint32_t SccGcRoutineRefArgs(int slot) {
  return slot == kSccRtPrint ? 1u : 0u;  // print(pointer, length)
}

static bool InStack(const SccTcb* tcb, uint64_t a, uint64_t bytes) {
  return a % 8 == 0 && a >= tcb->stack_base && a <= tcb->stack_top &&
         bytes <= tcb->stack_top - a;
}

static int Refuse(SccGcRootIter* it, const char* why) {
  it->error = why;
  it->done = true;
  return kSccGcWalkRefused;
}

/* Makes a frame the one being listed. Only that frame is kept: the walk
   streams frames, so it has no frame limit. */
static void Enter(SccGcRootIter* it, uint64_t pc, uint64_t fp,
                  const SccGcMapEntry* e, bool slots_only, bool own,
                  uint64_t base) {
  it->cur = {pc, fp, e, slots_only, base};
  ++it->n_frames;
  ++it->piece_frames;
  it->entry = e;
  it->slots_only = slots_only;
  it->own_frame = own;
  it->frame_told = false;
  it->next_root = 0;
  it->next_pair = 0;
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  it->n_frame_pairs = 0;
  it->frame_pair_words = nullptr;
#endif
}

/* The caller of the frame whose record is at fp: up_fp = [fp],
   and up_ra = [fp + 8] unless up_fp is 0 (the outermost frame, whose
   record may be just below the stack's top word: AllocThread starts a
   thread at rsp = stack_top - 8, at a return address word of 0). A
   caller's record lies above its callee's: an up_fp at or below fp, or
   not 8-aligned, is refused, so the walk ends in at most
   (stack_top - fp) / 8 frames whatever the unit wrote there. */
static int Up(SccGcRootIter* it, uint64_t fp) {
  if (!InStack(it->tcb, fp, 8)) return Refuse(it, "fp outside this thread's stack");
  it->up_fp = reinterpret_cast<const uint64_t*>(fp)[0];
  if (it->up_fp == 0) return 0;
  if (it->up_fp <= fp || it->up_fp % 8 != 0) return Refuse(it, "the frame chain does not rise");
  if (!InStack(it->tcb, fp, 16)) {
    return Refuse(it, "the return address above fp is outside this thread's stack");
  }
  it->up_ra = reinterpret_cast<const uint64_t*>(fp)[1];
  return 0;
}

int SccGcRootsBegin(SccGcRootIter* it, const SccTcb* tcb,
                    SccGcThreadRegs* regs) {
  it->tcb = tcb;
  it->regs = regs;
  it->routine_args = 0;
  it->entry = nullptr;
  it->done = false;
  it->error = nullptr;
  it->n_frames = 0;
  it->budget = 0;
  it->piece_frames = 0;
  it->blocked_next = false;
  it->cache_ra = 0;
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  it->reads_pairs = false;  // SccGcRootsBeginPairs sets it, after this
  it->n_frame_pairs = 0;
  it->frame_pair_words = nullptr;
#endif
  for (int r = 0; r < 16; ++r) it->reg_loc[r] = &regs->gpr[r];
  uint64_t pc = regs->pc, fp = regs->gpr[5], sp = regs->gpr[4];
  int f = SccGcFindUnit(pc, &it->unit);
  if (f < 0) {
    return Refuse(it, f == kSccGcNotInUnit ? "pc is not in the loaded unit's code"
                      : f == kSccGcOldTables
                          ? "tables from an older compiler: recompile the unit"
                          : "the unit's tables (granule word or entries)");
  }
  if (regs->blocked) {
    // Blocked in a routine: the first frame is the caller's, at return address
    // pc, with the thread's own fp (SccGcRootsNext); then the routine's
    // reference arguments come first.
    it->up_fp = fp;
    it->up_ra = pc;
    it->blocked_next = true;
    it->routine_args = SccGcRoutineRefArgs(regs->routine_slot) &
                       ((1u << regs->routine_args) - 1);
    return 0;
  }
  // Not blocked: a thread running at its own pc.
  const SccGcUnit* u = &it->unit;
  int in_ms = SccGcInMorestack(u, pc, fp, sp);
  if (in_ms < 0) return Refuse(it, "the tables (malformed)");
  if (in_ms != 0 && pc != u->ms_ret) {
    return Refuse(it, "inside morestack's dynamic extent; drive it to ms_ret first");
  }
  const SccGcMapEntry* e;
  bool slots_only = false;
  int c = SccGcChooseEntry(u, pc, kSccGcAtOwnPc, &e, &slots_only);
  if (c < 0) return Refuse(it, "the tables (malformed)");
  if (c == 0) {
    return Refuse(it, "pc is not a safe point for a running thread; drive it");
  }
  // A frameless entry's slots are relative to the record the prologue will
  // build at sp - 8 (SccGcFrame::base).
  bool frameless = (e->kind & kSccGcFramelessBit) != 0;
  Enter(it, pc, fp, e, slots_only, true, frameless ? sp - 8 : fp);
  if (frameless) {
    // A frameless entry: the return address at [sp], fp unchanged. Read
    // only if there is a caller frame.
    it->up_fp = fp;
    if (fp != 0) {
      if (!InStack(tcb, sp, 8)) return Refuse(it, "sp outside this thread's stack");
      it->up_ra = *reinterpret_cast<const uint64_t*>(sp);
    }
    return 0;
  }
  return Up(it, fp) < 0 ? kSccGcWalkRefused : 0;
}

int SccGcRootsBeginAt(SccGcRootIter* it, const SccTcb* tcb,
                      SccGcThreadRegs* regs, const SccGcResume* at) {
  it->tcb = tcb;
  it->regs = regs;
  it->routine_args = 0;
  it->entry = nullptr;
  it->done = false;
  it->error = nullptr;
  it->n_frames = at->frame;
  it->budget = 0;
  it->piece_frames = 0;
  it->blocked_next = false;  // a piece never stops before frame 0
  it->cache_ra = 0;
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  it->reads_pairs = false;  // a partial walk never reads frame pairs
  it->n_frame_pairs = 0;
  it->frame_pair_words = nullptr;
#endif
  for (int r = 0; r < 16; ++r) it->reg_loc[r] = at->rl[r];
  int f = SccGcFindUnit(at->ra, &it->unit);
  if (f == kSccGcOldTables) {
    return Refuse(it, "tables from an older compiler: recompile the unit");
  }
  if (f < 0) {
    return Refuse(it, "a resume point whose return address is not in the unit's code");
  }
  // SccGcRootsNext goes on to the caller frame at (fp, ra) (the frame
  // record's step), as after the frame below it.
  it->up_fp = at->fp;
  it->up_ra = at->ra;
  return 0;
}

void SccGcRootsResumePoint(const SccGcRootIter* it, SccGcResume* out) {
  out->fp = it->up_fp;
  out->ra = it->up_ra;
  out->frame = it->n_frames;
  for (int r = 0; r < 16; ++r) out->rl[r] = it->reg_loc[r];
}

/* Where root word w of the frame being listed is: 1 with *where and
   *kind set, 0 if this entry does not read it (a call entry's register
   that is not callee-saved),
   or a refusal. A slot is at the frame's base plus its offset
   (SccGcFrame::base). Refused: a slot at a ret entry (the frame is gone),
   and a slot below 16 at a frameless entry (it would name the record the
   prologue has not built yet, or the frame below it). */
static int Resolve(SccGcRootIter* it, int64_t w, uint64_t** where,
                   SccGcRootKind* kind, SccGcRootWord* r) {
  SccGcDecodeRoot(w, r);
  const SccGcFrame& fr = it->cur;
  if (r->is_slot) {
    if ((fr.entry->kind & kSccGcKindMask) == kSccGcRet) {
      return Refuse(it, "a slot root at a ret entry");
    }
    if ((fr.entry->kind & kSccGcFramelessBit) != 0 && r->off < 16) {
      return Refuse(it, "a slot root below 16 at a frameless entry");
    }
    uint64_t a = fr.base + static_cast<uint64_t>(r->off);
    if (!InStack(it->tcb, a, 8)) return Refuse(it, "a slot outside this thread's stack");
    *kind = kSccGcRootSlot;
    *where = reinterpret_cast<uint64_t*>(a);
    return 1;
  }
  if (!r->reg_ok) return Refuse(it, "a register number the format does not define");
  if (it->slots_only) {
    // A call entry: the callee-saved registers, where the walk
    // says they are.
    if (!SccGcCalleeSaved(r->reg)) return 0;
    *kind = kSccGcRootReg;
    *where = it->reg_loc[r->reg];
    return 1;
  }
  if (r->reg < 16) {
    *kind = kSccGcRootReg;
    *where = it->reg_loc[r->reg];
    return 1;
  }
  if (r->reg < 32) return Refuse(it, "a register that is not an x86-64 register");
  *kind = kSccGcRootVector;
  *where = nullptr;
  return 1;
}

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
/* Record w = (name, target) of the frame being listed (gcroots_x64.h, frame pairs). */
static int ResolvePair(SccGcRootIter* it, const int64_t* w, SccGcPairLoc* p) {
  *p = {};
  SccGcRootKind nk, tk;
  SccGcRootWord n, t;
  int cn = Resolve(it, w[0], &p->name_where, &nk, &n);
  if (cn < 0) return cn;
  int ct = Resolve(it, w[1], &p->target_where, &tk, &t);
  if (ct < 0) return ct;
  if (cn == 0 && ct == 0) {  // both in registers a call entry does not read, as its result roots
    p->skipped = true;
    return 1;
  }
  if (cn == 0 || ct == 0) return Refuse(it, "a pair with one word in a register the walk does not read");
  if (nk == kSccGcRootVector || tk == kSccGcRootVector) return Refuse(it, "a pair word in a vector register");
  if (p->name_where == kSccGcRlDone || p->target_where == kSccGcRlDone) {
    return Refuse(it, "a pair word whose register was dealt with already");
  }
  p->scoped = n.tag != 0;
  p->name_reg = n.reg;
  p->name_off = n.off;
  p->target_reg = t.reg;
  p->target_off = t.off;
  return 1;
}

/* The frame's pair records, checked when its frame event is returned (gcroots_x64.h). */
static int FramePairsCheck(SccGcRootIter* it) {
  uint64_t n = 0;
  const int64_t* w = nullptr;
  if (SccGcEntryPairs(&it->unit, it->entry, &n, &w) != 0) {
    return Refuse(it, "a frame's pair records the walk cannot use (gctab_x64.h, SccGcEntryPairs)");
  }
  it->n_frame_pairs = n;
  it->frame_pair_words = w;
  if (n == 0) return 0;
  if (!it->reads_pairs) return Refuse(it, "frame pairs, and this walk does not read them");
  for (uint64_t i = 0; i < n; ++i) {
    SccGcPairLoc p;
    if (int c = ResolvePair(it, w + 2 * i, &p); c < 0) return c;
  }
  return 0;
}
#endif

int SccGcRootsNext(SccGcRootIter* it, SccGcRootLoc* loc) {
  for (;;) {
    if (it->done) return it->error != nullptr ? kSccGcWalkRefused : 0;
    if (it->routine_args != 0) {
      static const int kArgRegs[6] = {7, 6, 2, 1, 8, 9};  // rdi rsi rdx rcx r8 r9
      int i = __builtin_ctz(it->routine_args);
      it->routine_args &= it->routine_args - 1;
      *loc = {};
      loc->kind = kSccGcRootRoutineArg;
      loc->frame = -1;
      loc->pc = it->regs->pc;
      loc->fp = it->regs->gpr[5];
      loc->reg = kArgRegs[i];
      loc->where = it->reg_loc[kArgRegs[i]];
      return 1;
    }
    const SccGcMapEntry* e = it->entry;
    if (e != nullptr) {
      if (!it->frame_told) {
        it->frame_told = true;
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
        if (FramePairsCheck(it) < 0) return kSccGcWalkRefused;
#endif
        return kSccGcRootsFrame;
      }
      const SccGcFrame& fr = it->cur;
      const int64_t* w = SccGcRootWords(&it->unit) + e->first_root;
      *loc = {};
      loc->frame = static_cast<int>(it->n_frames - 1);
      loc->pc = fr.pc;
      loc->fp = fr.fp;
      loc->frameless = (e->kind & kSccGcFramelessBit) != 0;
      SccGcRootWord r;
      if (it->next_root < e->n_roots) {
        int c = Resolve(it, w[it->next_root++], &loc->where, &loc->kind, &r);
        if (c <= 0) {
          if (c < 0) return c;
          continue;
        }
        loc->tag = r.tag;
        loc->reg = r.reg;
        loc->off = r.off;
        loc->rl_done = loc->kind == kSccGcRootReg && loc->where == kSccGcRlDone;
        return 1;
      }
      if (it->next_pair < e->n_derived) {
        uint64_t i = e->n_roots + 2 * it->next_pair++;
        SccGcRootKind dk, bk;
        SccGcRootWord b;
        int c = Resolve(it, w[i], &loc->where, &dk, &r);
        if (c < 0) return c;
        int cb = Resolve(it, w[i + 1], &loc->base_where, &bk, &b);
        if (cb < 0) return cb;
        if (c == 0 || cb == 0 || dk == kSccGcRootVector || bk == kSccGcRootVector) {
          return Refuse(it, "a derived pair in a register the walk does not read");
        }
        loc->rl_done = (dk == kSccGcRootReg && loc->where == kSccGcRlDone) ||
                       (bk == kSccGcRootReg && loc->base_where == kSccGcRlDone);
        loc->kind = kSccGcRootDerived;
        loc->tag = 0;
        loc->reg = r.reg;
        loc->off = r.off;
        loc->base_is_slot = b.is_slot;
        loc->base_reg = b.reg;
        loc->base_off = b.off;
        return 1;
      }
      // The frame's roots are done: its save words now say where its
      // caller's callee-saved registers are (version 2).
      uint64_t n_saves = it->ignore_saves ? 0 : e->n_saves;
      for (uint64_t j = 0; j < n_saves; ++j) {
        int64_t reg, off;
        SccGcDecodeSave(w[e->n_roots + 2 * e->n_derived + j], &reg, &off);
        uint64_t a = fr.fp + static_cast<uint64_t>(off);
        if (!InStack(it->tcb, a, 8)) return Refuse(it, "a save slot outside this thread's stack");
        it->reg_loc[reg] = reinterpret_cast<uint64_t*>(a);
      }
      it->entry = nullptr;
    }
    // On to the caller (through the frame record): a call entry.
    if (it->up_fp == 0) {
      it->done = true;
      return 0;
    }
    if (it->budget > 0 && it->piece_frames >= it->budget) {
      // The piece's budget is spent: stop between the two frames. Called
      // again, the walk goes on with a new budget.
      it->piece_frames = 0;
      return kSccGcRootsPaused;
    }
    uint64_t fp = it->up_fp, ra = it->up_ra;
    if (!InStack(it->tcb, fp, 8)) return Refuse(it, "fp outside this thread's stack");
    bool blocked = it->blocked_next;
    it->blocked_next = false;
    const SccGcMapEntry* ce;
    bool slots_only = false;
    int c;
    if (it->pc_cache && !blocked && ra == it->cache_ra) {
      // The same return address as the last caller frame: the same entry.
      ce = it->cache_entry;
      slots_only = it->cache_slots_only;
      c = 1;
    } else {
      c = SccPcInUnitCode(ra)
              ? SccGcChooseEntry(&it->unit, ra,
                                 blocked ? kSccGcBlockedInRoutine
                                         : kSccGcCallerFrame,
                                 &ce, &slots_only)
              : 0;
      if (c == 1 && !blocked) {
        it->cache_ra = ra;
        it->cache_entry = ce;
        it->cache_slots_only = slots_only;
      }
    }
    if (c < 0) return Refuse(it, "a return address: the tables (malformed)");
    if (c == 0) return Refuse(it, "a return address with no call entry");
    Enter(it, ra, fp, ce, slots_only, false, fp);
    if (Up(it, fp) < 0) return kSccGcWalkRefused;
  }
}

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
int SccGcRootsBeginPairs(SccGcRootIter* it, const SccTcb* tcb, SccGcThreadRegs* regs) {
  const int r = SccGcRootsBegin(it, tcb, regs);
  it->reads_pairs = true;
  return r;
}

uint64_t SccGcRootsFramePairCount(const SccGcRootIter* it) {
  return it->entry != nullptr && it->frame_told ? it->n_frame_pairs : 0;
}

int SccGcRootsFramePair(SccGcRootIter* it, uint64_t i, SccGcPairLoc* out) {
  *out = {};
  if (it->done) return kSccGcWalkRefused;
  if (it->entry == nullptr || !it->frame_told || it->next_root != 0 || it->next_pair != 0 ||
      i >= it->n_frame_pairs) {
    return Refuse(it, "a frame pair read out of place (after the frame's first root, or past its last)");
  }
  return ResolvePair(it, it->frame_pair_words + 2 * i, out) < 0 ? kSccGcWalkRefused : 1;
}
#endif
