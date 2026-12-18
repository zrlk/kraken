/*
 * Kraken EFI stub, x86-64: the GC table reader, the next safe points, the
 * safe-point dump and the boot self-check (gctab_x64.h).
 */
#include "gctab_x64.h"

#include "debug.h"
#include "gcroots_x64.h"
#include "rseq_x64.h"     // RseqDescVersionOk
#include "runtime_x64.h"  // SccTcb
#include "x64.h"          // Cpu, readgsqword

/* The absolute address of a relative descriptor word (the format's
   SCC_REL). */
static uint64_t Rel(const int64_t* word) {
  return reinterpret_cast<uint64_t>(word) + static_cast<uint64_t>(*word);
}

static const SccGcMapEntry* Entry(const SccGcUnit* u, uint64_t i) {
  return &u->maps->entries[i];
}

static const int64_t* Roots(const SccGcUnit* u) {
  return reinterpret_cast<const int64_t*>(Entry(u, u->maps->n_entries));
}

static const uint64_t* Nexts(const SccGcSuccs* s) {
  return reinterpret_cast<const uint64_t*>(&s->entries[s->n_entries]);
}

/* Root words: w = 4n + t for register n, w = 4o + 2 + t for
   the frame slot at signed byte offset o from the frame pointer; t = 0 a
   heap reference, 1 a stack address. */
static int64_t Mod4(int64_t w) { return ((w % 4) + 4) % 4; }
static bool RootIsSlot(int64_t w) { return Mod4(w) >= 2; }
static int RootTag(int64_t w) { return static_cast<int>(Mod4(w) & 1); }
static int64_t RootReg(int64_t w) { return w >> 2; }
static int64_t RootOff(int64_t w) { return (w - 2 - RootTag(w)) / 4; }
constexpr int64_t kVregBase = 64, kVlanes = 8;
static bool RegOk(int64_t n) {
  return (n >= 0 && n < 32) || (n >= kVregBase && n < kVregBase + kVlanes * 32);
}
static bool CalleeSaved(int64_t n) { return n == 3 || (n >= 12 && n <= 15); }
/* Save words (version 2): w = 64*off + n, n = w mod 64 (Euclidean). */
static int64_t SaveReg(int64_t w) { return ((w % 64) + 64) % 64; }
static int64_t SaveOff(int64_t w) { return (w - SaveReg(w)) / 64; }

/* ---------------------------------------------------------------------- */
/* Output helpers. Every line printed here stays under about 120 characters,
   so that it fits on one line of the screen. */

static void Hex(uint64_t v) {
  DisplayString("0x");
  DisplayUint64(v);
}

static void Dec(uint64_t v) {
  char buf[21];
  int i = 20;
  buf[i] = 0;
  do {
    buf[--i] = static_cast<char>('0' + v % 10);
    v /= 10;
  } while (v != 0);
  DisplayString(buf + i);
}

static void SignedHex(int64_t v) {
  if (v < 0) {
    DisplayString("-");
    Hex(static_cast<uint64_t>(0) - static_cast<uint64_t>(v));
  } else {
    DisplayString("+");
    Hex(static_cast<uint64_t>(v));
  }
}

/* ---------------------------------------------------------------------- */
/* The reader. */

/* Finding the descriptor (steps 1-4, scc_gc_find_desc): step 1 reads
   the granule word at the end of pc's granule, which must name the
   descriptor the loader recorded (the loader refuses a unit whose
   executable range is not whole granules, so the word is in the range).
   Nothing is read before the SccPcInUnitCode guard. */
int SccGcFindUnit(uint64_t pc, SccGcUnit* u) {
  if (!SccPcInUnitCode(pc)) return kSccGcNotInUnit;
  const SccGcDesc* d = gRawUnitCode.desc;
  const int64_t* w =
      reinterpret_cast<const int64_t*>((pc | (kSccGcGranule - 1)) - 7);
  if (Rel(w) != reinterpret_cast<uint64_t>(d)) return kSccGcRefused;
  if (d->magic != kSccGcMagic) return kSccGcRefused;
  if (d->version == 1) return kSccGcOldTables;
  if (!RseqDescVersionOk(d->version)) return kSccGcRefused;
  u->desc = d;
  u->text_start = Rel(&d->text_start);
  u->text_end = Rel(&d->text_end);
  if (pc < u->text_start || pc >= u->text_end) return kSccGcRefused;
  u->maps = reinterpret_cast<const SccGcMaps*>(Rel(&d->maps));
  u->succs = reinterpret_cast<const SccGcSuccs*>(Rel(&d->succs));
  if (u->maps->version != 2) return kSccGcOldTables;
  u->ms_start = d->ms_start != 0 ? Rel(&d->ms_start) : 0;
  u->ms_ret = d->ms_ret != 0 ? Rel(&d->ms_ret) : 0;
  return 0;
}

/* The entries with pt == pc - text_start: [*lo, *hi), at most 2
   (scc_gc_lookup). */
static void Lookup(const SccGcUnit* u, uint64_t pc, uint64_t* lo,
                   uint64_t* hi) {
  const SccGcMaps* m = u->maps;
  uint64_t off = pc - u->text_start;
  uint64_t a = 0, b = m->n_entries;
  while (a < b) {
    uint64_t mid = a + (b - a) / 2;
    if (Entry(u, mid)->pt < off) a = mid + 1; else b = mid;
  }
  *lo = a;
  while (b < m->n_entries && Entry(u, b)->pt == off && b - a < 2) b++;
  *hi = b;
}

bool SccGcIsMapKey(const SccGcUnit* u, uint64_t addr) {
  if (addr < u->text_start || addr >= u->text_end) return false;
  uint64_t lo, hi;
  Lookup(u, addr, &lo, &hi);
  return hi > lo;
}

enum class Ctx { kOwnPc, kBlockedInRoutine, kCallerFrame };

/* Whether entry x is well formed (the format's rules, and the checks in
   SccGcChooseEntry's comment, gctab_x64.h). */
static bool EntryOk(const SccGcUnit* u, const SccGcMapEntry* x) {
  const SccGcMaps* m = u->maps;
  uint64_t k = x->kind & kSccGcKindMask;
  if ((x->kind & ~(kSccGcKindMask | kSccGcFramelessBit)) != 0 ||
      k > kSccGcRet || x->first_root > m->n_roots ||
      x->n_roots > m->n_roots - x->first_root) {
    return false;
  }
  uint64_t n_saves = x->n_saves;
  uint64_t left = m->n_roots - x->first_root - x->n_roots;
  if (x->n_derived > left / 2 || n_saves > left - 2 * x->n_derived ||
      n_saves > kSccGcMaxSaves ||
      (n_saves != 0 && (x->kind & kSccGcFramelessBit) != 0)) {
    return false;
  }
  const int64_t* w = Roots(u) + x->first_root;
  if (k == kSccGcCall) {  // U5: no stack address in a register across a call
    for (uint64_t i = 0; i < x->n_roots; ++i) {
      if (!RootIsSlot(w[i]) && RootTag(w[i]) == 1 && CalleeSaved(RootReg(w[i]))) {
        return false;
      }
    }
  }
  // Every register a root or a derived pair's word names is one the reader
  // knows (RegOk: a general register, or a 64-bit lane of a vector register),
  // at every kind. And VR1 (the vector rule): no vector state is live across
  // a routine call, so a call or ret entry names no vector lane (register
  // number kVregBase and up). Lane roots are allowed only in block-entry
  // entries (a thread stopped at its own pc).
  for (uint64_t i = 0; i < x->n_roots + 2 * x->n_derived; ++i) {
    if (RootIsSlot(w[i])) continue;
    int64_t n = RootReg(w[i]);
    if (!RegOk(n)) return false;
    if ((k == kSccGcCall || k == kSccGcRet) && n >= kVregBase) return false;
  }
  for (uint64_t i = 0; i < x->n_derived; ++i) {
    int64_t d = w[x->n_roots + 2 * i], b = w[x->n_roots + 2 * i + 1];
    if (RootTag(d) != 0 || RootTag(b) != 0) return false;
    bool listed = false;
    for (uint64_t j = 0; j < x->n_roots && !listed; ++j) listed = w[j] == b;
    if (!listed) return false;
  }
  uint64_t seen = 0;
  for (uint64_t i = 0; i < n_saves; ++i) {
    int64_t s = w[x->n_roots + 2 * x->n_derived + i];
    int64_t n = SaveReg(s);
    if (!CalleeSaved(n) || (seen >> n & 1) != 0 || SaveOff(s) % 8 != 0) {
      return false;
    }
    seen |= uint64_t{1} << n;
  }
  return true;
}

/* The entry that applies at pc in context ctx (scc_gc_choose):
   1 with *e set (and *slots_only for a call entry), 0 when there is none
   (kOwnPc: not a safe point, drive; otherwise refuse), kSccGcRefused on a
   refusal of a malformed entry. Difference from the reference C: refusal is told
   apart from "none". Morestack's ret label has its own rootless, frameless
   kind-2 entry in the tables (scc emits it), like every
   other safe point; a unit without one has no safe point there. */
static int Choose(const SccGcUnit* u, uint64_t pc, Ctx ctx,
                  const SccGcMapEntry** e, bool* slots_only) {
  if (pc < u->text_start || pc >= u->text_end) return 0;
  uint64_t lo, hi;
  Lookup(u, pc, &lo, &hi);
  for (uint64_t i = lo; i < hi; i++) {
    const SccGcMapEntry* x = Entry(u, i);
    uint64_t k = x->kind & kSccGcKindMask;
    if (!EntryOk(u, x)) return kSccGcRefused;
    if (ctx == Ctx::kOwnPc && (k == kSccGcBlockEntry || k == kSccGcRet)) {
      *e = x;
      *slots_only = false;
      return 1;
    }
    if (ctx != Ctx::kOwnPc && k == kSccGcCall) {
      if ((x->kind & kSccGcFramelessBit) != 0) return kSccGcRefused;
      *e = x;
      *slots_only = true;
      return 1;
    }
  }
  return 0;
}

static bool InMsBody(const SccGcUnit* u, uint64_t pc) {
  return u->ms_start != 0 && pc >= u->ms_start && pc < u->ms_ret;
}

/* The morestack test (scc_gc_in_morestack): tests (a), (b) and (c).
   1 inside morestack's dynamic extent, 0 not, kSccGcRefused if the own
   pc's entries are refused. The chain walk is bounded (4096 frames) and
   stops at a frame pointer that is not 8-aligned. */
static int InMorestack(const SccGcUnit* u, uint64_t pc, uint64_t fp,
                       uint64_t sp) {
  if (u->ms_start == 0) return 0;
  if (InMsBody(u, pc)) return 1;  // (a)
  const SccGcMapEntry* e;
  bool slots_only;
  int c = Choose(u, pc, Ctx::kOwnPc, &e, &slots_only);
  if (c < 0) return c;
  if (c == 1 && (e->kind & kSccGcFramelessBit) != 0) {  // (b): only here
    uint64_t ra0 = *reinterpret_cast<const uint64_t*>(sp);
    if (InMsBody(u, ra0)) return 1;
  }
  for (int n = 0; fp != 0 && fp % 8 == 0 && n < 4096; ++n) {  // (c)
    const uint64_t* rec = reinterpret_cast<const uint64_t*>(fp);
    if (InMsBody(u, rec[1])) return 1;
    fp = rec[0];
  }
  return 0;
}

/* scc_gc_drive, with in_ms the morestack test's result. */
static int Drive(const SccGcUnit* u, uint64_t pc, bool in_ms, uint64_t* out,
                 int cap) {
  if (in_ms) {  // in morestack: one breakpoint at ms_ret
    if (cap < 1) return kSccGcCapTooSmall;
    out[0] = u->ms_ret;
    return 1;
  }
  const SccGcMapEntry* e;
  bool slots_only;
  int c = Choose(u, pc, Ctx::kOwnPc, &e, &slots_only);
  if (c < 0) return c;
  if (c == 1) {  // a safe point for a thread running at pc: stop here
    if (cap < 1) return kSccGcCapTooSmall;
    out[0] = pc;
    return 1;
  }
  const SccGcSuccs* s = u->succs;
  uint64_t off = pc - u->text_start;
  uint64_t a = 0, b = s->n_entries;  // the largest blk <= off
  while (a < b) {
    uint64_t mid = a + (b - a) / 2;
    if (s->entries[mid].blk <= off) a = mid + 1; else b = mid;
  }
  if (a == 0) return kSccGcNoBlock;  // before the first block: the trampolines
  const SccGcSuccsEntry* x = &s->entries[a - 1];
  if (x->n_next > 2 || x->first_next > s->n_next ||
      x->n_next > s->n_next - x->first_next) {
    return kSccGcRefused;
  }
  if (static_cast<uint64_t>(cap) < x->n_next) return kSccGcCapTooSmall;
  for (uint64_t i = 0; i < x->n_next; i++) {
    out[i] = u->text_start + Nexts(s)[x->first_next + i];
  }
  return static_cast<int>(x->n_next);
}

int SccNextSafePoints(uint64_t pc, uint64_t* out, int cap) {
  SccGcUnit u;
  int r = SccGcFindUnit(pc, &u);
  if (r < 0) return r;
  return Drive(&u, pc, InMsBody(&u, pc), out, cap);
}

int SccNextSafePointsForThread(uint64_t pc, uint64_t fp, uint64_t sp,
                               uint64_t* out, int cap) {
  SccGcUnit u;
  int r = SccGcFindUnit(pc, &u);
  if (r < 0) return r;
  int in_ms = InMorestack(&u, pc, fp, sp);
  if (in_ms < 0) return in_ms;
  return Drive(&u, pc, in_ms == 1, out, cap);
}

/* ---------------------------------------------------------------------- */
/* The dump. */

void SccGcRegsFromTcb(const SccTcb* tcb, SccGcThreadRegs* r) {
  const GprBlock& g = tcb->gprs;
  const uint64_t v[16] = {g.rax, g.rcx, g.rdx, g.rbx, g.rsp, g.rbp,
                          g.rsi, g.rdi, g.r8,  g.r9,  g.r10, g.r11,
                          g.r12, g.r13, g.r14, g.r15};
  for (int i = 0; i < 16; ++i) r->gpr[i] = v[i];
  r->pc = tcb->rip;
  r->blocked = false;
  r->routine = nullptr;
  r->routine_slot = 0;
  r->routine_args = 0;
}

static const char* const kRegNames[16] = {
    "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi",
    "r8",  "r9",  "r10", "r11", "r12", "r13", "r14", "r15"};

struct DumpCx {
  const SccTcb* tcb;
  uint64_t heap_lo, heap_hi;  // what this CPU's allocator handed out
  uint64_t text_start;
  uint64_t roots;
};

static bool InStack(const DumpCx* cx, uint64_t a, uint64_t bytes) {
  return a % 8 == 0 && a >= cx->tcb->stack_base &&
         a <= cx->tcb->stack_top && bytes <= cx->tcb->stack_top - a;
}

static void Pc(const DumpCx* cx, uint64_t pc) {
  Hex(pc);
  DisplayString(" (text+");
  Hex(pc - cx->text_start);
  DisplayString(")");
}

/* One root's value: its tag, and what it points into. */
static void Value(const DumpCx* cx, uint64_t v, int tag) {
  Hex(v);
  if (tag == 1) {
    DisplayString(" stack address");
    if (InStack(cx, v & ~uint64_t{7}, 8) && v < cx->tcb->stack_top) {
      DisplayString(": this thread's stack, base+");
      Hex(v - cx->tcb->stack_base);
      if (v % 8 == 0) {
        DisplayString(", word there ");
        Hex(*reinterpret_cast<const uint64_t*>(v));
      }
    } else {
      DisplayString(": NOT in this thread's stack [");
      Hex(cx->tcb->stack_base);
      DisplayString(", ");
      Hex(cx->tcb->stack_top);
      DisplayString(")");
    }
  } else {
    DisplayString(" heap reference");
    if (KRAKEN_IRM(v) % 8 == 0 && KRAKEN_IRM(v) >= cx->heap_lo + 8 && KRAKEN_IRM(v) < cx->heap_hi) {
      DisplayString(", header at -8: ");
      Hex(*reinterpret_cast<const uint64_t*>(KRAKEN_IRM(v) - 8));
    } else {
      DisplayString(", outside this CPU's allocated slab [");
      Hex(cx->heap_lo);
      DisplayString(", ");
      Hex(cx->heap_hi);
      DisplayString(")");
    }
  }
}

/* A value the tables do not tag (a routine argument): where it points. */
static void Target(const DumpCx* cx, uint64_t v) {
  Hex(v);
  if (v >= cx->tcb->stack_base && v < cx->tcb->stack_top) {
    DisplayString(": this thread's stack, base+");
    Hex(v - cx->tcb->stack_base);
    if (v % 8 == 0) {
      DisplayString(", word there ");
      Hex(*reinterpret_cast<const uint64_t*>(v));
    }
  } else if (KRAKEN_IRM(v) >= cx->heap_lo && KRAKEN_IRM(v) < cx->heap_hi) {
    DisplayString(": this CPU's allocated slab +");
    Hex(KRAKEN_IRM(v) - cx->heap_lo);
    if (KRAKEN_IRM(v) % 8 == 0 && KRAKEN_IRM(v) >= cx->heap_lo + 8) {
      DisplayString(", word at -8 (header if a base) ");
      Hex(*reinterpret_cast<const uint64_t*>(KRAKEN_IRM(v) - 8));
    } else {
      DisplayString(" (unaligned: inside an object; base unknown)");
    }
  } else {
    DisplayString(": not this thread's stack or this CPU's slab");
  }
}

static void Frame(const DumpCx* cx, int n, uint64_t pc,
                  const SccGcMapEntry* e, bool slots_only, uint64_t fp) {
  static const char* const kKind[3] = {"block entry (0)", "call (1)",
                                       "ret (2)"};
  DisplayString("gcdump: frame ");
  Dec(static_cast<uint64_t>(n));
  DisplayString(" pc ");
  Pc(cx, pc);
  DisplayString(" kind ");
  DisplayString(kKind[e->kind & kSccGcKindMask]);
  DisplayString((e->kind & kSccGcFramelessBit) ? " frameless" : " framed");
  DisplayString(" fp ");
  Hex(fp);
  DisplayString(" roots ");
  Dec(e->n_roots);
  if (slots_only) DisplayString(" (slots only)");
  DisplayString("\n");
}

/* Where a root word of a frame is, for the dump: a slot as fp+off (at a
   frameless entry sp-8+off, SccGcFrame::base), a register by name. */
static void Place(bool is_slot, int64_t reg, int64_t off, bool frameless) {
  if (is_slot) {
    DisplayString(frameless ? "slot sp-8" : "slot fp");
    SignedHex(off);
  } else if (reg >= 0 && reg < 16) {
    DisplayString("reg ");
    DisplayString(kRegNames[reg]);
  } else {
    DisplayString("reg ");
    Dec(static_cast<uint64_t>(reg));
  }
}

/* The dump is a walk of the root iterator (gcroots_x64.h), so that it
   lists exactly what a collector visits; refusals print the iterator's
   reason. */
int SccDumpSafePoint(const SccTcb* tcb, const SccGcThreadRegs* r) {
  DumpCx cx;
  cx.tcb = tcb;
  // The heap: what SccRtAlloc has handed out from this CPU's slab
  // (runtime_x64.cc). There is no other heap record; objects allocated on
  // another CPU are not recognised.
  cx.heap_lo = readgsqword(offsetof(Cpu, small_alloc_slab_start));
  cx.heap_hi = readgsqword(offsetof(Cpu, small_alloc_slab));
  cx.roots = 0;
  uint64_t pc = r->pc, fp = r->gpr[5], sp = r->gpr[4];
  DisplayString("gcdump: thread tcb ");
  Hex(reinterpret_cast<uint64_t>(tcb));
  DisplayString(" stack [");
  Hex(tcb->stack_base);
  DisplayString(", ");
  Hex(tcb->stack_top);
  DisplayString(") pc ");
  Hex(pc);
  DisplayString(" sp ");
  Hex(sp);
  DisplayString(" fp ");
  Hex(fp);
  DisplayString("\ngcdump: ");
  DisplayString(r->blocked ? "blocked in a routine at return address pc "
                             "(the caller's entry)\n"
                           : "running at pc (its own entry)\n");
  // Static: the dump runs on the unit's stack. One thread at a time
  // (debug).
  static SccGcRootIter it;
  static SccGcThreadRegs regs;
  regs = *r;
  int k = SccGcRootsBegin(&it, tcb, &regs);
  cx.text_start = it.unit.text_start;
  uint64_t pairs = 0, saves = 0;
  SccGcRootLoc l;
  while (k == 0 || k == 1 || k == kSccGcRootsFrame) {
    k = SccGcRootsNext(&it, &l);
    if (k == kSccGcRootsFrame) {
      const SccGcFrame& f = it.cur;
      Frame(&cx, static_cast<int>(it.n_frames - 1), f.pc, f.entry, f.slots_only, f.fp);
      uint64_t ns = f.entry->n_saves;
      const int64_t* w = SccGcRootWords(&it.unit) + f.entry->first_root +
                         f.entry->n_roots + 2 * f.entry->n_derived;
      for (uint64_t j = 0; j < ns; ++j) {
        int64_t reg, off;
        SccGcDecodeSave(w[j], &reg, &off);
        DisplayString("gcdump:   save: the caller's ");
        DisplayString(kRegNames[reg]);
        DisplayString(" is in slot fp");
        SignedHex(off);
        DisplayString("\n");
        ++saves;
      }
      continue;
    }
    if (k != 1) break;
    switch (l.kind) {
      case kSccGcRootRoutineArg:
        continue;  // printed after the frames, from r
      case kSccGcRootSlot:
        DisplayString(l.frameless ? "gcdump:   slot (frameless) sp-8" : "gcdump:   slot fp");
        SignedHex(l.off);
        DisplayString(" @");
        Hex(reinterpret_cast<uint64_t>(l.where));
        DisplayString(" = ");
        Value(&cx, *l.where, l.tag);
        break;
      case kSccGcRootReg:
        DisplayString("gcdump:   reg ");
        DisplayString(kRegNames[l.reg]);
        if (l.where < &regs.gpr[0] || l.where >= &regs.gpr[16]) {
          DisplayString(" (in a callee's save slot @");
          Hex(reinterpret_cast<uint64_t>(l.where));
          DisplayString(")");
        }
        DisplayString(" = ");
        Value(&cx, *l.where, l.tag);
        break;
      case kSccGcRootVector:
        DisplayString("gcdump:   reg xmm");
        Dec(static_cast<uint64_t>((l.reg - kVregBase) / kVlanes));
        DisplayString(" lane ");
        Dec(static_cast<uint64_t>((l.reg - kVregBase) % kVlanes));
        DisplayString(l.tag ? " (stack address)" : " (heap reference)");
        DisplayString(": vector registers are not passed to this dump");
        break;
      case kSccGcRootDerived:
        DisplayString("gcdump:   derived ");
        Place(l.reg < 0, l.reg, l.off, l.frameless);
        DisplayString(" = ");
        Hex(*l.where);
        DisplayString(", base ");
        Place(l.base_is_slot, l.base_reg, l.base_off, l.frameless);
        DisplayString(" = ");
        Hex(*l.base_where);
        DisplayString(", offset ");
        SignedHex(static_cast<int64_t>(*l.where - *l.base_where));
        DisplayString("\n");
        ++pairs;
        continue;  // a pair is not counted as a root
    }
    DisplayString("\n");
    ++cx.roots;
  }
  if (k < 0) {
    DisplayString("gcdump: REFUSED: ");
    DisplayString(it.error);
    DisplayString("\n");
    return -1;
  }
  int64_t frames = it.n_frames;
  DisplayString("gcdump: end of chain (fp = 0): frames ");
  Dec(static_cast<uint64_t>(frames));
  DisplayString(", roots ");
  Dec(cx.roots);
  DisplayString("\ngcdump: maps version 2: derived pairs ");
  Dec(pairs);
  DisplayString(", save words ");
  Dec(saves);
  DisplayString("\n");
  if (r->blocked) {
    DisplayString("gcdump: blocked in routine ");
    DisplayString(r->routine != nullptr ? r->routine : "(unknown)");
    DisplayString(" (slot ");
    Dec(static_cast<uint64_t>(r->routine_slot));
    DisplayString("): the caller's live values are in the frame slots and\n"
                  "gcdump:   callee-saved registers listed above (maps "
                  "version 2);\n");
    DisplayString("gcdump:   the routine's own references are kernel-held "
                  "(platform 3.3)\n");
    static const int kArgRegs[6] = {7, 6, 2, 1, 8, 9};  // rdi rsi rdx rcx r8 r9
    DisplayString("gcdump: routine arguments (kernel-held, not in the "
                  "tables):\n");
    for (int i = 0; i < r->routine_args && i < 6; ++i) {
      DisplayString("gcdump:   routine argument ");
      Dec(static_cast<uint64_t>(i));
      DisplayString(" ");
      DisplayString(kRegNames[kArgRegs[i]]);
      DisplayString(" = ");
      Target(&cx, r->gpr[kArgRegs[i]]);
      DisplayString("\n");
    }
  }
  return frames;
}

/* ---------------------------------------------------------------------- */
/* The self-check. */

/* VR1's rule and the register check in EntryOk on synthetic entries (no
   unit emits a lane root today, so a real unit cannot show the refusal):
   one entry with the given roots and derived pairs at each kind, against
   the answer EntryOk must give. Returns the number of wrong answers. */
static uint64_t Vr1EntryRuleFails() {
  // The maps image: the header (version, N = 1, R), one
  // entry (pt, kind, n_roots, first_root = 0, n_derived, n_saves = 0), then
  // the root words (the roots, then each derived pair: derived, base).
  static_assert(sizeof(SccGcMaps) == 3 * 8 && sizeof(SccGcMapEntry) == 6 * 8);
  alignas(8) static uint64_t img[3 + 6 + 3];
  struct Case {
    uint64_t n_roots, n_derived;
    int64_t words[3];
    bool ok[3];  // block entry, call, ret
  };
  constexpr int64_t kLane0 = kVregBase, kTop = kVregBase + kVlanes * 32 - 1;
  const Case cases[] = {
      {1, 0, {4 * kLane0}, {true, false, false}},          // lane 0 of v0, a heap reference
      {1, 0, {4 * 3}, {true, true, true}},                 // rbx
      {1, 0, {4 * kTop}, {true, false, false}},            // the last lane of v31
      {1, 0, {4 * (kTop + 1)}, {false, false, false}},     // past the last lane
      {1, 0, {4 * 40}, {false, false, false}},             // between the general registers and the lanes
      {1, 0, {4 * kLane0 + 1}, {true, false, false}},      // a lane holding a stack address (tag 1)
      {1, 1, {4 * 3, 4 * kLane0, 4 * 3}, {true, false, false}},  // derived word in a lane, base rbx
  };
  SccGcUnit fu = {};
  fu.maps = reinterpret_cast<const SccGcMaps*>(img);
  uint64_t fails = 0;
  const uint64_t kinds[] = {kSccGcBlockEntry, kSccGcCall, kSccGcRet};
  for (const Case& c : cases) {
    uint64_t n_words = c.n_roots + 2 * c.n_derived;
    for (uint64_t ki = 0; ki < 3; ++ki) {
      img[0] = 2;
      img[1] = 1;
      img[2] = n_words;
      img[3] = 0;
      img[4] = kinds[ki];
      img[5] = c.n_roots;
      img[6] = 0;
      img[7] = c.n_derived;
      img[8] = 0;
      for (uint64_t i = 0; i < 3; ++i) img[9 + i] = i < n_words ? static_cast<uint64_t>(c.words[i]) : 0;
      if (EntryOk(&fu, Entry(&fu, 0)) != c.ok[ki]) ++fails;
    }
  }
  return fails;
}

bool SccGcSelfCheck() {
  if (gRawUnitCode.desc == nullptr) {
    DisplayString("gc tables: no unit loaded, nothing checked\n");
    return false;
  }
  SccGcUnit u;
  uint64_t lo = gRawUnitCode.code_lo, hi = gRawUnitCode.code_hi;
  uint64_t fails = 0;
  int f = SccGcFindUnit(Rel(&gRawUnitCode.desc->text_start), &u);
  if (f == kSccGcOldTables) {
    DisplayString("gc tables: self-check FAILED: tables from an older "
                  "compiler: recompile the unit\n");
    return false;
  }
  if (f != 0) {
    DisplayString("gc tables: self-check FAILED: the descriptor is refused\n");
    return false;
  }
  constexpr uint64_t kMaxSeen = 8192;
  static bool seen[kMaxSeen];
  uint64_t n_entries = u.maps->n_entries;
  uint64_t pcs = 0, trampolines = 0, here = 0, driven = 0, to_ms = 0,
           dead = 0, returned = 0, distinct = 0;
  for (uint64_t pc = u.text_start; pc < u.text_end; ++pc) {
    ++pcs;
    if (!SccPcInUnitCode(pc)) ++fails;
    uint64_t out[2];
    int n = SccNextSafePoints(pc, out, 2);
    if (n == kSccGcNoBlock) {
      // Allowed only before the first block entry (the trampolines).
      if (u.succs->n_entries != 0 &&
          pc - u.text_start >= u.succs->entries[0].blk) {
        ++fails;
      }
      ++trampolines;
      continue;
    }
    if (n < 0) {
      ++fails;
      continue;
    }
    if (n == 0) ++dead;
    else if (InMsBody(&u, pc)) ++to_ms;
    else if (n == 1 && out[0] == pc) ++here;
    else ++driven;
    for (int i = 0; i < n; ++i) {
      ++returned;
      uint64_t a = out[i];
      if (a < u.text_start || a >= u.text_end) {
        ++fails;
      } else if (!SccGcIsMapKey(&u, a)) {
        ++fails;
      } else {
        uint64_t l, h;
        Lookup(&u, a, &l, &h);
        if (l < kMaxSeen && !seen[l]) {
          seen[l] = true;
          ++distinct;
        }
      }
    }
  }
  // The guard: false outside the executable range.
  if (SccPcInUnitCode(reinterpret_cast<uint64_t>(&SccPcInUnitCode))) ++fails;
  if (SccPcInUnitCode(hi) || SccPcInUnitCode(lo - 1)) ++fails;
  uint64_t out[2];
  if (SccNextSafePoints(reinterpret_cast<uint64_t>(&SccPcInUnitCode), out,
                        2) != kSccGcNotInUnit) {
    ++fails;
  }
  DisplayString("gc tables: text [");
  Hex(u.text_start);
  DisplayString(", ");
  Hex(u.text_end);
  DisplayString("), ");
  Dec(n_entries);
  DisplayString(" maps, ");
  Dec(u.succs->n_entries);
  DisplayString(" blocks\ngc tables: ");
  Dec(pcs);
  DisplayString(" pcs (every byte): ");
  Dec(trampolines);
  DisplayString(" before the first block (refused), ");
  Dec(here);
  DisplayString(" at a safe point, ");
  Dec(driven);
  DisplayString(" driven,\ngc tables: ");
  Dec(to_ms);
  DisplayString(" in morestack (-> ms_ret), ");
  Dec(dead);
  DisplayString(" dead ends; ");
  Dec(returned);
  DisplayString(" safe points returned, ");
  Dec(distinct);
  uint64_t vr1 = Vr1EntryRuleFails();
  fails += vr1;
  DisplayString(" distinct map keys,\ngc tables: VR1 (no lane root at a call or ret entry) and "
                "known registers, on 21 synthetic entries: ");
  DisplayString(vr1 == 0 ? "ok" : "WRONG");
  DisplayString("\ngc tables: self-check failures ");
  Dec(fails);
  DisplayString("\n");
  return fails == 0;
}

/* ---------------------------------------------------------------------- */
/* The reader's internals, for the root iterator (gcroots_x64.h): thin
   wrappers over the static functions above. */

int SccGcChooseEntry(const SccGcUnit* u, uint64_t pc, SccGcChooseCtx ctx,
                     const SccGcMapEntry** e, bool* slots_only) {
  Ctx c = ctx == kSccGcAtOwnPc            ? Ctx::kOwnPc
          : ctx == kSccGcBlockedInRoutine ? Ctx::kBlockedInRoutine
                                          : Ctx::kCallerFrame;
  return Choose(u, pc, c, e, slots_only);
}

int SccGcInMorestack(const SccGcUnit* u, uint64_t pc, uint64_t fp,
                     uint64_t sp) {
  return InMorestack(u, pc, fp, sp);
}

const int64_t* SccGcRootWords(const SccGcUnit* u) { return Roots(u); }

bool SccGcCalleeSaved(int64_t n) { return CalleeSaved(n); }

void SccGcDecodeSave(int64_t w, int64_t* reg, int64_t* off) {
  *reg = SaveReg(w);
  *off = SaveOff(w);
}

void SccGcDecodeRoot(int64_t w, SccGcRootWord* out) {
  out->is_slot = RootIsSlot(w);
  out->tag = RootTag(w);
  out->reg = out->is_slot ? -1 : RootReg(w);
  out->off = out->is_slot ? RootOff(w) : 0;
  out->reg_ok = out->is_slot || RegOk(out->reg);
}

#if KRAKEN_SCHED_DRIVE
/* SCHED_DRIVE's successors of a stop (gctab_x64.h). After every other line,
   so that a build without it keeps this object byte for byte. */
int SccBlockSuccessors(uint64_t pc, uint64_t sp, uint64_t* out, int cap) {
  SccGcUnit u;
  int r = SccGcFindUnit(pc, &u);
  if (r < 0) return r;
  const SccGcMapEntry* e;
  bool slots_only;
  int c = Choose(&u, pc, Ctx::kOwnPc, &e, &slots_only);
  if (c < 0) return c;
  if (c == 0) return kSccGcRefused;
  const SccGcSuccs* s = u.succs;
  const uint64_t off = pc - u.text_start;
  uint64_t a = 0, b = s->n_entries;  // the block entry at off, if any
  while (a < b) {
    uint64_t mid = a + (b - a) / 2;
    if (s->entries[mid].blk < off) a = mid + 1; else b = mid;
  }
  if (a < s->n_entries && s->entries[a].blk == off) {
    const SccGcSuccsEntry* x = &s->entries[a];
    if (x->n_next > 2 || x->first_next > s->n_next || x->n_next > s->n_next - x->first_next) {
      return kSccGcRefused;
    }
    if (static_cast<uint64_t>(cap) < x->n_next) return kSccGcCapTooSmall;
    for (uint64_t i = 0; i < x->n_next; i++) out[i] = u.text_start + Nexts(s)[x->first_next + i];
    return static_cast<int>(x->n_next);
  }
  if ((e->kind & kSccGcKindMask) != kSccGcRet) return kSccGcRefused;
  const uint64_t ra = *reinterpret_cast<const uint64_t*>(sp);
  if (!SccPcInUnitCode(ra)) return 0;
  // The return address is the next stop only when it is a safe
  // point for a thread AT it (Ctx::kOwnPc). Some are listed only for the
  // frame walk: the grow stub's return from morestack (.xN after `call
  // scc_rt_morestack`, which a stop at ms_ret returns to) is not one, and
  // arming it made DriveStop's check fail. For those, the stops a thread at
  // ra reaches next, as SccNextSafePoints gives (after the ret the thread
  // is in its caller's frame, inside morestack only if ra is in its body).
  SccGcUnit v;
  r = SccGcFindUnit(ra, &v);
  if (r < 0) return r;
  c = Choose(&v, ra, Ctx::kOwnPc, &e, &slots_only);
  if (c < 0) return c;
  if (c == 0) return Drive(&v, ra, InMsBody(&v, ra), out, cap);
  if (cap < 1) return kSccGcCapTooSmall;
  out[0] = ra;
  return 1;
}
#endif
