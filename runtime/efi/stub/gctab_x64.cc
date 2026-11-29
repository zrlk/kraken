/*
 * Kraken EFI stub, x86-64: the GC table reader, the next safe points, the
 * safe-point dump and the boot self-check (gctab_x64.h).
 */
#include "gctab_x64.h"

#include "debug.h"
#include "runtime_x64.h"  // SccTcb
#include "x64.h"          // Cpu, readgsqword

/* The absolute address of a relative descriptor word (spec section 2,
   SCC_REL). */
static uint64_t Rel(const int64_t* word) {
  return reinterpret_cast<uint64_t>(word) + static_cast<uint64_t>(*word);
}

static const int64_t* Roots(const SccGcMaps* m) {
  return reinterpret_cast<const int64_t*>(&m->entries[m->n_entries]);
}

static const uint64_t* Nexts(const SccGcSuccs* s) {
  return reinterpret_cast<const uint64_t*>(&s->entries[s->n_entries]);
}

/* Root words (section 3.2): w = 4n + t for register n, w = 4o + 2 + t for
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

/* ---------------------------------------------------------------------- */
/* Output helpers. Every line printed here stays under about 120 characters:
   DisplayChars (debug.cc) sends a character to the serial port twice where
   the line wraps on the screen. */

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
/* The loaded unit (the record and SccPcInUnitCode: stub_x64.cc). */

uint64_t SccGcFindDescInSegment(uint64_t seg, uint64_t len, uint64_t code_lo,
                                uint64_t code_hi, const SccGcDesc** found) {
  uint64_t n = 0;
  uint64_t a = (seg + 7) & ~uint64_t{7};
  for (; a + sizeof(SccGcDesc) <= seg + len; a += 8) {
    const SccGcDesc* d = reinterpret_cast<const SccGcDesc*>(a);
    if (d->magic != kSccGcMagic || d->version != 1) continue;
    uint64_t ts = Rel(&d->text_start), te = Rel(&d->text_end);
    if (ts < code_lo || ts >= te || te > code_hi) continue;
    *found = d;
    ++n;
  }
  return n;
}

/* ---------------------------------------------------------------------- */
/* The reader. */

/* Spec section 1 steps 2-4 and scc_gc_find_desc (section 3.6), on the
   descriptor the loader recorded. Difference from the spec's C: step 1 (the
   granule word) is the loader's scan (SccGcFindDescInSegment) for a text
   that is not whole granules, which is every raw unit today; for a text of
   whole granules the granule word is read and must name the recorded
   descriptor. Nothing is read before the SccPcInUnitCode guard. */
int SccGcFindUnit(uint64_t pc, SccGcUnit* u) {
  if (!SccPcInUnitCode(pc)) return kSccGcNotInUnit;
  const SccGcDesc* d = gRawUnitCode.desc;
  uint64_t lo = gRawUnitCode.code_lo, hi = gRawUnitCode.code_hi;
  if (lo % kSccGcGranule == 0 && (hi - lo) % kSccGcGranule == 0) {
    const int64_t* w =
        reinterpret_cast<const int64_t*>((pc | (kSccGcGranule - 1)) - 7);
    if (Rel(w) != reinterpret_cast<uint64_t>(d)) return kSccGcRefused;
  }
  if (d->magic != kSccGcMagic || d->version != 1) return kSccGcRefused;
  u->desc = d;
  u->text_start = Rel(&d->text_start);
  u->text_end = Rel(&d->text_end);
  if (pc < u->text_start || pc >= u->text_end) return kSccGcRefused;
  u->maps = reinterpret_cast<const SccGcMaps*>(Rel(&d->maps));
  u->succs = reinterpret_cast<const SccGcSuccs*>(Rel(&d->succs));
  if (u->maps->version != 1) return kSccGcRefused;
  u->ms_start = d->ms_start != 0 ? Rel(&d->ms_start) : 0;
  u->ms_ret = d->ms_ret != 0 ? Rel(&d->ms_ret) : 0;
  return 0;
}

/* The entries with pt == pc - text_start: [*lo, *hi), at most 2
   (scc_gc_lookup, section 3.1). */
static void Lookup(const SccGcUnit* u, uint64_t pc, uint64_t* lo,
                   uint64_t* hi) {
  const SccGcMaps* m = u->maps;
  uint64_t off = pc - u->text_start;
  uint64_t a = 0, b = m->n_entries;
  while (a < b) {
    uint64_t mid = a + (b - a) / 2;
    if (m->entries[mid].pt < off) a = mid + 1; else b = mid;
  }
  *lo = a;
  while (b < m->n_entries && m->entries[b].pt == off && b - a < 2) b++;
  *hi = b;
}

bool SccGcIsMapKey(const SccGcUnit* u, uint64_t addr) {
  if (addr < u->text_start || addr >= u->text_end) return false;
  uint64_t lo, hi;
  Lookup(u, addr, &lo, &hi);
  return hi > lo;
}

enum class Ctx { kOwnPc, kBlockedInRoutine, kCallerFrame };

/* Morestack's ret label carries no map entry in the tables scc emits today
   (hello1: none at .Lscc_rt_morestack.ret), although spec sections 7 (step
   3) and 10.6 give it a rootless, frameless kind-2 entry. This reader uses
   that entry when the table has none. */
static const SccGcMapEntry kMsRetEntry = {0, kSccGcRet | kSccGcFramelessBit,
                                          0, 0, 0};

/* The entry that applies at pc in context ctx (scc_gc_choose, section 3.3):
   1 with *e set (and *slots_only for a call entry, *synth for kMsRetEntry),
   0 when there is none (kOwnPc: not a safe point, drive; otherwise refuse),
   kSccGcRefused on a refusal of section 3.5. Difference from the spec's C:
   refusal is told apart from "none", and kMsRetEntry. */
static int Choose(const SccGcUnit* u, uint64_t pc, Ctx ctx,
                  const SccGcMapEntry** e, bool* slots_only, bool* synth) {
  const SccGcMaps* m = u->maps;
  *synth = false;
  if (pc < u->text_start || pc >= u->text_end) return 0;
  uint64_t lo, hi;
  Lookup(u, pc, &lo, &hi);
  for (uint64_t i = lo; i < hi; i++) {
    const SccGcMapEntry* x = &m->entries[i];
    uint64_t k = x->kind & kSccGcKindMask;
    if ((x->kind & ~(kSccGcKindMask | kSccGcFramelessBit)) != 0 ||
        k > kSccGcRet || x->n_derived != 0 || x->first_root > m->n_roots ||
        x->n_roots > m->n_roots - x->first_root) {
      return kSccGcRefused;
    }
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
  if (ctx == Ctx::kOwnPc && hi == lo && u->ms_ret != 0 && pc == u->ms_ret) {
    *e = &kMsRetEntry;
    *slots_only = false;
    *synth = true;
    return 1;
  }
  return 0;
}

static bool InMsBody(const SccGcUnit* u, uint64_t pc) {
  return u->ms_start != 0 && pc >= u->ms_start && pc < u->ms_ret;
}

/* Spec section 7 step 1 (scc_gc_in_morestack): tests (a), (b) and (c).
   1 inside morestack's dynamic extent, 0 not, kSccGcRefused if the own
   pc's entries are refused. The chain walk is bounded (4096 frames) and
   stops at a frame pointer that is not 8-aligned. */
static int InMorestack(const SccGcUnit* u, uint64_t pc, uint64_t fp,
                       uint64_t sp) {
  if (u->ms_start == 0) return 0;
  if (InMsBody(u, pc)) return 1;  // (a)
  const SccGcMapEntry* e;
  bool slots_only, synth;
  int c = Choose(u, pc, Ctx::kOwnPc, &e, &slots_only, &synth);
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

/* scc_gc_drive (section 4.3), with in_ms the morestack test's result. */
static int Drive(const SccGcUnit* u, uint64_t pc, bool in_ms, uint64_t* out,
                 int cap) {
  if (in_ms) {  // section 7: one breakpoint at ms_ret
    if (cap < 1) return kSccGcCapTooSmall;
    out[0] = u->ms_ret;
    return 1;
  }
  const SccGcMapEntry* e;
  bool slots_only, synth;
  int c = Choose(u, pc, Ctx::kOwnPc, &e, &slots_only, &synth);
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
  if (a == 0) return kSccGcNoBlock;  // section 4.1: the trampolines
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

/* The caller of the frame whose record is at fp (spec 3.4): *fp_out =
   [fp], and *ra = [fp + 8] unless [fp] is 0, where the chain ends and the
   word above the record is not read (the entry frame's record may be the
   stack's top word: AllocThread starts a thread at rsp = stack_top, with no
   return address above it). False, after printing why, if a word read is
   outside the thread's stack. */
static bool Caller(const DumpCx* cx, uint64_t fp, uint64_t* fp_out,
                   uint64_t* ra) {
  if (!InStack(cx, fp, 8)) {
    DisplayString("gcdump: REFUSED: fp ");
    Hex(fp);
    DisplayString(" outside this thread's stack\n");
    return false;
  }
  *fp_out = reinterpret_cast<const uint64_t*>(fp)[0];
  if (*fp_out == 0) return true;
  if (!InStack(cx, fp, 16)) {
    DisplayString("gcdump: REFUSED: the return address above fp ");
    Hex(fp);
    DisplayString(" is outside this thread's stack\n");
    return false;
  }
  *ra = reinterpret_cast<const uint64_t*>(fp)[1];
  return true;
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
    if (v % 8 == 0 && v >= cx->heap_lo + 8 && v < cx->heap_hi) {
      DisplayString(", header at -8: ");
      Hex(*reinterpret_cast<const uint64_t*>(v - 8));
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
  } else if (v >= cx->heap_lo && v < cx->heap_hi) {
    DisplayString(": this CPU's allocated slab +");
    Hex(v - cx->heap_lo);
    if (v % 8 == 0 && v >= cx->heap_lo + 8) {
      DisplayString(", word at -8 (header if a base) ");
      Hex(*reinterpret_cast<const uint64_t*>(v - 8));
    } else {
      DisplayString(" (unaligned: inside an object; base unknown)");
    }
  } else {
    DisplayString(": not this thread's stack or this CPU's slab");
  }
}

static bool DumpRoots(DumpCx* cx, const SccGcUnit* u, const SccGcMapEntry* e,
                      bool slots_only, uint64_t fp, const SccGcThreadRegs* r) {
  const int64_t* roots = Roots(u->maps);
  for (uint64_t i = 0; i < e->n_roots; i++) {
    int64_t w = roots[e->first_root + i];
    int tag = RootTag(w);
    if (RootIsSlot(w)) {
      int64_t off = RootOff(w);
      uint64_t a = fp + static_cast<uint64_t>(off);
      DisplayString("gcdump:   slot fp");
      SignedHex(off);
      DisplayString(" @");
      Hex(a);
      if (!InStack(cx, a, 8)) {
        DisplayString(" REFUSED: outside this thread's stack\n");
        return false;
      }
      DisplayString(" = ");
      Value(cx, *reinterpret_cast<const uint64_t*>(a), tag);
      DisplayString("\n");
      ++cx->roots;
      continue;
    }
    int64_t n = RootReg(w);
    if (!RegOk(n)) {
      DisplayString("gcdump:   REFUSED: register number ");
      Dec(static_cast<uint64_t>(n));
      DisplayString(" (spec 3.5)\n");
      return false;
    }
    if (slots_only) continue;  // a call entry's registers are not read (3.3)
    DisplayString("gcdump:   reg ");
    if (n < 16) {
      DisplayString(kRegNames[n]);
      DisplayString(" = ");
      Value(cx, r->gpr[n], tag);
    } else if (n < 32) {
      Dec(static_cast<uint64_t>(n));
      DisplayString(" REFUSED: not an x86-64 register\n");
      return false;
    } else {
      DisplayString("xmm");
      Dec(static_cast<uint64_t>((n - kVregBase) / kVlanes));
      DisplayString(" lane ");
      Dec(static_cast<uint64_t>((n - kVregBase) % kVlanes));
      DisplayString(tag ? " (stack address)" : " (heap reference)");
      DisplayString(": vector registers are not passed to this dump");
    }
    DisplayString("\n");
    ++cx->roots;
  }
  return true;
}

static void Frame(const DumpCx* cx, int n, uint64_t pc,
                  const SccGcMapEntry* e, bool slots_only, bool synth,
                  uint64_t fp) {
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
  if (slots_only) DisplayString(" (slots only, spec 3.3)");
  if (synth) {
    DisplayString("\ngcdump:   (morestack's ret label: no table entry; "
                  "spec 7 gives it a rootless frameless kind 2)");
  }
  DisplayString("\n");
}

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
                             "(spec 3.3 case 2)\n"
                           : "running at pc (spec 3.3 case 1)\n");
  SccGcUnit u;
  int f = SccGcFindUnit(pc, &u);
  if (f < 0) {
    DisplayString(f == kSccGcNotInUnit
                      ? "gcdump: REFUSED: pc is not in the loaded unit's code\n"
                      : "gcdump: REFUSED: the unit's tables (spec 1, 3.5)\n");
    return -1;
  }
  cx.text_start = u.text_start;
  const SccGcMapEntry* e;
  bool slots_only = false, synth = false;
  int frames = 0;
  uint64_t ra = pc;
  if (!r->blocked) {
    int in_ms = InMorestack(&u, pc, fp, sp);
    if (in_ms != 0 && pc != u.ms_ret) {
      DisplayString(in_ms < 0 ? "gcdump: REFUSED: the tables (spec 3.5)\n"
                              : "gcdump: REFUSED: inside morestack's dynamic "
                                "extent; drive it to ms_ret first (spec 7)\n");
      return -1;
    }
    int c = Choose(&u, pc, Ctx::kOwnPc, &e, &slots_only, &synth);
    if (c != 1) {
      DisplayString(c < 0 ? "gcdump: REFUSED: the tables (spec 3.5)\n"
                          : "gcdump: REFUSED: pc is not a safe point for a "
                            "running thread; drive it (spec 4.2)\n");
      return -1;
    }
    bool frameless = (e->kind & kSccGcFramelessBit) != 0;
    Frame(&cx, frames, pc, e, slots_only, synth, fp);
    if (!DumpRoots(&cx, &u, e, slots_only, fp, r)) return -1;
    ++frames;
    if (frameless) {
      // ra at [sp], fp unchanged (spec 3.4 step 1). Read only if there is a
      // caller frame to look up.
      if (fp != 0) {
        if (!InStack(&cx, sp, 8)) {
          DisplayString("gcdump: REFUSED: sp outside this thread's stack\n");
          return -1;
        }
        ra = *reinterpret_cast<const uint64_t*>(sp);
      }
    } else if (!Caller(&cx, fp, &fp, &ra)) {
      return -1;
    }
  }
  bool blocked = r->blocked;
  while (fp != 0) {  // spec 3.4 step 2: caller frames, slots only
    if (!InStack(&cx, fp, 8)) {
      DisplayString("gcdump: REFUSED: fp ");
      Hex(fp);
      DisplayString(" outside this thread's stack\n");
      return -1;
    }
    if (frames >= 256) {
      DisplayString("gcdump: REFUSED: more than 256 frames\n");
      return -1;
    }
    int c = SccPcInUnitCode(ra)
                ? Choose(&u, ra, blocked ? Ctx::kBlockedInRoutine
                                         : Ctx::kCallerFrame,
                         &e, &slots_only, &synth)
                : 0;
    if (c != 1) {
      DisplayString("gcdump: REFUSED: return address ");
      Hex(ra);
      DisplayString(c < 0 ? ": the tables (spec 3.5)\n"
                          : " has no call entry (spec 3.4 step 2)\n");
      return -1;
    }
    Frame(&cx, frames, ra, e, slots_only, synth, fp);
    if (!DumpRoots(&cx, &u, e, slots_only, fp, r)) return -1;
    ++frames;
    blocked = false;
    if (!Caller(&cx, fp, &fp, &ra)) return -1;
  }
  DisplayString("gcdump: end of chain (fp = 0): frames ");
  Dec(static_cast<uint64_t>(frames));
  DisplayString(", roots ");
  Dec(cx.roots);
  DisplayString("\ngcdump: format 1 has no derived pairs (n_derived = 0): "
                "no root is known to be derived from a base\n");
  if (r->blocked) {
    DisplayString("gcdump: blocked in routine ");
    DisplayString(r->routine != nullptr ? r->routine : "(unknown)");
    DisplayString(" (slot ");
    Dec(static_cast<uint64_t>(r->routine_slot));
    DisplayString("): the caller's live values are all in the frame slots\n"
                  "gcdump:   listed above (scc keeps no register live across "
                  "a call, IR/StackMap.lean \"Safepoints\");\n"
                  "gcdump:   the routine's own references are kernel-held "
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

bool SccGcSelfCheck() {
  if (gRawUnitCode.desc == nullptr) {
    DisplayString("gc tables: no unit loaded, nothing checked\n");
    return false;
  }
  SccGcUnit u;
  uint64_t lo = gRawUnitCode.code_lo, hi = gRawUnitCode.code_hi;
  uint64_t fails = 0;
  if (SccGcFindUnit(Rel(&gRawUnitCode.desc->text_start), &u) != 0) {
    DisplayString("gc tables: self-check FAILED: the descriptor is refused\n");
    return false;
  }
  constexpr uint64_t kMaxSeen = 8192;
  static bool seen[kMaxSeen];
  uint64_t n_entries = u.maps->n_entries;
  uint64_t pcs = 0, trampolines = 0, here = 0, driven = 0, to_ms = 0,
           dead = 0, returned = 0, ms_ret_nokey = 0, distinct = 0;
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
        if (a == u.ms_ret) ++ms_ret_nokey; else ++fails;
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
  DisplayString(" distinct map keys,\ngc tables: ");
  Dec(ms_ret_nokey);
  DisplayString(" times ms_ret, which has no map entry; self-check "
                "failures ");
  Dec(fails);
  DisplayString("\n");
  return fails == 0;
}
