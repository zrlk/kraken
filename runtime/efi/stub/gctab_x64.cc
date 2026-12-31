/*
 * Kraken EFI stub, x86-64: the GC table reader, the next safe points, the
 * safe-point dump and the boot self-check (gctab_x64.h).
 */
#include "gctab_x64.h"

#include "debug.h"
#include "gcroots_x64.h"
#include "heap_x64.h"     // HeapSBase, HeapMappedBytes
#include "rseq_x64.h"     // RseqDescVersionOk
#include "runtime_x64.h"  // SccTcb
#include "x64.h"          // Cpu, readgsqword; rdmsr, kMsrEfer, kEferNxe: PageIdentityReadOnlyWhy
#include "windows_x64.h"  // kColours, kColourShift: PageReadOnlyWhy
#include "x64_mmu.h"      // Leaf4kRaw: PageReadOnlyWhy
#if defined(KRAKEN_MSTEST) && KRAKEN_MSTEST
#include "ord_x64.h"  // OrdLoad64: MSTEST's counts
#endif

/* The absolute address of a relative descriptor word (the format's
   SCC_REL). */
static uint64_t Rel(const int64_t* word) {
  return reinterpret_cast<uint64_t>(word) + static_cast<uint64_t>(*word);
}

/* The maps format, as this reader reads it (gctab_x64.h's SccGcMaps and
   SccGcMapEntry are the version-2 view; these constants are the reader's
   own). Version 2: a 3-word header {2, N, R} and 6-word entries. Version 3:
   a 4-word header {3, N, R, F} and 8-word entries (the six, then n_pairs and
   n_handles); F bit 0 says the unit is a domain unit, every other bit is
   refused; a pair record is kPairWords root words (name, target). */
constexpr uint64_t kMapsV2 = 2, kMapsV3 = 3;
constexpr uint64_t kMapsV2HeaderWords = 3, kMapsV3HeaderWords = 4;
constexpr uint64_t kEntryWordsV2 = 6, kEntryWordsV3 = 8;
constexpr uint64_t kMapsFlagDomain = 1;
constexpr uint64_t kPairWords = 2;
static_assert(sizeof(SccGcMapEntry) == kEntryWordsV2 * 8 && sizeof(SccGcMaps) == kMapsV2HeaderWords * 8);
// SccGcUnit is declared in the untrusted header; the reader fills and trusts
// these fields, so their places are fixed here.
static_assert(__builtin_offsetof(SccGcUnit, desc) == 0 && __builtin_offsetof(SccGcUnit, text_start) == 8 &&
              __builtin_offsetof(SccGcUnit, text_end) == 16 && __builtin_offsetof(SccGcUnit, maps) == 24 &&
              __builtin_offsetof(SccGcUnit, succs) == 32 && __builtin_offsetof(SccGcUnit, ms_start) == 40 &&
              __builtin_offsetof(SccGcUnit, ms_ret) == 48 && __builtin_offsetof(SccGcUnit, entries) == 56 &&
              __builtin_offsetof(SccGcUnit, entry_words) == 64 && __builtin_offsetof(SccGcUnit, flags) == 72 &&
              sizeof(SccGcUnit) == 80);
static_assert(__is_same(decltype(SccGcUnit::entries), const uint64_t*) &&
              __is_same(decltype(SccGcUnit::entry_words), uint64_t) && __is_same(decltype(SccGcUnit::flags), uint64_t));

/* The descriptor SccGcLoadMaps accepted at load (one unit per boot), set
   once, only on success; and whether SccGcReachCheck then passed. SccGcFindUnit refuses every other
   descriptor, and this one until the reach check passed, so a unit the loader let through without
   either has no GC tables. REVISIT: loading more than one unit makes this a set. */
static const SccGcDesc* gGcMapsAccepted = nullptr; static bool gGcReachChecked = false;

/* Entry i: its first six words are an SccGcMapEntry in both versions. */
static const SccGcMapEntry* Entry(const SccGcUnit* u, uint64_t i) {
  return reinterpret_cast<const SccGcMapEntry*>(u->entries + i * u->entry_words);
}

static const int64_t* Roots(const SccGcUnit* u) {
  return reinterpret_cast<const int64_t*>(u->entries + u->maps->n_entries * u->entry_words);
}

/* Version 3's two extra entry words; 0 in version 2. */
static uint64_t EntryPairs(const SccGcUnit* u, const SccGcMapEntry* x) {
  return u->entry_words == kEntryWordsV3 ? reinterpret_cast<const uint64_t*>(x)[6] : 0;
}
static uint64_t EntryHandles(const SccGcUnit* u, const SccGcMapEntry* x) {
  return u->entry_words == kEntryWordsV3 ? reinterpret_cast<const uint64_t*>(x)[7] : 0;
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

/* The absolute view of descriptor d (steps 2-4 after the granule word):
   magic, descriptor version, text range, maps and successors, and the maps
   header (version 2 or 3; version 3's flags). nullptr with *code 0, or the
   refusal's text with *code kSccGcOldTables (version 1 tables) or
   kSccGcRefused. In a marking image (KRAKEN_GC_MARKER, the marker's
   knob) a version-2 unit is refused: its tables are not collector-aware.
   SccGcFindUnit and SccGcLoadMaps both use it. */
static const char* UnitFromDesc(const SccGcDesc* d, SccGcUnit* u, int* code) {
  *code = kSccGcRefused;
  if (d->magic != kSccGcMagic) return "its GC table descriptor's magic is wrong";
  if (d->version == 1) {
    *code = kSccGcOldTables;
    return "its GC tables are from an older compiler: recompile the unit";
  }
  if (!RseqDescVersionOk(d->version)) return "its GC table descriptor's version is not one this reader reads";
  u->desc = d;
  u->text_start = Rel(&d->text_start);
  u->text_end = Rel(&d->text_end);
  u->maps = reinterpret_cast<const SccGcMaps*>(Rel(&d->maps));
  u->succs = reinterpret_cast<const SccGcSuccs*>(Rel(&d->succs));
  const uint64_t* mw = reinterpret_cast<const uint64_t*>(u->maps);
  if (mw[0] == 1) {
    *code = kSccGcOldTables;
    return "its GC maps are from an older compiler (maps version 1): recompile the unit";
  }
  if (mw[0] == kMapsV2) {
#if defined(KRAKEN_GC_MARKER) && KRAKEN_GC_MARKER
    return "marking image: the unit's GC tables are not collector-aware (maps version 2; version 3 is needed)";
#endif
    u->entries = mw + kMapsV2HeaderWords;
    u->entry_words = kEntryWordsV2;
    u->flags = 0;
  } else if (mw[0] == kMapsV3) {
    if ((mw[3] & ~kMapsFlagDomain) != 0) return "its GC maps flags have a bit other than bit 0 (the domain flag)";
    u->entries = mw + kMapsV3HeaderWords;
    u->entry_words = kEntryWordsV3;
    u->flags = mw[3];
  } else {
    return "its GC maps' version is not 2 or 3";
  }
  u->ms_start = d->ms_start != 0 ? Rel(&d->ms_start) : 0;
  u->ms_ret = d->ms_ret != 0 ? Rel(&d->ms_ret) : 0;
  *code = 0;
  return nullptr;
}

/* Finding the descriptor (steps 1-4, scc_gc_find_desc): step 1 reads
   the granule word at the end of pc's granule, which must name the
   descriptor the loader recorded (the loader refuses a unit whose
   executable range is not whole granules, so the word is in the range),
   and that descriptor must be the one SccGcLoadMaps accepted at load.
   Nothing is read before the SccPcInUnitCode guard. */
int SccGcFindUnit(uint64_t pc, SccGcUnit* u) {
  if (!SccPcInUnitCode(pc)) return kSccGcNotInUnit;
  const SccGcDesc* d = gRawUnitCode.desc;
  const int64_t* w =
      reinterpret_cast<const int64_t*>((pc | (kSccGcGranule - 1)) - 7);
  if (Rel(w) != reinterpret_cast<uint64_t>(d)) return kSccGcRefused;
  if (d == nullptr || d != gGcMapsAccepted || !gGcReachChecked) return kSccGcRefused;
  int code;
  UnitFromDesc(d, u, &code);
  if (code != 0) return code;
  if (pc < u->text_start || pc >= u->text_end) return kSccGcRefused;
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
   SccGcChooseEntry's comment, gctab_x64.h): nullptr, or the rule it fails.
   Version 3's rules on pairs and handles come first, so that each refuses
   by its own name; then the version-2 rules, with the pair records' bound
   after the save words'. */
static const char* const kEntryMalformed = "its GC maps: an entry is malformed";
static const char* EntryWhy(const SccGcUnit* u, const SccGcMapEntry* x) {
  const SccGcMaps* m = u->maps;
  uint64_t n_pairs = EntryPairs(u, x);
  if (n_pairs != 0 && (u->flags & kMapsFlagDomain) == 0) {
    return "its GC maps: pairs in a non-domain unit (F bit 0 clear, an entry's n_pairs not 0)";
  }
  if (EntryHandles(u, x) != 0) return "its GC maps: an entry's n_handles is not 0";
  uint64_t k = x->kind & kSccGcKindMask;
  if ((x->kind & ~(kSccGcKindMask | kSccGcFramelessBit)) != 0 ||
      k > kSccGcRet || x->first_root > m->n_roots ||
      x->n_roots > m->n_roots - x->first_root) {
    return kEntryMalformed;
  }
  uint64_t n_saves = x->n_saves;
  uint64_t left = m->n_roots - x->first_root - x->n_roots;
  if (x->n_derived > left / 2 || n_saves > left - 2 * x->n_derived ||
      n_saves > kSccGcMaxSaves ||
      (n_saves != 0 && (x->kind & kSccGcFramelessBit) != 0)) {
    return kEntryMalformed;
  }
  // The pair records follow the save words, inside the root words.
  if (n_pairs > (left - 2 * x->n_derived - n_saves) / kPairWords) {
    return "its GC maps: an entry's pair records run past the root words";
  }
  const int64_t* w = Roots(u) + x->first_root;
  if (k == kSccGcCall) {  // U5: no stack address in a register across a call
    for (uint64_t i = 0; i < x->n_roots; ++i) {
      if (!RootIsSlot(w[i]) && RootTag(w[i]) == 1 && CalleeSaved(RootReg(w[i]))) {
        return kEntryMalformed;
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
    if (!RegOk(n)) return kEntryMalformed;
    if ((k == kSccGcCall || k == kSccGcRet) && n >= kVregBase) return kEntryMalformed;
  }
  for (uint64_t i = 0; i < x->n_derived; ++i) {
    int64_t d = w[x->n_roots + 2 * i], b = w[x->n_roots + 2 * i + 1];
    if (RootTag(d) != 0 || RootTag(b) != 0) return kEntryMalformed;
    bool listed = false;
    for (uint64_t j = 0; j < x->n_roots && !listed; ++j) listed = w[j] == b;
    if (!listed) return kEntryMalformed;
  }
  uint64_t seen = 0;
  for (uint64_t i = 0; i < n_saves; ++i) {
    int64_t s = w[x->n_roots + 2 * x->n_derived + i];
    int64_t n = SaveReg(s);
    if (!CalleeSaved(n) || (seen >> n & 1) != 0 || SaveOff(s) % 8 != 0) {
      return kEntryMalformed;
    }
    seen |= uint64_t{1} << n;
  }
  // A pair record: the name word (a root word whose bit 0 says the name is in scope) and the
  // target word (a heap root word: bit 0 clear). A register either names must be a general
  // register (0-31; no vector lane).
  const int64_t* p = w + x->n_roots + 2 * x->n_derived + n_saves;
  for (uint64_t i = 0; i < n_pairs; ++i) {
    const int64_t name = p[kPairWords * i], target = p[kPairWords * i + 1];
    if ((target & 1) != 0) {
      return "its GC maps: a pair record's target word is not heap-tagged (bit 0 set)";
    }
    const auto gpr = [](int64_t r) { return r >= 0 && r < 32; };
    if ((!RootIsSlot(name) && !gpr(RootReg(name))) || (!RootIsSlot(target) && !gpr(RootReg(target)))) {
      return "its GC maps: a pair record names a register that is not a general register";
    }
  }
  return nullptr;
}

static bool EntryOk(const SccGcUnit* u, const SccGcMapEntry* x) { return EntryWhy(u, x) == nullptr; }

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

/* The morestack test (scc_gc_in_morestack) as this reader runs it: tests
   (a) and (b). 1 inside morestack's dynamic extent, 0 not, kSccGcRefused if
   the own pc's entries are refused. At most one read, of [sp].
   The format's test (c), a walk of the saved-rbp chain from fp for a return
   address in morestack's body, is not run. It finds one only if a callee of
   morestack pushed a frame record on the thread's stack and the thread
   stopped there. SccGcSelfCheck admits a unit with a morestack only if it
   passes MorestackRefusal's rules: morestack's bytes are the template, its
   two calls go to exactly the slot-10 and slot-9 trampolines (one jmp each,
   no push; the routines behind them switch to the kernel stack before they
   push anything), and every call at a call map key is a direct call to a
   function's symbol, a trampoline or morestack's start. So in an admitted
   unit no frame record on a thread's chain holds a body address, and (c)
   would return 0. This assumes the unit is scc's output: control enters
   morestack only at ms_start (scc emits no branch into it; it has no label
   inside) and no code writes a body address into a frame record. Neither is
   checked at load, as the tables' roots are not. It also needs the unit's
   text to stay as checked: not writable at the unit window (UNIT_PERMS=1,
   the default; with UNIT_PERMS=0, a comparison build, a unit could rewrite
   morestack after the check) and read-only and execute-disable at its
   identity address (the load pass checks it, and refuses a writable text
   segment under either value), so no kernel store through that alias
   changes it either. The old test (c) did not protect against a crafted unit
   either: it walked a unit-controlled rbp chain. MSTEST (build.sh, a test
   build) runs (c) as well and PANICs if it ever finds one. */
static int InMorestackAB(const SccGcUnit* u, uint64_t pc, uint64_t sp) {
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
  return 0;
}

#if defined(KRAKEN_MSTEST) && KRAKEN_MSTEST
/* MSTEST: test (c) as the format states it (the walk is bounded at 4096
   frames and stops at a frame pointer that is 0 or not 8-aligned): 1 with
   *depth the records read, if a record's return address is in morestack's
   body; else 0, with *depth the records read and *end why it stopped (0: fp
   0, 1: fp not 8-aligned, 2: the 4096 bound). Counted per CPU (by dense
   index; only that CPU writes its row) for SccGcMsTestReport, with the calls
   that (a) or (b) answered 1 and those refused. */
struct alignas(64) MsTestRow {
  uint64_t walks, deepest, end[3], ab, refused;
};
static MsTestRow gMsTestRows[kMaxCpus];

static int MsTestWalk(const SccGcUnit* u, uint64_t fp, uint64_t* depth, int* end) {
  uint64_t n = 0;
  for (; fp != 0 && fp % 8 == 0 && n < 4096; ++n) {
    const uint64_t* rec = reinterpret_cast<const uint64_t*>(fp);
    if (InMsBody(u, rec[1])) {
      *depth = n + 1;
      return 1;
    }
    fp = rec[0];
  }
  *depth = n;
  *end = n == 4096 ? 2 : fp == 0 ? 0 : 1;
  return 0;
}

void SccGcMsTestReport() {
  uint64_t walks = 0, deepest = 0, end[3] = {0, 0, 0}, ab = 0, refused = 0;
  for (uint32_t i = 0; i < kMaxCpus; ++i) {
    walks += OrdLoad64(&gMsTestRows[i].walks);
    uint64_t d = OrdLoad64(&gMsTestRows[i].deepest);
    if (d > deepest) deepest = d;
    for (int k = 0; k < 3; ++k) end[k] += OrdLoad64(&gMsTestRows[i].end[k]);
    ab += OrdLoad64(&gMsTestRows[i].ab);
    refused += OrdLoad64(&gMsTestRows[i].refused);
  }
  DisplayString("mstest: walks ");
  Dec(walks);
  DisplayString(", found 0, deepest ");
  Dec(deepest);
  DisplayString("\nmstest: walk ends: fp 0 ");
  Dec(end[0]);
  DisplayString(", fp misaligned ");
  Dec(end[1]);
  DisplayString(", 4096 bound ");
  Dec(end[2]);
  DisplayString("; not walked: (a)/(b) 1 ");
  Dec(ab);
  DisplayString(", refused ");
  Dec(refused);
  DisplayString("\n");
}
#endif

static int InMorestack(const SccGcUnit* u, uint64_t pc, uint64_t fp,
                       uint64_t sp) {
  int r = InMorestackAB(u, pc, sp);
#if defined(KRAKEN_MSTEST) && KRAKEN_MSTEST
  MsTestRow& row = gMsTestRows[ThisCpuIndex() % kMaxCpus];
  if (r == 0 && u->ms_start != 0) {
    uint64_t depth;
    int end = 0;
    if (MsTestWalk(u, fp, &depth, &end) != 0) PANIC("morestack test (c) found a frame");
    ++row.walks;
    ++row.end[end];
    if (depth > row.deepest) row.deepest = depth;
  } else if (r == 1) {
    ++row.ab;
  } else if (r < 0) {
    ++row.refused;
  }
#else
  (void)fp;
#endif
  return r;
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
  uint64_t heap_lo, heap_hi;  // S's mapped part (heap_x64.h): every CPU's blocks and runs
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
      DisplayString(", outside S's mapped part [");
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
    DisplayString(": S +");
    Hex(KRAKEN_IRM(v) - cx->heap_lo);
    if (KRAKEN_IRM(v) % 8 == 0 && KRAKEN_IRM(v) >= cx->heap_lo + 8) {
      DisplayString(", word at -8 (header if a base) ");
      Hex(*reinterpret_cast<const uint64_t*>(KRAKEN_IRM(v) - 8));
    } else {
      DisplayString(" (unaligned: inside an object; base unknown)");
    }
  } else {
    DisplayString(": not this thread's stack or S's mapped part");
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
  // The heap: S's mapped part, where SccRtAlloc hands out every CPU's
  // objects from its block or a run (heap_x64.h). Mapped as a whole at
  // setup, so the word at -8 of any address in it can be read.
  cx.heap_lo = HeapSBase();
  cx.heap_hi = HeapSBase() + HeapMappedBytes();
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
/* Morestack's load-time rules (InMorestackAB's comment says what they buy). */

/* Morestack's 34 bytes (the trusted template Scc.Cert.Rt.X64.Morestack.
   morestackIn; scc's emitMorestack): push rbp; mov rbp, rsp; mov rsi, rdi;
   mov rdi, rbp; call grow (E8 at 10, its rel32 at 11); add rbp, rax;
   mov rsp, rbp; mov rdi, rdx; mov rsi, rcx; call release (E8 at 27, its
   rel32 at 28); pop rbp; ret (at 33: ms_ret). The rel32 bytes are 0 here
   and not compared. */
constexpr uint64_t kMsBytes = 34, kMsRetOff = 33, kMsCall1 = 10, kMsCall2 = 27;
constexpr uint8_t kMsTemplate[kMsBytes] = {
    0x55, 0x48, 0x89, 0xe5, 0x48, 0x89, 0xfe, 0x48, 0x89, 0xef, 0xe8, 0,    0,    0,    0,    0x48, 0x01,
    0xc5, 0x48, 0x89, 0xec, 0x48, 0x89, 0xd7, 0x48, 0x89, 0xce, 0xe8, 0,    0,    0,    0,    0x5d, 0xc3};
static bool MsMasked(uint64_t i) {
  return (i > kMsCall1 && i <= kMsCall1 + 4) || (i > kMsCall2 && i <= kMsCall2 + 4);
}

/* The signed 32-bit little-endian word at p. */
static int64_t Rel32(const uint8_t* p) {
  uint32_t v = uint32_t{p[0]} | uint32_t{p[1]} << 8 | uint32_t{p[2]} << 16 | uint32_t{p[3]} << 24;
  return static_cast<int32_t>(v);
}

/* The target of the 5-byte `call rel32` (E8) at c. */
static uint64_t CallTarget(uint64_t c) {
  return c + 5 + static_cast<uint64_t>(Rel32(reinterpret_cast<const uint8_t*>(c + 1)));
}

/* The routine-table slot through which the trampoline at t jumps, or -1.
   t must lie in [text_start, fb), fb the first block entry (the
   trampolines, Emit/X64.lean kabiFirst), with every byte decoded below fb,
   and the bytes at t must be exactly one of scc's two forms of a raw unit's
   trampoline, neither of which pushes:
   - `jmp *scc_kabi_<n>(%rip)` (ff 25 rel32), whose word is routine[n] of the
     unit's own table (SccUnitKabi, words 2..; the loader's record of it,
     SccUnitCode::kabi);
   - `movq %fs:96, %r11; jmp *8n(%r11)` (Tcb.kabi; 64 4c 8b 1c 25 60 00 00 00,
     then 41 ff 63 disp8 for 8n < 128, else 41 ff a3 disp32).
   Any other byte offset, form or slot decodes as no slot or another slot. */
static int TrampolineSlot(const SccGcUnit* u, uint64_t fb, uint64_t t) {
  if (t < u->text_start || t >= fb) return -1;
  const uint8_t* p = reinterpret_cast<const uint8_t*>(t);
  const uint64_t room = fb - t;
  if (room >= 6 && p[0] == 0xff && p[1] == 0x25) {
    const uint64_t w = t + 6 + static_cast<uint64_t>(Rel32(p + 2));
    const uint64_t k = gRawUnitCode.kabi;
    if (k == 0 || w < k + offsetof(SccUnitKabi, routine)) return -1;
    const uint64_t off = w - k - offsetof(SccUnitKabi, routine);
    if (off % 8 != 0 || off / 8 >= kSccKabiSlotCount) return -1;
    return static_cast<int>(off / 8);
  }
  static_assert(offsetof(SccTcb, kabi) == 0x60);
  constexpr uint8_t kMovFs[9] = {0x64, 0x4c, 0x8b, 0x1c, 0x25, 0x60, 0, 0, 0};
  if (room < 13) return -1;
  for (int i = 0; i < 9; ++i) {
    if (p[i] != kMovFs[i]) return -1;
  }
  if (p[9] != 0x41 || p[10] != 0xff) return -1;
  int64_t d;
  if (p[11] == 0x63) {
    d = p[12];
    if (d >= 128) return -1;
  } else if (p[11] == 0xa3 && room >= 16) {
    d = Rel32(p + 12);
    if (d < 128) return -1;
  } else {
    return -1;
  }
  if (d % 8 != 0 || d / 8 >= kSccKabiSlotCount) return -1;
  return static_cast<int>(d / 8);
}

/* Whether a is a function's symbol or its stack-check point: a map key
   whose entry is a frameless block entry (scc's FnTags.paramPts lists both;
   every block label after the prologue is framed). */
static bool IsParamPoint(const SccGcUnit* u, uint64_t a) {
  if (a < u->text_start || a >= u->text_end) return false;
  uint64_t lo, hi;
  Lookup(u, a, &lo, &hi);
  for (uint64_t i = lo; i < hi; ++i) {
    if (Entry(u, i)->kind == (kSccGcBlockEntry | kSccGcFramelessBit)) return true;
  }
  return false;
}

/* Morestack's load-time rules, for a unit with stack growth (ms_start != 0):
   nullptr if it passes, else the rule it fails. *calls: the direct calls at
   call map keys checked.
   - bounds: a first block entry fb, fb <= ms_start, ms_start + 33 == ms_ret,
     ms_ret < text_end (so the body is inside the text, past the trampolines);
   - body: the 34 bytes at ms_start are kMsTemplate, the rel32s not compared;
   - callees: the call at 10 goes to the slot-10 trampoline (scc_rt_grow) and
     the call at 27 to the slot-9 trampoline (scc_rt_stack_release),
     exactly (TrampolineSlot);
   - callers: at every call map entry, the 5 bytes before its key are a
     direct `call rel32` (E8; scc emits every call so), and its target is a
     function's symbol or stack-check point (IsParamPoint), a trampoline of
     any slot, or ms_start exactly. The byte is not decoded in context: an
     E8 inside a longer instruction would be read as a call.
   Only the body and callees rules are needed for (c) to find nothing: a body
   return address is pushed only by morestack's own two calls. The bounds
   and callers rules are defence in depth: they tie the descriptor's
   morestack to the one the grow stubs call, and keep every direct call in
   the unit to a known kind of target. The rip form of a trampoline reads
   the loaded unit's table (gRawUnitCode.kabi: one unit per boot); the fs
   form trusts Tcb.kabi to name the kernel's table, as every routine call
   does. */
static const char* MorestackRefusal(const SccGcUnit* u, uint64_t* calls) {
  *calls = 0;
  if (u->ms_start == 0 && u->ms_ret == 0) return nullptr;
  const SccGcSuccs* s = u->succs;
  if (u->ms_start == 0 || s->n_entries == 0 || s->entries[0].blk >= u->text_end - u->text_start) {
    return "bounds: no morestack start or no first block";
  }
  const uint64_t fb = u->text_start + s->entries[0].blk;
  if (fb > u->ms_start || u->ms_ret >= u->text_end || u->ms_ret < u->ms_start ||
      u->ms_ret - u->ms_start != kMsRetOff) {
    return "bounds";
  }
  const uint8_t* b = reinterpret_cast<const uint8_t*>(u->ms_start);
  for (uint64_t i = 0; i < kMsBytes; ++i) {
    if (!MsMasked(i) && b[i] != kMsTemplate[i]) return "body";
  }
  if (TrampolineSlot(u, fb, CallTarget(u->ms_start + kMsCall1)) != kSccRtGrow) {
    return "callees: the first call is not the slot-10 trampoline";
  }
  if (TrampolineSlot(u, fb, CallTarget(u->ms_start + kMsCall2)) != kSccRtStackRelease) {
    return "callees: the second call is not the slot-9 trampoline";
  }
  const SccGcMaps* m = u->maps;
  for (uint64_t i = 0; i < m->n_entries; ++i) {
    const SccGcMapEntry* x = Entry(u, i);
    if ((x->kind & kSccGcKindMask) != kSccGcCall) continue;
    if (x->pt < 5 || x->pt > u->text_end - u->text_start) return "callers: a call key outside the text";
    const uint64_t c = u->text_start + x->pt - 5;
    if (*reinterpret_cast<const uint8_t*>(c) != 0xe8) return "callers: a call key not after a direct call";
    const uint64_t t = CallTarget(c);
    if (t != u->ms_start && TrampolineSlot(u, fb, t) < 0 && !IsParamPoint(u, t)) {
      return "callers: a call goes to no function, trampoline or morestack";
    }
    ++*calls;
  }
  return nullptr;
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
  fu.entries = img + kMapsV2HeaderWords;
  fu.entry_words = kEntryWordsV2;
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
  uint64_t ms_calls = 0;
  if (const char* why = MorestackRefusal(&u, &ms_calls)) {
    DisplayString("gc tables: self-check FAILED: morestack is not the template (");
    DisplayString(why);
    DisplayString(")\n");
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
  // Morestack: the rules passed (above); tests (a) and (b) at ms_start,
  // after the first call, at the ret's address minus 1 (1, the body), and
  // at ms_ret (0: a safe point, not the body; [sp] is not a body address).
  if (u.ms_start != 0) {
    const uint64_t not_body = 0;
    const uint64_t sp = reinterpret_cast<uint64_t>(&not_body);
    const uint64_t at[4] = {u.ms_start, u.ms_start + kMsCall1 + 5, u.ms_ret - 1, u.ms_ret};
    uint64_t wrong = 0;
    for (int i = 0; i < 4; ++i) {
      if (InMorestackAB(&u, at[i], sp) != (i < 3 ? 1 : 0)) ++wrong;
    }
    fails += wrong;
    DisplayString("\ngc tables: morestack: the template, calls slots 10 and 9; ");
    Dec(ms_calls);
    DisplayString(" calls checked; in body at +0 +15 +32 +33: ");
    DisplayString(wrong == 0 ? "1 1 1 0" : "WRONG");
#if defined(KRAKEN_MSTEST) && KRAKEN_MSTEST == 2
    // MSTEST=2 (n1): a frame record holding a body return address, the
    // shape the rules exclude (a framed callee of morestack): the walk finds
    // it, (a) and (b) do not, and the cross-check must PANIC.
    uint64_t rec[2] = {0, u.ms_start + kMsCall1 + 5};
    uint64_t depth = 0;
    int end = 0;
    int old_c = MsTestWalk(&u, reinterpret_cast<uint64_t>(rec), &depth, &end);
    int new_c = InMorestackAB(&u, u.ms_ret, sp);
    DisplayString("\nmstest: n1: walk ");
    Dec(static_cast<uint64_t>(old_c));
    DisplayString(", (a)(b) ");
    Dec(static_cast<uint64_t>(new_c));
    DisplayString("\n");
    InMorestack(&u, u.ms_ret, reinterpret_cast<uint64_t>(rec), sp);
    PANIC("mstest: n1: the cross-check did not fire");
#endif
  } else {
    DisplayString("\ngc tables: morestack: none (no stack growth)");
  }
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

/* Whether n words from address a lie inside [lo, hi), with a 8-aligned (no overflow: n is compared
   with the words left). */
static bool WordsIn(uint64_t a, uint64_t n, uint64_t lo, uint64_t hi) {
  return a % 8 == 0 && a >= lo && a < hi && n <= (hi - a) / 8;
}

/* The load pass's extent rule: every table the descriptor names lies inside the read-only segment
   [lo, hi) that holds the descriptor (the loader's, as for RseqLoad's window table), so that no
   rel aims a read of this reader, of the walk or of the grow routine outside the unit's read-only
   data. In order, each bound before the words it covers are read: the descriptor; the maps, by
   its version's layout (header, N entries, R root words; for any other version only the 3-word
   header, and UnitFromDesc then refuses the version); the successor table (header, M entries, K
   successor words); the stack map if named (header, its entries, and each entry's first + nStack +
   nHeap offset words); morestack's two labels if named, inside the descriptor's text. nullptr, or
   the refusal's text. */
static const char* TablesIn(const SccGcDesc* d, uint64_t lo, uint64_t hi) {
  static const char* const kMapsOut = "its GC maps are not in its GC descriptor's read-only segment";
  static const char* const kSuccsOut = "its successor table is not in its GC descriptor's read-only segment";
  static const char* const kStackOut = "its stack map is not in its GC descriptor's read-only segment";
  if (!WordsIn(reinterpret_cast<uint64_t>(d), sizeof(SccGcDesc) / 8, lo, hi)) {
    return "its GC table descriptor is not in its read-only segment";
  }
  uint64_t n;
  const uint64_t m = Rel(&d->maps);
  if (!WordsIn(m, kMapsV2HeaderWords, lo, hi)) return kMapsOut;
  const uint64_t* mw = reinterpret_cast<const uint64_t*>(m);
  if (mw[0] == kMapsV2 || mw[0] == kMapsV3) {
    const uint64_t hw = mw[0] == kMapsV3 ? kMapsV3HeaderWords : kMapsV2HeaderWords;
    const uint64_t ew = mw[0] == kMapsV3 ? kEntryWordsV3 : kEntryWordsV2;
    if (!WordsIn(m, hw, lo, hi) || __builtin_mul_overflow(mw[1], ew, &n) || __builtin_add_overflow(n, hw, &n) ||
        __builtin_add_overflow(n, mw[2], &n) || !WordsIn(m, n, lo, hi)) {
      return kMapsOut;
    }
  }
  const uint64_t s = Rel(&d->succs);
  if (!WordsIn(s, 2, lo, hi)) return kSuccsOut;
  const uint64_t* sw = reinterpret_cast<const uint64_t*>(s);
  if (__builtin_mul_overflow(sw[0], uint64_t{3}, &n) || __builtin_add_overflow(n, uint64_t{2}, &n) ||
      __builtin_add_overflow(n, sw[1], &n) || !WordsIn(s, n, lo, hi)) {
    return kSuccsOut;
  }
  if (d->stackmap != 0) {
    const uint64_t t = Rel(&d->stackmap);
    if (!WordsIn(t, 1, lo, hi)) return kStackOut;
    const uint64_t* tw = reinterpret_cast<const uint64_t*>(t);
    if (__builtin_mul_overflow(tw[0], uint64_t{4}, &n) || __builtin_add_overflow(n, uint64_t{1}, &n) ||
        !WordsIn(t, n, lo, hi)) {
      return kStackOut;
    }
    const uint64_t offs = (hi - (t + 8 * n)) / 8;  // the words after the entries
    for (uint64_t i = 0; i < tw[0]; ++i) {
      const uint64_t* e = tw + 1 + 4 * i;  // ret, nStack, nHeap, first
      uint64_t k;
      if (__builtin_add_overflow(e[3], e[1], &k) || __builtin_add_overflow(k, e[2], &k) || k > offs) return kStackOut;
    }
  }
  const uint64_t ts = Rel(&d->text_start), te = Rel(&d->text_end);
  const int64_t* const ms[2] = {&d->ms_start, &d->ms_ret};
  for (const int64_t* w : ms) {
    if (*w != 0 && (Rel(w) < ts || Rel(w) >= te)) return "its morestack labels are not inside its GC tables' text";
  }
  return nullptr;
}

/* Whether the page at va is read-only at every mapping of it the kernel keeps: CR0.WP set; the page
   present and not writable at va and at the identity address of its physical page, each colour
   alias of each giving the same leaf (MirrorLowerHalf: they share the leaf tables). 0 if so; 1 if a
   mapping is missing or writable, or WP is clear; 2 if a colour alias differs. */
static int PageReadOnlyWhy(uint64_t va) {
  const uint64_t w = Leaf4kRaw(va);
  const uint64_t pa = w & 0x000FFFFFFFFFF000ull;
  const uint64_t id = Leaf4kRaw(pa);
  if ((readcr0() & kCr0Wp) == 0 || (w & 1) == 0 || (w & kPteWritable) != 0 || (id & 1) == 0 ||
      (id & 0x000FFFFFFFFFF000ull) != pa || (id & kPteWritable) != 0) {
    return 1;
  }
  for (uint64_t c = 1; c < kColours; ++c) {
    if (Leaf4kRaw(va | (c << kColourShift)) != w || Leaf4kRaw(pa | (c << kColourShift)) != id) return 2;
  }
  return 0;
}

/* Whether the text page at va is read-only at the identity address of its physical page: va present
   (its own leaf's write and execute bits are not read: the unit window's are UNIT_PERMS's, and the
   unit runs only there); CR0.WP set; the identity leaf present, mapping that page, not writable and,
   when EFER.NXE is set, execute-disable, each colour alias of the identity address giving the same
   leaf. 0 if so; 1 if a mapping is missing, the identity leaf is writable or (with NXE) executable,
   or WP is clear; 2 if a colour alias differs. */
static int PageIdentityReadOnlyWhy(uint64_t va) {
  const uint64_t w = Leaf4kRaw(va);
  if ((w & 1) == 0) return 1;
  const uint64_t pa = w & 0x000FFFFFFFFFF000ull;
  const uint64_t id = Leaf4kRaw(pa);
  const bool nxe = (rdmsr(kMsrEfer) & kEferNxe) != 0;
  if ((readcr0() & kCr0Wp) == 0 || (id & 1) == 0 || (id & 0x000FFFFFFFFFF000ull) != pa ||
      (id & kPteWritable) != 0 || (nxe && (id & kPteXd) == 0)) {
    return 1;
  }
  for (uint64_t c = 1; c < kColours; ++c) {
    if (Leaf4kRaw(pa | (c << kColourShift)) != id) return 2;
  }
  return 0;
}

/* The stack map's rules, for the grow routine (stack_x64.cc, GrowOnKernelStack), which bisects the
   entries by return point and rewrites the slots an entry lists (Scc/IR/StackMap.lean, "Table
   format"): nullptr, or the rule the unit fails. The extent rule (TablesIn) has bounded the table.
   - The return points strictly ascending (the bisection finds every entry).
   - The return points exactly the unit's call points: each is the pt of a call entry (kind 1) of
     the maps, and each call entry's pt is one of them (the bisection finds every frame a call
     suspended; morestack's ret label is a ret entry, kind 2, and is not one). Each side is looked
     up in the other's order, so a maps table out of order fails here rather than passing.
   - Every offset word an entry lists (stack and heap lists) 8-aligned and in its frame: below the
     frame record, -8 down to the stack's cap, or, at a prologue check's entry (its return point
     follows `call scc_rt_morestack`, E8 rel32), in the stub's six-word save area or a stack
     parameter's word 16 + 8j above the record, j < kMaxStackParams. */
static const char* StackMapWhy(const SccGcUnit* u) {
  // scc's limits: 32 arguments (Scc/IR/Core.lean, maxArgs), 6 of them in registers; the save area
  // is the 6 argument registers (Emit/X64Func.lean, the check stub); the cap is the stack's
  // (stack_x64.h, kSccStackCapBytes).
  constexpr int64_t kMaxStackParams = 32 - 6, kSaveWords = 6, kStackCap = int64_t{64} << 20;
  const uint64_t* tw = reinterpret_cast<const uint64_t*>(Rel(&u->desc->stackmap));
  const uint64_t n = tw[0];
  const uint64_t* e = tw + 1;  // n entries of 4 words: ret, nStack, nHeap, first
  const int64_t* offs = reinterpret_cast<const int64_t*>(tw + 1 + 4 * n);
  const uint64_t text = u->text_end - u->text_start;
  for (uint64_t i = 1; i < n; ++i) {
    if (e[4 * i] <= e[4 * (i - 1)]) return "its stack map's return points are not strictly sorted";
  }
  for (uint64_t i = 0; i < n; ++i) {
    const uint64_t r = e[4 * i];
    if (r >= text) return "its stack map's return points are not its call points";
    uint64_t lo, hi;
    Lookup(u, u->text_start + r, &lo, &hi);
    bool call = false;
    for (uint64_t k = lo; k < hi; ++k) call = call || (Entry(u, k)->kind & kSccGcKindMask) == kSccGcCall;
    if (!call) return "its stack map's return points are not its call points";
  }
  for (uint64_t k = 0; k < u->maps->n_entries; ++k) {
    const SccGcMapEntry* x = Entry(u, k);
    if ((x->kind & kSccGcKindMask) != kSccGcCall) continue;
    uint64_t a = 0, b = n;
    while (a < b) {
      const uint64_t mid = a + (b - a) / 2;
      if (e[4 * mid] < x->pt) a = mid + 1; else b = mid;
    }
    if (a == n || e[4 * a] != x->pt) return "its stack map's return points are not its call points";
  }
  for (uint64_t i = 0; i < n; ++i) {
    const uint64_t r = e[4 * i], c = u->text_start + r - 5;
    const bool check = u->ms_start != 0 && r >= 5 && reinterpret_cast<const uint8_t*>(c)[0] == 0xE8 &&
                       CallTarget(c) == u->ms_start;
    for (uint64_t j = 0; j < e[4 * i + 1] + e[4 * i + 2]; ++j) {
      const int64_t o = offs[e[4 * i + 3] + j];
      const bool below = o <= -8 && o >= -kStackCap;
      const bool saved = o <= -8 && o >= -8 * kSaveWords;
      const bool param = o >= 16 && o < 16 + 8 * kMaxStackParams;
      if (o % 8 != 0 || !(check ? saved || param : below)) return "its stack map has an offset outside its frame";
    }
  }
  return nullptr;
}

const char* SccGcLoadMaps(const SccGcDesc* desc, uint64_t ro_lo, uint64_t ro_hi, uint64_t code_lo, uint64_t code_hi,
                          uint64_t* maps_version, uint64_t* flags) {
  if (gGcMapsAccepted != nullptr) return "a unit's GC tables were accepted already (one unit per boot)";
  if (const char* why = TablesIn(desc, ro_lo, ro_hi)) return why;
  // The tables' text inside the executable segment, whose every page the text loop below checks.
  const uint64_t ts = Rel(&desc->text_start), te = Rel(&desc->text_end);
  if (ts < code_lo || ts >= te || te > code_hi) return "its GC tables' text is not inside its executable segment";
  // The extent rule bounds the tables only while their segment cannot change: every page of it
  // read-only at every mapping the kernel keeps, from here on (the loader made it so).
  for (uint64_t va = ro_lo & ~uint64_t{4095}; va < ro_hi; va += 4096) {
    if (const int k = PageReadOnlyWhy(va); k != 0) {
      return k == 1 ? "its GC tables' segment is not read-only at every mapping (unit window, identity)"
                    : "its GC tables' segment has a colour alias that differs";
    }
  }
  // The text stays as checked only while no kernel store reaches it through the identity address of
  // its physical pages: every page of the executable segment read-only there, and execute-disable
  // with NXE, from here on (the loader made it so).
  for (uint64_t va = code_lo & ~uint64_t{4095}; va < code_hi; va += 4096) {
    if (const int k = PageIdentityReadOnlyWhy(va); k != 0) {
      return k == 1 ? "its text is not read-only and execute-disable at its identity address"
                    : "its text's identity address has a colour alias that differs";
    }
  }
  SccGcUnit u;
  int code;
  if (const char* why = UnitFromDesc(desc, &u, &code)) return why;
#if !(defined(KRAKEN_GC_LOADPASS_NEG) && KRAKEN_GC_LOADPASS_NEG)
  // Every entry once, at load: the version-3 rules then hold for the whole
  // table before the unit runs (Choose still checks each entry it reads).
  for (uint64_t i = 0; i < u.maps->n_entries; ++i) {
    if (const char* why = EntryWhy(&u, Entry(&u, i))) return why;
  }
#endif
  if (desc->stackmap != 0) {
    if (const char* why = StackMapWhy(&u)) return why;
  }
  gGcMapsAccepted = desc;
  *maps_version = u.maps->version;
  *flags = u.flags;
  return nullptr;
}

/* The consumer's register rule: a register that a pair record's word names must be one of x64's 16
   general registers. The load pass admits 0-31 for a pair's register as for every root's (RegOk, the
   gpr test in EntryWhy); this rule is checked where the records are used (SccGcEntryPairs). */
constexpr int64_t kX64Gprs = 16;
static bool PairRegsUsable(uint64_t n, const int64_t* w) {
  for (uint64_t i = 0; i < kPairWords * n; ++i) {
    if (!RootIsSlot(w[i]) && RootReg(w[i]) >= kX64Gprs) return false;
  }
  return true;
}

int SccGcEntryPairs(const SccGcUnit* u, const SccGcMapEntry* x, uint64_t* n,
                    const int64_t** words) {
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  // A version-2 unit's maps carry no pair records, yet in a DOMAINS image it may reach the domain
  // routines (the fill of its table is not checked): "no pairs" would be false, so it is refused.
  if (u->entry_words != kEntryWordsV3) {
    *n = 0;
    *words = nullptr;
    return kSccGcRefused;
  }
#endif
  *n = EntryPairs(u, x);
  *words = *n == 0 ? nullptr : Roots(u) + x->first_root + x->n_roots + 2 * x->n_derived + x->n_saves;
  if (*n != 0 && !PairRegsUsable(*n, *words)) {
    *n = 0;
    *words = nullptr;
    return kSccGcRefused;
  }
  return 0;
}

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

/* The reach check (gctab_x64.h). After every other line, so that no line above moves. */
const char* SccGcReachCheck() {
  const SccGcDesc* d = gRawUnitCode.desc;
  // No accepted descriptor (a loader that skipped the load pass): nothing to vouch for, and every
  // lookup is refused without the latch.
  if (d == nullptr || d != gGcMapsAccepted || gGcReachChecked) return nullptr;
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  SccGcUnit u;
  int code;
  if (const char* why = UnitFromDesc(d, &u, &code)) return why;
  if (u.entry_words == kEntryWordsV3 && (u.flags & kMapsFlagDomain) == 0) {
    // Read-only at every mapping of the table's page the kernel keeps: the unit window (t) and the
    // identity map of its physical page, each with its colour aliases (PageReadOnlyWhy).
    const uint64_t t = gRawUnitCode.kabi;
    if (const int k = PageReadOnlyWhy(t); k != 0) {
      return k == 1 ? "a non-domain unit's routine table is not read-only when its slots are checked"
                    : "a non-domain unit's routine table has a colour alias that differs when its slots are checked";
    }
    const SccUnitKabi* table = reinterpret_cast<const SccUnitKabi*>(t);
    if (table->slot_count > kSccKabiSlotCount) return "a non-domain unit's routine table has too many slots";
    for (uint64_t i = 0; i < table->slot_count; ++i) {
      const void* e = KabiNoDomEntry(i);
      if (e != nullptr && table->routine[i] != e) {
        return "a non-domain unit's routine table gives a domain slot a routine other than its fault entry";
      }
    }
    // Past its slot count the table holds no routine at all (the loader fills only the unit's slots,
    // and the file's words there are zero), so a shorter table (17 or 24 slots) names no domain routine.
    for (uint64_t i = table->slot_count; i < kSccKabiSlotCount; ++i) {
      if (table->routine[i] != nullptr) {
        return "a non-domain unit's routine table has a word past its slot count that is not zero";
      }
    }
  }
#endif
  gGcReachChecked = true;
  return nullptr;
}
