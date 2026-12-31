/*
 * Kraken EFI stub, x86-64: the closure-check debug lever (closure_check_x64.h; built only with
 * GC_CLOSURE_CHECK=1). Untrusted, debug-only. Independence: it builds a thread's registers from the TCB
 * and walks its frames with gctab's maps API itself; it calls no marker, gcroots or gcmark function (the
 * build's nm check), and reads the marker's bits only through the heal's set (HealMarkBitsOf).
 * Stated limits: a misreading of the TCB layout or of gctab's maps shared with the marker is not caught; the
 * line closures' envs are read at the term (later than MarkKernelRoots), which relies on a kernel env store
 * being covered by the barrier or the young window.
 */
#include "closure_check_x64.h"

#include "debug.h"        // PANIC, DisplayString, DisplayUint64
#include "gctab_x64.h"    // SccGcFindUnit, SccGcChooseEntry, SccGcRootWords, SccGcDecodeRoot, SccGcDecodeSave
#include "heal_x64.h"     // heal_mark_x64.h: gHealMark, HealMarkTag, HealMarkBitsOf, HealLoad64
#include "heap_x64.h"     // HeapSBase, HeapMappedBytes, HeapRegionState, kBlockBytes
#include "line_x64.h"     // LineSlot, kLines, LineSlotAt
#include "ord_x64.h"      // OrdLoad64, OrdStore64, OrdFetchOr64, Xadd64, Cas64
#include "runtime_x64.h"  // SccTcb, kSaved*, kThread*
#include "windows_x64.h"  // kSlotWindowBase, kSlotStride, kTcbPrefix, kColourMask
#include "x64.h"          // Load16, rdtsc
#include "x64_mmu.h"      // AllocatePages

#if !defined(KRAKEN_HEAL_MARK) || !KRAKEN_HEAL_MARK
#error "GC_CLOSURE_CHECK needs the heal's mark mode (build.sh)"
#endif

extern "C" uint64_t SlotWindowMark();  // ord_x64.asm
extern uint64_t gTicksPerSecond;      // stub_x64.cc

namespace {

constexpr uint64_t kCkptScan = uint64_t{1} << 63;  // marker_roots_x64.h kCkptScanning: a walker's claim
constexpr uint64_t kHdrTag = 7, kHdrFloor = 256;   // the header's tag and floor (runtime_x64.cc's layout)
constexpr unsigned kHdrN = 8, kHdrM = 22, kHdrLen = 36;
constexpr uint64_t kF14 = (uint64_t{1} << 14) - 1, kF28 = (uint64_t{1} << 28) - 1;
constexpr uint64_t kMaxSlots = 4096;   // the coverage record; a slot past it is counted, not judged
constexpr uint64_t kMaxFrames = 1 << 16;
constexpr uint64_t kPage = 4096;

struct CcCounts {
  uint64_t terms, clean, incomplete, refusals, bad_headers, slots_over, young_late, late_walks, doubles, walks, roots,
      marked, young, words, young_groups, ticks_roots, ticks_copy, ticks_scan, max_term, neg_dropped, neg_none, rbits;
};
CcCounts gC;  // Xadd64 (CcRoots, any CPU) or the flipper's own (CcTerm)

uint64_t* gR;  // the lever's roots for the generation being marked: one bit per header word of S
uint64_t* gM;  // M': the marker's bits copied at the term
uint64_t* gY;  // Y': the heal's young table copied at the term
uint64_t gS, gBytes, gWords, gGroups;
uint64_t gRec[kMaxSlots];  // per slot: the generation of its last recorded walk
uint64_t gReady;           // 0, 1 (allocating), 2 (ready)
uint64_t gJudged;          // the last generation CcTerm judged (a walk for it or below is late)
uint64_t gInflight;        // CcRoots calls running
uint64_t gIncGen;          // the last generation a walk of was refused
uint64_t gIncomplete;      // cumulative: refused walks and unjudgeable terms (reclaim's gate word)
#if defined(KRAKEN_GC_CLOSURE_CHECK_NEG) && KRAKEN_GC_CLOSURE_CHECK_NEG == 1
uint64_t gNegDone;  // drop_root: the header whose bit was cleared
#endif

void Add(uint64_t CcCounts::*f, uint64_t d) { Xadd64(&(gC.*f), d); }

void Init() {
  if (OrdLoad64(&gReady) == 2) return;
  if (Cas64(&gReady, 0, 1) == 0) {
    gS = HeapSBase();
    gBytes = HeapMappedBytes();
    if (gS == 0 || gBytes == 0 || gBytes % kBlockBytes != 0) PANIC("closure: before HeapSetup, or S not whole groups");
    gWords = gBytes / 512;
    gGroups = gBytes / kBlockBytes;
    // AllocatePages PANICs when its block is exhausted (x64_mmu.cc); it never returns 0.
    gR = reinterpret_cast<uint64_t*>(AllocatePages((gWords * 8 + kPage - 1) / kPage));
    gM = reinterpret_cast<uint64_t*>(AllocatePages((gWords * 8 + kPage - 1) / kPage));
    gY = reinterpret_cast<uint64_t*>(AllocatePages((gGroups * 8 + kPage - 1) / kPage));
    for (uint64_t i = 0; i < gWords; ++i) gR[i] = 0;
    OrdStore64(&gReady, 2);
    return;
  }
  const uint64_t bound = rdtsc() + gTicksPerSecond;
  while (OrdLoad64(&gReady) != 2) {
    if (rdtsc() > bound) PANIC("closure: the lever's setup took a second");
    __asm__ volatile("pause");
  }
}

bool IsHdr(uint64_t w) { return (w & kHdrTag) == kHdrTag && w >= kHdrFloor; }

// The header word of the object v refers to, or 0 (null, a niche, outside S, not a base).
uint64_t HdrOf(uint64_t v) {
  const uint64_t b = (v >> 47) == 0 ? v & ~kColourMask : v;
  if (b < kHdrFloor || b < gS + 8 || b - gS >= gBytes || b % 8 != 0) return 0;
  return IsHdr(OrdLoad64(reinterpret_cast<const uint64_t*>(b - 8))) ? b - 8 : 0;
}

bool BitOf(const uint64_t* m, uint64_t h) {
  const uint64_t i = (h - gS) / 8;
  return (m[i / 64] >> (i % 64)) & 1;
}

void Root(uint64_t v) {
  const uint64_t h = HdrOf(v);
  if (h == 0) return;
  const uint64_t i = (h - gS) / 8;
  OrdFetchOr64(&gR[i / 64], uint64_t{1} << (i % 64));
  Add(&CcCounts::roots, 1);
}

bool YoungBy(uint64_t y, uint64_t h, uint64_t tag) { return (y >> 48) == tag && h >= (y & kHealMarkThrMask); }
bool YoungCopy(uint64_t h, uint64_t tag) { return YoungBy(gY[(h - gS) / kBlockBytes], h, tag); }
uint64_t YthrLive(uint64_t h) { return HealLoad64(&gHealMark.ythr[(h - gS) / kBlockBytes]); }

bool InStk(const SccTcb* t, uint64_t a, uint64_t bytes) {
  return a % 8 == 0 && a >= t->stack_base && a <= t->stack_top && bytes <= t->stack_top - a;
}

bool AtMsCall(uint64_t pc) {
  SccGcUnit u = {};
  if (SccGcFindUnit(pc, &u) < 0 || u.ms_start == 0) return false;
  return pc == u.ms_start + 15 || pc == u.ms_ret - 1;
}

// t's roots into gR by the lever's own walk: false if it cannot (a refusal, counted by the caller).
bool Walk(const SccTcb* t) {
  SccGcThreadRegs r = {};
  const GprBlock& g = t->gprs;
  switch (t->saved) {
    case kSavedFull: {  // never run: its spawn words
      const uint64_t w[6] = {g.rdi, g.rsi, g.rdx, g.rcx, g.r8, g.r9};
      for (uint64_t v : w) Root(v);
      return true;
    }
    case kSavedPreempted:
      if ((t->drive_flags & 1) == 0) return false;  // mid-block: no exact maps
      SccGcRegsFromTcb(t, &r);
      break;
    case kSavedAtYield:
    case kSavedAtCall:
      if (t->saved == kSavedAtYield) {  // the routine had returned: its results
        const uint64_t w[3] = {g.rax, g.rdx, g.rcx};
        for (uint64_t v : w) Root(v);
      }
      r.gpr[3] = g.rbx, r.gpr[5] = g.rbp, r.gpr[12] = g.r12, r.gpr[13] = g.r13, r.gpr[14] = g.r14, r.gpr[15] = g.r15;
      if (!InStk(t, g.rsp, 8)) return false;
      r.pc = *reinterpret_cast<const uint64_t*>(g.rsp);
      r.gpr[4] = g.rsp + 8;
      r.blocked = true;
      if (AtMsCall(r.pc)) {  // in a routine morestack called: the stub's frame, through morestack's record
        if (!InStk(t, g.rbp, 16)) return false;
        const uint64_t* rec = reinterpret_cast<const uint64_t*>(g.rbp);
        r.gpr[5] = rec[0];
        r.pc = rec[1];
        r.gpr[4] = g.rbp + 16;
      }
      break;
    default:
      return false;
  }
  uint64_t* loc[16];
  for (int i = 0; i < 16; ++i) loc[i] = &r.gpr[i];
  SccGcUnit u = {};
  if (SccGcFindUnit(r.pc, &u) < 0) return false;
  const uint64_t pc = r.pc, sp = r.gpr[4];
  uint64_t fp = r.gpr[5], up_fp = 0, up_ra = 0, base = 0;
  bool blocked_next = false, so = false;
  const SccGcMapEntry* e = nullptr;
  auto up = [&](uint64_t f) {
    if (!InStk(t, f, 8)) return false;
    up_fp = reinterpret_cast<const uint64_t*>(f)[0];
    if (up_fp == 0) return true;
    if (!InStk(t, f, 16)) return false;
    up_ra = reinterpret_cast<const uint64_t*>(f)[1];
    return true;
  };
  if (r.blocked) {
    up_fp = fp, up_ra = pc, blocked_next = true;
  } else {
    const int ms = SccGcInMorestack(&u, pc, fp, sp);
    if (ms < 0 || (ms != 0 && pc != u.ms_ret)) return false;
    if (SccGcChooseEntry(&u, pc, kSccGcAtOwnPc, &e, &so) != 1) return false;
    if ((e->kind & kSccGcFramelessBit) != 0) {
      base = sp - 8;
      up_fp = fp;
      if (fp != 0) {
        if (!InStk(t, sp, 8)) return false;
        up_ra = *reinterpret_cast<const uint64_t*>(sp);
      }
    } else {
      base = fp;
      if (!up(fp)) return false;
    }
  }
  for (uint64_t frames = 0;; ++frames) {
    if (frames > kMaxFrames) return false;
    if (e != nullptr) {
      const int64_t* w = SccGcRootWords(&u) + e->first_root;
      const bool frameless = (e->kind & kSccGcFramelessBit) != 0;
      for (uint64_t i = 0; i < e->n_roots; ++i) {
        SccGcRootWord rw;
        SccGcDecodeRoot(w[i], &rw);
        uint64_t* where;
        if (rw.is_slot) {
          if ((e->kind & kSccGcKindMask) == kSccGcRet || (frameless && rw.off < 16)) return false;
          const uint64_t a = base + static_cast<uint64_t>(rw.off);
          if (!InStk(t, a, 8)) return false;
          where = reinterpret_cast<uint64_t*>(a);
        } else {
          if (!rw.reg_ok) return false;
          if (so && !SccGcCalleeSaved(rw.reg)) continue;  // a call entry reads its callee-saved registers only
          if (rw.reg >= 16) return false;                 // a vector register: none is saved
          where = loc[rw.reg];
        }
        if (rw.tag == 1) continue;  // a stack address
        Root(*where);
      }
      // Derived pairs: each base is among the entry's roots. Then the save words: where the caller's
      // callee-saved registers are.
      for (uint64_t j = 0; j < e->n_saves; ++j) {
        int64_t reg, off;
        SccGcDecodeSave(w[e->n_roots + 2 * e->n_derived + j], &reg, &off);
        const uint64_t a = fp + static_cast<uint64_t>(off);
        if (reg < 0 || reg >= 16 || !InStk(t, a, 8)) return false;
        loc[reg] = reinterpret_cast<uint64_t*>(a);
      }
      e = nullptr;
    }
    if (up_fp == 0) return true;
    fp = up_fp;
    const uint64_t ra = up_ra;
    if (!InStk(t, fp, 8)) return false;
    const bool blocked = blocked_next;
    blocked_next = false;
    if (!SccPcInUnitCode(ra)) return false;
    if (SccGcChooseEntry(&u, ra, blocked ? kSccGcBlockedInRoutine : kSccGcCallerFrame, &e, &so) != 1) return false;
    base = fp;
    if (!up(fp)) return false;
  }
}

void NoteIncomplete(uint64_t gen) {
  Xadd64(&gIncomplete, 1);
  for (uint64_t m = OrdLoad64(&gIncGen); m < gen;) {
    const uint64_t was = Cas64(&gIncGen, m, gen);
    if (was == m) break;
    m = was;
  }
}

void Violation(char cause, uint64_t src, uint64_t i, uint64_t tgt, uint64_t gen) {
  DisplayString("closure: edge ");
  DisplayUint64(src);
  DisplayString("+");
  DisplayUint64(i);
  DisplayString(" -> ");
  DisplayUint64(tgt);
  DisplayString(" (generation ");
  DisplayUint64(gen);
  if (cause != 'C') {
    DisplayString(", ythr word ");
    DisplayUint64(YthrLive(tgt));
  }
  DisplayString(cause == 'R' ? ", cause R)\n" : cause == 'F' ? ", cause F)\n" : ", cause C)\n");
  if (cause == 'C') PANIC("closure: a unit thread reached the generation without a walk (cause C)");
  PANIC("closure: an object the closure reaches is neither marked nor young");
}

void ScanObj(uint64_t h, uint64_t hd, uint64_t tag, uint64_t gen) {
  const uint64_t m = (hd >> kHdrM) & kF14, len = (hd >> kHdrLen) & kF28, trace = len * m;
  if (8 * trace > h - gS) {
    Add(&CcCounts::bad_headers, 1);
    return;
  }
  Add(&CcCounts::words, trace);
  for (uint64_t j = 0; j < trace; ++j) {
    const uint64_t tgt = HdrOf(OrdLoad64(reinterpret_cast<const uint64_t*>(h - 8 - 8 * j)));
    if (tgt == 0 || BitOf(gM, tgt) || YoungCopy(tgt, tag)) continue;
    if (YoungBy(YthrLive(tgt), tgt, tag)) {
      Add(&CcCounts::young_late, 1);
      continue;
    }
    Violation('F', h, j, tgt, gen);
  }
}

bool HoldsObjects(HeapRegion r) {
  return r == kRegAllocating || r == kRegAllocated || r == kRegRunHead;
}

}  // namespace

void CcRoots(const SccTcb* t) {
  if (t->kernel_code != 0) return;
  Init();
  const uint64_t gen = OrdLoad64(&t->ckpt) & ~kCkptScan;
  const uint64_t slot = (reinterpret_cast<uint64_t>(t) - kTcbPrefix - kSlotWindowBase) / kSlotStride;
  Xadd64(&gInflight, 1);  // locked: ordered before the gJudged load (CcTerm's side is a locked exchange)
  if (gen <= OrdLoad64(&gJudged)) {  // after its term (a late checkpoint, legal): coverage recorded, not judged
    if (slot < kMaxSlots) __atomic_exchange_n(&gRec[slot], gen, __ATOMIC_SEQ_CST);
    Add(&CcCounts::late_walks, 1);
    Xadd64(&gInflight, ~uint64_t{0});
    return;
  }
  if (slot >= kMaxSlots) {
    Add(&CcCounts::slots_over, 1);
    NoteIncomplete(gen);
  } else if (__atomic_exchange_n(&gRec[slot], gen, __ATOMIC_SEQ_CST) == gen) {
    Add(&CcCounts::doubles, 1);  // a rewalk at the same generation: legal, counted
  }
  const uint64_t t0 = rdtsc();
  if (!Walk(t)) {
    Add(&CcCounts::refusals, 1);
    NoteIncomplete(gen);
  }
  Add(&CcCounts::walks, 1);
  Add(&CcCounts::ticks_roots, rdtsc() - t0);
  Xadd64(&gInflight, ~uint64_t{0});
}

void CcTerm(uint64_t gen) {
  Init();
  const uint64_t t0 = rdtsc();
  // A walk that starts now is late. A locked exchange, so the gInflight load below cannot pass it (TSO lets a
  // plain store's later load go first): with CcRoots' locked increment before its gJudged load, either side
  // sees the other (a walk is waited for, or it reads gJudged and stays out of gR).
  __atomic_exchange_n(&gJudged, gen, __ATOMIC_SEQ_CST);
  const uint64_t bound = t0 + gTicksPerSecond;
  while (OrdLoad64(&gInflight) != 0) {
    if (rdtsc() > bound) PANIC("closure: a walk ran a second past the term");
    __asm__ volatile("pause");
  }
  const uint64_t hg = gen + 1, tag = HealMarkTag(hg);  // the heal's generation during marker cycle gen
  if (gHealMark.groups != gGroups) PANIC("closure: the heal's young table is not S's groups");
  const uint64_t* bits = HealMarkBitsOf(hg);  // the marker's bitmap (bound to it at MarkHealFlip); PANICs otherwise
  for (uint64_t i = 0; i < gWords; ++i) gM[i] = OrdLoad64(&bits[i]);
  for (uint64_t i = 0; i < gGroups; ++i) gY[i] = HealLoad64(&gHealMark.ythr[i]);
  for (uint64_t i = 0; i < kLines; ++i) {  // the kernel's roots: the line closures' envs (one 16-byte load)
    LineSlot* s = LineSlotAt(i);
    if (s == nullptr) break;
    uint64_t code = 0, env = 0;
    Load16(reinterpret_cast<uint64_t>(s->closure), &code, &env);
    if (code != 0) Root(env);
  }
  const uint64_t t1 = rdtsc();
  Add(&CcCounts::ticks_copy, t1 - t0);
#if defined(KRAKEN_GC_CLOSURE_CHECK_NEG) && KRAKEN_GC_CLOSURE_CHECK_NEG == 1  // drop_root: the teeth
  if (gNegDone == 0) {
    for (uint64_t w = 0; w < gWords && gNegDone == 0; ++w) {
      for (uint64_t m = gR[w] & gM[w]; m != 0; m &= m - 1) {
        const uint64_t b = static_cast<uint64_t>(__builtin_ctzll(m)), h = gS + 8 * (64 * w + b);
        if (YoungCopy(h, tag) || YoungBy(YthrLive(h), h, tag)) continue;
        gM[w] &= ~(uint64_t{1} << b);
        gNegDone = h;
        Add(&CcCounts::neg_dropped, 1);
        DisplayString("closure: neg drop_root: cleared ");
        DisplayUint64(h);
        DisplayString("\n");
        break;
      }
    }
    if (gNegDone == 0) Add(&CcCounts::neg_none, 1);
  }
#endif
  // (R): every root in K.
  for (uint64_t w = 0; w < gWords; ++w) {
    Add(&CcCounts::rbits, static_cast<uint64_t>(__builtin_popcountll(gR[w])));
    for (uint64_t m = gR[w] & ~gM[w]; m != 0; m &= m - 1) {
      const uint64_t h = gS + 8 * (64 * w + static_cast<uint64_t>(__builtin_ctzll(m)));
      if (YoungCopy(h, tag)) continue;
      if (YoungBy(YthrLive(h), h, tag)) {
        Add(&CcCounts::young_late, 1);
        continue;
      }
      Violation('R', 0, 0, h, gen);
    }
  }
  // (F): every trace word of a marked object, then of each young object, in K.
  for (uint64_t w = 0; w < gWords; ++w) {
    for (uint64_t m = gM[w]; m != 0; m &= m - 1) {
      const uint64_t h = gS + 8 * (64 * w + static_cast<uint64_t>(__builtin_ctzll(m)));
      const uint64_t hd = OrdLoad64(reinterpret_cast<const uint64_t*>(h));
      if (!IsHdr(hd)) {
        Add(&CcCounts::bad_headers, 1);
        continue;
      }
      Add(&CcCounts::marked, 1);
      ScanObj(h, hd, tag, gen);
    }
  }
  for (uint64_t gi = 0; gi < gGroups; ++gi) {
    const uint64_t y = gY[gi];
    if ((y >> 48) != tag) continue;
    const uint64_t g0 = gS + gi * kBlockBytes;
    const HeapRegion st = HeapRegionState(g0);
    if (!HoldsObjects(st)) continue;  // a run's tail is parsed from its head
    Add(&CcCounts::young_groups, 1);
    uint64_t end = g0 + kBlockBytes;
    if (st == kRegRunHead) {
      while (end < gS + gBytes && HeapRegionState(end) == kRegRunTail) end += kBlockBytes;
    }
    const uint64_t thr = y & kHealMarkThrMask;
    // Objects from the threshold (an object boundary: a TAMS or the group's start): trace words, then a
    // header, then its scalars. A trace word or a zero is never a header (low bits 0); scalars are hopped.
    for (uint64_t p = thr > g0 ? thr : g0; p + 8 <= end;) {
      const uint64_t hd = OrdLoad64(reinterpret_cast<const uint64_t*>(p));
      if (!IsHdr(hd)) {
        p += 8;
        continue;
      }
      if (!BitOf(gM, p)) {
        Add(&CcCounts::young, 1);
        ScanObj(p, hd, tag, gen);
      }
      const uint64_t scal = 8 * ((hd >> kHdrLen) & kF28) * ((hd >> kHdrN) & kF14);
      if (scal > end - p) break;
      p += 8 + scal;
    }
  }
  // Coverage: every unit thread whose ckpt reached gen had a walk recorded for gen.
  const uint64_t hi = SlotWindowMark();
  for (uint64_t a = kSlotWindowBase; a < hi; a += kSlotStride) {
    const SccTcb* t = reinterpret_cast<const SccTcb*>(a + kTcbPrefix);
    if (t->kernel_code != 0) continue;
    const uint64_t st = OrdLoad64(reinterpret_cast<const uint64_t*>(&t->state));
    if (st != kThreadRunnable && st != kThreadBlocked && st != kThreadRunning) continue;
    if ((OrdLoad64(&t->ckpt) & ~kCkptScan) < gen) continue;  // pending: the marker's own PANIC before the term
    const uint64_t slot = (a - kSlotWindowBase) / kSlotStride;
    if (slot >= kMaxSlots) continue;  // counted at its walk
    // A dispatch or switch-out that flipped ckpt to gen after the term records its late walk just after its CAS
    // (phase_x64.cc PhaseCkptFlip, interrupts masked): a miss is waited for, 100 ms, before it is cause C.
    const uint64_t until = rdtsc() + gTicksPerSecond / 10;  // 100 ms: a descheduled vCPU under TCG
    while (OrdLoad64(&gRec[slot]) != gen && rdtsc() < until) __asm__ volatile("pause");
    if (OrdLoad64(&gRec[slot]) != gen) Violation('C', reinterpret_cast<uint64_t>(t), st, OrdLoad64(&t->ckpt), gen);
  }
  const uint64_t t2 = rdtsc();
  Add(&CcCounts::ticks_scan, t2 - t1);
  if (t2 - t0 > gC.max_term) gC.max_term = t2 - t0;
  ++gC.terms;
  if (OrdLoad64(&gIncGen) == gen || gC.bad_headers != 0) {
    ++gC.incomplete;
  } else {
    ++gC.clean;
  }
  for (uint64_t i = 0; i < gWords; ++i) gR[i] = 0;  // the next generation's walks start after MarkFlip(gen + 1)
}

void CcReport() {
  const uint64_t v[] = {gC.terms,       gC.clean,      gC.incomplete,   gC.refusals,   gC.bad_headers, gC.slots_over,
                        gC.young_late,  gC.late_walks, gC.doubles,      gC.walks,      gC.roots,       gC.rbits,
                        gC.marked,      gC.young,      gC.words,        gC.young_groups, gC.ticks_roots, gC.ticks_copy,
                        gC.ticks_scan,  gC.max_term,   gC.neg_dropped,  gC.neg_none};
  static const char* const kLabels[] = {
      "closure: terms ", ", clean ", ", incomplete ", " (walks refused ", ", bad headers ", ", slots over ",
      "), violations 0, young-late ", ", late walks ", ", doubles ", "; walks ", ", roots ", " (bits ",
      "); objects marked ", " young ", ", words tested ", ", young groups ", "; ticks roots ", " copy ",
      " scan ", ", max term ", "; neg dropped ", " none "};
  for (uint64_t i = 0; i < sizeof(v) / sizeof(v[0]); ++i) {
    DisplayString(kLabels[i]);
    DisplayUint64(v[i]);
  }
  DisplayString("\n");
}

uint64_t CcIncomplete() { return OrdLoad64(&gIncomplete); }
