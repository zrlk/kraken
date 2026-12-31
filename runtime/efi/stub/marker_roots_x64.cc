/*
 * Kraken EFI stub, x86-64: the marker's roots and its calls from the phase
 * layer (marker_roots_x64.h, mark_x64.h; built only in the marker's test
 * image, GC_MARKER_TEST=2).
 */
#include "marker_roots_x64.h"

#include "debug.h"         // PANIC, DisplayString, DisplayUint64
#include "gcroots_x64.h"   // SccGcRootIter, SccGcRootsBegin, SccGcRootsNext
#include "heal_x64.h"      // HealCountsNow (KRAKEN_HEAL_MARK)
#include "line_x64.h"      // LineSlot, kLines, LineSlotAt
#include "mark_x64.h"      // MarkFlip, MarkCheckpoint, MarkFlipDone, MarkRound
#include "marker_x64.h"    // MarkBitmapClear, MarkCountsOf
#include "marktrace_x64.h" // MarkObject, MarkDrain, TraceCountsOf
#include "ord_x64.h"       // OrdLoad64, OrdStore64, Xadd64, Cas64, IrqSaveCli, IrqRestore
#include "runtime_x64.h"   // SccTcb, kSaved*, kThread*
#include "windows_x64.h"   // kSlotWindowBase, kSlotStride, kTcbPrefix, kColourMask
#include "x64.h"           // Load16, rdtsc
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
#include "marker_dom_x64.h"  // MarkDomWalk: a walked thread's roots charged to its record, or a victim's not walked
#endif

extern "C" uint64_t SlotWindowMark();  // ord_x64.asm (domain_x64.cc declares it the same way)
extern uint64_t gTicksPerSecond;      // stub_x64.cc

namespace {

MarkRootCounts gRc;  // shared words, Xadd64 only
// The first refused walk, for the report (the first refuser to win gFirstRefusedTaken writes the rest).
uint64_t gFirstRefusedTaken, gFirstRefusedSaved, gFirstRefusedPc, gFirstRefusedFlags;
const char* gFirstRefusedWhy;
uint64_t gMarkGen;   // the generation of the last MarkFlip (the flipper writes it; gPhaseGen's value once published)
uint64_t gMarkTerm = 0;  // the generation whose term was reached (after MarkTryTerminate closed the queue)
constexpr uint64_t kMarkTermRounds = 64;  // a PANIC past it (a mutator that keeps pushing)

void Count(uint64_t MarkRootCounts::*f) { Xadd64(&(gRc.*f), 1); }

void NoteRefused(const SccTcb* t, const SccGcThreadRegs& r, const char* why) {
  if (Cas64(&gFirstRefusedTaken, 0, 1) != 0) return;
  gFirstRefusedWhy = why;
  gFirstRefusedSaved = t->saved;
  gFirstRefusedFlags = t->drive_flags;
  gFirstRefusedPc = r.pc;
}

void Max(uint64_t* p, uint64_t v) {
  for (uint64_t m = OrdLoad64(p); m < v;) {
    const uint64_t was = Cas64(p, m, v);
    if (was == m) break;
    m = was;
  }
}

// One thread's walk (A and B share it). t is stopped and nobody else runs it.
// A root word: marked (before the term), or only tested after it (late:
// nothing is pushed into a queue nobody drains).
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
// The record the thread being walked on this CPU charges its roots to (MarkThreadRoots sets it; a walk
// runs masked on one CPU from its claim to its release, MarkCheckpoint masked too).
uint64_t gWalkRec[kMaxCpus];
#endif
void Root(uint64_t v, bool late) {
  if (!late) {
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
    MarkObjectUnder(v, gWalkRec[ThisCpuIndex()]);  // strips the colour; irq-safe
#else
    MarkObject(v);  // strips the colour; irq-safe
#endif
    return;
  }
  if (MarkPeek(v) != kTraceUnmarked) return;  // marked, or no heap base (counted there)
  const uint64_t b = (v >> 47) == 0 ? v & ~kColourMask : v;
  if (!MarkYoung(b - 8)) Count(&MarkRootCounts::late_roots);  // wanted 0 (with the barrier; informational without it)
}

int WalkThread(SccTcb* t, bool late) {
  SccGcThreadRegs regs = {};
  if (!MarkRegsOf(t, &regs)) {
    Count(&MarkRootCounts::regs_refused);
    return kSccGcWalkRefused;
  }
  SccGcRootIter it = {}; KRAKEN_MARK_HEAL_SRCMAP(t, regs)  // the register source map (marker_heal_x64.cc)
  int r = KRAKEN_MARK_ROOTS_BEGIN(&it, t, &regs);  // DOMAINS: it reads frame pairs (mark_x64.h)
  if (r != 0) {
    Count(&MarkRootCounts::walks_refused);
    NoteRefused(t, regs, it.error);
    return r;
  }
  SccGcRootLoc loc;
  for (;;) {
    r = SccGcRootsNext(&it, &loc);
    if (r == 0) break;
    KRAKEN_MARK_FRAME_EVENT(r, &it, t, regs, late)  // DOMAINS: the frame's pairs (mark_x64.h)
    if (r < 0) {
      Count(&MarkRootCounts::walks_refused);
      NoteRefused(t, regs, it.error);
      return r;
    }
    if (loc.kind == kSccGcRootVector || loc.where == nullptr) {
      Count(&MarkRootCounts::vectors_refused);
      continue;
    }
    if (loc.kind == kSccGcRootDerived) {  // its base is listed as a root of the same frame
      Count(&MarkRootCounts::derived_skipped);
      continue;
    }
    if (loc.tag == 1) {  // a stack address, not a heap root
      Count(&MarkRootCounts::stack_addrs);
      continue;
    }
    if (loc.kind == kSccGcRootRoutineArg) {  // maybe interior: skipped, counted (the header)
      Count(&MarkRootCounts::routine_args);
      continue;
    }
    Count(&MarkRootCounts::roots);
    Root(*loc.where, late);
    KRAKEN_MARK_HEAL_ROOT(t, regs, loc.where)  // (b): the root's source word to the generation's colour
  }
  Count(&MarkRootCounts::threads);
  return 0;
}

// kSavedFull (never run): its roots are the argument registers SpawnPublish stored.
void GreySpawnArgs(const SccTcb* t, bool late) {
  const uint64_t w[6] = {t->gprs.rdi, t->gprs.rsi, t->gprs.rdx, t->gprs.rcx, t->gprs.r8, t->gprs.r9};
  for (uint64_t v : w) {
    Count(&MarkRootCounts::spawn_words);
    Root(v, late);  // a word that is no heap base is counted by MarkObject, not marked
  }
}

// Stopped at a safe point and not running: Blocked (left at a call or a
// yield), or Runnable and left at a call, at a yield, at a drive's stop, or
// never run. kSavedNone (running, or not set up) is not.
bool StoppedNow(const SccTcb* t) {
  const uint64_t st = OrdLoad64(reinterpret_cast<const uint64_t*>(&t->state));
  if (st == kThreadBlocked) return t->saved == kSavedAtCall || t->saved == kSavedAtYield;
  if (st != kThreadRunnable) return false;
  return t->saved == kSavedAtCall || t->saved == kSavedAtYield || t->saved == kSavedFull ||
         (t->saved == kSavedPreempted && (t->drive_flags & 1) != 0);
}

// Whether pc is the return address of one of morestack's two calls (the template,
// gctab_x64.cc: push rbp; mov rbp, rsp; ...; call grow at +10; ...; call release at +27;
// pop rbp at +32; ret at +33 = ms_ret), in a unit with stack growth.
bool InMorestackCall(uint64_t pc) {
  SccGcUnit u = {};
  if (SccGcFindUnit(pc, &u) < 0 || u.ms_start == 0) return false;
  return pc == u.ms_start + 15 || pc == u.ms_ret - 1;
}

// MarkDrain until it reports the queue empty; false = another drainer, which
// never runs here (only MarkFlipDone drains): a 1 s bound, then PANIC.
void DrainAll() {
  const uint64_t bound = rdtsc() + gTicksPerSecond;
  while (!MarkDrain()) {
    Count(&MarkRootCounts::drains_busy);
    if (rdtsc() > bound) PANIC("marker: another drainer held the queue for a second");
    __asm__ volatile("pause");
  }
}

// The heal's counted pushes since its cycle opened (HealCountsNow().pushes + .overflow, heal_x64.h):
// monotone while the cycle stays open, so the termination loop compares two reads (s, e) of
// the same sum: a delta, never an absolute count. 0 without the heal's mark mode.
uint64_t HealPushes() {
#if defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK
  const HealCounts h = HealCountsNow();
  return h.pushes + h.overflow;
#else
  return 0;
#endif
}

}  // namespace

uint64_t gMarkOpenFrontiers = 0;  // incremented at a frontier's open, decremented at its close; 0 until frontiers exist

bool MarkRegsOf(const SccTcb* t, SccGcThreadRegs* r) {
  *r = {};
  const GprBlock& g = t->gprs;
  switch (t->saved) {
    case kSavedPreempted:
      if ((t->drive_flags & 1) == 0) return false;  // mid-block: never a checkpoint
      SccGcRegsFromTcb(t, r);
      return true;
    case kSavedAtCall:
    case kSavedAtYield:
      // Left at its call (thread_x64.h, "Kernel stack"): the slot entry saved the
      // callee-saved registers and rsp; rsp points at the return address
      // (ThreadResumeAtCall ends in `ret`), as gcmark_x64.cc's blocked case builds it.
      r->gpr[3] = g.rbx;
      r->gpr[5] = g.rbp;
      r->gpr[12] = g.r12;
      r->gpr[13] = g.r13;
      r->gpr[14] = g.r14;
      r->gpr[15] = g.r15;
      r->pc = *reinterpret_cast<const uint64_t*>(g.rsp);
      r->gpr[4] = g.rsp + 8;
      r->blocked = true;
      if (InMorestackCall(r->pc)) {
        // Left inside morestack's call of grow or release (the routine's return address is
        // in morestack, which has no call entry): the thread counts as blocked in a routine
        // called from the stub that called morestack, as gcmark_x64.cc's SccGcVerifyGrow
        // builds it. rbp is morestack's frame pointer (after release: the moved frame, as
        // morestack set rbp before the call); its record holds the stub's fp and the return
        // address into the stub. Morestack itself holds no root.
        const uint64_t* rec = reinterpret_cast<const uint64_t*>(g.rbp);
        r->gpr[5] = rec[0];
        r->pc = rec[1];
        r->gpr[4] = g.rbp + 16;
        Count(&MarkRootCounts::in_morestack);
      }
      r->routine = nullptr;  // the TCB does not record the routine: no routine
      r->routine_args = 0;   // arguments are listed (park has none; a print's
      return true;           // slice is live in its caller's frame)
    default:
      return false;  // kSavedNone (running) or kSavedFull (never run: its spawn words)
  }
}

int MarkThreadRoots(SccTcb* t, bool late) { KRAKEN_CC_ROOTS(t)
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
#if !defined(KRAKEN_MARKER_NEG) || KRAKEN_MARKER_NEG != 3  // MARKER_NEG=walker_unmasked: preemptible (its own PANIC is the row's)
  if ((readrflags() & kRflagsIf) != 0) PANIC("marker: a thread's roots walked with interrupts enabled (its record is per CPU)");
#endif
  if (!MarkDomWalk(t, late, &gWalkRec[ThisCpuIndex()])) return 0;  // a victim: none of its roots (the lazy reap)
#endif
  if (t->saved == kSavedFull) {  // the first dispatch of a never-run thread
    Count(&MarkRootCounts::fresh_args);
    GreySpawnArgs(t, late);
    KRAKEN_MARK_HEAL_TCB(t)
    return 0;
  }
#if !defined(KRAKEN_MARKER_NEG) || KRAKEN_MARKER_NEG != 9  // MARKER_NEG=no_yield_results: not greyed
  if (t->saved == kSavedAtYield) {  // the routine had returned: its results (rax, rdx, rcx) are in the TCB
    const uint64_t w[3] = {t->gprs.rax, t->gprs.rdx, t->gprs.rcx};
    for (uint64_t v : w) {
      Count(&MarkRootCounts::yield_results);
      Root(v, late);  // a word that is no heap base is counted by MarkObject, not marked
    }
  }
#endif
  KRAKEN_MARK_HEAL_TCB(t)
  return WalkThread(t, late);
}

void MarkStoppedWalk(uint64_t gen) {
  const uint64_t hi = SlotWindowMark();
  for (uint64_t a = kSlotWindowBase; a < hi; a += kSlotStride) {
    SccTcb* t = reinterpret_cast<SccTcb*>(a + kTcbPrefix);  // the TCB's place in its slot
    if (t->kernel_code != 0) continue;
    if (!StoppedNow(t)) continue;  // a hint: a claimed thread is checked again below
    const uint64_t seen = OrdLoad64(&t->ckpt);
    if (seen >= gen) continue;  // checkpointed already (a claimed word reads above every generation)
#if defined(KRAKEN_MARKER_NEG) && KRAKEN_MARKER_NEG == 3  // MARKER_NEG=walker_unmasked: preemptible while claimed
    [[maybe_unused]] const uint64_t fl = 0;
#else
    const uint64_t fl = IrqSaveCli();  // claim to release on this CPU, never preempted (the header, B)
#endif
    const uint64_t t0 = rdtsc();
    if (Cas64(&t->ckpt, seen, gen | kCkptScanning) != seen) {  // a dispatch won
#if !defined(KRAKEN_MARKER_NEG) || KRAKEN_MARKER_NEG != 3
      IrqRestore(fl);
#endif
      Count(&MarkRootCounts::stopped_lost);
      continue;
    }
    if (!StoppedNow(t)) PANIC("marker: a claimed thread is not stopped (it ran without its dispatch's flip)");
#if defined(KRAKEN_MARKER_NEG) && KRAKEN_MARKER_NEG == 3  // hold the claim, unmasked, across slice ends (forced preemption)
    for (const uint64_t until = rdtsc() + gTicksPerSecond / 20; rdtsc() < until;) __asm__ volatile("pause");
#endif
    Count(&MarkRootCounts::stopped_claimed);
    KRAKEN_MARK_NEG18_SKIP(t, gen) MarkThreadRoots(t);  // a refusal is counted; MarkReport PANICs on it
    if (!StoppedNow(t)) PANIC("marker: a claimed thread ran during its walk");
    OrdStore64(&t->ckpt, gen);  // release: a dispatch may run t now
    Max(&gRc.max_masked_ticks, rdtsc() - t0);
#if !defined(KRAKEN_MARKER_NEG) || KRAKEN_MARKER_NEG != 3
    IrqRestore(fl);
#endif
  }
  // What is still pending after the walk (the header, B: a count, never a PANIC). Below hi, a
  // unit thread on a run queue, running or parked with ckpt below gen; at or above hi, or not
  // yet Runnable (spawned during the walk), a new thread: it reaches call 2 at its first dispatch.
  const uint64_t hi2 = SlotWindowMark();
  for (uint64_t a = kSlotWindowBase; a < hi2; a += kSlotStride) {
    const SccTcb* t = reinterpret_cast<const SccTcb*>(a + kTcbPrefix);
    if (t->kernel_code != 0 || OrdLoad64(&t->ckpt) >= gen) continue;
    const uint64_t st = OrdLoad64(reinterpret_cast<const uint64_t*>(&t->state));
    if (a < hi && st >= kThreadRunnable && st <= kThreadBlocked) {
      Count(&MarkRootCounts::pending_after);
    } else if (st == kThreadAllocated || st == kThreadInit || (st >= kThreadRunnable && st <= kThreadBlocked)) {
      Count(&MarkRootCounts::pending_new);  // spawned during or after the walk (exited and free slots are not counted)
    }
  }
}

void MarkKernelRoots() {
  for (uint64_t i = 0; i < kLines; ++i) {
    LineSlot* s = LineSlotAt(i);
    if (s == nullptr) break;
    // One 16-byte load, as LineEntry (never the bind lock: the header, C).
    uint64_t code = 0, env = 0;
    Load16(reinterpret_cast<uint64_t>(s->closure), &code, &env);
    if (code == 0) continue;
    Count(&MarkRootCounts::line_envs);
    MarkObject(env);
  }
  KRAKEN_DOM_PUB_TEST_ROOTS();
}

void MarkScanWait(const SccTcb* t, bool pending, uint64_t seen, uint64_t gen) {
#if defined(KRAKEN_MARKER_NEG) && KRAKEN_MARKER_NEG == 1  // MARKER_NEG=no_scan_check: never waits
  (void)t, (void)pending, (void)seen, (void)gen;
  return;
#else
#if defined(KRAKEN_MARKER_NEG) && KRAKEN_MARKER_NEG == 2  // MARKER_NEG=scan_check_cas_only: waits only after a flip try
  if (seen >= gen) return;
#else
  (void)seen, (void)gen;
#endif
  if ((OrdLoad64(&t->ckpt) & kCkptScanning) == 0) return;
  if (pending) PANIC("marker: a claimed thread dispatched on a CPU that has not acknowledged");
  Count(&MarkRootCounts::scan_waits);
  const uint64_t bound = rdtsc() + gTicksPerSecond;
  while ((OrdLoad64(&t->ckpt) & kCkptScanning) != 0) {
    if (rdtsc() > bound) PANIC("marker: a dispatch waited a second for a walker's claim");
    __asm__ volatile("pause");
  }
#endif
}

void MarkFlip(uint64_t gen) {
  MarkQueueOpen();  // PANICs if a push outlived the last term
  OrdStore64(&gMarkGen, gen);
  MarkBitmapClear();
  KRAKEN_MARK_HEAL_FLIP(gen)  // the heal's rollover, the bitmap bound, PhasePublish (marker_heal_x64.cc)
  Count(&MarkRootCounts::flips);
  KRAKEN_MARK_TW_TIME_ROUND_A(MarkColourClamp(gen)) KRAKEN_RECLAIM_SNAPSHOT(gen)  // round A, before PhaseFlip publishes gen; then the candidates
  MarkKernelRoots();
}

void MarkCheckpoint(Cpu& c, SccTcb* t) {
  (void)c;
  if (t->kernel_code != 0) return;  // outside the phase protocol: not walked (the header, B)
  // t's ckpt was just flipped; below the last flip's gen (in-cycle) t is walked again later (the header, A)
  if (OrdLoad64(&t->ckpt) < OrdLoad64(&gMarkGen)) Count(&MarkRootCounts::rewalks);
  // After this cycle's term: test the roots, push nothing.
  // gMarkClamp is the cycle's generation from MarkFlip on, so the last cycle's term never reads as this one's.
  const uint64_t term = OrdLoad64(&gMarkTerm);
  const bool late = term != 0 && term == MarkCycleGen();
  if (late) Count(&MarkRootCounts::late_checkpoints);
  MarkThreadRoots(t, late);
}

void MarkFlipDone(uint64_t gen) {
  KRAKEN_MARK_HEAL_TAMS(gen) KRAKEN_MARK_TAMS_GAP()  // first: a Place after `h1c` finds the heal's TAMS armed, so it never un-clamps unrecorded
  MarkColourDone(gen);  // `h1c`: Place colours black from here
  KRAKEN_RECLAIM_RELEASE()  // GC_RECLAIM: the lists MarkFlip's snapshot armed, released here on the flipper, after the TAMS
  MarkKernelRoots();
  uint64_t r = 0, pending = 0;
  for (;; ++r) {
    const uint64_t p0 = OrdLoad64(&gRc.pending_after);  // cumulative over flips: this walk's own count
    MarkStoppedWalk(gen);  // re-run each round: claims threads spawned since the last walk
    pending = OrdLoad64(&gRc.pending_after) - p0;
    DrainAll();
    const uint64_t s = TraceCountsOf().queued + HealPushes();
    MarkColourRound();  // every CPU: its TAMS if pending, and the flush barrier (O-a)
    KRAKEN_MARK_HEAL_LOG_DRAIN()  // every CPU's heal log and grey bits, via MarkEnqueueMarked; empty here
    DrainAll();
#if defined(KRAKEN_MARKER_NEG) && KRAKEN_MARKER_NEG == 6  // MARKER_NEG=term_one_round: stop after one round
    (void)s;
    if (MarkTryTerminate(TraceCountsOf().queued + HealPushes(), HealPushes(), false)) break;
#else
    if (MarkTryTerminate(s, HealPushes(), OrdLoad64(&gMarkOpenFrontiers) != 0)) break;
#endif
    if (r + 1 >= kMarkTermRounds) PANIC("marker: termination did not converge");
  }
  OrdStore64(&gMarkTerm, gen);  // MarkCheckpoint's late test (the queue is closed already)
  KRAKEN_MARK_HEAL_TERM(gen)
  Max(&gRc.max_term_rounds, r + 1); KRAKEN_MARK_TW_TIME_ROUNDS(r + 1)
  if (pending != 0) PANIC("marker: a thread was still pending after the last walk before the term");
  if (!MarkTamsAll(gen)) PANIC("marker: a joined CPU has no TAMS after the termination round"); KRAKEN_MARK_HEAL_TW(gen) KRAKEN_MARK_CENSUS(gen) KRAKEN_CC_TERM(gen)
}

void MarkRound(Cpu& c) { (void)c; }

void MarkReport() {
  const MarkRootCounts r = MarkRootCountsOf();
  const MarkCounts m = MarkCountsOf();
  const TraceCounts q = TraceCountsOf();
  DisplayString("marker: flips ");
  DisplayUint64(r.flips);
  DisplayString(", threads walked ");
  DisplayUint64(r.threads);
  DisplayString(" rewalks ");
  DisplayUint64(r.rewalks);
  DisplayString(", stopped claimed ");
  DisplayUint64(r.stopped_claimed);
  DisplayString(" lost ");
  DisplayUint64(r.stopped_lost);
  DisplayString(", fresh ");
  DisplayUint64(r.fresh_args);
  DisplayString(", roots ");
  DisplayUint64(r.roots);
  DisplayString(", line envs ");
  DisplayUint64(r.line_envs);
  DisplayString(", pending after walk ");
  DisplayUint64(r.pending_after);
  DisplayString(" new ");
  DisplayUint64(r.pending_new);
  DisplayString(", in morestack ");
  DisplayUint64(r.in_morestack);
  DisplayString(", yield results ");
  DisplayUint64(r.yield_results);
  DisplayString(", scan waits ");
  DisplayUint64(r.scan_waits);
  DisplayString(", max masked ticks ");
  DisplayUint64(r.max_masked_ticks);
  DisplayString(", refused walks ");
  DisplayUint64(r.walks_refused);
  DisplayString(" regs ");
  DisplayUint64(r.regs_refused);
  DisplayString(", vectors refused ");
  DisplayUint64(r.vectors_refused);
  DisplayString(", routine args ");
  DisplayUint64(r.routine_args);
  DisplayString(", busy drains ");
  DisplayUint64(r.drains_busy);
  DisplayString("; marked ");
  DisplayUint64(m.marked);
  DisplayString(", live bytes ");
  DisplayUint64(m.live_bytes);
  DisplayString(", scanned ");
  DisplayUint64(q.scanned);
  DisplayString("\n");
  if (OrdLoad64(&gFirstRefusedTaken) != 0) {
    DisplayString("marker: first refused walk: ");
    DisplayString(gFirstRefusedWhy != nullptr ? gFirstRefusedWhy : "(no reason)");
    DisplayString(", saved ");
    DisplayUint64(gFirstRefusedSaved);
    DisplayString(", drive flags ");
    DisplayUint64(gFirstRefusedFlags);
    DisplayString(", pc ");
    DisplayUint64(gFirstRefusedPc);
    DisplayString("\n");
  }
  const MarkColourCounts k = MarkColourCountsOf();
  DisplayString("marker colour: clamps ");
  DisplayUint64(k.clamps);
  DisplayString(", tolerated ");
  DisplayUint64(k.tolerated);
  DisplayString(", grey pushes ");
  DisplayUint64(k.grey_pushes);
  DisplayString(", tams place ");
  DisplayUint64(k.tams_place);
  DisplayString(" round ");
  DisplayUint64(k.tams_round);
  DisplayString(", young groups ");
  DisplayUint64(k.young_groups);
  DisplayString(", max grey masked ticks ");
  DisplayUint64(k.max_grey_masked_ticks);
  DisplayString("; term rounds max ");
  DisplayUint64(r.max_term_rounds);
  DisplayString(", late checkpoints ");
  DisplayUint64(r.late_checkpoints);
  DisplayString(" roots ");
  DisplayUint64(r.late_roots);
  DisplayString(", late marked ");
  DisplayUint64(q.late_marked); KRAKEN_MARK_TAMS_GAP_REPORT() KRAKEN_MARK_YOUNG_WINDOW_REPORT() KRAKEN_MARK_NEG18_REPORT()
  DisplayString("\n");
  KRAKEN_MARK_HEAL_REPORT() KRAKEN_CC_REPORT()
  if (r.walks_refused != 0 || r.regs_refused != 0) PANIC("marker: a root walk was refused");
  if (r.vectors_refused != 0 || r.routine_args != 0) PANIC("marker: a root was skipped (a vector root or a routine argument)");
}

MarkRootCounts MarkRootCountsOf() {
  MarkRootCounts c;
  const uint64_t* src = reinterpret_cast<const uint64_t*>(&gRc);
  uint64_t* dst = reinterpret_cast<uint64_t*>(&c);
  for (uint64_t i = 0; i < sizeof(c) / 8; ++i) dst[i] = OrdLoad64(src + i);
  return c;
}

#if defined(KRAKEN_GC_VERIFY_ALLTHREADS) && KRAKEN_GC_VERIFY_ALLTHREADS == 2
// GC_VERIFY_ALLTHREADS=2 (reclaim_x64.cc, the audit): the last MarkFlip's generation (stored before its
// bitmap clear) and the last term's.
uint64_t MarkAuditGen() { return OrdLoad64(&gMarkGen); }
uint64_t MarkAuditTerm() { return OrdLoad64(&gMarkTerm); }
#endif

#if defined(KRAKEN_MARKER_TAMS_GAP_US) && KRAKEN_MARKER_TAMS_GAP_US
#if !defined(KRAKEN_HEAL_MARK) || !KRAKEN_HEAL_MARK
#error "MARKER_TAMS_GAP_US needs the heal's mark mode (build.sh)"
#endif
// MARKER_TAMS_GAP_US: the flipper spins between MarkFlipDone's first two statements, unmasked (as its
// own wait between flips), so the boot CPU's unit thread may run and place in that window. The black
// arm's count reads the published heal set's TAMS word (heal_mark_x64.h) and writes nothing of it.
namespace {
uint64_t gTamsGaps, gTamsGapMaxTicks, gTamsGapBlack, gTamsGapNoSet;  // Xadd64 / Cas64 only
}  // namespace

void MarkTamsGap() {
  const uint64_t t0 = rdtsc(), until = t0 + gTicksPerSecond / 1000000 * KRAKEN_MARKER_TAMS_GAP_US;
  while (rdtsc() < until) __asm__ volatile("pause");
  Xadd64(&gTamsGaps, 1);
  const uint64_t d = rdtsc() - t0;
  for (uint64_t m = OrdLoad64(&gTamsGapMaxTicks); m < d;) {
    const uint64_t was = Cas64(&gTamsGapMaxTicks, m, d);
    if (was == m) break;
    m = was;
  }
}

void MarkTamsGapCount() {  // Place's black arm, interrupts masked: HealMarkPlace's own set selection
  const HealMarkSet* const s = HealMarkSetOfColour(HealLoad64(&gGcPhase) & kColourMask);
  if (s == nullptr) {
    Xadd64(&gTamsGapNoSet, 1);
  } else if (HealLoad64(&s->tams) == 0) {
    Xadd64(&gTamsGapBlack, 1);
  }
}

void MarkTamsGapReport() {
  DisplayString(", tams gap spins ");
  DisplayUint64(OrdLoad64(&gTamsGaps));
  DisplayString(" (max ticks ");
  DisplayUint64(OrdLoad64(&gTamsGapMaxTicks));
  DisplayString("), black before heal arm ");
  DisplayUint64(OrdLoad64(&gTamsGapBlack));
  DisplayString(", no set ");
  DisplayUint64(OrdLoad64(&gTamsGapNoSet));
}
#endif

#if defined(KRAKEN_MARKER_NEG) && KRAKEN_MARKER_NEG == 18
#include "heap_x64.h"  // HeapSBase, HeapMappedBytes, HeapRegionState, kRegAllocated, kBlockBytes
#ifndef KRAKEN_MARKER_NEG18_GEN
#define KRAKEN_MARKER_NEG18_GEN 0  // build.sh MARKER_NEG18_GEN: 0 = the run's first claim
#endif
namespace {
uint64_t gNeg18Done, gNeg18Gen, gNeg18Tcb, gNeg18Roots, gNeg18Base, gNeg18Tested;

// t's root words read only (nothing marked, recoloured or counted): the lowest base in a kRegAllocated
// group (the longest-held, e.g. retain's chain from main), else 0; *n = the heap roots seen. A refused
// walk reads as none (the real walk counts and reports it).
uint64_t Neg18AllocatedRoot(const SccTcb* t, uint64_t* n) {
  *n = 0;
  SccGcThreadRegs regs = {};
  if (!MarkRegsOf(t, &regs)) return 0;
  SccGcRootIter it = {};
  if (SccGcRootsBegin(&it, t, &regs) != 0) return 0;
  const uint64_t lo = HeapSBase(), hi = lo + HeapMappedBytes();
  uint64_t found = 0;
  SccGcRootLoc loc;
  for (int r; (r = SccGcRootsNext(&it, &loc)) != 0;) {
    if (r < 0) return 0;
    if (r == kSccGcRootsFrame || loc.where == nullptr || loc.tag == 1) continue;
    if (loc.kind != kSccGcRootSlot && loc.kind != kSccGcRootReg) continue;
    const uint64_t v = *loc.where;
    const uint64_t b = (v >> 47) == 0 ? v & ~kColourMask : v;
    ++*n;
    if (b >= lo && b < hi && (found == 0 || b < found) && HeapRegionState(b) == kRegAllocated) found = b;
  }
  return found;
}

}  // namespace
void MarkNeg18Report() {
  DisplayString(", neg18 skipped generation ");
  DisplayUint64(OrdLoad64(&gNeg18Gen));
  DisplayString(" tcb ");
  DisplayUint64(OrdLoad64(&gNeg18Tcb));
  DisplayString(" roots ");
  DisplayUint64(OrdLoad64(&gNeg18Roots));
  DisplayString(" allocated base ");
  const uint64_t b = OrdLoad64(&gNeg18Base);
  DisplayUint64(b);
  DisplayString(" (group ");
  DisplayUint64(b != 0 ? (b - HeapSBase()) / kBlockBytes : 0);
  DisplayString("), claims tested ");
  DisplayUint64(OrdLoad64(&gNeg18Tested));
}

bool MarkNeg18Skip(const SccTcb* t, uint64_t gen) {
  if (OrdLoad64(&gNeg18Done) != 0) return false;
  uint64_t n = 0, b = 0;
  if (KRAKEN_MARKER_NEG18_GEN != 0) {
    if (gen < KRAKEN_MARKER_NEG18_GEN) return false;
    Xadd64(&gNeg18Tested, 1);
    b = Neg18AllocatedRoot(t, &n);
    if (b == 0) return false;
  }
  if (Cas64(&gNeg18Done, 0, 1) != 0) return false;
  OrdStore64(&gNeg18Gen, gen);
  OrdStore64(&gNeg18Tcb, reinterpret_cast<uint64_t>(t));
  OrdStore64(&gNeg18Roots, n);
  OrdStore64(&gNeg18Base, b);
  // One line, once (the flipper's; it may interleave with another CPU's line): the row needs the skip
  // even when a later PANIC ends the run before MarkReport.
  DisplayString("marker: neg18 skipped generation ");
  DisplayUint64(gen);
  DisplayString(" tcb ");
  DisplayUint64(reinterpret_cast<uint64_t>(t));
  DisplayString(" roots ");
  DisplayUint64(n);
  DisplayString(" allocated base ");
  DisplayUint64(b);
  DisplayString(" (group ");
  DisplayUint64(b != 0 ? (b - HeapSBase()) / kBlockBytes : 0);
  DisplayString(")\n");
  return true;
}
uint64_t MarkNeg18Base() { return OrdLoad64(&gNeg18Base); }
#endif
