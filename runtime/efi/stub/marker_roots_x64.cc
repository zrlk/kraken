/*
 * Kraken EFI stub, x86-64: the marker's roots and its calls from the phase
 * layer (marker_roots_x64.h, mark_x64.h; built only in the marker's
 * image, KRAKEN_MARKER).
 */
#include "marker_roots_x64.h"

#include <stddef.h>  // offsetof

#include "debug.h"         // PANIC, DisplayString, DisplayUint64
#include "gcroots_x64.h"   // SccGcRootIter, SccGcRootsBegin, SccGcRootsNext
#include "heal_x64.h"      // HealCountsNow (KRAKEN_HEAL_MARK)
#include "line_x64.h"      // LineSlot, LineSlotCount, LineSlotAt
#include "mark_x64.h"      // MarkFlip, MarkCheckpoint, MarkFlipDone, MarkRound
#include "marker_x64.h"    // MarkBitmapClear, MarkCountsOf
#include "markq_pool_x64.h" // MarkPoolChunks, MarkPoolGrownTotal
#include "markq_x64.h"     // MarkAddLocal64, MarkqOpen, MarkqWorkHere, MarkqTryTerminate, MarkStatSum
#include "marktrace_x64.h" // MarkObject, TraceCountsOf
#include "ord_x64.h"       // OrdLoad64, OrdStore64, Xadd64, Cas64, IrqSaveCli, IrqRestore
#include "runtime_x64.h"   // SccTcb, kSaved*, kThread*
#include "windows_x64.h"   // kSlotWindowBase, kSlotStride, kTcbPrefix, kColourMask
#include "x64.h"           // Load16, rdtsc
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
#include "marker_dom_x64.h"  // MarkDomWalk: a walked thread's roots charged to its record, or a victim's not walked
#include "domain_x64.h"      // DomRecordOfName, DomDeadAtStart, DomRoot, DomNameOf: the line envs' record
#endif

extern "C" uint64_t SlotWindowMark();  // ord_x64.asm (domain_x64.cc declares it the same way)
extern uint64_t gTicksPerSecond;      // stub_x64.cc
extern "C" uint32_t gCpuCount;        // stub_x64.cc: counted before WakeupAPs, then fixed

namespace {

// The root walks' counts: one line per CPU, written only by that CPU (MarkAddLocal64; a maximum by Cas64 on its
// own line), summed on read (MarkRootCountsOf; the two maxima are the maximum over CPUs). MARKQ_STATS_CHECK=1
// keeps the old shared words beside them, compared at the unit's end.
struct alignas(64) RcLine {
  MarkRootCounts c;
};
RcLine gRcCpu[kMaxCpus];
MarkRootCounts& RcHere() { return gRcCpu[ThisCpuIndex()].c; }
#if defined(KRAKEN_MARKQ_STATS_CHECK) && KRAKEN_MARKQ_STATS_CHECK
MarkRootCounts gRc;  // shared words, Xadd64 only
#endif
// The first refused walk, for the report (the first refuser to win gFirstRefusedTaken writes the rest).
uint64_t gFirstRefusedTaken, gFirstRefusedSaved, gFirstRefusedPc, gFirstRefusedFlags;
const char* gFirstRefusedWhy;
uint64_t gMarkGen;   // the generation of the last MarkFlip (the flipper writes it; gPhaseGen's value once published)
uint64_t gMarkTerm = 0;  // the generation whose term was reached (after MarkTryTerminate closed the queue)

void Count(uint64_t MarkRootCounts::*f) {
  MarkAddLocal64(&(RcHere().*f), 1);
#if defined(KRAKEN_MARKQ_STATS_CHECK) && KRAKEN_MARKQ_STATS_CHECK
  Xadd64(&(gRc.*f), 1);
#endif
}
// The sum of one count over every started CPU, one load per word.
uint64_t RcSum(uint64_t MarkRootCounts::*f) {
  uint64_t t = 0;
  for (uint32_t c = 0; c < gCpuCount; ++c) t += OrdLoad64(&(gRcCpu[c].c.*f));
  return t;
}
#if defined(KRAKEN_MARKER_NEG) && KRAKEN_MARKER_NEG == 20  // MARKER_NEG=young_marked: an open term's rounds, shown
// At every power-of-two count of failed rounds (1, 2, 4, ...) of an open term: a term that never closes still shows
// how far it got, and how many young objects were skipped (0 here: the young test is off).
void TermRoundsNow(uint64_t n) {
  if ((n & (n - 1)) != 0) return;
  DisplayString("mterm: term rounds now ");
  DisplayUint64(n);
  DisplayString(", young skipped ");
  DisplayUint64(TraceCountsOf().young);
  DisplayString("\n");
}
#define KRAKEN_MARK_TERM_ROUNDS_NOW(n) TermRoundsNow(n);
#else
#define KRAKEN_MARK_TERM_ROUNDS_NOW(n)
#endif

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
    if (!KRAKEN_HANDLE_NEG_WALK_DROP(*loc.where)) Root(*loc.where, late);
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

// The heal's counted pushes since its cycle opened (HealCountsNow().pushes + .overflow, heal_x64.h):
// monotone while the cycle stays open, so the termination loop compares two reads (s, e) of
// the same sum: a delta, never an absolute count. 0 without the heal's mark mode.
uint64_t HealPushes() {
#if defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK
  const HealCounts h = HealCountsNow();
  return h.pushes + h.overflow KRAKEN_HEAL_NAMES_OF(h);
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
    KRAKEN_MARK_SPAWN_ROOTS(t, late)  // DOMAINS: the words its entry declares (mark_x64.h, MarkTcbWords)
    KRAKEN_MARK_HEAL_TCB(t)
    return 0;
  }
#if (!defined(KRAKEN_MARKER_NEG) || KRAKEN_MARKER_NEG != 9) && (!defined(KRAKEN_DOMAINS) || !KRAKEN_DOMAINS)  // MARKER_NEG=no_yield_results: not greyed
  if (t->saved == kSavedAtYield) {  // the routine had returned: its results (rax, rdx, rcx) are in the TCB
    const uint64_t w[3] = {t->gprs.rax, t->gprs.rdx, t->gprs.rcx};
    for (uint64_t v : w) {
      Count(&MarkRootCounts::yield_results);
      Root(v, late);  // a word that is no heap base is counted by MarkObject, not marked
    }
  }
#endif
  KRAKEN_MARK_YIELD_ROOTS(t, late) KRAKEN_MARK_HEAL_TCB(t)  // DOMAINS: the results by the call entry's pairs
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
    KRAKEN_MARK_NEG18_SKIP(t, gen) MarkThreadRoots(t); KRAKEN_NE_STEP_WALK(t, gen, 1)  // a refusal is counted; MarkReport PANICs on it
    if (!StoppedNow(t)) PANIC("marker: a claimed thread ran during its walk");
    OrdStore64(&t->ckpt, gen);  // release: a dispatch may run t now
    Max(&RcHere().max_masked_ticks, rdtsc() - t0);
#if defined(KRAKEN_MARKQ_STATS_CHECK) && KRAKEN_MARKQ_STATS_CHECK
    Max(&gRc.max_masked_ticks, RcHere().max_masked_ticks);
#endif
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
  // The flipper's explicit order: PhasePublish's store of the new colour (MarkHealFlip, a
  // release store) before this walk's first Load16 of a slot, whatever counters run between them. What
  // closes a binder's masked span open at the publish is round A (MarkColourClamp's CpuRound, MarkFlip):
  // no CPU answers it inside a masked section, so by walk 1 every exchange begun before the publish has
  // ended and its HealLineEnv (which reads the colour first) has run; every later exchange reads the new
  // colour. Moving round A off this path reopens that (every bound env is colour(k) or newer and marked
  // in k from walk 1 on). One fence per walk.
  __asm__ volatile("mfence" ::: "memory");
  for (uint64_t i = 0, n = LineSlotCount(); i < n; ++i) {
    LineSlot* s = LineSlotAt(i);
    if (s == nullptr) break;
    // One 16-byte load, as LineEntry (never the bind lock: the header, C).
    uint64_t code = 0, env = 0;
    Load16(reinterpret_cast<uint64_t>(s->closure), &code, &env);
    if (code == 0) continue;
    Count(&MarkRootCounts::line_envs);
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
    // Under the binder's record (line_x64.h, LineSlot::rec), read after the
    // closure: a skew bills one walk to a live record or to the root, never
    // to 0 (an uncharged INEXACT). 0, no record or dead_at_start: the root.
    const uint64_t rec = OrdLoad64(&s->rec);
    const DomRecord* r = rec != 0 ? DomRecordOfName(rec) : nullptr;
    uint64_t name = rec;
    if (r == nullptr || DomDeadAtStart(r, MarkDomStart())) {
      name = DomNameOf(DomRoot());
      Count(&MarkRootCounts::line_env_root);
    }
#if defined(KRAKEN_LINE_REC_NEG) && KRAKEN_LINE_REC_NEG == 1  // LINE_REC_NEG=rec0: the walk charges no record (uncharged: the publication goes INEXACT)
    name = 0;
#endif
    if (MarkObjectUnder(env, name) == kTraceQueued) Count(&MarkRootCounts::line_env_first);
#else
    MarkObject(env);
#endif
    KRAKEN_MARK_HEAL_LINE_ENV(s->closure, code, env)  // marked, then recoloured
  }
  KRAKEN_DOM_PUB_TEST_ROOTS(); KRAKEN_MARKQ_TEST_ROOTS()
  KRAKEN_LINE_ENV_WALKED()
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
  MarkqOpen(gen);  // PANICs if a task outlived the last term
  OrdStore64(&gMarkGen, gen);
  MarkBitmapClear();
  KRAKEN_MARK_HEAL_FLIP(gen)  // the heal's rollover, the bitmap bound, PhasePublish (marker_heal_x64.cc)
  Count(&MarkRootCounts::flips); KRAKEN_FLIP_LINE(gen)
  KRAKEN_MARK_TW_TIME_ROUND_A(MarkColourClamp(gen)) KRAKEN_RECLAIM_SNAPSHOT(gen)  // round A, before PhaseFlip publishes gen; then the candidates
  MarkKernelRoots(); KRAKEN_NE_STEP_FLIP(gen)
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
  MarkThreadRoots(t, late); KRAKEN_NE_STEP_WALK(t, OrdLoad64(&t->ckpt), 0)
}

void MarkFlipDone(uint64_t gen) {
  KRAKEN_MARK_HEAL_TAMS(gen) KRAKEN_MARK_TAMS_GAP()  // first: a Place after `h1c` finds the heal's TAMS armed, so it never un-clamps unrecorded
  MarkColourDone(gen);  // `h1c`: Place colours black from here
  KRAKEN_RECLAIM_RELEASE()  // GC_RECLAIM: the lists MarkFlip's snapshot armed, released here on the flipper, after the TAMS
  MarkKernelRoots(); KRAKEN_NE_STEP_FLIP_DONE(gen)
  uint64_t r = 0, pending = 0;
  for (;; ++r) {
    const uint64_t p0 = RcSum(&MarkRootCounts::pending_after);  // cumulative over flips: this walk's own count
    MarkStoppedWalk(gen);  // re-run each round: claims threads spawned since the last walk
    pending = RcSum(&MarkRootCounts::pending_after) - p0;
    MarkqScanOpen(gen);  // after the first stopped walk: the workers scan from here (mark_x64.h, the scan order)
    MarkqWorkHere();
    const uint64_t s = TraceCountsOf().queued + HealPushes();
    MarkColourRound();  // every CPU: its TAMS if pending, and the flush barrier (O-a)
    KRAKEN_MARK_HEAL_LOG_DRAIN()  // every CPU's heal log and grey bits, via MarkEnqueueMarked; empty here
    MarkqWorkHere();
#if defined(KRAKEN_MARKER_NEG) && KRAKEN_MARKER_NEG == 6  // MARKER_NEG=term_one_round: stop after one round
    (void)s;
    if (MarkqTryTerminate(gen, TraceCountsOf().queued + HealPushes(), HealPushes(), false)) break;
#else
    // A thread still pending after this round's walk (preempted off a safe point, or running) holds roots
    // not yet walked: it is walked at its next dispatch (PhaseDispatch), so the term waits for it, as for
    // an open frontier. Without this, a round with no push closes over its roots (the PANIC below). The
    // flipper running this loop is a kernel thread, preemptible here (thread_x64.cc :701 refuses a preempt
    // only for unit code in the kernel image, no save area or a held lock), so a pending thread on the
    // flipper's own CPU still gets its dispatch.
    if (MarkqTryTerminate(gen, s, HealPushes(), pending != 0 || OrdLoad64(&gMarkOpenFrontiers) != 0)) break;
#endif
    // No bound on the rounds: with young objects never marked (MarkObject's young test, marktrace_x64.h),
    // every push this loop counts is the first mark of an object that existed at `h1c`, or a heal push
    // (once per object per cycle), so each failed round consumes one of a set fixed at `h1c`, and a pending
    // thread holds a round open only until its next dispatch walks it.
    KRAKEN_MARK_TERM_ROUNDS_NOW(r + 1)
  }
  OrdStore64(&gMarkTerm, gen);  // MarkCheckpoint's late test (the close committed already)
  MarkqTermEnd(gen);  // flags left, the spares back, the pool's line
  KRAKEN_MARK_HEAL_TERM(gen) KRAKEN_MARKQ_TEST_TERM(gen)  // after the publication
  Max(&RcHere().max_term_rounds, r + 1); KRAKEN_MARK_TW_TIME_ROUNDS(r + 1)
#if defined(KRAKEN_MARKQ_STATS_CHECK) && KRAKEN_MARKQ_STATS_CHECK
  Max(&gRc.max_term_rounds, r + 1);
#endif
  if (pending != 0) PANIC("marker: a thread was still pending after the last walk before the term");
  if (!MarkTamsAll(gen)) PANIC("marker: a joined CPU has no TAMS after the termination round"); KRAKEN_MARK_HEAL_TW(gen) KRAKEN_MARK_CENSUS(gen) KRAKEN_CC_TERM(gen) KRAKEN_NE_STEP_TERM(gen)
}

void MarkRound(Cpu& c) { (void)c; }

void MarkReport() {
#if defined(KRAKEN_MARKQ_STATS_CHECK) && KRAKEN_MARKQ_STATS_CHECK
  {  // the unit's end: nothing marks, heals or runs
    const uint64_t k = MarkStatsCheck() + MarkRootStatsCheck();
    DisplayString("markq stats: checked at unit end, equal (");
    DisplayUint64(k);
    DisplayString(" counters)\n");
  }
#endif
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
  DisplayUint64(r.yield_results); KRAKEN_MARK_TCB_REPORT()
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
  DisplayString("; marked ");
  DisplayUint64(m.marked);
  DisplayString(", live bytes ");
  DisplayUint64(m.live_bytes);
  DisplayString(", pushed ");
  DisplayUint64(q.queued);
  DisplayString(", scanned ");
  DisplayUint64(q.scanned);
  DisplayString(", steals ");  // taken / CAS lost
  DisplayUint64(MarkStatSum(kMsSteals));
  DisplayString("/");
  DisplayUint64(MarkStatSum(kMsStealFails));
  DisplayString(", spills ");
  DisplayUint64(MarkStatSum(kMsSpills));
  DisplayString(", refills ");
  DisplayUint64(MarkStatSum(kMsRefills));
  DisplayString(", pool chunks ");
  DisplayUint64(MarkPoolChunks());
  DisplayString(" (grown ");
  DisplayUint64(MarkPoolGrownTotal());
  DisplayString(" frames), slices ");
  DisplayUint64(MarkStatSum(kMsSlices));
  DisplayString(", max task words ");
  DisplayUint64(MarkStatMaxOf(kMsMaxTaskWords));
  DisplayString(", backstop objs ");
  DisplayUint64(MarkStatSum(kMsBackstopObjs));
  DisplayString(" groups ");
  DisplayUint64(MarkStatSum(kMsBackstopGroups));
  DisplayString(", buffer backstop ");
  DisplayUint64(MarkStatSum(kMsBufBackstop));
  DisplayString("\n");
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  DisplayString("marker line envs: first marks ");
  DisplayUint64(r.line_env_first);
  DisplayString(", root charged ");
  DisplayUint64(r.line_env_root);
  uint64_t lr[3];
  LineRecCounts(lr);
  DisplayString("; record words: phase 2 roots ");
  DisplayUint64(lr[0]);
  DisplayString(", phase 2 clears ");
  DisplayUint64(lr[1]);
  DisplayString(", kill sweep clears ");
  DisplayUint64(lr[2]);
  DisplayString("\n");
#endif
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
  DisplayUint64(q.late_marked);
  DisplayString(", young skipped ");
  DisplayUint64(q.young);
  DisplayString(", bytes ");
  DisplayUint64(q.young_bytes);
  KRAKEN_MARK_TAMS_GAP_REPORT() KRAKEN_MARK_YOUNG_WINDOW_REPORT() KRAKEN_MARK_NEG18_REPORT()
  DisplayString("\n");
  KRAKEN_MARK_HEAL_REPORT() KRAKEN_CC_REPORT()
  if (r.walks_refused != 0 || r.regs_refused != 0) PANIC("marker: a root walk was refused");
  if (r.vectors_refused != 0 || r.routine_args != 0) PANIC("marker: a root was skipped (a vector root or a routine argument)");
}

MarkRootCounts MarkRootCountsOf() {
  MarkRootCounts c = {};
  uint64_t* dst = reinterpret_cast<uint64_t*>(&c);
  constexpr uint64_t kMaxMasked = offsetof(MarkRootCounts, max_masked_ticks) / 8;
  constexpr uint64_t kMaxRounds = offsetof(MarkRootCounts, max_term_rounds) / 8;
  for (uint32_t cpu = 0; cpu < gCpuCount; ++cpu) {
    const uint64_t* src = reinterpret_cast<const uint64_t*>(&gRcCpu[cpu].c);
    for (uint64_t i = 0; i < sizeof(c) / 8; ++i) {
      const uint64_t v = OrdLoad64(src + i);
      if (i == kMaxMasked || i == kMaxRounds) {
        if (v > dst[i]) dst[i] = v;
      } else {
        dst[i] += v;
      }
    }
  }
  return c;
}

#if defined(KRAKEN_MARKQ_STATS_CHECK) && KRAKEN_MARKQ_STATS_CHECK
// MARKQ_STATS_CHECK=1, at the unit's end: every root count's sum (the maxima's maximum) equals its shared word.
uint64_t MarkRootStatsCheck() {
  const MarkRootCounts c = MarkRootCountsOf();
  const uint64_t* a = reinterpret_cast<const uint64_t*>(&c);
  const uint64_t* g = reinterpret_cast<const uint64_t*>(&gRc);
  for (uint64_t i = 0; i < sizeof(c) / 8; ++i) {
    if (a[i] != OrdLoad64(g + i)) PANIC("markq: stats differ: a root count");
  }
  return sizeof(c) / 8;
}
#endif

#if (defined(KRAKEN_GC_VERIFY_ALLTHREADS) && KRAKEN_GC_VERIFY_ALLTHREADS == 2) || \
    (defined(KRAKEN_LINE_ENV_SELFTEST) && KRAKEN_LINE_ENV_SELFTEST)
// GC_VERIFY_ALLTHREADS=2 (reclaim_x64.cc, the audit) and LINE_ENV_SELFTEST=1 (its window): the last
// MarkFlip's generation (stored before its bitmap clear) and the last term's.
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
#ifndef KRAKEN_MARKER_NEG18_RUN
#define KRAKEN_MARKER_NEG18_RUN 0  // build.sh MARKER_NEG18_RUN=1: the highest run head, not the lowest block
#endif
namespace {
uint64_t gNeg18Done, gNeg18Gen, gNeg18Tcb, gNeg18Roots, gNeg18Base, gNeg18Tested;

// t's root words read only (nothing marked, recoloured or counted): the lowest base in a kRegAllocated
// group (the longest-held, e.g. retain's chain from main), else 0; *n = the heap roots seen. A refused
// walk reads as none (the real walk counts and reports it). With MARKER_NEG18_RUN, the highest base in a
// kRegRunHead group instead: runs are placed from S's high end down (heap_x64.h), so before any release it
// is the first run t allocated (hello's first held buffer).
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
    if (KRAKEN_MARKER_NEG18_RUN) {
      if (b >= lo && b < hi && b > found && HeapRegionState(b) == kRegRunHead) found = b;
    } else if (b >= lo && b < hi && (found == 0 || b < found) && HeapRegionState(b) == kRegAllocated) {
      found = b;
    }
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

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
// A stopped unit thread's TCB words by its entry's declared layout (mark_x64.h, MarkTcbWords). Below every
// existing line, so no PANIC's line moves.
#include "domain_x64.h"  // DomRecord, DomRecordOfName, DomDeadAtStart
namespace {
struct TcbCounts {
  uint64_t spawn_live, spawn_dead, yield_live, yield_dead, dead_targets;
};
TcbCounts gTc;  // Xadd64 only

// Root-word register n (SccGcRegsFromTcb's order) in t's TCB: the heal's recolour writes it in place.
uint64_t* TcbReg(const SccTcb* t, int64_t n) {
  GprBlock& g = const_cast<SccTcb*>(t)->gprs;
  uint64_t* const m[16] = {&g.rax, &g.rcx, &g.rdx, &g.rbx, &g.rsp, &g.rbp, &g.rsi, &g.rdi,
                           &g.r8,  &g.r9,  &g.r10, &g.r11, &g.r12, &g.r13, &g.r14, &g.r15};
  return m[n];
}

// One classification of t's TCB words: the registers it reads (a bit per root-word register), those taken
// so far (each register is one word of one root or pair), and the pair counts it adds to.
struct TcbWalk {
  const SccTcb* t;
  uint64_t walk_rec;
  bool late;
  MarkTcbFn f;
  void* cx;
  uint32_t readable, taken;
  uint64_t TcbCounts::*live;
  uint64_t TcbCounts::*dead;
  bool dead_only;  // MarkTcbDeadTargets: f gets only the targets of dead pairs that are not SCOPED
};

// Root word w as a register the walk reads: 1 with *reg and *tag (bit 0: a root's stack-address tag, a pair
// name's SCOPED), 0 for a word elsewhere (a slot, or a register outside readable), -1 for a register taken
// already or one the format does not define (a vector register).
int TcbRegOf(const TcbWalk& k, int64_t w, int64_t* reg, int* tag) {
  SccGcRootWord rw;
  SccGcDecodeRoot(w, &rw);
  *tag = rw.tag;
  if (rw.is_slot) return 0;
  if (!rw.reg_ok || rw.reg < 0 || rw.reg >= 16) return -1;
  if (((k.readable >> rw.reg) & 1) == 0) return 0;
  if (((k.taken >> rw.reg) & 1) != 0) return -1;
  *reg = rw.reg;
  return 1;
}

// Entry e's pair records. A pair with both words in readable registers is classified as a frame's pair
// (MarkDomFramePair: the name's edge unless late, the dead test before the target is read); its target,
// unless dead and not SCOPED, goes to f under the record it is charged to. strict: any other pair refuses
// (false), as the frame walk refuses a pair it cannot read; else such a pair is left to the frame walk.
bool TcbPairs(TcbWalk* k, const SccGcUnit& u, const SccGcMapEntry* e, bool strict) {
  uint64_t n = 0;
  const int64_t* w = nullptr;
  if (SccGcEntryPairs(&u, e, &n, &w) != 0) return false;
  for (uint64_t i = 0; i < n; ++i) {
    int64_t nr = -1, tr = -1;
    int scoped = 0, tag = 0;
    const int cn = TcbRegOf(*k, w[2 * i], &nr, &scoped), ct = TcbRegOf(*k, w[2 * i + 1], &tr, &tag);
    if (cn < 0 || ct < 0 || (cn == 1 && ct == 1 && nr == tr)) return false;
    if (cn == 0 || ct == 0) {
      if (strict) return false;
      continue;
    }
    k->taken |= (1u << nr) | (1u << tr);
    const uint64_t name = OrdLoad64(TcbReg(k->t, nr));
    const uint64_t rec = MarkDomFramePair(name, scoped != 0, k->walk_rec, k->late);
    if (rec == kMarkDomNoFollow) {
      if (!k->late) {
        Xadd64(&(gTc.*k->dead), 1);
        Xadd64(&gTc.dead_targets, 1);
      }
      if (k->dead_only) k->f(k->cx, TcbReg(k->t, tr), k->walk_rec);
      continue;
    }
    const DomRecord* r = DomRecordOfName(name);
    if (!k->late && r != nullptr && !DomDeadAtStart(r, MarkDomStart())) Xadd64(&(gTc.*k->live), 1);
    if (!k->dead_only) k->f(k->cx, TcbReg(k->t, tr), rec);
  }
  return true;
}

// kSavedFull, a unit thread: the frameless block entry (kind 256) at rip, the trampoline's or scc_rt_main's
// first instruction, with rbp 0 (SpawnPublish and main's TCB: the end of the frame chain, so no caller frame
// follows). Its pairs first, then its register roots; a slot word refuses.
bool FullWords(TcbWalk* k) {
  const SccTcb* t = k->t;
  SccGcUnit u = {};
  const SccGcMapEntry* e = nullptr;
  bool so = false;
  if (t->gprs.rbp != 0 || SccGcFindUnit(t->rip, &u) < 0) return false;
  if (SccGcChooseEntry(&u, t->rip, kSccGcAtOwnPc, &e, &so) != 1 || (e->kind & kSccGcFramelessBit) == 0 ||
      e->n_derived != 0) {
    return false;  // no entry, or not the block entry a spawn or main starts at
  }
  if (!TcbPairs(k, u, e, true)) return false;
  const int64_t* w = SccGcRootWords(&u) + e->first_root;
  for (uint64_t i = 0; i < e->n_roots; ++i) {
    int64_t reg = -1;
    int tag = 0;
    if (TcbRegOf(*k, w[i], &reg, &tag) != 1) return false;
    k->taken |= 1u << reg;
    if (tag == 1 || k->dead_only) continue;  // a stack address, not a heap root; or no dead pair's target
    k->f(k->cx, TcbReg(t, reg), k->walk_rec);
  }
  return true;
}

// kSavedAtYield: the routine's results are in rax, rcx and rdx (root-word registers 0-2). The call entry at
// the return address lists its result pairs there (registers the frame walk does not read at a call entry):
// each is classified; every other result word is a plain root (nothing checks that a call entry lists every
// reference result). A return into morestack (grow or release) lists none.
bool YieldWords(TcbWalk* k) {
  const SccTcb* t = k->t;
  const uint64_t ra = *reinterpret_cast<const uint64_t*>(t->gprs.rsp);
  SccGcUnit u = {};
  const SccGcMapEntry* e = nullptr;
  bool so = false;
  if (!InMorestackCall(ra) && SccGcFindUnit(ra, &u) >= 0 &&
      SccGcChooseEntry(&u, ra, kSccGcBlockedInRoutine, &e, &so) == 1 && !TcbPairs(k, u, e, false)) {
    return false;
  }
  for (int64_t reg = 0; reg < 3 && !k->dead_only; ++reg) {
    if (((k->taken >> reg) & 1) == 0) k->f(k->cx, TcbReg(t, reg), k->walk_rec);
  }
  return true;
}

// MarkThreadRoots' root for a TCB word: Root under the record it is charged to (the frame-pair arm's swap of
// gWalkRec, mark_x64.h), counted as a spawn word or a yield result.
struct TcbRootCx {
  bool late;
  uint64_t MarkRootCounts::*count;
};
void TcbRoot(void* cx, uint64_t* word, uint64_t rec) {
  const TcbRootCx& c = *static_cast<const TcbRootCx*>(cx);
  uint64_t* const wr = &gWalkRec[ThisCpuIndex()];
  const uint64_t save = *wr;
  *wr = rec;
  Count(c.count);
  if (!KRAKEN_HANDLE_NEG_TCB_DROP(OrdLoad64(word))) Root(OrdLoad64(word), c.late);
  *wr = save;
}
}  // namespace

bool MarkTcbDeadTargets(const SccTcb* t, MarkTcbFn f, void* cx) {
  if (t->saved == kSavedFull && t->kernel_code != 0) return true;  // no maps, so no pairs
  TcbWalk k = {t, 0, true, f, cx, 0xffff, 0, &TcbCounts::spawn_live, &TcbCounts::spawn_dead, true};
  if (t->saved == kSavedFull) return FullWords(&k);
  if (t->saved != kSavedAtYield) return true;
  k.readable = 0x7;
  k.live = &TcbCounts::yield_live;
  k.dead = &TcbCounts::yield_dead;
  return YieldWords(&k);
}

bool MarkTcbWords(const SccTcb* t, uint64_t walk_rec, bool late, MarkTcbFn f, void* cx) {
  TcbWalk k = {t, walk_rec, late, f, cx, 0xffff, 0, &TcbCounts::spawn_live, &TcbCounts::spawn_dead, false};
  if (t->saved == kSavedFull && t->kernel_code != 0) {  // kernel code has no maps: its six argument words
    const int64_t args[6] = {7, 6, 2, 1, 8, 9};  // rdi, rsi, rdx, rcx, r8, r9
    for (int64_t reg : args) f(cx, TcbReg(t, reg), walk_rec);
    return true;
  }
  if (t->saved == kSavedFull) return FullWords(&k);
  if (t->saved != kSavedAtYield) return true;
  k.readable = 0x7;
  k.live = &TcbCounts::yield_live;
  k.dead = &TcbCounts::yield_dead;
  return YieldWords(&k);
}

int MarkTcbRoots(SccTcb* t, bool late) {
  if (t->saved == kSavedFull && t->kernel_code != 0) {
    GreySpawnArgs(t, late);
    return 0;
  }
  TcbRootCx cx = {late, t->saved == kSavedFull ? &MarkRootCounts::spawn_words : &MarkRootCounts::yield_results};
  if (MarkTcbWords(t, gWalkRec[ThisCpuIndex()], late, TcbRoot, &cx)) return 0;
  Count(&MarkRootCounts::walks_refused);
  SccGcThreadRegs regs = {};
  SccGcRegsFromTcb(t, &regs);
  NoteRefused(t, regs, t->saved == kSavedFull ? "a never-run thread's rip has no usable kind-256 entry"
                                              : "a yield's call entry lists a result pair the walk cannot read");
  return kSccGcWalkRefused;
}

void MarkTcbReport() {
  DisplayString(", spawn pairs live ");
  DisplayUint64(OrdLoad64(&gTc.spawn_live));
  DisplayString(" dead ");
  DisplayUint64(OrdLoad64(&gTc.spawn_dead));
  DisplayString(", yield pairs live ");
  DisplayUint64(OrdLoad64(&gTc.yield_live));
  DisplayString(" dead ");
  DisplayUint64(OrdLoad64(&gTc.yield_dead));
  DisplayString(", tcb dead targets ");
  DisplayUint64(OrdLoad64(&gTc.dead_targets));
}
#endif
