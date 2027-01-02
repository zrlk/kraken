/*
 * Kraken EFI stub, x86-64: the marker's roots (the marker's image only,
 * KRAKEN_MARKER; nothing here is built in any other image). Untrusted
 * code. Built on marker_x64.h (the bitmap) and marktrace_x64.h
 * (MarkObject, MarkDrain). The phase layer reaches it only through
 * mark_x64.h's calls.
 *
 * Three sources of roots, each with its caller and the locks it holds:
 *
 * A. A thread's roots at its checkpoint: MarkCheckpoint (mark_x64.h call 2,
 *    first caller), from the phase layer's flip of t: PhaseSwitchOut (t is
 *    c's current thread, its saved kind just set), PhaseDispatch (t not
 *    running yet) or the eager queue walk (t queued on c). On c, interrupts
 *    masked, t stopped at a safe point: kSavedPreempted with drive_flags
 *    bit 0 (a drive's stop), kSavedAtCall (a park or another blocking
 *    routine), kSavedAtYield, or kSavedFull (never run: its spawn argument
 *    registers are its roots). The registers the walk needs come from the
 *    TCB (MarkRegsOf); then gcroots_x64.h's SccGcRootsBegin/Next walk the
 *    whole stack. A thread left inside one of morestack's two calls (grow,
 *    release: the return address is in morestack, which has no call entry)
 *    is walked as blocked in a routine called from the stub that called
 *    morestack, from morestack's frame record, as GC_VERIFY's grow
 *    collection does (gcmark_x64.cc, SccGcVerifyGrow). At kSavedAtYield the
 *    routine's results (rax, rdx, rcx, in the TCB) are greyed too: the
 *    caller's call entry need not list them. A thread is walked once per flip of its ckpt, not once per
 *    generation: in-cycle, a CPU that has not acknowledged gPhaseGen flips t
 *    to its own acknowledged generation, below gPhaseGen, and t is walked
 *    again when it later flips to gPhaseGen. The earlier walk only adds to
 *    the current bitmap (conservative); such walks are counted (rewalks).
 *    Schedule's own-thread path (next == self, thread_x64.cc) dispatches
 *    self on self's kernel stack: self's switch-out has already written its
 *    registers, rsp and saved kind (SaveControl, then kSavedAtCall or
 *    kSavedAtYield), the walk reads only that TCB block and the unit stack
 *    below the saved rsp, and a dispatcher waiting in MarkScanWait touches
 *    neither; self's state becomes Running only after PhaseDispatch, so the
 *    walker's re-read after the walk cannot see it running.
 *
 *    With DOMAINS, a thread whose HOME is dead_at_start is not walked at
 *    all, in A or B (marker_dom_x64.h: the lazy reap; phase 2 takes its
 *    names), unless it is inside its kill. The masked-walk check holds
 *    for every walk: a thread's roots walked with interrupts enabled
 *    PANICs (its record is per CPU), and no row may hit it.
 *
 * B. Stopped threads that may not run again this generation: MarkStoppedWalk
 *    (call 2's second caller), from MarkFlipDone, on the flipper's thread
 *    after every CPU acknowledged gen. It reads the slot window up to its
 *    mark (SlotWindowMark, ord_x64.asm, as DomKillHandOffWalk does: the TCB
 *    at slot + kTcbPrefix) and takes each unit thread that is Blocked, or
 *    Runnable at a safe point, with ckpt below gen (plain reads, a hint only:
 *    everything is read again after the claim; slots are never reused,
 *    windows_x64.h, so a slot read here is the same thread when claimed).
 *    The once-per-generation guard and the exclusion against a dispatch are
 *    one word, t->ckpt:
 *      1. with interrupts masked on the walker's CPU, claim:
 *         Cas64(&t->ckpt, seen, gen | kCkptScanning);
 *      2. walk t's roots as in A;
 *      3. release: OrdStore64(&t->ckpt, gen), then interrupts back.
 *    Every run of a unit thread starts with PhaseDispatch, whose flip is a
 *    compare-exchange on the same word (seen -> gen), so the walker and a
 *    dispatch cannot both win: a walker that wins holds a thread that has
 *    not run since `seen`. A claimed word reads as gen | kCkptScanning,
 *    above every generation, so each other reader of ckpt treats it as
 *    already checkpointed (which it is about to be) and no other
 *    compare-exchange can replace it (they all expect a word below gen);
 *    no reader masks the bit. A dispatch that meets a claimed word also
 *    skips its own acknowledgement (PhaseAckLocal sits inside the flip it
 *    skips); that is safe only because B runs after every CPU acknowledged
 *    gen, so no dispatching CPU still has one to make (MarkScanWait PANICs
 *    if it does). The dispatch waits for the bit to clear right before it
 *    reads the thread's generation for its checks
 *    (MarkScanWait, KRAKEN_MARK_SCAN_WAIT in PhaseDispatch): a claim made
 *    before or after its compare-exchange is waited out, and once the bit
 *    is clear the word is gen and no walker claims it again. That wait is
 *    on another CPU only: the walker holds its own CPU with interrupts
 *    masked from claim to release, so it is never preempted while it holds
 *    a claim, and its masked section waits on nothing another CPU provides
 *    (no IPI, no allocation or budget call, and no lock a dispatcher holds
 *    while it waits: the trace queue's lock is taken and released inside
 *    MarkObject, and a waiting dispatcher holds none). One flipper at a time
 *    (PhaseFlip) runs MarkFlipDone, so no later flip begins while a claim
 *    is held. A claimed thread is still stopped after the claim and after
 *    the walk (a wake may move it from Blocked to Runnable, never to
 *    Running): anything else PANICs. Kernel-code threads are outside the
 *    phase protocol (PhaseSwitchOut, PhaseDispatch) and are not walked here.
 *    So a kernel-code thread holds no unit heap reference across a point
 *    where it can be interrupted while a cycle can run, except through a
 *    kernel root (a line slot, a self-test's root table) or with the
 *    allocation and the store that publishes it in one section with
 *    interrupts masked (no round is answered inside it, so the object is
 *    reached from walk 1 on or born grey or black). No barrier is on its
 *    stores; a reference held only in its registers across a flip and then
 *    stored into a scanned object is a marked -> unmarked edge. Direct
 *    kernel-code callers of slot 0 (SccRtAlloc) are self-tests only:
 *    dom_pub_selftest (Obj, LhObj: masked with their store in Keep and
 *    LhObjInto; unkept in Garbage; held to a bind, not masked, for the line
 *    rec env and the line heal test's PB and E: scalar or not yet reached
 *    from a scanned object, so no cause F, and a bind after the second walk
 *    is the line env gap the install heal closes), dom_k10,
 *    dom_alloc, colour, alloc selftests and gcmark's GC_VERIFY_ALLCPU and
 *    APFIRST jobs; gcmark's SccGcVerifyAlloc and thread_x64's WaitRetryAlloc
 *    wrap slot 0 for whichever thread called it (the reclaim wait refuses
 *    kernel code, WaitRefused).
 *    With DOMAINS (GC_MARKER=1) victims are not walked (marker_dom_x64.h) and are reaped on
 *    their home CPU (pick, wake drain, bound expiry) with the stack freed late. After the walk the slot
 *    window is read again and what is still below gen is counted, not
 *    PANICked: a queued, running or parked thread below the walk's mark
 *    (pending after walk: wanted 0), and a thread spawned during or after
 *    the walk (new: it reaches call 2 at its first dispatch).
 *
 * C. Kernel-held roots: MarkKernelRoots, from MarkFlip (after the bitmap is
 *    cleared) and again from MarkFlipDone (a root stored between the two is
 *    caught by the second pass; a later one is the barrier's). Thread
 *    context, interrupts enabled.
 *    - Line closures' env (line_x64.h LineSlot::closure[1]): one 16-byte
 *      load (Load16, x64.h), as LineEntry reads it, WITHOUT the bind lock:
 *      the binders spin on it or retry, so a marker holding it would delay
 *      them, and correctness does not need it (every writer's locked
 *      exchange, LineXchgClosure, and HealLineEnv after it). The
 *      load sees the old or the new closure whole. A marked env of another
 *      colour is then recoloured by one 16-byte CAS, never retried
 *      (MarkHealLineEnv).
 *    - A never-run thread's spawn argument registers: in B (claimed by the
 *      same compare-exchange) or, if its first dispatch wins, in A. A new
 *      slot's ckpt starts at 0 (slot pages are fresh zeroed pages and slots
 *      are never reused, windows_x64.h), so a thread spawned during the
 *      flip is below gen and reaches call 2 by B or by its first dispatch.
 *    - Box words: none in the kernel; a later one adds itself here.
 *    - Unit statics and the start package's data: no source here, as in
 *      gcmark (both root thread words and line envs only). Pending
 *      finalizers: no writer yet (domain_x64.h, kDomRecovery), so none.
 *    Each root word goes through MarkObject (it strips the colour itself).
 *
 * Root kinds from the walk (gcroots_x64.h): kSccGcRootSlot and
 * kSccGcRootReg with tag 0 are greyed; tag 1 (a stack address) is not a heap
 * root; kSccGcRootRoutineArg may be an interior address (a slice), which
 * MarkObject (bases only) cannot name, so it is skipped and counted (the
 * slice's object is live in the caller's frame, which the walk lists);
 * kSccGcRootDerived's base is listed as a root of the same frame, so the
 * derived word is skipped; kSccGcRootVector has no `where` and is refused
 * (counted: no vector register is saved at a safe point). A refused walk
 * or register set is counted, and MarkReport PANICs on either count. It
 * PANICs too on a refused vector root or a skipped routine argument: either
 * is a root the marker did not mark. Neither is expected: MarkRegsOf gives
 * no routine (so the walk lists no routine argument) and no safe point
 * keeps a vector root.
 */
#ifndef KRAKEN_EFI_MARKER_ROOTS_X64_H_
#define KRAKEN_EFI_MARKER_ROOTS_X64_H_

#include <stdint.h>  // clang's own header

#include "gctab_x64.h"  // SccGcThreadRegs

struct Cpu;     // x64.h
struct SccTcb;  // runtime_x64.h

// The ckpt word's scanning bit (B, above): never part of a generation.
constexpr uint64_t kCkptScanning = uint64_t{1} << 63;

// The registers the root walk needs, from t's TCB, for a thread stopped at a
// safe point. false for a kind the walk cannot start from: kSavedFull (never
// run: its spawn words instead), kSavedNone, and kSavedPreempted without
// drive_flags bit 0 (mid-block: never at a checkpoint).
bool MarkRegsOf(const SccTcb* t, SccGcThreadRegs* r);

// A: one thread's roots. 0, or the walk's refusal (negative; counted).
// late (after the cycle's term): roots are tested, never pushed.
int MarkThreadRoots(SccTcb* t, bool late = false);
// B: the collector-side checkpoint of every stopped unit thread below gen.
void MarkStoppedWalk(uint64_t gen);
// C: the kernel-held roots.
void MarkKernelRoots();
// PhaseDispatch, before it reads t's generation for its checks (interrupts
// masked, on c): waits while a walker holds t's claim. pending: c has put
// off acknowledging a generation (in-cycle), which PANICs if a claim is
// seen (B runs only once every CPU has acknowledged). seen and gen are the
// dispatch's own (used by MARKER_NEG=scan_check_cas_only only).
void MarkScanWait(const SccTcb* t, bool pending, uint64_t seen, uint64_t gen);
// The marker's report line (PhaseReport); PANICs on a refused walk or
// register set, a refused vector root or a skipped routine argument.
void MarkReport();

struct MarkRootCounts {
  uint64_t threads, stopped_claimed, stopped_lost, fresh_args, roots, routine_args, stack_addrs, derived_skipped,
      vectors_refused, walks_refused, regs_refused, line_envs, spawn_words, scan_waits, flips, max_masked_ticks,
      rewalks, pending_after, pending_new, in_morestack, yield_results,
      max_term_rounds, late_checkpoints, late_roots,
      line_env_first, line_env_root;  // DOMAINS: line envs first marked from the slots; charged to the root
};
MarkRootCounts MarkRootCountsOf();
#if defined(KRAKEN_MARKQ_STATS_CHECK) && KRAKEN_MARKQ_STATS_CHECK
uint64_t MarkRootStatsCheck();  // MARKQ_STATS_CHECK=1: the root counts' sums against the shared words
#endif

// FLIP_LINES=1 (build.sh, a test image): MarkFlip prints "marker: flip to generation G", so a unit's own lines
// on the same serial can be placed against the collector's cycles. On MarkFlip's existing line, so no other
// line of marker_roots_x64.cc moves (its PANIC texts carry their line numbers).
#if defined(KRAKEN_FLIP_LINES) && KRAKEN_FLIP_LINES
#define KRAKEN_FLIP_LINE(gen) { DisplayString("marker: flip to generation "); DisplayUint64(gen); DisplayString("\n"); }
#else
#define KRAKEN_FLIP_LINE(gen)
#endif

#endif  // KRAKEN_EFI_MARKER_ROOTS_X64_H_
