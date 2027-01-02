/*
 * Kraken EFI stub, x86-64: the marker's domain side (the marker's image with DOMAINS:
 * GC_MARKER=1, COLOURS=1, DOMAINS=1; build.sh). Untrusted code.
 *
 * Each marker generation is one domain cycle (marker_heal_x64.cc): MarkFlip begins it
 * (DomCycleBeginRead) before the heal rolls over to the generation's set, which reads the same
 * count as its cycle-start (heal_mark_x64.h, cstart); the generation's term ends it (DomCycleEnd).
 * Every dead_at_start test here is against that set's cstart (MarkDomStart), the start the leaf
 * uses for the generation, so the leaf and the marker agree on which names are dead.
 *
 * Trace words (MarkDomTraceWord, from marktrace_x64.cc's Scan), classified BEFORE any is followed,
 * in trace-index order so a pair's name is met first (domgc_x64.h's order):
 *  - a word in record space is a domain-pointer pair's name at j, its target at j + 1. A name that
 *    is the object's last trace word, or no allocated record's name, is counted and its next word is
 *    traced as an ordinary word (an over-mark, never an under-mark; the all-thread oracle FAILs the
 *    name with no record instead, so the two differ there and the oracle is the stricter);
 *  - otherwise the name's dead_at_start is tested BEFORE the target is read. Live: the target is
 *    traced (MarkObject) and its field recoloured as any field. Dead: the target is not followed;
 *    the 16-byte cell (target at the lower address) is released by heal_mark's
 *    HealMarkNullDeadPair, which re-tests the name itself (Done, Lost or Refused, counted). A Refused
 *    pair is then traced as a live one and counted "traced" (an unaligned cell, never offered, is
 *    traced too and counted only "unaligned"; with LOS, so is a cell in L, counted only "in L": only
 *    a forged unit puts a pair there, and the release's PANIC on a cell off S stays a defect's):
 *    the leaf's verdict decides, so no pair it takes as live goes untraced, whatever the two starts.
 *    A Lost one needs no trace: the store that replaced it wrote a reference its thread held, which
 *    the thread's roots or the load barrier's heal already gave the marker;
 *  - anything else: 0, Scan's ordinary path.
 * A live pair's name is a NAME EDGE (domgc_x64.cc's NameEdge, concurrent form): the record lives, its
 * slab page is charged whole to its creator once per generation (one CAS on charged_epoch), then its
 * parent, unless the record is dead_at_start; the walk stops at a record already reached in this
 * generation (the page's reached bit and reached_ep, one 16-byte CAS), so each record is walked once.
 *
 * Charging (domgc's accounting, concurrent; marktrace_x64.cc's MarkObjectUnder): an object is charged
 * once, to the record it was first marked and queued under (its size, 16-rounded), and an object's
 * scan charges what its ordinary trace words mark to the same record; a live pair's target goes to the
 * name's record; a thread's roots to its ACTING (HOME if ACTING is dead_at_start); a birth during
 * marking to the allocating thread's. Each CPU caches (record, bytes) pairs, kMarkDomCacheWays of
 * them, interrupts masked; an evicted or flushed pair is one atomic add to the record's charge_cur,
 * after the record's TOUCHED CLAIM: a single CAS of cepoch to the generation's start + 1 (no retry;
 * its winner pushes the record onto its own CPU's touched list, through touched_link). There is no
 * lazy reset: charge_cur is zero at every claim, because the publication zeroes it.
 *
 * Threads (marker_roots_x64.cc's MarkThreadRoots, through MarkDomWalk): a thread
 * whose HOME is dead_at_start is a VICTIM, and no root class of it is taken (domgc's lazy reap: it is reaped
 * at its next dispatch and never runs unit code again); one inside its kill (kDomInKill) is walked anyway,
 * since it runs the kill to its end as kernel code (an over-mark). A walked thread's HOME, ACTING and the
 * domains of its open builds (its kernel-held build chain) are name edges, read through one accessor.
 *
 * Phase 2 (the publication's first step, MarkDomPublish: at the generation's term, on the flipper; the
 * queue is closed, so no first-phase edge runs after it begins): the RECORD-ONLY roots, which keep records alive and
 * charge no heap object to them: every victim's (never-run victims too) HOME, ACTING and build-chain names,
 * every TCB's tier-2 stack-charge word and the other stack-charge words (the tier-1 pool ranges', each CPU's
 * charge record). A record one of them reaches first, or a parent its walk reaches first, is counted
 * victim-only (the report's count, per generation and its maximum); no list is kept and no count makes a
 * generation INEXACT: the kill itself hands every victim to its home CPU (DomKillHandOffWalk).
 *
 * Publication (MarkDomPublish, at the generation's term, on the flipper, before DomCycleEnd): every
 * CPU flushes its cache (one CpuRound), then every touched record's charge_cur is copied and zeroed
 * (one xchg each) into the generation's table. The table is PUBLISHED only when the generation is
 * EXACT; it is INEXACT, and nothing is published (the last publication stays), when any object was
 * charged to no record (a root without a record, a heal log entry without one, a grey-bitmap adoption,
 * a rescan's marks) or the table is full. The sum copied must equal the sum flushed, else PANIC.
 * The published table is the flipper's report (MarkDomPublished). The allocation brake's publication
 * (dom_alloc_x64.cc) is per record, in the same loop: each touched record's copied bytes go into
 * its traced slot (DomPublishTraced), whatever the table. After the loop, charges with none to no
 * record make them the brake's and the epoch ends (DomPublishEnd), and a second round drops every
 * CPU's allowance. MarkDomPublish PANICs without KRAKEN_SMP_ROUNDS, so the DOMAINS marker image has
 * both rounds.
 */
#ifndef KRAKEN_EFI_MARKER_DOM_X64_H_
#define KRAKEN_EFI_MARKER_DOM_X64_H_

#include <stdint.h>  // clang's own header

/* The generation's cycle-start count (the bound heal set's cstart); 0 before the first flip. */
uint64_t MarkDomStart();
// The charges to no record and while closed, so far (each makes the next publication INEXACT).
uint64_t MarkDomUncharged();
uint64_t MarkDomClosed();
#if defined(KRAKEN_LINE_REC_TEST) && KRAKEN_LINE_REC_TEST
// LINE_REC_TEST (a test build): name's record was reached this generation (NameEdge's mark, its slab
// page's reached bit under this generation's tag).
bool MarkDomReached(uint64_t name);
#endif
/* marker_heal_x64.cc: the heal generation now bound (after each rollover). */
void MarkDomBind(uint64_t hgen);
/* Scan's trace word v at index j of the object at b (trace words in all): 0 if v is no pair name
   (the ordinary path), else the words consumed (1: the name only, 2: the name and its target). */
uint64_t MarkDomTraceWord(uint64_t b, uint64_t j, uint64_t trace, uint64_t v);
/* Charges bytes to the record named rec (a name word; 0: no record, which makes the generation
   INEXACT). Interrupts masked (the per-CPU cache); before the generation's term only. */
void MarkDomCharge(uint64_t rec, uint64_t bytes);
/* A heal log entry's record word: its record's name, or 0 if it names none. */
uint64_t MarkDomRecOf(uint64_t w);
struct SccTcb;
/* A walked thread t's root record (ACTING, or HOME if ACTING is 0 or dead_at_start; 0 if t has
   neither), after the name edges of both and of its build chain. Before the generation's term only. */
uint64_t MarkDomThreadRec(const SccTcb* t);
/* A thread walk's start (MarkThreadRoots; interrupts masked, on the walker's CPU): false, and *rec 0, for a
   victim whose roots are not taken (above; counted); else true and *rec its root record (MarkDomThreadRec),
   0 when late (after the term: nothing is marked or charged). */
bool MarkDomWalk(const SccTcb* t, bool late, uint64_t* rec);
/* The running thread's charge record (ACTING, else HOME; 0 for none), for a birth during marking. */
uint64_t MarkDomSelfRec();
/* At generation gen's term, on the flipper, interrupts enabled, before DomCycleEnd: phase 2, the flush
   round, the copy-then-zero of every touched record, and the publication when EXACT (above). */
void MarkDomPublish(uint64_t gen);
/* The last publication: its generation (0: none yet) and, for a record name, its bytes (0 if the
   record was not charged in that generation). */
uint64_t MarkDomPublishedGen();
uint64_t MarkDomPublished(uint64_t name);
/* The report line "marker dom: ...". */
void MarkDomReport();

/* MARKER_DOM_NEG=skip_live (4; a test build): MarkDomWalk also skips a thread whose HOME is alive and
   not the root (MarkDomNeg4Skip, at the end of marker_dom_x64.cc). Without it the hook is empty, so no
   line of MarkDomWalk moves. */
#if defined(KRAKEN_MARKER_DOM_NEG) && KRAKEN_MARKER_DOM_NEG == 4
bool MarkDomNeg4Skip(uint64_t h);
#define KRAKEN_MARKER_DOM_NEG4_SKIP(h) \
  if (MarkDomNeg4Skip(h)) return false;
#else
#define KRAKEN_MARKER_DOM_NEG4_SKIP(h)
#endif
/* MARKER_DOM_NEG=null_live (5; a test build): each live pair is also offered to heal_mark's dead-pair
   release, whose dead test must refuse it (MarkDomNeg5Offer, at the end of marker_dom_x64.cc), and
   the report gains a "marker dom null_live:" line. Without it both hooks are empty, so no line of
   marker_dom_x64.cc moves. */
#if defined(KRAKEN_MARKER_DOM_NEG) && KRAKEN_MARKER_DOM_NEG == 5
void MarkDomNeg5Offer(uint64_t* tp, uint64_t name);
void MarkDomNeg5Report();
#define KRAKEN_MARKER_DOM_NEG5_OFFER(tp, name) MarkDomNeg5Offer(tp, name);
#define KRAKEN_MARKER_DOM_NEG5_REPORT() MarkDomNeg5Report();
#else
#define KRAKEN_MARKER_DOM_NEG5_OFFER(tp, name)
#define KRAKEN_MARKER_DOM_NEG5_REPORT()
#endif
/* MARKER_DOM_NEG=start_ahead (6; a test build): MarkDomStart is one past the bound generation's start,
   so a record killed in this cycle reads dead to the drain and live to the leaf, whose release refuses
   it; the drain must then trace it (the "traced" count). Empty without it. */
#if defined(KRAKEN_MARKER_DOM_NEG) && KRAKEN_MARKER_DOM_NEG == 6
#define KRAKEN_MARKER_DOM_NEG6_AHEAD + 1
#else
#define KRAKEN_MARKER_DOM_NEG6_AHEAD
#endif

/* A frame pair (gcroots_x64.h, frame pairs; the walk's hook, mark_x64.h KRAKEN_MARK_FRAME_EVENT),
   classified BEFORE its target word is read, as domgc_x64.cc's Pair for a frame pair (b == 0):
   - a name of 0 (a null pointer), or a word outside record space, or no record's name: counted, and
     the target is a root of the frame under walk_rec (an over-mark, never an under-mark; the
     oracle Fails on the last two, gcmark_x64.cc);
   - else a name edge (the record lives), then the dead test against the generation's start:
     live, or dead and SCOPED: the target is followed, charged to the name's record (a dead record
     is charged as domgc's Mark(t, r, true) charges it); dead and not SCOPED: kMarkDomNoFollow, the
     frame word is not read (nothing is released: release is for heap cells).
   Returns the record name to charge the target to, walk_rec, or kMarkDomNoFollow. Late (after the
   term, MarkDomWalk's rule): the same classification, but no name edge and nothing counted, so
   nothing is reached or charged after the generation closed (Root's late path only peeks). */
constexpr uint64_t kMarkDomNoFollow = ~uint64_t{0};
uint64_t MarkDomFramePair(uint64_t name, bool scoped, uint64_t walk_rec, bool late);
/* At the term, after MarkDomPublish (the flipper): the start + 1 of generation gen when it is the one
   just published and it was EXACT, else 0. DomReturnCarves's argument (domain_x64.h). */
uint64_t MarkDomExactTag(uint64_t gen);
/* DOM_FREE (domain_x64.h): the same walk's tag with the record free: the start + 1 of generation gen when
   it is the one just published and its heal set lost no name to a full log (HealMarkNameOverflowOf),
   EXACT or not; else 0. */
uint64_t MarkDomReachTag(uint64_t gen);
#if defined(KRAKEN_DOM_FREE) && KRAKEN_DOM_FREE
#define KRAKEN_MARK_DOM_WALK_TAG(gen) MarkDomReachTag(gen)
#else
#define KRAKEN_MARK_DOM_WALK_TAG(gen) MarkDomExactTag(gen)
#endif

/* MARKER_DOM_NEG=fp_skip_dead (9; a test build): MarkDomFramePair skips the dead test, every name read as live
   (an over-mark, which the oracle cannot fail; the row judges the counters). fp_scoped_as_dead (10): a dead
   SCOPED frame pair is read as dead unscoped, its target not followed (an under-mark, which the audit must
   PANIC on). Hooks on existing lines, so no line of marker_dom_x64.cc moves. */
#if defined(KRAKEN_MARKER_DOM_NEG) && KRAKEN_MARKER_DOM_NEG == 9
#define KRAKEN_MARKER_DOM_NEG9_LIVE(live) true
#else
#define KRAKEN_MARKER_DOM_NEG9_LIVE(live) (live)
#endif
#if defined(KRAKEN_MARKER_DOM_NEG) && KRAKEN_MARKER_DOM_NEG == 10
#define KRAKEN_MARKER_DOM_NEG10_SCOPED && false
#else
#define KRAKEN_MARKER_DOM_NEG10_SCOPED
#endif

/* Phase 2's kernel-held name words beside each TCB's stack-charge word: its slot's charge record (kDomSlotWord,
   K4) and, with the alarm slots, the timer domain's name (gTimerDomain, dom_k10_x64.cc), which DomTimerFlagsOk
   compares but nothing dereferences. Rooted so that no reachability free can re-issue either record while a
   kernel word still names it (an ABA on the slot charge or the alarm grant). */
#if defined(KRAKEN_ALARM_SLOTS) && KRAKEN_ALARM_SLOTS
extern uint64_t gTimerDomain;
#define KRAKEN_MARK_DOM_TIMER_WORD(f) f(OrdLoad64(&gTimerDomain) & kDomRecordAddrMask);
#else
#define KRAKEN_MARK_DOM_TIMER_WORD(f)
#endif

/* A heal log entry's record word, before its target is adopted (marker_heal_x64.cc's Adopt): a NAME EDGE for the
   record it names (NameEdge: the record lives this generation, idempotent per generation), so a name whose only
   copy the mutator moved through a healed load still reaches its record. Returns MarkDomRecOf(w); 0 (no record,
   or a grey-bitmap adoption's 0) makes no edge. Its one caller is the drain (MarkHealDrain), which runs in the
   marker's termination rounds (marker_roots_x64.cc), so every edge lands before the term's census and DomCycleEnd
   (MarkHealTerm). */
uint64_t MarkDomNameEdge(uint64_t w);
#if defined(KRAKEN_NAME_EDGE_NEG) && KRAKEN_NAME_EDGE_NEG == 3  // NAME_EDGE_NEG=adopt_no_edge: the record word only
#define KRAKEN_NAME_EDGE_ADOPT(w) MarkDomRecOf(w)
#else
#define KRAKEN_NAME_EDGE_ADOPT(w) MarkDomNameEdge(w)
#endif

/* A domain handle as a trace word (domain_x64.h, DomIsHandleWord): MarkDomIsHandle tests it (marktrace_x64.cc
   Check, before the outside-S refusal), MarkDomHandleEdge makes the NAME EDGE for its record (NameEdge:
   idempotent per generation), never a trace. Called only before the term (MarkObjectUnder; a late root
   only peeks), so every edge lands before the term's census and DomCycleEnd. */
bool MarkDomIsHandle(uint64_t v);
void MarkDomHandleEdge(uint64_t v);

#endif  // KRAKEN_EFI_MARKER_DOM_X64_H_
