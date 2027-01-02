/*
 * Kraken EFI stub, x86-64: the DOMAINS K7 marker core (roots, packets
 * and the dead_at_start test). Uncertified, debug-only (the GC_VERIFY oracle); built only in DOMAINS images that
 * ask for it (K7a: DOM_SELFTEST=6, the C-built-heap harness, stub/dom_gc_selftest_x64.cc).
 *
 * One stop-the-world worker (W = 1, so B_pkt = 0): the mark stack is a stack of PACKETS, each
 * headed by one domain record; every entry of a packet is charged to its record. A
 * cycle: DomGcBegin (DomCycleBegin, then `start` = DomCycleStarts(), read once), the roots
 * (DomGcRoot, by the root-kind table below), DomGcDrain, DomGcEnd (flush, cycle end).
 *
 * Every trace word is classified BEFORE it is followed, walking the trace region in trace-index
 * order (index j, descending address), so a pair's name is met first:
 *  - 0: nothing;
 *  - in record space (DomInRecordSpace): a domain-pointer pair, name at j, target at j + 1 (the
 *    name never the last trace word, else FAIL). The name is traced as an uncharged edge into
 *    record space (the record lives; its slab page is charged whole to its creator once per cycle).
 *    Then the name's dead_at_start is tested BEFORE any read of the target (the barrier's order): live,
 *    the target goes into a packet of the name's record; dead, the target is NOT followed and,
 *    with record release on (the default; release = false is the read-only oracle), the heap cell
 *    is nulled by one lock cmpxchg16b expecting the pair just read (4c). The cell's granule
 *    (target at the lower address) must be 16-byte aligned, else FAIL (never skipped);
 *  - in the device-memory pool: counted, not followed;
 *  - a recorded base: an ordinary edge, into a packet of the scanned object's record;
 *  - anything else: FAIL.
 *
 * Counting: marking an object (winning its mark bit) charges its size to the record of the
 * packet it goes into, through one (record, count) pair flushed into charge_cur on every record
 * change and at the end. charge_cur is reset lazily by the record's cepoch word; a record's first
 * charge in a cycle (the winner of one CAS on cepoch) pushes it onto the touched list, an intrusive
 * list through touched_link, so the list has no capacity to run out of.
 * Asserts: no packet is opened under a dead_at_start record except for a scoped frame pair's
 * target; "already marked under a record of another domain" collisions are counted (should
 * read 0: the first reach charges).
 *
 * Mark-stack growth: packets come from the page allocator (PageAllocForUnit, unit room) one page
 * at a time up to a cap (kDomGcPacketCap pages = 64 MiB); past it, or when the allocator refuses,
 * the cycle FAILs closed, and that cycle's charges are VOID (unmarked objects were not counted): a
 * FAILed cycle publishes nothing.
 * W = 1: the mark bitmap is written non-atomically and the lazy reset is three steps; both are
 * single-worker only; a concurrent marker is a later step. The pages stay in the marker's pool
 * for the next cycle (they are not returned at cycle end).
 */
#ifndef KRAKEN_EFI_DOMGC_X64_H_
#define KRAKEN_EFI_DOMGC_X64_H_

#include <stdint.h>  // clang's own header

#include "domain_x64.h"

/* The heap the marker traces: [lo, hi) and two bitmaps of one bit per 8 bytes, keyed by
   (base - lo) / 8: `bases` (set: an object's base) and `marks` (set: marked this cycle). `owner`,
   optional (GC_VERIFY oracle), one record pointer per bit: the record an object was marked under
   (collision counter, oracle). */
struct DomGcHeap {
  uint64_t lo, hi;
  uint64_t* bases;
  uint64_t* marks;
  DomRecord** owner;
};

/* The root kinds (r1-r8) and the record each attaches to. */
enum DomGcRootKind : uint32_t {
  kDomGcThread = 1,     // r2: a thread's stack and registers -> ACTING, or HOME when ACTING is
                        // dead_at_start; skipped over every root class when HOME is (the lazy reap)
  kDomGcThreadId = 2,   // a ThreadId held by `holder`: an implicit dptr to its thread's domain
                        // (TCB slot charged to it; to the holder once it is dead, E2); not traced
  kDomGcLineEnv = 3,    // r4: a line slot closure env -> the device's owner domain (`rec`)
  kDomGcSpawnEnv = 4,   // r5: kernel-held spawn env / routine args -> target or caller (`rec`)
  kDomGcFinalizer = 5,  // r8: a pending finalizer record -> the box's domain (`rec`)
  kDomGcStatic = 6,     // unit statics and start-package data -> the root domain
  kDomGcLent = 7,       // r6 lent records, r7 the device-owner table: keep records alive only
  kDomGcHandle = 8,     // r1: a handle -> its record lives; no heap charge
  kDomGcFramePair = 9,  // a frame dptr pair (the GC maps' pair records); SCOPED read only when
                        // the name is dead_at_start: scoped -> target under it, else name only
  kDomGcLineOwner = 10, // r4 (STRONG): a bound line's owner record (`rec`; K6b c2a's
                        // DevMemLineOwner(slot), the binder's HOME) lives; no heap charge, no trace.
                        // r7 (the device-owner table) is WEAK and is NOT a root
  kDomGcVictim = 11,    // RECORD-ONLY: the HOME or ACTING name word (`word`) of a thread not yet
                        // reaped whose HOME is dead_at_start. The record lives; the thread's words
                        // are not traced and nothing is charged to the record (`thread` is ignored)
  kDomGcStackCharge = 12,  // RECORD-ONLY: a stack-charge word (`word`: a tier-1 granule's record, a
                        // tier-2 reservation's TCB word, a CPU's current charge record); 0 names none
};
/* Record liveness: EVERY root that names a record calls the name edge
   (the record lives; its slab page charged to its creator once per cycle; then its parent,
   unless the record is dead_at_start): thread -> HOME (+ ACTING), ThreadId -> HOME, line env /
   spawn env / finalizer -> rec, line owner, handle, lent record, frame pair name. K7b adds the
   build-chain entries (ThreadStackOf(t)->build.name[0..depth)) and the never-run TCB's HOME.
   Victim and stack-charge roots go in a second phase (DomGcPhase2), after every other root: a
   record they reach that nothing reached before, the named record or a parent on its walk, is
   listed (DomGcVictimOnly), the records held only by kernel words of victims and stack charges,
   whose blocked victims the collector hands to their home CPUs. A record-only root before the
   second phase, or any other root in it, is a FAIL (counted in errors) and is not taken. */

/* A thread as the marker sees it (K7a: harness-built; K7 wiring: from the TCB). `slot_epoch` is
   the cycle that last charged its TCB slot and stack class (charged once per cycle, by whoever
   reaches the slot first); `spawned_epoch` the cycle it was spawned in (already in alloc[e]: not
   charged again). */
struct DomGcThread {
  DomRecord* home;
  DomRecord* acting;  // nullptr: acting as HOME
  uint64_t slot_bytes;  // the committed TCB slot (SlotPages() x 4 KiB)
  uint64_t stack_bytes;  // the stack class
  uint64_t slot_epoch;
  uint64_t spawned_epoch;
  const uint64_t* words;  // its stack/register root words
  uint64_t n_words;
};

/* One root. `word` for the word kinds; `name`/`target`/`scoped` for a frame pair; `thread` for
   kDomGcThread / kDomGcThreadId (`holder` too for the latter); `rec` the attached record for
   kDomGcLineEnv, kDomGcSpawnEnv and kDomGcFinalizer. */
struct DomGcRoot {
  DomGcRootKind kind;
  uint32_t scoped;
  uint64_t word;
  uint64_t name, target;
  DomGcThread* thread;
  DomRecord* holder;
  DomRecord* rec;
};

/* A cycle's counts. */
struct DomGcStats {
  uint64_t start;  // the cycle-start count this cycle read
  uint64_t objects, bytes;
  uint64_t record_edges, pages_charged;
  uint64_t pairs_live, pairs_dead, released, release_lost;
  uint64_t devmem;
  uint64_t roots, roots_skipped;
  uint64_t victim_roots, charge_roots;  // record-only roots taken (kDomGcVictim, kDomGcStackCharge)
  uint64_t victim_only;  // records first reached by them in the second phase
  uint64_t slots_charged, slots_to_holder;
  uint64_t collisions;
  uint64_t s6;  // packets opened under a dead_at_start record without a scoped root (assert)
  uint64_t touched;
  uint64_t packets_max;
  uint64_t errors;  // FAILs: unclassifiable words, name last, misaligned dead pair, bad header,
                    // outside the heap, packet pool full
};

constexpr uint64_t kDomGcPacketCap = 16384;  // pages, 64 MiB

/* Starts a cycle over `heap` (its marks cleared): DomCycleBegin, then start = DomCycleStarts().
   `release`: record release (4c) on. */
void DomGcBegin(DomGcHeap* heap, bool release);
void DomGcAddRoot(const DomGcRoot& r);
void DomGcDrain();
/* The second phase: drains the first phase's roots, then victim and stack-charge roots
   (kDomGcVictim, kDomGcStackCharge), and only they, are added; a record one of them reaches
   first (or a parent its walk reaches first) is listed. */
void DomGcPhase2();
/* The records the last cycle reached only through the second phase's roots (at most
   kDomGcVictimOnlyCap; one more is a FAIL). */
constexpr uint64_t kDomGcVictimOnlyCap = 64;
uint64_t DomGcVictimOnly(DomRecord** out, uint64_t cap);
/* Ends the cycle: flushes the last count, DomCycleEnd; the cycle's counts. */
DomGcStats DomGcEnd();
/* A record's charge for the cycle that started at `start`: charge_cur if its cepoch is
   `start` + 1, else 0 (the lazy reset: an untouched record reads empty, C3). */
uint64_t DomGcCharge(const DomRecord* r, uint64_t start);
/* The touched list of the last cycle. */
uint64_t DomGcTouched(DomRecord** out, uint64_t cap);

// The DOMAINS marker self-test only (dom_gc_selftest_x64.cc): when set,
// called with a heap pair's cell after Scan has classified its name word
// and before it loads the pair whole, so a test can play a writer that
// changes the name in between (the marker must refuse that pair).
extern void (*gDomGcPairProbe)(uint64_t cell);

#if defined(KRAKEN_K7B) && KRAKEN_K7B
/* K7B (dom_k7b_x64.cc): one domgc cycle at a time, so that cycles never overlap (the cycle
   counts' test, DomCycleEndedSince, assumes it). DomGcTryBegin takes the owner word (one CAS
   0 -> 1) and then begins the cycle; false, and nothing begun, while a cycle runs ("busy",
   counted). DomGcBegin PANICs unless the owner word is taken; DomGcEnd clears it. */
bool DomGcTryBegin(DomGcHeap* heap, bool release);
uint64_t DomGcBusy();
#endif

/* A domain handle (domain_x64.h, DomIsHandleWord) as a trace or root word (domgc_x64.cc Scan, RootWord): a name
   edge for its record (NameEdge), never an object; the word is then done. */
#define KRAKEN_DOMGC_HANDLE(w, out)                     \
  if (DomIsHandleWord(w)) {                             \
    NameEdge(DomNameOf(DomRecordOfHandle(w)));          \
    out;                                                \
  }

#endif  // KRAKEN_EFI_DOMGC_X64_H_
