/*
 * Kraken EFI stub, x86-64: the DOMAINS K7 marker core (roots, marking and counting of the domain
 * specification). Uncertified, debug-only (the GC_VERIFY oracle); built only in DOMAINS images that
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
 *    Then the name's dead_at_start is tested BEFORE any read of the target (this order matters): live,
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
 * read 0: an object is charged to the first record that reaches it).
 *
 * Mark-stack growth: packets come from AllocatePages one page at a time up to a cap
 * (kDomGcPacketCap pages = 64 MiB); past it the cycle FAILs closed, and that cycle's charges are
 * VOID (unmarked objects were not counted): a FAILed cycle publishes nothing.
 * W = 1: the mark bitmap is written non-atomically and the lazy reset is three steps; both are
 * single-worker only. A concurrent marker is separate work. AllocatePages has no free, so
 * the pages stay in the marker's pool for the next cycle [deviation from the specified behaviour,
 * "returned at cycle end"].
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
                        // dead_at_start; skipped over every root class when HOME is
  kDomGcThreadId = 2,   // a ThreadId held by `holder`: an implicit dptr to its thread's domain
                        // (TCB slot charged to it; to the holder once it is dead); not traced
  kDomGcLineEnv = 3,    // r4: a line slot closure env -> the device's owner domain (`rec`)
  kDomGcSpawnEnv = 4,   // r5: kernel-held spawn env / routine args -> target or caller (`rec`)
  kDomGcFinalizer = 5,  // r8: a pending finalizer record -> the box's domain (`rec`)
  kDomGcStatic = 6,     // unit statics and start-package data -> the root domain
  kDomGcLent = 7,       // r6 lent records, r7 the device-owner table: keep records alive only
  kDomGcHandle = 8,     // r1: a handle -> its record lives; no heap charge
  kDomGcFramePair = 9,  // a frame dptr pair (K7b: from scc_dom_pairs_gc); SCOPED read only when
                        // the name is dead_at_start: scoped -> target under it, else name only
  kDomGcLineOwner = 10, // r4 (STRONG): a bound line's owner record (`rec`; K6b's
                        // DevMemLineOwner(slot), the binder's HOME) lives; no heap charge, no trace.
                        // r7 (the device-owner table) is WEAK and is NOT a root
};
/* Record liveness: EVERY root that names a record calls the name edge
   (the record lives; its slab page charged to its creator once per cycle; then its parent,
   unless the record is dead_at_start): thread -> HOME (+ ACTING), ThreadId -> HOME, line env /
   spawn env / finalizer -> rec, line owner, handle, lent record, frame pair name. K7b adds the
   build-chain entries (ThreadStackOf(t)->build.name[0..depth)) and the never-run TCB's HOME. */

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

#endif  // KRAKEN_EFI_DOMGC_X64_H_
