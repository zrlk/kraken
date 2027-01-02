/*
 * Kraken EFI stub, x86-64: the loaded-value barrier's heal (kabi slot 38,
 * scc_rt_dom_heal_barrier) as a handler-safe LEAF entry. Built with KRAKEN_DOMAINS=1, and with
 * KRAKEN_COLOURS=1 alone (the non-DOMAINS branch, below). Uncertified: no proof covers this code;
 * the self-tests (DOM_SELFTEST=7; HEAL_SELFTEST=1 without DOMAINS) exercise it.
 *
 * The call (scc-dom --host raw, LvbWire.rawHealCalls): SysV, kind rdi, base rsi, disp rdx,
 * w0 rcx, w1 r8; results rax (kind 0) or rax:rdx (kinds 1, 2):
 *   kind 0 heal_dom        w0 = v, w1 = rec        -> v'
 *   kind 1 heal_dom_scope  w0 = rec, w1 = v        -> {rec, v'}
 *   kind 2 heal_pair       w0 = name, w1 = tgt     -> {name, tgt'}
 * The slot is base - disp (base's colour stripped). The unit's routine word 38 is SccKabiLeaf38: a
 * two-instruction head (the return address into the unit, read at entry, then a tail jump) and
 * HealLeaf, a C body with no callee but UnitFault (fault paths only; build.sh checks the object's
 * undefined symbols and its calls) and a static frame of at most kHealLeafStack bytes (build.sh,
 * -fstack-usage). So on the unit's stack the heal uses 8 (the unit's call) + at most 256 bytes,
 * inside scc's 4096-byte headroom. No KRAKEN_KABI_GUARD, no TCB store, no kernel stack, no yield,
 * no lock, no wait, no unbounded loop (the record test walks at most kDomMaxFrames frames): it may run
 * in an interrupt handler.
 *
 * What it reads: the phase word gGcPhase (runtime_x64.h) first, by one acquire load: its open bit
 * (kPhaseOpen, set by HealCycleBegin after the descriptor's words, release) and its current good
 * colour (never from %fs: a handler's %fs is the interrupted thread's), both from that one word;
 * then the published cycle: the cycle-start count, the push mode and the heap range (the mark
 * mode's bitmaps and per-CPU logs are heal_mark_x64's, never this file's). Record tests are
 * inline copies of DomRecordOfName and
 * DomDeadAtStart (no call out; DOM_SELFTEST=7 t15 compares them with the originals). ACTING/HOME come from
 * %fs only for a rec = 0 heal in thread context; in handler context (rsp on this CPU's IST 1, the
 * guard's own test) a rec = 0 heal is a UnitFault (scc refuses it in handler code).
 *
 * The push, in the cycle's mode (HealCycleDesc.push). kHealPushCount: a word that is 8-aligned
 * and inside the heap is counted (HealCounts.pushes, an upper bound on the objects: there is no
 * bases test), and nothing else is read or written. kHealPushMark exists only with KRAKEN_HEAL_MARK
 * (heal_mark_x64.h, trusted): HealCycleBegin admits no other mark descriptor, with or without
 * DOMAINS. The object's header bit in the generation's set by lock bts; already set: no push. Won:
 * an entry (a, R) in this CPU's log of that set (R = 0 without DOMAINS); a full log sets the grey
 * bit instead and counts an overflow. There is no bases test: a word that is no object's header
 * gets a bit (an over-mark), and the marker refuses it at drain. With DOMAINS the body takes the set
 * for the phase colour once, before its dead tests, and tests dead_at_start against that set's
 * cycle-start count (so the leaf and the marker use the same start for a generation); no set for
 * the colour is a fault. A heal that wins the mark bit owns the object's charge and scan: the
 * marker's termination drains every CPU's log (charge a's size to R, scan a under R, without
 * re-testing the bit) and then the grey bitmap, before the generation's term.
 * The write-back (one attempt, no loop): HealDom, when R is not dead_at_start, one 8-byte lock
 * cmpxchg at the slot expecting v -> a | good, lost: the slot's current word is returned (the
 * caller's barrier re-tests); HealPair, the dead test first (before tgt is read), dead: unchanged and no write;
 * live: one lock cmpxchg16b expecting {tgt, name} -> {a | good, name}, lost: the current pair.
 * Faults (UnitFault slot 38, from the return address read at entry): kind > 2; no cycle published
 * (the open bit clear, or the colour 0); a
 * bad record word (not a name of an allocated record, bit 3, colour or bits 63:48 set); kind 1 with
 * rec 0; rec = 0 in handler context; a slot not 8-aligned (kinds 0, 1) or 16-aligned (kind 2); a slot
 * not inside the published heap's bytes [lo, hi) (with LOS=1: nor inside a Live L object's pages, below).
 *
 * The producers: the self-tests, HEAL_DRILL (count mode, no DOMAINS) and the concurrent marker's heal
 * mark mode (heal_mark_x64.h: HealMarkBegin publishes); with no cycle a heal call is a fault (fail closed).
 *
 * TRUSTED: new branch. Without DOMAINS (COLOURS=1) there are no records: kind 0 with rec 0 is
 * the only heal; kinds 1 and 2 and a nonzero rec are UnitFaults. Nothing is read from %fs, so
 * no handler-context test is made; a cmpxchg from handler context in this branch comes from the
 * self-test's drill (it calls SccKabiLeaf38 itself) or, under the E11 bridge (the leaf is slot 38
 * of every unit's table, runtime_x64.cc), from a unit's handler. The push mode must be
 * kHealPushCount (HealCycleBegin refuses mark but heal_mark_x64.h's own, GC_MARKER_TEST=2 only).
 *
 * TRUSTED: new branch, LOS=1 (no DOMAINS): the large-object space L (heap_x64.h). heap_x64.cc's
 * LosSetupTables hands the leaf its own copy of L's base, size, state bytes and records once, before the
 * APs run (HealLosSetup, which calls nothing; the leaf only reads through them, each word by HealLoad64).
 * A slot outside [lo, hi) is also admitted when [slot, slot + width) lies inside L, in a slot whose state
 * is Live, below the end of the pages taken for its object (pages x 2 MiB from the slot's first byte);
 * else the same fault. Live is read once, before the write: a release on another CPU may unmap the page
 * after the test, but only after a wrong dead verdict (a reachable object is never released); its frames
 * are held until its tag, which cannot pass while this CPU is in the masked leaf, so a write through a
 * stale translation lands in a held frame (every later taker of a frame zeroes or overwrites it first),
 * and a write after the unmap is a kernel page fault (fail-stop). A pushed a that is an L base
 * (8-aligned, lbase < a <= lbase + lbytes) is tested before S's range: h = a - 8 counts as the object's
 * header only if its slot is Live and the slot's recorded header is h. Count mode: pushes for a Live
 * slot, else outside. Mark mode: heal_mark_x64.h's L push (one mark bit per slot), only for the header.
 */
#ifndef KRAKEN_EFI_HEAL_X64_H_
#define KRAKEN_EFI_HEAL_X64_H_

#include <stdint.h>  // clang's own header

#include "runtime_x64.h"  // SccRtPair, KRAKEN_SCC_ABI
#include "thread_x64.h"   // KRAKEN_SMP_ROUNDS, CpuRound (HealQuiesce)
#include "x64.h"          // kMaxCpus

struct DomRecord;

constexpr uint64_t kHealSlot = 38;  // the slot a heal fault names (kSccRtDomHealBarrier under DOMAINS: 38, dom_k10_x64.cc)
constexpr uint64_t kHealLeafStack = 256;  // build.sh checks HealLeaf's static frame against it
constexpr uint64_t kHealLogEntries = 4096;
constexpr uint64_t kHealCpus = kMaxCpus;  // indexed by the dense CPU index (Cpu::index), as dom_alloc_x64.cc's Here()

struct HealLogEntry {
  uint64_t a;    // the object (colour stripped)
  uint64_t rec;  // the record pushed under (a name word)
};

/* The push modes (HealCycleDesc.push). Mark: heal_mark_x64's push (HealMarkPush) on its own
   bitmaps and logs, which a mark descriptor must name exactly (HealMarkAdmit compares bases,
   marks, grey and logs; this file keeps no copy of them). Count: the aligned and in-heap test,
   then a count (bases, marks, grey and logs may be null and are never read). */
constexpr uint64_t kHealPushMark = 0;
constexpr uint64_t kHealPushCount = 1;

/* A cycle as its producer publishes it. In mark mode bases is null and marks, grey and logs are
   heal_mark_x64's own (HealMarkAdmit): logs[c] is the log, of kHealLogEntries entries, of the CPU
   whose dense index (Cpu::index) is c; marks and grey each hold at least (hi - lo) / 8 + 1 bits,
   bit (a - lo) / 8 for every lo < a <= hi. In count mode none of the four is read. */
struct HealCycleDesc {
  uint64_t lo, hi;  // the heap, as DomGcHeap: a pushable object a has lo < a <= hi
  const uint64_t* bases;  // read only
  uint64_t* marks;
  uint64_t* grey;
  uint64_t start;  // the cycle-start count (DomCycleStarts after the cycle's begin)
  uint64_t good;   // the good colour (one colour bit, in kColourMask), nonzero; under COLOURS=1 PhaseGood()
  uint64_t push;   // kHealPushMark or kHealPushCount
  HealLogEntry* const* logs;  // kHealCpus pointers, or nullptr
};

/* The counts since HealCycleBegin, kept per CPU (heal_x64.cc: one row per dense index, written only
   by its own CPU inside the masked body). */
struct HealCounts {
  uint64_t calls, pushes, dups, outside, overflow, writes, cas_lost, dead_no_write;
  // DOMAINS, a heal in a line handler (kind 0, rec 0): under the binder's record (handler_rec), else
  // under the root (handler_root), of which the word named a dead_at_start record (handler_dead) or
  // the running slot failed the bound (handler_badslot).
  uint64_t handler_rec, handler_root, handler_dead, handler_badslot;
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
  uint64_t names;  // a dead pair's name-only log entries, and each row's first full log for one (HealMarkNameIn)
  uint64_t record_edges;  // the domain handles Push met (each its record's edge: its name's entry in mark mode)
#endif
};

/* A line handler's heal finds its line through LineEntry's per-CPU record (entry.asm, gLineCpu):
   kLineCpuStride bytes per dense CPU index, the running slot at kLineCpuSlot (the slot's address
   while its handler runs, else 0). A slot is kLineSlotBytes long with the binder's record name at
   kLineSlotRec (line_x64.h, LineSlot::rec, asserted there); gLineSlotsBase and gLineSlotsCount
   (entry.asm, published once by line_x64.cc before the first line) bound the slot address. */
constexpr uint64_t kLineCpuStride = 64, kLineCpuSlot = 16, kLineSlotBytes = 128, kLineSlotRec = 48;
extern "C" uint64_t gLineCpu[];
extern "C" uint64_t gLineSlotsBase, gLineSlotsCount;
extern "C" uint64_t gHealRootName;  // heal_x64.cc: the root record's name, written once by DomainInit

/* A bound line's env: HealLineEnv(closure) recolours the env of the line slot whose closure
   word is `closure` to the phase's good colour c, after pushing it, so that a slot written in a cycle
   holds an env the marker has (or will have) marked and that carries c at the cycle's term. Kernel
   code only, interrupts masked (else PANIC), after the slot's exchange (line_x64.cc SwapHeld).
   Before any access through it, `closure` must be a slot's closure: closure - kLineSlotClosure is
   gLineSlotsBase + i * kLineSlotBytes with i < gLineSlotsCount, 16-aligned, and that slot's first word
   is kHealLineSlotMagic (line_x64.h asserts the layout); anything else PANICs, so the one write below
   can only land in a slot's closure. With no cycle open, code 0, an env with no colour bits, or an
   env already of colour c: no write (kHealLineNoWrite), so a cleared slot never gets a colour. Else
   the push (with DOMAINS under the slot's binder record, else the root's, as a handler's heal), then
   one 16-byte CAS {code, env} -> {code, env with colour c}, never retried: a loss (kHealLineLost)
   means a walk or a writer changed the slot, and its value stands. LINE_HEAL_DRILL (test builds): =1,
   between the push and the CAS the routine itself makes that same write, so the CAS loses; =3, the
   push is skipped and the CAS kept (the mark detector's negative control). */
constexpr uint64_t kLineSlotClosure = 16;
constexpr uint64_t kHealLineSlotMagic = 0x31454e494c434353ull;  // "SCCLINE1", line_x64.h's kLineSlotMagic
constexpr uint64_t kHealLineNoWrite = 0, kHealLineRecoloured = 1, kHealLineLost = 2;
extern "C" uint64_t HealLineEnv(uint64_t* closure);

extern "C" void SccKabiLeaf38();  // the routine word of slot 38 (runtime_x64.cc's gKabi)

/* Publishes a cycle: the descriptor's words, then the phase word's open bit (release). Thread
   context, no heal running, the phase word's only publisher (runtime_x64.h). COLOURS=0: the
   phase word is 0 first, then good | kPhaseOpen. COLOURS=1: the words, then fetch_or of
   kPhaseOpen. Either way it PANICs if a cycle is open or if a cycle
   ended with no HealRoundWitness since (a broken producer). COLOURS=1: a descriptor whose colour
   is not PhaseGood(), or whose push is not kHealPushCount and which is not heal_mark_x64's (any
   COLOURS with DOMAINS), is refused: false, counted (HealBeginRefusals), nothing published; true
   once the cycle is open. */
bool HealCycleBegin(const HealCycleDesc& d);
uint64_t HealBeginRefusals();
/* Ends it (COLOURS=0: the phase word 0; COLOURS=1: fetch_and clearing kPhaseOpen; release):
   later heal calls fault. */
void HealCycleEnd();
/* The quiescence witness HealCycleBegin needs after an End. HealLeaf's body runs with
   interrupts masked, so once every CPU has answered a round that began after the End, no heal of
   the ended cycle is running. HealRoundWitness records that for the last End: call it only after
   such a round (HealQuiesce) or where no other heal can be running (the heal self-tests, whose one
   thread is the only healer). Without it the next HealCycleBegin PANICs. An image without rounds
   (KRAKEN_SMP_ROUNDS 0, thread_x64.h) has no HealQuiesce, so a producer there begins at most one
   cycle per boot until a producer's own acknowledgement round provides the witness. */
void HealRoundWitness();
#if defined(KRAKEN_HEAL_T20) && KRAKEN_HEAL_T20
constexpr uint64_t kHealT20Spin = 200000;  // t20: TSC ticks each body waits inside (a test build)
uint64_t HealT20Mixed();                   // t20: bodies that saw the lower bound change under them
#endif
#if KRAKEN_SMP_ROUNDS
inline void HealRoundNop(void*) {}
/* End; HealQuiesce; Begin: the round, then the witness. Thread context, as CpuRound. */
inline void HealQuiesce() {
  CpuRound(&HealRoundNop, nullptr);
  HealRoundWitness();
}
#endif
/* The counts: HealCountsNow sums
   every CPU's row, each field by one load. While heals run on other CPUs the sum is not one
   instant's; it is exact once no body runs (after HealQuiesce, or for the self-tests' own thread,
   or after another CPU's heals are known finished through an acquire load of a word it stored
   after them). HealCountsCpu: the row of the CPU whose dense index is c (zero if c >= kHealCpus). */
HealCounts HealCountsNow();
HealCounts HealCountsCpu(uint64_t c);

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
/* The leaf's inline copies, callable: DOM_SELFTEST=7 t15 compares them with the originals, and
   heal_mark_x64.cc's HealMarkNullDeadPair (with KRAKEN_HEAL_MARK) tests a name with them. */
const DomRecord* HealTestRecordOfName(uint64_t w);
bool HealTestDeadAtStart(const DomRecord* r, uint64_t start);
#endif

/* The mark mode (KRAKEN_HEAL_MARK: the marker, GC_MARKER=1 or GC_MARKER_TEST=2, with COLOURS=1, build.sh): the push,
   with or without DOMAINS. Every other image: Push's count line and Begin's refusal as were (with
   DOMAINS: no set, so count mode only). */
#if defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK
#include "heal_mark_x64.h"
#else
#define KRAKEN_HEAL_MARK_PUSH(a, push, f) Bump(f)
#define KRAKEN_HEAL_MARK_ADMIT(d) false
/* LOS=1 (heal_x64.cc's PushL): count mode only, so an L base of a Live slot counts f, any other outside. */
#define KRAKEN_HEAL_MARK_PUSH_L(a, s, live, is_hdr, push, f) \
  do {                                                      \
    (void)(a);                                              \
    (void)(s);                                              \
    (void)(is_hdr);                                         \
    (void)(push);                                           \
    Bump((live) ? (f) : &HealCounts::outside);              \
  } while (0)
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
struct HealMarkSet;  // no mark mode in this image
#define KRAKEN_HEAL_MARK_SET_NOW() static_cast<HealMarkSet*>(nullptr)
#define KRAKEN_HEAL_MARK_CSTART(s) uint64_t{0}
#define KRAKEN_HEAL_MARK_PUSH_SET(a, rec, s, f) \
  do {                                          \
    (void)(rec);                                \
    (void)(s);                                  \
    Bump(f);                                    \
  } while (0)
#define KRAKEN_HEAL_MARK_NAME(name, s) \
  do {                                 \
    (void)(name);                      \
    (void)(s);                         \
  } while (0)
#endif
#endif

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
/* HealBody's dead pair path (heal_x64.cc), whose dead test comes before anything of tgt is read: the
   pair it returns, the name and the target word in the phase colour good (a = tgt without its colour
   bits; a null target stays 0). The slot is not written and the target is not read. A copy taken now
   is bad in the next generation, so its first load there runs the leaf again (and logs the name, in
   mark mode); a copy can never carry a colour three generations old, which would read good again. */
#if defined(KRAKEN_HEAL_NEG) && KRAKEN_HEAL_NEG == 13  // HEAL_NEG=dead_stale_return: the word as it came
#define KRAKEN_HEAL_DEAD_PAIR(name, tgt, a, good) (static_cast<void>(a), static_cast<void>(good), SccRtPair{name, tgt})
#else
#define KRAKEN_HEAL_DEAD_PAIR(name, tgt, a, good) (static_cast<void>(tgt), SccRtPair{name, (a) != 0 ? (a) | (good) : 0})
#endif
#endif

/* heal_x64.cc Push's outside arm, with DOMAINS: a domain handle (its record's name with kDomHandleBit;
   the caller stripped its colour) is never a heap base but its record's edge, as a pair's name is. It
   gives the record the name-only entry in the set (KRAKEN_HEAL_MARK_NAME; none in count mode) and counts
   record_edges, whatever the entry's fate; true for it, false for any other word (counted outside).
   HEAL_NEG=heal_no_record_edge (KRAKEN_HEAL_NEG 14, a test build) leaves the arm out. */
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS && !(defined(KRAKEN_HEAL_NEG) && KRAKEN_HEAL_NEG == 14)
#define KRAKEN_HEAL_RECORD_EDGE(a, set)                                                                \
  ({                                                                                                   \
    const bool heal_record_edge =                                                                      \
        ((a) & kDomHandleBit) != 0 && RecordOfName((a) & ~kDomHandleBit) != nullptr;                   \
    if (heal_record_edge) {                                                                            \
      Bump(&HealCounts::record_edges);                                                                 \
      KRAKEN_HEAL_MARK_NAME((a) & ~kDomHandleBit, set);                                                \
    }                                                                                                  \
    heal_record_edge;                                                                                  \
  })
#else
#define KRAKEN_HEAL_RECORD_EDGE(a, set) false
#endif

#endif  // KRAKEN_EFI_HEAL_X64_H_
