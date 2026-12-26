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
 * then the published cycle: the cycle-start count, the push mode, the heap range and its
 * bitmaps, the per-CPU logs. Record tests are inline copies of DomRecordOfName and
 * DomDeadAtStart (no call out; DOM_SELFTEST=7 t15 compares them with the originals). ACTING/HOME come from
 * %fs only for a rec = 0 heal in thread context; in handler context (rsp on this CPU's IST 1, the
 * guard's own test) a rec = 0 heal is a UnitFault (scc refuses it in handler code).
 *
 * The push, in the cycle's mode (HealCycleDesc.push). kHealPushCount: a word that is 8-aligned
 * and inside the heap is counted (HealCounts.pushes, an upper bound on the objects: there is no
 * bases test), and nothing else is read or written. kHealPushMark: the object's bit in the cycle's MARK bitmap (DomGcHeap.marks, one bit per 8
 * heap bytes, (a - lo) / 8) by lock bts; already set: no push (the marker or another heal has it).
 * Won: an entry (a, R) in this CPU's log under pushfq; cli (a straight line); a full or missing log
 * sets the object's bit in the GREY bitmap instead (lock bts) and counts an overflow. A word that is
 * not a recorded base of the heap (the bases bitmap, read only) is healed but not pushed (counted).
 * A heal that wins the mark bit owns the object's charge and scan: the marker's termination drains
 * every CPU's log (charge a's size to R, scan a under R, without re-testing the bit) and then the grey
 * bitmap, before the cycle ends. A precondition on any concurrent marker: while a cycle is published
 * it sets and clears mark and grey bits only by atomic RMW. The marker today is stop-the-world and
 * never runs with a published heal cycle, so nothing is drained yet (the self-test is the producer).
 * The write-back (one attempt, no loop): HealDom, when R is not dead_at_start, one 8-byte lock
 * cmpxchg at the slot expecting v -> a | good, lost: the slot's current word is returned (the
 * caller's barrier re-tests); HealPair, the dead test first (before tgt is read), dead: unchanged and no write;
 * live: one lock cmpxchg16b expecting {tgt, name} -> {a | good, name}, lost: the current pair.
 * Faults (UnitFault slot 38, from the return address read at entry): kind > 2; no cycle published
 * (the open bit clear, or the colour 0); a
 * bad record word (not a name of an allocated record, bit 3, colour or bits 63:48 set); kind 1 with
 * rec 0; rec = 0 in handler context; a slot not 8-aligned (kinds 0, 1) or 16-aligned (kind 2); a slot
 * not inside the published heap's bytes [lo, hi).
 *
 * The producer: no concurrent marker exists yet, so only the self-tests (and, without DOMAINS, the
 * count-mode drill HEAL_DRILL) publish a cycle; with no cycle a heal call is a fault (fail closed).
 *
 * TRUSTED: new branch. Without DOMAINS (COLOURS=1) there are no records: kind 0 with rec 0 is
 * the only heal; kinds 1 and 2 and a nonzero rec are UnitFaults. Nothing is read from %fs, so
 * no handler-context test is made; a cmpxchg from handler context in this branch comes from the
 * self-test's drill (it calls SccKabiLeaf38 itself) or, under the E11 bridge (the leaf is slot 38
 * of every unit's table, runtime_x64.cc), from a unit's handler. The push mode must be
 * kHealPushCount (HealCycleBegin refuses mark but heal_mark_x64.h's own, GC_MARKER_TEST=2 only).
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

/* The push modes (HealCycleDesc.push). Mark: the bases test, the mark bit, the log or the grey
   bit (bases, marks, grey and logs are used). Count: the aligned and in-heap test, then a count
   (bases, marks, grey and logs may be null and are never read; HealCycleBegin reads no log
   pointer when logs is null). */
constexpr uint64_t kHealPushMark = 0;
constexpr uint64_t kHealPushCount = 1;

/* A cycle as the drill (later the marker) publishes it. logs[c]: the log of the CPU whose dense
   index (Cpu::index) is c, of `cap` entries (cap <= kHealLogEntries), or nullptr (that CPU's pushes
   go grey); logs itself may be null (every CPU's log missing). In mark mode bases, marks and grey
   each hold at least (hi - lo) / 8 + 1 bits: bit (a - lo) / 8 for every lo < a <= hi. */
struct HealCycleDesc {
  uint64_t lo, hi;  // the heap, as DomGcHeap: a pushable object a has lo < a <= hi
  const uint64_t* bases;  // read only
  uint64_t* marks;
  uint64_t* grey;
  uint64_t start;  // the cycle-start count (DomCycleStarts after the cycle's begin)
  uint64_t good;   // the good colour (one colour bit, in kColourMask), nonzero; under COLOURS=1 PhaseGood()
  uint64_t push;   // kHealPushMark or kHealPushCount
  uint64_t cap;
  HealLogEntry* const* logs;  // kHealCpus pointers, or nullptr
};

/* The counts since HealCycleBegin, kept per CPU (heal_x64.cc: one row per dense index, written only
   by its own CPU inside the masked body). */
struct HealCounts {
  uint64_t calls, pushes, dups, outside, overflow, writes, cas_lost, dead_no_write;
};

extern "C" void SccKabiLeaf38();  // the routine word of slot 38 (runtime_x64.cc's gKabi)

/* Publishes a cycle: the descriptor's words, then the phase word's open bit (release). Thread
   context, no heal running, the phase word's only publisher (runtime_x64.h). COLOURS=0: the
   phase word is 0 first, then good | kPhaseOpen. COLOURS=1: the words, then fetch_or of
   kPhaseOpen. Either way it PANICs if a cycle is open or if a cycle
   ended with no HealRoundWitness since (a broken producer). COLOURS=1: a descriptor whose colour
   is not PhaseGood(), or (without DOMAINS) whose push is not kHealPushCount, is refused: false,
   counted (HealBeginRefusals), nothing published; true once the cycle is open. */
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
/* The entries this cycle of the CPU whose dense index is c, and the counts: HealCountsNow sums
   every CPU's row, each field by one load. While heals run on other CPUs the sum is not one
   instant's; it is exact once no body runs (after HealQuiesce, or for the self-tests' own thread,
   or after another CPU's heals are known finished through an acquire load of a word it stored
   after them). HealCountsCpu: the row of the CPU whose dense index is c (zero if c >= kHealCpus). */
uint64_t HealLogCount(uint64_t c);
HealCounts HealCountsNow();
HealCounts HealCountsCpu(uint64_t c);

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
/* DOM_SELFTEST=7 t15: the leaf's inline copies, callable (no other caller). */
const DomRecord* HealTestRecordOfName(uint64_t w);
bool HealTestDeadAtStart(const DomRecord* r, uint64_t start);
#endif

/* The mark mode (KRAKEN_HEAL_MARK: GC_MARKER_TEST=2 with COLOURS=1 and DOMAINS=0, build.sh): the
   mark-mode push without DOMAINS. Every other image: Push's count line and Begin's refusal as were. */
#if defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK
#include "heal_mark_x64.h"
#else
#define KRAKEN_HEAL_MARK_PUSH(a, push, f) Bump(f)
#define KRAKEN_HEAL_MARK_ADMIT(d) false
#endif

#endif  // KRAKEN_EFI_HEAL_X64_H_
