/*
 * Kraken EFI stub, x86-64: memory domains, step K1 of the DOMAINS stage 1
 * steps (slab pages charged whole to their creator: option B below).
 * Built only with KRAKEN_DOMAINS=1 (build.sh DOMAINS=1);
 * without it no object of the stub changes.
 *
 * What K1 holds: the domain RECORD as a kernel type, its RECORD SPACE
 * (per-creator slab pages in 2 MiB frames, the region class the marker and
 * the handle routines test), the ROOT domain made at boot, and the HANDLE
 * and NAME word encodings. Not yet (later steps): carving and reserved(P)
 * (K2), the TCB words (K3), counters and the brake (K4), kill (K5),
 * marking, charging the slab pages and collecting records (K7, K8).
 *
 * THE WORD ENCODING (shared with the compiler: its runtime
 * support code in scc mirrors this text):
 * 1. Records are 32-byte aligned in record-space slab pages: a page is a
 *    64-byte header and kDomSlots = 21 slots of kDomRecordBytes = 192 bytes
 *    (64 + 21 x 192 = 4096), so every record address has bits 5:0 = 0. A
 *    32-aligned address is not necessarily a record base (page + 96 lies
 *    inside slot 0): a base is page + 64 + 192 k, k < 21.
 * 2. In a stored WORD bits 2:0 keep scc's niche-tag meaning and must
 *    not be assumed 0 (only a record ADDRESS has them 0). In stage 1 a
 *    `handle?` uses the null niche only: no other tag sits in bits 2:0 of
 *    a handle.
 * 3. Bit 3: a HANDLE has bit 3 = 1 (handle = record address | 8); a
 *    domain pointer's NAME word has bit 3 = 0 (name = record address). The
 *    test reads bit 3 alone, never `word & 0xF == 8`.
 * 4. The handle routines refuse a word unless bit 3 = 1 AND the address
 *    (word & ~0xF, colour bits 46:44 cleared) lies in record space AND is a
 *    record base (offset from its page >= 64 and (offset - 64) % 192 == 0)
 *    of a slot that is in use. DomRecordOfHandle does exactly this.
 * 5. The marker and the LVB (K7) take the record address as
 *    word & ~0x1F & ~colour, mapping an interior address to its containing
 *    record; on a heal they keep bits 3:0 and the colour.
 * 6. Equality of two handles, or of two name words, is word equality after
 *    masking the niche bits; a handle compared with a name word is a TYPE
 *    ERROR in scc (different types), never "false".
 * 7. A handle word points at record + 8, an interior address: every "is
 *    this an object base" check (GC_VERIFY's recorded bases, the marker)
 *    must mask first. The self-test checks that the masked lookup accepts
 *    a handle and that an interior offset is refused (DOM_SELFTEST=2 is
 *    the negative control: the base check skipped, the refusal fails).
 * 8. Stage-2 attenuated handles: a cap-object reference with bit 3 set,
 *    told apart by its region class; no new bit.
 *
 * Record space. The record space is a list of 2 MiB frames (FrameAlloc,
 * frame_alloc_x64.h), at most kDomMaxFrames, taken as they are needed and
 * never returned in K1; each frame's 512 pages are handed out one by one
 * as slab pages. A slab page belongs to ONE creator (the domain whose
 * newDomain made the records in it), named in its header; under option B
 * the page is charged whole to that creator (the charge itself is K4/K7;
 * the header already carries the parity and charged-epoch words K7 uses,
 * see the slab page header below). DomInRecordSpace is the region-class test (O(frames)).
 *
 * Concurrency (K1): slot and page claims are lock-free (a CAS on the
 * page's slot bitmap, a fetch-or on the frame's page bitmap; a frame is
 * published by a CAS on the frame count after its slot in the list is
 * written; a loser gives its frame back). DomRecordAlloc finds a creator's
 * pages by scanning the page headers (O(pages)); a per-creator page list
 * is a K2 item. DomRecordFree exists for the self-test only: from K7 on a
 * record is freed by collection, never by a call.
 *
 * AArch64: the twin waits for the a64/x64 line merge.
 */
#ifndef KRAKEN_EFI_DOMAIN_X64_H_
#define KRAKEN_EFI_DOMAIN_X64_H_

#include <stdint.h>  // clang's own header

#include "ord_x64.h"  // OrdLoad64

constexpr uint64_t kDomPageBytes = 4096;
constexpr uint64_t kDomPageHeaderBytes = 64;
constexpr uint64_t kDomRecordBytes = 192;
constexpr uint64_t kDomSlots = 21;
static_assert(kDomPageHeaderBytes + kDomSlots * kDomRecordBytes == kDomPageBytes,
              "64-byte header + 21 slots of 192 bytes fill the page");
static_assert(kDomPageHeaderBytes % 32 == 0 && kDomRecordBytes % 32 == 0,
              "every record address is 32-aligned (rule 1)");
constexpr uint64_t kDomHandleBit = 8;        // rule 3
constexpr uint64_t kDomNicheMask = 7;        // rule 2: bits 2:0
constexpr uint64_t kDomRecordAddrMask = ~uint64_t{0x1F};  // rule 5
constexpr uint32_t kDomMaxFrames = 16;
constexpr uint64_t kDomPagesPerFrame = (uint64_t{1} << 21) / kDomPageBytes;  // 512
constexpr uint64_t kDomPageMagic = 0x3147415042534D44ull;  // "DMSBPAG1"

/* Record states. kDomLink (K2) marks a GIVE-LINK slot: not a
   domain, never named by a handle; see DomGive. */
enum : uint8_t { kDomAlive = 1, kDomDying = 2, kDomDead = 3, kDomLink = 4 };
constexpr uint64_t kDomStrictBit = uint64_t{1} << 8;

/* The record: 24 words in three 64-byte lines, grouped by
   who writes them, so that the marker's and the mutators' words do not
   share a line with the read-mostly words. Line 0 is read-mostly: the
   header and the tree. Line 1 is the marker's. Line 2 is the mutators'
   (admission) and the cycle end's (publication). Words a later step
   writes are zero until then. hdr bits 9 and 63:32 are zero (the
   request-cycle flag and the cycle epoch have their own words, rc and
   cepoch); a debug check asserts it (DomHdrCheck). */
struct alignas(64) DomRecord {
  // Line 0 (read-mostly).
  uint64_t hdr;           // state (bits 7:0), strict (bit 8), devices (31:16); 9 zero; 63:32 zero or DEAD's epoch
  uint64_t epochs;        // death epoch (31:0), grow epoch (63:32)
  uint64_t parent;        // the parent's name word (0 for the root); untraced
  uint64_t group;         // acct: the nearest strict ancestor's name word (itself if strict)
  uint64_t budget;        // bytes
  uint64_t children;      // first child's name word (K2); untraced
  uint64_t sibling;       // next sibling's name word (K2); untraced
  uint64_t res_head;      // stack: the first of its free tier-2 entries + 1 (stack_x64.cc, ResSetWord); 0: none
  // Line 1 (the marker).
  uint64_t charge_cur;    // marker's charge this cycle (K7)
  uint64_t cepoch;        // the cycle that claimed the record for the touched list, + 1 (0: never)
  uint64_t touched_link;  // the next record on the worker's touched list (a name word; 0 ends it)
  uint64_t zombie;        // K8
  uint64_t pin;           // K8
  uint64_t waiters;       // the domain budget wait: this domain's threads waiting on its budget (dom_alloc_x64.cc)
  uint64_t group_ctr;     // K8 (a strict domain's group counter)
  uint64_t held;          // thread memory admitted (slots, stacks, tier-2), never reset
  // Line 2 (the mutators and publication).
  uint64_t alloc[2];      // admitted bytes by parity (K4)
  uint64_t reserved;      // reserved(P): live carves + zombies, ONE word (see K2)
  uint64_t rc;            // request-cycle: nonzero once a brake asked for a cycle (K4)
  uint64_t traced[2];     // a publication's traced bytes, by slot
  uint64_t pub_ep;        // slot k's tag (its epoch + 1, low 32 bits) in bits 32k+31:32k
  uint64_t alloc_ep;      // half p: alloc[p]'s claimed epoch + 1 (bits 30:0), decided (bit 31)
};
static_assert(sizeof(DomRecord) == kDomRecordBytes, "the record is one 192-byte slot");
static_assert(__builtin_offsetof(DomRecord, hdr) == 0 && __builtin_offsetof(DomRecord, epochs) == 8 &&
                  __builtin_offsetof(DomRecord, parent) == 16 && __builtin_offsetof(DomRecord, group) == 24 &&
                  __builtin_offsetof(DomRecord, budget) == 32 && __builtin_offsetof(DomRecord, children) == 40 &&
                  __builtin_offsetof(DomRecord, sibling) == 48 && __builtin_offsetof(DomRecord, res_head) == 56,
              "line 0: hdr, epochs, parent, group, budget, children, sibling, res_head");
static_assert(__builtin_offsetof(DomRecord, charge_cur) == 64 && __builtin_offsetof(DomRecord, cepoch) == 72 &&
                  __builtin_offsetof(DomRecord, touched_link) == 80 && __builtin_offsetof(DomRecord, zombie) == 88 &&
                  __builtin_offsetof(DomRecord, pin) == 96 && __builtin_offsetof(DomRecord, waiters) == 104 &&
                  __builtin_offsetof(DomRecord, group_ctr) == 112 && __builtin_offsetof(DomRecord, held) == 120,
              "line 1: charge_cur, cepoch, touched_link, zombie, pin, waiters, group_ctr, held");
static_assert(__builtin_offsetof(DomRecord, alloc) == 128 && __builtin_offsetof(DomRecord, reserved) == 144 &&
                  __builtin_offsetof(DomRecord, rc) == 152 && __builtin_offsetof(DomRecord, traced) == 160 &&
                  sizeof(DomRecord::traced) == 16 && __builtin_offsetof(DomRecord, pub_ep) == 176 &&
                  __builtin_offsetof(DomRecord, alloc_ep) == 184,
              "line 2: alloc[2], reserved, rc, traced[2], pub_ep, alloc_ep");
constexpr uint64_t kDomHdrZeroBits = (uint64_t{1} << 9) | (~uint64_t{0} << 32);

/* A slab page's header (64 bytes). */
struct DomSlabPage {
  uint64_t magic;          // kDomPageMagic once set up
  uint64_t creator;        // the creator's name word; 0 while the page is set up
  uint64_t slots;          // bit k: slot k in use (k < kDomSlots)
  uint64_t parity;         // allocation parity of the page's admission (K4/K7)
  uint64_t charged_epoch;  // cycle that last charged the page (K7)
  uint64_t charged_away;   // slots charged to a holder this cycle (K7)
  uint64_t reached;        // bit k: slot k's record reached this cycle (valid iff reached_ep == start + 1)
  uint64_t reached_ep;     // the cycle reached belongs to, + 1
};
static_assert(sizeof(DomSlabPage) == kDomPageHeaderBytes, "the header is 64 bytes");

/* Encodings (rules 3, 4). */
inline uint64_t DomHandleOf(const DomRecord* r) {
  return reinterpret_cast<uint64_t>(r) | kDomHandleBit;
}
inline uint64_t DomNameOf(const DomRecord* r) { return reinterpret_cast<uint64_t>(r); }

/* Whether a (colour cleared) lies in a record-space frame (the region
   class, O(frames)). Any CPU. */
bool DomInRecordSpace(uint64_t a);
/* Rule 4: the record a handle word names, or nullptr (refused): bit 3
   clear, outside record space, not a record base, or a free slot. */
DomRecord* DomRecordOfHandle(uint64_t w);
/* The same for a name word: bit 3 must be clear. */
DomRecord* DomRecordOfName(uint64_t w);
/* The slab slot number of a record: (record-space page index) x kDomSlots
   + slot, 32 bits (the frame-take path PANICs before the record space
   grows past that); and its inverse (0 if no such page yet). Any CPU. */
uint32_t DomSlotNumber(const DomRecord* r);
uint64_t DomSlotAddress(uint32_t num);
uint32_t DomFrameCountNow();  // the record frames taken (slot numbers below it x kDomSlotsPerFrame exist)
/* The domain budget wait's kill (dom_alloc_x64.cc, the gate): step 1's CAS on d's own hdr, ALIVE -> DYING, under the
   give mutex, first; the one caller whose CAS moved d from ALIVE runs announce(d) and then DomKill(d, d, self), which
   does not return when self is in d's subtree. false: another caller's kill claimed d (or d was not ALIVE). */
bool DomBudgetKill(DomRecord* d, SccTcb* self, void (*announce)(DomRecord*));

/* The side table: per record slot, the domain budget wait's three counts (dom_alloc_x64.cc), read and written
   on the wait's slow path and by the report only, never on a refill. One entry per slot, by slot number: a
   record frame's slots take kDomSidePartBytes, and one frame (FrameAlloc) holds the parts of
   kDomSideFramesPer record frames. AddFrame maps a side frame before it takes the first record frame that
   needs it (failing as a full record space does when it cannot); a new slab page's entries are zeroed with
   the page (NewPage: 21 x 32 bytes beside its 4 KiB), and a record's free zeroes its entry before the slot is
   given back. So an entry reads 0 when its record first exists. Reaching an entry: DomSlotNumber (a scan over
   the frame bases) and one load of the side base. */
struct DomSide {
  uint64_t waits;        // first refusals in this domain that waited
  uint64_t held_cycles;  // generations whose cycle the driver ran for the wait count, counted by the claiming waiter
  uint64_t gate_kills;   // gate kills of this domain
  uint64_t zero;         // zero
};
constexpr uint64_t kDomSlotsPerFrame = kDomPagesPerFrame * kDomSlots;             // 10,752
constexpr uint64_t kDomSidePartBytes = kDomSlotsPerFrame * sizeof(DomSide);      // 344,064
constexpr uint32_t kDomSideFramesPer = (uint64_t{1} << 21) / kDomSidePartBytes;  // 6
constexpr uint32_t kDomSideFrames = (kDomMaxFrames + kDomSideFramesPer - 1) / kDomSideFramesPer;
static_assert(sizeof(DomSide) == 32 && kDomSideFramesPer >= 1 &&
                  kDomSideFramesPer * kDomSidePartBytes <= (uint64_t{1} << 21),
              "side entries of 32 bytes; a side frame holds kDomSideFramesPer record frames' parts");
/* r's side entry (r a record in record space). Any CPU. */
DomSide* DomSideOf(const DomRecord* r);

/* A new zeroed record (state ALIVE, parent and group 0) in one of the
   creator's slab pages (a new page when none has a free slot), or nullptr
   when the record space is full. creator != nullptr. Any CPU. */
DomRecord* DomRecordAlloc(const DomRecord* creator);
/* The root domain (DomainInit). */
DomRecord* DomRoot();

/* ---- K2: carving in bytes; newDomain, grow, give ----
 * reserved(P) is ONE word: the sum of the carves of P's live children
 * (+ zombies, from K5). Room(P) = budget(P) - reserved(P) - brake sum(P);
 * the brake sum is K4's and is 0 here. newDomain and grow CAS reserved(P)
 * with the room test inline (one CAS). The children list is a lock-free push
 * (push only), INTRUSIVE (one sibling word per record), so a record sits on one
 * list only, its first parent's (= its slab page's creator). `give` cannot
 * move it; instead it pushes a GIVE-LINK slot (state
 * kDomLink, parent = B, children = M's name) onto B's list, taken from B's
 * slab pages, and stores parent(M) := B. A walker of P visits an entry e
 * when e is a domain with parent(e) == P, or a link whose target t has
 * parent(t) == P and is not physically on P's list (t's page creator is
 * not P), so each child is visited exactly once, also after a give back to
 * the creator (DomForEachChild; the kill stamp is an idempotent CAS
 * anyway). A record's sibling word is written once, at its push, and is
 * meaningful only to its ORIGINAL parent's walk; walkers skip and continue
 * through entries they do not visit. A give to M's creator adds no link;
 * otherwise give reuses B's link to M or a STALE link of B's (one whose
 * target is no longer B's child), so links on B ≤ B's given-in children
 * at their peak, and link slots are B's records (admitted like newDomain's,
 * in the creation-bomb bound). K7 obligations: a record is freed only
 * after it is unlinked from its original parent's list (the collector is
 * the only remover: a dead P's chain still runs through records given
 * away), and a link is freed or retargeted before its target's slot is
 * reused. The give mutex is taken by give AND by
 * grow (otherwise a grow that reserved from the old parent
 * races give's move of the carve and B is under-reserved). Authority
 * is passed as `auth`: the caller's domain or the domain a held handle
 * names; it must be the parent or an ancestor of it. Single records are
 * published by a release store of hdr after their fields. */
enum DomResult : uint32_t {
  kDomOk = 0,
  kDomNoRoom = 1,   // the room test failed: `else`
  kDomRDying = 2,   // a domain involved (or an ancestor) is not ALIVE: `else`
  kDomRefused = 3,  // no authority, a cycle, the root, a cross-group lax give: `else`
  kDomNoSpace = 4,  // the record space is full: `else`
};
/* newDomain p strict? budget: a child of p, its record ALWAYS in p's own
   slab pages (whoever calls; the walk's dedupe relies on creator(M) = M's
   original parent). */
DomResult DomNew(DomRecord* p, bool strict, uint64_t budget, DomRecord** out);
/* grow d n, with auth = d's parent or an ancestor of it. */
DomResult DomGrow(DomRecord* auth, DomRecord* d, uint64_t n);
/* give m to b, with auth = m's parent P or an ancestor of P (can kill P),
   b named by a handle the caller holds (B's consent). */
DomResult DomGive(DomRecord* auth, DomRecord* m, DomRecord* b);
/* (give vs kill of B: after parent(M) := B give fences and
   re-reads B's chain; if a kill stamped it, give stamps M's subtree DYING
   itself and still returns kDomOk: M has moved and dies as B's child.) */
/* Calls fn(ctx, child) for each child of p (see above); untraced walk. */
void DomForEachChild(DomRecord* p, void (*fn)(void*, DomRecord*), void* ctx);

/* ---- K3: TCB v2 words ----
 * HOME (SccTcb::home, TCB 448) is the thread's domain: the root for the
 * main and kernel-made threads, the spawner's HOME for a unit spawn (no
 * handles before K10). ACTING (SccTcb::acting, TCB 152, the last word of
 * scc's prefix) is 0 = "acting as HOME" until K10's build sets it; a TCB's
 * slot pages come zeroed and are never reused, so a new thread starts
 * with ACTING 0 (checked at every spawn, after the unit wrote its TCB
 * object). The current domain and the charge domain are
 * DomActingOf(t). K4/K5 read HOME (K1 dispatch, RunnableOrReap, the lazy reap). */
struct SccTcb;
DomRecord* DomHomeOf(const SccTcb* t);
DomRecord* DomActingOf(const SccTcb* t);

/* ---- K5: kill ----
 * DomKill(auth, d, self): the kill sequence, called directly (`kill h` is
 * K10's), on any CPU, never with interrupts masked; auth is d or an
 * ancestor of it (the domain a held handle names, or the caller's); the
 * root is refused (kDomRefused). self is the calling thread (nullptr on a
 * CPU with no thread: the self-test's AP).
 * 1. DYING on d and on every descendant record: the stackless walk
 *    (WalkSubtree) under the give mutex, the ONE kill mutex (k1): it writes
 *    nothing but the st CAS, and nested kills serialise. Every later st
 *    test is one load (dispatch, the spawn guard, newDomain, grow, give).
 * 2. Devices: K6.
 * 3. DomStopVictims (thread_x64.cc): running[] scanned until no CPU runs a
 *    thread whose HOME is not ALIVE (each dispatch publishes running[cpu],
 *    fences, re-checks).
 * 4. DEAD on the subtree (CAS DYING -> DEAD, release), a full fence, then
 *    the cycle-start count, stamped (+1, once) as each death epoch.
 * 5. LAZY (thread_x64.cc): each victim thread is reaped by whoever
 *    touches it first (RunnableOrReap); its stack is freed later
 *    (deferred).
 * Then, if self's HOME is not ALIVE (self-kill, or a killer inside the
 * subtree), self parks as a victim and DomKill does not return.
 * Kills are idempotent: a second kill of a dying or dead d runs the steps
 * again over the same subtree and returns kDomOk.
 * AArch64 obligation (a64 twin): the running[] publish and re-check need
 * DMB ISH between the store and the load (or STLR + LDAR, as in the
 * litmus pair), and the DEAD store is STLR read with LDAR at dispatch. */
DomResult DomKill(DomRecord* auth, DomRecord* d, SccTcb* self);
/* Whether t is a victim: its HOME's state is not ALIVE (one load of the
   HOME word, one of the record's hdr): dom_x64.asm's DomDoomedAsm, called
   directly by every site (Microsoft x64). */
extern "C" bool DomDoomedAsm(const SccTcb* t);
inline bool DomDoomed(const SccTcb* t) { return DomDoomedAsm(t); }
/* A thread inside DomKill (SccTcb::kernel_spare2[1] bit 0, kDomInKill): a
   self-kill or a killer inside the subtree is doomed after step 1, but it
   runs the kill to its end like a kernel routine and parks itself
   there; until then RunnableOrReap, the dispatch re-check and step 3 pass
   it (DomDoomedRunnable). */
constexpr uint64_t kDomInKill = 1;
/* The other bits of that word (kDomFlagsWord, the ONE kernel flags word of
   a thread; every writer uses fetch_or / fetch_and): bit 1 marks the box
   finalizer's recovery thread (no writer yet); bits 63:2 are reserved and
   zero. */
constexpr uint64_t kDomRecovery = 2;
constexpr uint64_t kDomFlagsReserved = ~uint64_t{3};
// DomDoomed && !kDomInKill (HOME, hdr, then the flags word): dom_x64.asm.
extern "C" bool DomDoomedRunnableAsm(const SccTcb* t);
inline bool DomDoomedRunnable(const SccTcb* t) { return DomDoomedRunnableAsm(t); }
/* DOMAINS dispatch (thread_x64.cc DomDispatch), dom_x64.asm, Microsoft x64:
   run->t := t by XCHG (the publish, locked); then DomDoomedRunnableAsm's
   three loads on t; then run->dispatches + 1 stored by one MOV; then one
   load each of *defer_new and *defer_old. Returns kDomDispatchVictim if t
   is doomed and runnable, | kDomDispatchDeferred if either list was set.
   run is thread_x64.cc's DomRun (t at 0, dispatches at 8). */
constexpr uint64_t kDomDispatchVictim = 1, kDomDispatchDeferred = 2;
extern "C" uint64_t DomDispatchAsm(void* run, const SccTcb* t, const void* defer_new, const void* defer_old);
/* The cycle-start and cycle-end counts (the image's one cycle driver bumps them through
   DomCycleBegin/End: the marker (GC_MARKER=1), else a self-test): step 4's epoch and the
   deferred stack free's "end of any cycle in progress at discovery" (DomCycleEndedSince(starts at
   discovery)). One driver at a time: DomCycleBegin/BeginRead PANIC while a cycle is in progress
   (ends != starts), DomCycleEnd when none is (DOM_CYCLE_NEG=overlap, a test build, drops the
   begin's check; gcmark_x64.h). */
uint64_t DomCycleStarts();
/* name's record is d or below it (false when name is no record): LineKillSweep's test. */
bool DomInSubtree(const DomRecord* d, uint64_t name);
void DomCycleBegin(); uint64_t DomCycleBeginRead();  // DomCycleBegin, then the count after it: one LOCK XADD
void DomCycleEnd();
bool DomCycleEndedSince(uint64_t starts);
/* The unit's-end line "domains: K5 kills ..." (none when nothing was killed). */
void DomKillReport();
/* thread_x64.cc (K5's thread side; thread_x64.h, "DOMAINS K5"). */
/* Step 3: returns once no CPU but self's runs a thread whose HOME is not
   ALIVE (running[]). A remote CPU running a victim is kicked (KillKicks,
   thread_x64.h); if one still runs it after 1 s, PANIC. */
void DomStopVictims(const SccTcb* self);
/* self, the running thread, a victim: reaped (KILLED), its stack deferred,
   and the CPU runs another thread; never returns (ord_x64.asm: IF := 0,
   then DomParkKilledIrqOff in thread_x64.cc). */
/* The spawn guard at alloc_tcb and thread_init, before
   anything changes: it tests the domain of the NEW thread's HOME. Today
   that is the spawner's HOME (K3; = ACTING before K10), so a dying one
   means the caller is a victim: it parks as killed (DomParkKilled). K10's
   spawn h_D passes the target domain and takes `else` for a foreign one;
   KernelSpawn needs none (HOME root, never killed). K4 folds this test
   into the brake check. */
void DomSpawnGuard(SccTcb* self);
void DomThreadKillReport();
#if defined(KRAKEN_DOM_SELFTEST) && KRAKEN_DOM_SELFTEST
extern void (*gDomKillPreStep3Hook)(DomRecord* d);
#endif
#if KRAKEN_DOM_SELFTEST >= 3
/* The K5 (and K4) self-tests' helpers: step 1 alone (under the give mutex); the
   records of d's subtree in state st (a walk under the give mutex); the
   thread side's counts: reaped, deferred, freed, ack rounds, victim
   dispatches, parked killed. */
void DomTestStep1(DomRecord* d);
uint64_t DomTestCountState(DomRecord* d, uint8_t st);
/* The heal self-test's worst case for the record test: frames added to the record space until
   its list is full (kDomMaxFrames) or no frame is free; the count. */
uint32_t DomTestFillFrames();
/* The side table's row: the record space filled as above, then `domains: side: frames F parts P pages N zero Z`: P side
   frames mapped, N slab pages handed out, Z of them with every side entry 0 (DOM_SIDE_TEST poisons each new side frame,
   so only NewPage's zeroing makes an entry 0). */
void DomTestSideLine();
#if defined(KRAKEN_HEAL_TIMING) && KRAKEN_HEAL_TIMING
/* The heal timing row's worst record (HEAL_TIMING=1): the frames filled as above, then the
   slot-0 record of a fresh page in the record space's last frame (creator's making), or nullptr
   if the list is not full or the page is not in that frame. */
DomRecord* DomTestRecordInLastFrame(uint64_t creator);
#endif
void DomK5ThreadCounts(uint64_t out[6]);
#endif

/* DOMAINS (dom_alloc_x64.cc): the allocation counters. alloc[e] of
   parity e (bit 0 of the allocation epoch); the brake sum (the last EXACT publication's traced
   bytes + alloc[0] + alloc[1] + held: what the room test counts against the budget); a
   charge or refund of bytes to a slot or stack record (a name word), in held; the
   allowance refund at an epoch's end. */
inline uint64_t* DomAllocWord(DomRecord* r, uint64_t e) { return &r->alloc[e & 1]; }
uint64_t DomBrakeSum(const DomRecord* r);
uint32_t DomRecordCharge(uint64_t rec, uint64_t bytes);
void DomRecordRefund(uint64_t rec, uint64_t bytes);
void DomAllocH1Refund();
/* The publication (marker_dom_x64.cc, MarkDomPublish; the flipper only): r's traced bytes of the
   generation into the slot that the readers of the last EXACT publication do not read, tagged with
   the epoch; after every touched record, DomPublishEnd: gDomExact := the epoch + 1 if the charges
   are EXACT, then the epoch ends. The caller then drops every CPU's allowance in a round. */
void DomPublishTraced(DomRecord* r, uint64_t bytes);
void DomPublishEnd(bool exact);
/* The publication's counts: the epoch, gDomExact, claims that reset, claims that kept, refunds dropped, undone. */
void DomPubCounts(uint64_t out[6]);

/* Takes the first frame, makes the root (its own creator: slot 0 of the
   first page), prints the boot line "domains: ..." and, in DOM_SELFTEST
   images, runs the self-test. Once, on the BSP, after PageAllocInit. */
void DomainInit();

#if defined(KRAKEN_DOM_SELFTEST) && KRAKEN_DOM_SELFTEST
/* The K1 self-test (build.sh DOM_SELFTEST=1, or 2: the negative control,
   whose base check is skipped; qemu_smoke.py --dom-test [2]); each check
   prints 'domains: <check>: ok' or ': FAILED', then 'domains: self-test
   ok' or 'domains: self-test FAILED (n)'. */
void DomSelfTest();
/* Self-test only: gives a slot back; false if it is not in use. */
bool DomRecordFree(DomRecord* r);
#endif

/* K7: dead_at_start, the ONE predicate of the marker, the frame scan and
   the barrier, against K5's death-epoch encoding (EpochOne: epochs bits 31:0 hold the cycle-start
   count read after DEAD, plus 1; 0 = not stamped). `start` is DomCycleStarts() read once AFTER
   this cycle's DomCycleBegin, before the root scan: a death during cycle s stores s + 1, so the
   cycle itself treats D as alive and the next (start = s + 1) as dead_at_start. 32-bit epochs:
   the compare is on the low 32 bits [I: wrap after 2^32 cycles]. */
inline bool DomDeadAtStart(const DomRecord* r, uint64_t start) {
  uint64_t s = OrdLoad64(&r->epochs) & 0xFFFFFFFFu;  // EpochOne's DomCas64 is the writer
  return s != 0 && s - 1 < (start & 0xFFFFFFFFu);
}

/* The root's name for a line handler's heal (heal_x64.h, gHealRootName), published once by DomainInit;
   a macro on the line that sets gDomRoot, so no line of domain_x64.cc moves. */
extern "C" uint64_t gHealRootName;
#define KRAKEN_DOM_HEAL_ROOT(r) OrdStore64(&gHealRootName, DomNameOf(r));

/* K7a (DOM_SELFTEST=6): the marker core's self-test (dom_gc_selftest_x64.cc), run by DomainInit
   after the K1 self-test; a macro on DomSelfTest's line, so no line of domain_x64.cc moves. */
#if KRAKEN_DOM_SELFTEST == 6
void DomGcSelfTest();
#define KRAKEN_DOM_K7A_HOOK() DomGcSelfTest()
#else
#define KRAKEN_DOM_K7A_HOOK() ((void)0)
#endif

/* ---- DOMAINS K6b: devices in kill (devmem_x64.cc) ----
 * Step 2 (KRAKEN_K6_KILL_TEARDOWN): every OWNED device whose owner is in d's
 * subtree is torn down (DevMemTeardown: bus mastering off and read back, MSI-X
 * masked, IRTEs cleared, its line unbound, IOTLB waited for, TORN) and marked
 * as torn by d's kill. A TORN device is skipped: the kill that tore it returns
 * it. After step 4, before kDomInKill is cleared and before a self-kill parks
 * (KRAKEN_K6_KILL_RETURN): each device d's kill tore is returned
 * (DevMemReturn's order: unmap all + sync, bump, reclaim, publish LAST) to the
 * nearest ALIVE ancestor of d, chosen and published under the give mutex,
 * which step 1's stamp holds. Both run under one kill-device lock. */
#if defined(KRAKEN_DOMAINS_K6) && KRAKEN_DOMAINS_K6
void DomK6Lock();    // the give mutex (step 1's), for the choice + publish
void DomK6Unlock();
bool DomK6InSubtree(const DomRecord* d, uint64_t name);  // name's record is d or below it
bool DomK6Alive(uint64_t name);
/* K6b c2a-2 (R-c): name is in anc's subtree and is not anc. */
bool DomK6StrictDescendant(uint64_t anc, uint64_t name);
uint64_t DomK6NearestAlive(const DomRecord* d);  // under DomK6Lock; the root at worst
void DevMemKillTeardown(DomRecord* d);
void DevMemKillReturn(DomRecord* d);
#define KRAKEN_K6_KILL_TEARDOWN(d) DevMemKillTeardown(d);
#define KRAKEN_K6_KILL_RETURN(d) DevMemKillReturn(d);
#else
#define KRAKEN_K6_KILL_TEARDOWN(d)
#define KRAKEN_K6_KILL_RETURN(d)
#endif
#if defined(KRAKEN_DOMAINS_OPASS) && KRAKEN_DOMAINS_OPASS
/* The record a name word names, as one number below 2^32: (frame x pages per
   frame + page) x slots per page + slot; ~0 for a word that is not a record
   slot's address. The pass routines keep a holder as this number in the
   high half of a buffer's state word. */
uint64_t DomRecordIndex(uint64_t name);
/* The name word of the record with that index (DomRecordIndex's inverse),
   or 0 if its frame is not taken. */
uint64_t DomRecordName(uint64_t index);
bool DevMemPassNames(uint64_t index);  // devmem_x64.h
/* DomRecordFree: a holder's slot stays taken while a pass state or a
   declaration names it. */
#define KRAKEN_DOM_FREE_NAMED(a) \
  if (DevMemPassNames(DomRecordIndex(a))) return false;
#else
#define KRAKEN_DOM_FREE_NAMED(a)
#endif

#if defined(KRAKEN_DOM_RECLAIM) && KRAKEN_DOM_RECLAIM
#if !(defined(KRAKEN_DOMAINS_OPASS) && KRAKEN_DOMAINS_OPASS)
#error "DOM_RECLAIM needs KRAKEN_DOMAINS_OPASS (build.sh DOMAINS_OPASS=1)"
#endif
/* ---- K7-free-a: collection's record free, as a mechanism (build.sh DOM_RECLAIM=1) ----
 * DomRecordReclaim(r) gives r's slab slot back for reuse. Nothing but the
 * self-test calls it: its caller is the collector, at the end of the cycle
 * that finds r unreachable, and that caller waits for traced handles, the
 * production marker and the cycle-end reach bitmap. Each precondition the
 * collector will establish is checked here, and a failed one is a PANIC:
 * - r is a record in use, not the root, DEAD, and dead at the start of the
 *   current cycle (DomDeadAtStart against DomCycleStarts(): a cycle began
 *   after its kill's step 4, so that kill's teardown and pass sweep are done).
 * - r is unlinked (the collector is the lists' only remover): its children
 *   list is empty, it is not on its creator's list, and no give-link targets
 *   it (a scan of every taken slot, which the reach bitmap will replace).
 * - No pass state or declaration names r (DevMemPassNames). The self-test
 *   free refuses in that case instead (KRAKEN_DOM_FREE_NAMED).
 * - No device names r as its owner, grantor or tearer. For such a record the
 *   r7 queue's kill and device return are to run first
 *   (KRAKEN_DOM_RECLAIM_R7); until that queue exists, it is a PANIC.
 * The free zeroes every word of r and gives its slot back; the slot's next
 * hand-out is a new record. Nothing in the record or the handle tells the
 * two uses apart, so a handle of r would be accepted for the new record:
 * that no such handle exists is the collector's part (every handle is a
 * root, so r is unreachable only when none is left), and kernel words that
 * name r weakly are cleared or proven not to name it first (the checks
 * above). Runs under the give mutex, on any CPU. The carve r held stays in
 * its parent's reserved word, as a zombie, for K8 to return. */
void DomRecordReclaim(DomRecord* r);
uint64_t DomReclaimCount();  // slots given back
/* Whether a device names the domain (owner, grantor or tearer); devmem_x64.cc. */
bool DevMemNamesDomain(uint64_t name);
#if defined(KRAKEN_DEVMEM_SELFTEST) && KRAKEN_DEVMEM_SELFTEST
/* The self-test's stand-in for the collector's unlink: r taken off its
   creator's children list; false if r is not on it. Under the give mutex.
   r's own sibling word is left (the reclaim's zeroing clears it): every
   walker that could still meet r runs under the give mutex too. */
bool DomTestUnlink(DomRecord* r);
/* The reclaim test (devmem_selftest_x64.cc), on a killed holder g and its
   killed parent p. */
void DomReclaimSelfTest(DomRecord* p, DomRecord* g);
#define KRAKEN_DOM_RECLAIM_TEST(p, g) DomReclaimSelfTest(p, g);
#endif
#endif
#ifndef KRAKEN_DOM_RECLAIM_TEST
#define KRAKEN_DOM_RECLAIM_TEST(p, g)
#endif
/* DOMAINS=1: a record's reclaim (DomRecordReclaim) first frees the free tier-2 reservations whose
   word names it, pages and charge (stack_x64.h, StackFreeRec), so no stack word names it after. */
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
#define KRAKEN_DOM_RECLAIM_STACK_FREE(name) StackFreeRec(name);
#else
#define KRAKEN_DOM_RECLAIM_STACK_FREE(name)
#endif
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS  // the kill's walk (domain_x64.cc), K5_HANDOFF, K7B
/* DOMAINS (thread_x64.cc; the kill's walk, K5_HANDOFF, K7B): hand victim t (its HOME not ALIVE,
   else PANIC) to its home CPU, which alone reaps it: t is woken whatever its state (a blocked
   t is then reaped by its home's wake drain, a queued t by its pick). Any CPU, interrupts on. */
void DomHandOffVictim(SccTcb* t);
/* The hand-offs made, and the reaps at the wake site (all CPUs). */
void DomK5HandOffCounts(uint64_t out[2]);
#endif

#if defined(KRAKEN_DOM_RECLAIM) && KRAKEN_DOM_RECLAIM
/* Whether a stack charge word (a tier-1 pool range's, a CPU's charge record, a TCB's tier-2 word)
   still names r (dom_alloc_x64.cc); DomRecordReclaim PANICs if one does. At the file's end. */
bool DomChargeNames(const DomRecord* r);
#endif

/* DOMAINS (domain_x64.cc, at its end): the kill's hand-off walk. After step 4 (DEAD), GiveUnlock and
   the in-kill flag's clear, interrupts on, holding nothing: every slot below the slot window's mark
   (read once, SlotWindowMark, ord_x64.asm) whose thread is live (Init..Blocked), not self, and a victim
   (DomDoomed: its HOME is not ALIVE) is handed to its home CPU (DomHandOffVictim), which reaps it, so a
   parked victim with no wake to come cannot keep the unit from ending (gLive). A slot above the mark was
   handed out after DEAD: the spawn guard refused it or its first pick reaps it. State 0 (a slot a CPU's
   cache holds, (A)) is skipped. Cost: one state read per slot below the mark per kill (the mark never
   falls; slots are not reused until T7b, which must add the reuse re-check). GLIVE_NEG=no_kill_handoff
   (3, build.sh; test-only): the walk hands nothing off, so GLIVE_ROW=a must hang. DomKillWalkReport:
   the unit's-end line "domains: K5 kill walks …" (after the K5 lines, only when something was killed). */
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
void DomKillHandOffWalk(const SccTcb* self);
void DomKillWalkReport();
void DomKillWalkCounts(uint64_t out[3]);  // walks, slots read, handed off (all CPUs)
#endif

/* A unit-visible domain handle is a coloured trace word (one word, bit 3 set): DomHandleOf(r) with the
   minting thread's good colour (GoodColourOf of its bad mask, runtime_x64.cc). The marker, the walk, the
   heal and the oracle treat it as they treat a heap reference, recoloured each generation, except that it is
   a name edge for r and never followed. DomKNew and DomKNewHere (dom_k10_x64.cc) are its only minters;
   every kernel-internal DomHandleOf stays bare, since it only prints or decodes (DomRecordOfHandle strips the
   colour). HANDLE_NEG=mint_colour0 (1, a test build, build.sh): the mint is bare, which GC_VERIFY's colour1
   must count bad. */
uint64_t GoodColourOf(uint64_t bad_mask);
inline uint64_t DomHandleMint(const DomRecord* r, uint64_t bad_mask) {
#if defined(KRAKEN_HANDLE_NEG) && KRAKEN_HANDLE_NEG == 1
  (void)bad_mask;
  return DomHandleOf(r);
#else
  return DomHandleOf(r) | GoodColourOf(bad_mask);
#endif
}
/* Whether w is a handle word of an allocated record (the program's half, bit 3 set, DomRecordOfHandle not
   nullptr), colour or none: the record arm of the marker, the closure check, domgc and the oracle. A heap
   base with bit 3 set is not one (it is outside record space). Any CPU. */
inline bool DomIsHandleWord(uint64_t w) {
  return (w >> 47) == 0 && (w & kDomHandleBit) != 0 && DomRecordOfHandle(w) != nullptr;
}

#if defined(KRAKEN_ALLOC_FAST_DOM_WIDE)
void DomAllocFastWindowInit();  // dom_alloc_x64.cc: the widened window's line (a test build)
#define KRAKEN_ALLOC_FAST_WINDOW_INIT() DomAllocFastWindowInit();
#else
#define KRAKEN_ALLOC_FAST_WINDOW_INIT()
#endif
/* DOMAINS (domain_x64.cc, at its end): carve return. At each generation's term, on the flipper, after
   the publication and before DomCycleEnd (MarkHealTerm), with tag = MarkDomExactTag(gen): when tag is 0
   (the generation was INEXACT, or another was published) nothing happens. Otherwise, under the give
   mutex, every taken slot of every record-space page is read, and a record r gives the part of its
   carve still held back to its parent iff all hold, with start = tag - 1:
   - r is DEAD and dead at start (DomDeadAtStart), and has a parent (the root is never returned);
   - the generation did not reach r (its page's reached bit is clear, or reached_ep != tag): no TCB's
     stack-charge word, pool range or CPU charge record names it (phase 2 roots each);
   - the generation charged r nothing (cepoch != tag);
   - held(r) == 0: every byte of thread memory charged to r is back;
   - each half p of alloc[] is 0, or decided with its epoch E_p + 2 <= G, G the allocation epoch now
     (after this generation's DomPublishEnd), compared mod 2^31: the generation publishing in epoch
     G - 1 covers every object of epochs <= G - 2, and r's own pairs are not followed (dead at start);
   - no device names r (DevMemNamesDomain), and pin(r) == 0.
   The amount is budget(r) - reserved(r) - zombie(r): reserved(parent) -= it, zombie(r) += it. zombie
   is the bytes of r's carve already returned, so a residue (a dead child's return lowering
   reserved(r)) goes back in a later generation, bottom up. The slab pages r created stay in
   reserved(r). Invariants kept: zombie(r) + reserved(r) <= budget(r), and reserved(D) = the sum over
   D's children c of (budget(c) - zombie(c)) + 4 KiB x pages(D). A domain that ran a thread holds its
   TCB slot's charge (held > 0) until slot reuse refunds it. DomCarveReport: the line
   "domains: carves returned <count>, bytes <hex>". */
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
void DomReturnCarves(uint64_t tag);
void DomCarveReport();
bool DevMemNamesDomain(uint64_t name);
#endif
/* DOM_FREE=1 (build.sh; the DOMAINS marker image with SMP rounds): the record free, in the carve return's
   walk, under the give mutex. The walk's tag is then MarkDomReachTag(gen): the generation's start + 1 when
   its heal set lost no name to a full log (HealMarkNameOverflowOf), else 0; the generation need not be
   EXACT, so the publication table's size caps nothing (the carve return's other tests make an INEXACT
   generation's return safe: they read reach and the allocation epochs, not the published charges). A
   record r is freed iff, after its carve's return in this walk:
   - it passes every carve return test (DEAD and dead at start, a parent, not reached and not charged in
     the generation, held 0, pin 0, both alloc[] halves closed, no device names it), and its carve is all
     back: reserved(r) == 0 and zombie(r) == budget(r);
   - its children list is empty (a dead subtree goes bottom up, a level per walk), no give-link targets
     it (a link keeps its target in an untraced word) and no pass state or declaration names it
     (DOMAINS_OPASS; pass holders are not marker roots). Every stack charge word (a TCB's, a pool range's,
     a CPU's, a free tier-2 reservation's, a large object's) is a phase 2 root, so an unreached record has
     none: reach covers them, and DomChargeNames (the test form's) is not read;
   - the allocation epoch is its death's + 2 or later (DomFreeEpochOk on the stamp the DEAD store wrote in
     hdr bits 63:32): an admission to r can still land in its death epoch + 1, before that epoch's
     allowance round reaches its CPU; from + 2 none exists or starts.
   A failed test is a skip, counted by cause; the next walk tests again. The free: r off its creator's
   children list, every word zeroed, its slot bit cleared; the slot's next hand-out is a new record.
   DomFreeReport: "domains: records freed N, skips carve C, children K, link L, pass P, epoch E, list
   steps S" (hex; a record the carve return skips is not counted here). */
#if defined(KRAKEN_DOM_FREE) && KRAKEN_DOM_FREE
void DomFreeReport();
#endif
/* The DEAD stores' stamp: the allocation epoch at the store, its low 32 bits in hdr bits 63:32 (only in a
   DEAD record, whose state byte says the word holds it). DomFreeEpochOk(e, hdr): e is at least the stamp
   + 2, by a 32-bit difference, so a wrap never frees early (a true difference below 2 reads below 2) and
   holds a record at most 2 epochs late once per 2^32. */
uint64_t DomEpochNow();  // dom_alloc_x64.cc: the allocation epoch (gDomEpoch)
inline uint64_t DomDeadHdr(uint64_t h) {
  return (h & 0xFFFFFF00u) | kDomDead | uint64_t{static_cast<uint32_t>(DomEpochNow())} << 32;
}
inline bool DomFreeEpochOk(uint64_t e, uint64_t hdr) {
  return static_cast<uint32_t>(static_cast<uint32_t>(e) - static_cast<uint32_t>(hdr >> 32)) >= 2;
}

#endif  // KRAKEN_EFI_DOMAIN_X64_H_
