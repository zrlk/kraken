/*
 * Kraken EFI stub, x86-64: memory domains: records, record space and root
 * (stage 1, per-creator slab pages).
 * Built only with KRAKEN_DOMAINS=1 (build.sh DOMAINS=1);
 * without it no object of the stub changes.
 *
 * What this holds: the domain RECORD as a kernel type, its RECORD SPACE
 * (per-creator slab pages in 2 MiB frames, the region class the marker and
 * the handle routines test), the ROOT domain made at boot, and the HANDLE
 * and NAME word encodings. Not yet (later steps): carving and reserved(P)
 * then the TCB words, counters and the brake, kill,
 * marking, charging the slab pages and collecting records.
 *
 * THE WORD ENCODING (shared with the compiler: scc
 * mirrors this text):
 * 1. Records are 32-byte aligned in record-space slab pages: a page is a
 *    64-byte header and kDomSlots = 42 slots of kDomRecordBytes = 96 bytes
 *    (64 + 42 x 96 = 4096), so every record address has bits 4:0 = 0. A
 *    32-aligned address is not necessarily a record base (page + 96 lies
 *    inside slot 0): a base is page + 64 + 96 k, k < 42.
 * 2. In a stored WORD bits 2:0 keep WeakCore's niche-tag meaning and must
 *    not be assumed 0 (only a record ADDRESS has them 0). In stage 1 a
 *    `handle?` uses the null niche only: no other tag sits in bits 2:0 of
 *    a handle.
 * 3. Bit 3: a HANDLE has bit 3 = 1 (handle = record address | 8); a
 *    domain pointer's NAME word has bit 3 = 0 (name = record address). The
 *    test reads bit 3 alone, never `word & 0xF == 8`.
 * 4. The handle routines refuse a word unless bit 3 = 1 AND the address
 *    (word & ~0xF, colour bits 46:44 cleared) lies in record space AND is a
 *    record base (offset from its page >= 64 and (offset - 64) % 96 == 0)
 *    of a slot that is in use. DomRecordOfHandle does exactly this.
 * 5. The marker and the LVB take the record address as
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
 * never returned yet; each frame's 512 pages are handed out one by one
 * as slab pages. A slab page belongs to ONE creator (the domain whose
 * newDomain made the records in it), named in its header; under option B
 * the page is charged whole to that creator (the counters and the marker do the charge;
 * the header already carries the parity and charged-epoch words the marker uses,
 * see DomSlabPage). DomInRecordSpace is the region-class test (O(frames)).
 *
 * Concurrency: slot and page claims are lock-free (a CAS on the
 * page's slot bitmap, a fetch-or on the frame's page bitmap; a frame is
 * published by a CAS on the frame count after its slot in the list is
 * written; a loser gives its frame back). DomRecordAlloc finds a creator's
 * pages by scanning the page headers (O(pages)); a per-creator page list
 * is later work. DomRecordFree exists for the self-test only: later a
 * record is freed by collection, never by a call.
 *
 * AArch64: the twin waits for the a64/x64 line merge.
 */
#ifndef KRAKEN_EFI_DOMAIN_X64_H_
#define KRAKEN_EFI_DOMAIN_X64_H_

#include <stdint.h>  // clang's own header

constexpr uint64_t kDomPageBytes = 4096;
constexpr uint64_t kDomPageHeaderBytes = 64;
constexpr uint64_t kDomRecordBytes = 96;
constexpr uint64_t kDomSlots = 42;
static_assert(kDomPageHeaderBytes + kDomSlots * kDomRecordBytes == kDomPageBytes,
              "64-byte header + 42 slots of 96 bytes fill the page");
static_assert(kDomPageHeaderBytes % 32 == 0 && kDomRecordBytes % 32 == 0,
              "every record address is 32-aligned (rule 1)");
constexpr uint64_t kDomHandleBit = 8;        // rule 3
constexpr uint64_t kDomNicheMask = 7;        // rule 2: bits 2:0
constexpr uint64_t kDomRecordAddrMask = ~uint64_t{0x1F};  // rule 5
constexpr uint32_t kDomMaxFrames = 16;
constexpr uint64_t kDomPagesPerFrame = (uint64_t{1} << 21) / kDomPageBytes;  // 512
constexpr uint64_t kDomPageMagic = 0x3147415042534D44ull;  // "DMSBPAG1"

/* Record states. kDomLink marks a GIVE-LINK slot: not a
   domain, never named by a handle; see DomGive. */
enum : uint8_t { kDomAlive = 1, kDomDying = 2, kDomDead = 3, kDomLink = 4 };
constexpr uint64_t kDomStrictBit = uint64_t{1} << 8;

/* The record, 12 words. Fields the later steps fill are
   zero for now. Words planned beyond these (the group counter at a
   strict domain, the SHORT_BUDGET since word, a per-creator page list) are
   placed by later steps; if they do not fit in 96 bytes the slot grows to 128
   (31 per page, still 32-aligned: the encoding is unchanged). */
struct alignas(32) DomRecord {
  uint64_t hdr;          // state (bits 7:0), strict (bit 8), request-cycle (bit 9), devices (31:16), cycle epoch (63:32)
  uint64_t epochs;       // death epoch (31:0), grow epoch (63:32)
  uint64_t parent;       // the parent's name word (0 for the root); untraced
  uint64_t group;        // acct: the nearest strict ancestor's name word (itself if strict)
  uint64_t budget;       // bytes
  uint64_t reserved;     // reserved(P): live carves + zombies, ONE word
  uint64_t charge_cur;   // marker's charge this cycle
  uint64_t charge_last;  // published at cycle end
  uint64_t alloc[2];     // admitted bytes by parity
  uint64_t children;     // first child's name word; untraced
  uint64_t sibling;      // next sibling's name word; untraced
};
static_assert(sizeof(DomRecord) == kDomRecordBytes, "the record is one 96-byte slot");

/* A slab page's header (64 bytes). */
struct DomSlabPage {
  uint64_t magic;          // kDomPageMagic once set up
  uint64_t creator;        // the creator's name word; 0 while the page is set up
  uint64_t slots;          // bit k: slot k in use (k < kDomSlots)
  uint64_t parity;         // allocation parity of the page's admission
  uint64_t charged_epoch;  // cycle that last charged the page
  uint64_t charged_away;   // slots charged to a holder this cycle
  uint64_t spare[2];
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

/* A new zeroed record (state ALIVE, parent and group 0) in one of the
   creator's slab pages (a new page when none has a free slot), or nullptr
   when the record space is full. creator != nullptr. Any CPU. */
DomRecord* DomRecordAlloc(const DomRecord* creator);
/* The root domain (DomainInit). */
DomRecord* DomRoot();

/* ---- Carving in bytes; newDomain, grow, give ----
 * reserved(P) is ONE word: the sum of the carves of P's live children
 * (+ zombies, after a kill). Room(P) = budget(P) - reserved(P) - brake sum(P);
 * the brake sum comes from the allocation counters. newDomain and grow CAS reserved(P)
 * with the room test inline. The children list is a lock-free push
 * and INTRUSIVE (one sibling word per record), so a record sits on one
 * list only, its first parent's (= its slab page's creator). `give` cannot
 * move it: it pushes a GIVE-LINK slot (state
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
 * in the creation-bomb bound). Collector obligations: a record is freed only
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

/* ---- TCB v2 words: HOME and ACTING ----
 * HOME (SccTcb::home, TCB 448) is the thread's domain: the root for the
 * main and kernel-made threads, the spawner's HOME for a unit spawn (no
 * handles yet). ACTING (SccTcb::acting, TCB 152, the last word of
 * scc's prefix) is 0 = "acting as HOME" until a build sets it; a TCB's
 * slot pages come zeroed and are never reused, so a new thread starts
 * with ACTING 0 (checked at every spawn, after the unit wrote its TCB
 * object). The current domain and the charge domain are
 * DomActingOf(t). The counters and the kill read HOME (dispatch, RunnableOrReap). */
struct SccTcb;
DomRecord* DomHomeOf(const SccTcb* t);
DomRecord* DomActingOf(const SccTcb* t);

/* ---- Kill ----
 * DomKill(auth, d, self): the kill sequence, called directly (`kill h` is
 * a later step's), on any CPU, never with interrupts masked; auth is d or an
 * ancestor of it (the domain a held handle names, or the caller's); the
 * root is refused (kDomRefused). self is the calling thread (nullptr on a
 * CPU with no thread: the self-test's AP).
 * 1. DYING on d and on every descendant record: the stackless walk
 *    (WalkSubtree) under the give mutex, the ONE kill mutex: it writes
 *    nothing but the st CAS, and nested kills serialise. Every later st
 *    test is one load (dispatch, the spawn guard, newDomain, grow, give).
 * 2. Devices: later work.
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
 * DMB ISH between the store and the load (or STLR + LDAR per the store-buffer
 * litmus pair), and the DEAD store is STLR read with LDAR at dispatch. */
DomResult DomKill(DomRecord* auth, DomRecord* d, SccTcb* self);
/* Whether t is a victim: its HOME's state is not ALIVE (one load of the
   HOME word, one of the record's hdr). */
bool DomDoomed(const SccTcb* t);
/* A thread inside DomKill (SccTcb::kernel_spare2[1] bit 0, kDomInKill): a
   self-kill or a killer inside the subtree is doomed after step 1, but it
   runs the kill to its end like a kernel routine and parks itself
   there; until then RunnableOrReap, the dispatch re-check and step 3 pass
   it (DomDoomedRunnable). */
constexpr uint64_t kDomInKill = 1;
bool DomDoomedRunnable(const SccTcb* t);
/* The cycle-start and cycle-end counts (the marker bumps them through
   DomCycleBegin/End; no caller yet, so no cycle is ever in progress
   today): step 4's epoch and the deferred stack free's "end of any cycle
   in progress at discovery" (DomCycleEndedSince(starts at discovery)). */
uint64_t DomCycleStarts();
void DomCycleBegin();
void DomCycleEnd();
bool DomCycleEndedSince(uint64_t starts);
/* The unit's-end line "domains: K5 kills ..." (none when nothing was killed). */
void DomKillReport();
/* thread_x64.cc (the kill's thread side; thread_x64.h, "domain kill"). */
/* Step 3: returns once no CPU but self's runs a thread whose HOME is not
   ALIVE (running[]). Threads run on the BSP only until threads run on several CPUs, so a remote CPU
   never runs one; if one ever did for 1 s, PANIC (the IPI comes with multi-CPU threads). */
void DomStopVictims(const SccTcb* self);
/* self, the running thread, a victim: reaped (KILLED), its stack deferred,
   and the CPU runs another thread; never returns. */
[[noreturn]] void DomParkKilled(SccTcb* self);
/* The spawn guard at alloc_tcb and thread_init, before
   anything changes: it tests the domain of the NEW thread's HOME. Today
   that is the spawner's HOME (= ACTING before handles), so a dying one
   means the caller is a victim: it parks as killed (DomParkKilled). A later
   spawn h_D passes the target domain and takes `else` for a foreign one;
   KernelSpawn needs none (HOME root, never killed). The allocation counters fold this test
   into the brake check. */
void DomSpawnGuard(SccTcb* self);
void DomThreadKillReport();
#if defined(KRAKEN_DOM_SELFTEST) && KRAKEN_DOM_SELFTEST
extern void (*gDomKillPreStep3Hook)(DomRecord* d);
#endif
#if KRAKEN_DOM_SELFTEST >= 3
/* The kill and allocation self-tests' helpers: step 1 alone (under the give mutex); the
   records of d's subtree in state st (a walk under the give mutex); the
   thread side's counts: reaped, deferred, freed, ack rounds, victim
   dispatches, parked killed. */
void DomTestStep1(DomRecord* d);
uint64_t DomTestCountState(DomRecord* d, uint8_t st);
void DomK5ThreadCounts(uint64_t out[6]);
#endif

/* Domain allocation (dom_alloc_x64.cc): the allocation counters. alloc[e] of
   parity e (bit 0 of e); the brake sum (charge_last + alloc[e] - alloc[e]@end
   + alloc[!e]: what the room test counts against the budget); a
   charge or refund of bytes to a slot or stack record (a name word | the
   parity charged: bit 0); the allowance refund at a cycle's end. */
inline uint64_t* DomAllocWord(DomRecord* r, uint64_t e) { return &r->alloc[e & 1]; }
uint64_t DomBrakeSum(const DomRecord* r);
uint32_t DomRecordCharge(uint64_t rec, uint64_t bytes);
void DomRecordRefund(uint64_t rec, uint64_t bytes);
void DomAllocH1Refund();

/* Takes the first frame, makes the root (its own creator: slot 0 of the
   first page), prints the boot line "domains: ..." and, in DOM_SELFTEST
   images, runs the self-test. Once, on the BSP, after PageAllocInit. */
void DomainInit();

#if defined(KRAKEN_DOM_SELFTEST) && KRAKEN_DOM_SELFTEST
/* The domain self-test (build.sh DOM_SELFTEST=1, or 2: the negative control,
   whose base check is skipped; qemu_smoke.py --dom-test [2]); each check
   prints 'domains: <check>: ok' or ': FAILED', then 'domains: self-test
   ok' or 'domains: self-test FAILED (n)'. */
void DomSelfTest();
/* Self-test only: gives a slot back; false if it is not in use. */
bool DomRecordFree(DomRecord* r);
#endif

#endif  // KRAKEN_EFI_DOMAIN_X64_H_
