/*
 * Kraken EFI stub, x86-64: DOMAINS K10a, the handle routines as internal
 * kernel calls: newDomain, kill, grow, give, spawn, isDead and mine.
 * Built only with
 * KRAKEN_DOMAINS=1 (build.sh DOMAINS=1).
 *
 * The kabi slots 26-36 (added in one change with scc's side) wrap these
 * routines in scc's raw ABI (dom_k10_x64.cc, SccRtDom*; runtime_x64.h).
 * Before that change there were none. Each routine takes the calling thread (self, the
 * running thread) and exactly the unit's argument WORDS of its scc extern
 * declaration, so the paired change only adds the slot
 * entries. Not in K10a: build (K10b, after K4), final/grant (after K6 and
 * the [DEVICE-BUNDLE] pick), isPinned/lastPinnedBy (K8).
 *
 * One word decoder: every handle argument goes through
 * DomRecordOfHandle (domain_x64.h rule 4), which refuses a name-only word
 * (bit 3 clear), an address outside record space, an interior address, a
 * free slot and a give-link slot. A refusal is `else` (inl), never a
 * PANIC: a unit's typing hole costs it the operation, not the kernel. Only
 * isDead's dptr form decodes a NAME word (DomRecordOfName).
 *
 * Authority (a MUST): `auth` is the caller's HOME record,
 * or the record of a handle word the caller passes; NEVER its ACTING
 * domain, so a builder (ACTING = D) gains no parent authority over D's
 * siblings. (Where a rule says "current domain", read HOME: the
 * caller's ACTING domain never grants authority.)
 *
 * AArch64: none here; the a64 decoder and TCB offsets follow the
 * line merge.
 */
#ifndef KRAKEN_EFI_DOM_K10_X64_H_
#define KRAKEN_EFI_DOM_K10_X64_H_

#include <stdint.h>  // clang's own header

#include "domain_x64.h"

struct SccTcb;

/* A routine's result, scc's `Int + τ`: ok 0 is `else` (inl), word = the
   DomResult reason (kDomRefused for a refused word); ok 1 is the value. */
struct DomKRes {
  uint64_t ok;
  uint64_t word;
};
/* A dptr {D, p}: D's name word, then the target word (the adjacent
   name-then-target pair). */
struct DomKPair {
  uint64_t name;
  uint64_t target;
};

/* The TCB word K10 uses (SccTcb::kernel_spare2[3], TCB 488:
   [0] 464 and [1] 472 are K5's, [2] 480 is K9's group word): the
   spawn target, the name word of D while DomKSpawn runs on the spawner,
   else 0. offsetof asserts in dom_k10_x64.cc. */
constexpr uint32_t kDomK10SpawnTargetWord = 3;

/* newDomain h strict? budget: a child of the domain h
   names, its record in that domain's slab pages (placement;
   DomNew has no caller argument). strict is 0 or 1; a strict child with
   budget 0 is refused (unsized is legal only for lax). ok:
   word = the child's handle. */
DomKRes DomKNew(SccTcb* self, uint64_t h, uint64_t strict, uint64_t budget);
/* The bare form (no handle) inside f: a child of the caller's ACTING
   domain (outside a build ACTING reads as HOME). */
DomKRes DomKNewHere(SccTcb* self, uint64_t strict, uint64_t budget);
/* kill h: the holder of h_D kills D (auth = D).
   K5's DomKill runs steps 1-4 in the caller and returns after DEAD
   (a deviation: the kill rule's step 1 queues steps 2-4 to a kernel reaper and
   returns at DYING; K5 has no reaper, so this returns later, never
   earlier). A caller whose HOME is in the subtree parks as a victim and
   does not return. The root is refused. ok: word 0. There is no h_auth
   form, deliberately: kill takes h_D alone, and holding
   h_D IS the power to kill D; grow and give take h_auth only because their
   rules ask for the parent's authority beside the handle. */
DomKRes DomKKill(SccTcb* self, uint64_t h);
/* grow h n: auth = the record of h_auth when h_auth is
   not 0 (a refused h_auth is `else`, never a fall-back), else the caller's
   HOME; auth must be D's parent or an ancestor of it, so a holder of h_D
   alone gets `else`. ok: word 0. */
DomKRes DomKGrow(SccTcb* self, uint64_t h, uint64_t n, uint64_t h_auth);
/* give h_M h_B: BOTH words decoded as handles, so a
   name word for B is refused (the caller HOLDS h_B, B's consent); auth as
   for grow (HOME, or h_auth for P or an ancestor of it). ok: word 0. */
DomKRes DomKGive(SccTcb* self, uint64_t h_m, uint64_t h_b, uint64_t h_auth);
/* spawn h_D f env: a new thread at entry f, rdi = env,
   HOME = D (the target, not the spawner's HOME; K3 n4), ACTING 0. D not
   ALIVE is `else` (p3), tested before the TCB and before the stack are
   taken; the spawn guard (alloc_tcb, thread_init) tests the new thread's
   domain, D (k3). ok: word = the ThreadId. Obligations kept out: K9's
   group word follows the NEW HOME; a slot reuse zeroes
   acting/home/drive_flags (K3 n5). The new thread starts with rdi, rsi,
   rdx = a0, a1, a2 (scc's dom_spawn: up to three argument words, padded
   with 0; E2). Called by a kernel thread: the thread routines through
   their slot entries (gKabi). */
DomKRes DomKSpawn(SccTcb* self, uint64_t h, uint64_t entry, uint64_t a0, uint64_t a1, uint64_t a2);
/* The same; direct: called inside a slot entry (slot 34, SccRtDomSpawn),
   so the thread routines are called as routines (KabiRoutine), not through
   their entries. */
DomKRes DomKSpawnAt(SccTcb* self, uint64_t h, uint64_t entry, uint64_t a0, uint64_t a1, uint64_t a2,
                    bool direct);
/* isDead h: one acquire load of the record's state;
   advisory; word 1 only at DEAD (yes only after DEAD; DYING reads 0). */
DomKRes DomKIsDead(SccTcb* self, uint64_t h);
/* isDead r, the dptr form: r's NAME word (DomRecordOfName). */
DomKRes DomKIsDeadName(SccTcb* self, uint64_t name);
/* mine p: {ACTING, p}. */
DomKPair DomKMine(SccTcb* self, uint64_t p);

/* build h f n (K10b-1):
   scc lowers `build` to enter, the call of f, exit, so no
   kernel frame sits between unit frames while f runs. The previous ACTING
   is kept only in the kernel-held chain (ThreadStackOf(self)->build), never
   in a frame word.
   enter(h, n): {1, 0}, or `else` BEFORE any side effect when the thread is
   NO-BUILD (kDomRefused), n != 0 (reserve-at-entry, deferred: kDomRefused,
   the full 64-bit word), h is not a handle (kDomRefused), D is not ALIVE
   (kDomRDying) or the chain is full (kDomBuildMax deep: kDomNoSpace).
   Otherwise: push D's name, then ACTING := D (release); K4's next refill
   charges D (it reads the charge domain there).
   exit(h, p): {D's name, p}, or {0, 0} for `else`. h must decode to the
   chain top; a mismatch, depth 0 or a refused word: `else`, and the chain
   is reset (depth 0, ACTING := 0: HOME). Else pop, ACTING :=
   the next entry or 0 (release), then ONE acquire load of D's
   state: not ALIVE, or p = 0 (f's failure, E8): {0, 0}. No allocation,
   park or safepoint in exit. */
DomKRes DomKBuildEnter(SccTcb* self, uint64_t h, uint64_t n);
DomKPair DomKBuildExit(SccTcb* self, uint64_t h, uint64_t p);
/* NO-BUILD: the calling thread marks ITSELF; there is
   no routine that clears the bit. Its children inherit it at spawn
   (DomBuildInherit). Refused (kDomRefused) inside an open build. */
DomKRes DomKNoBuild(SccTcb* self);
/* thread_x64 / domain_x64 side: the chain's depth and top name (0 at
   depth 0); the NO-BUILD bit copied to a new thread (after thread_init
   zeroed its chain); the chain reset at thread exit (counted as an
   unbalanced build when depth > 0). */
uint32_t DomBuildDepth(SccTcb* t);
bool DomBuildNoBuild(SccTcb* t);  // the NO-BUILD bit (the domain wait's class count)
uint64_t DomBuildTop(SccTcb* t);
void DomBuildInherit(SccTcb* t, SccTcb* spawner);
void DomBuildThreadExit(SccTcb* t);
/* A refused refill of self (the heap
   abort follows). Inside a build it
   is counted: ACTING ALIVE, D's own brake ("build brakes"); ACTING not
   ALIVE, the refill was HOME's ("HOME's"). Outside a build: nothing. */
void DomBuildBrake(SccTcb* self);

#if defined(KRAKEN_DOM_SELFTEST) && KRAKEN_DOM_SELFTEST
/* Self-test only: called by DomKSpawn after its first ALIVE test, with the
   target word set, just before alloc_tcb (so its guard sees whatever the
   hook did to d). */
extern void (*gDomK10SpawnMidHook)(DomRecord* d);
/* Self-test only: the K10b-1 counters (0 unbalanced builds, 1 in-build
   spawns, 2 NO-BUILD inherited, 3 exit resets) and K10b-2a's (4 build
   brakes, 5 HOME's brakes inside a build). */
uint64_t DomK10BuildCounter(uint32_t which);
#endif

/* The unit's-end line "domains: K10 ..." (DomThreadReport). */
void DomK10Report();
/* thread_x64 side (DomTcbHomeSpawn, DomSpawnGuard): the spawner's target
   word, 0 outside DomKSpawn. */
uint64_t DomK10SpawnTarget(const SccTcb* spawner);
/* The new thread's HOME for a spawn by spawner:
   the K10 target while DomKSpawn runs, else the chain top inside a build
   (a spawn inside build h_D makes a D thread), else the spawner's HOME
   (K3). Never derived from the ACTING word. The one place K4's
   charge domain for the slot and stack, the spawn guard
   and DomTcbHomeSpawn read. */
uint64_t DomNewThreadHome(const SccTcb* spawner);
/* DomTcbHomeSpawn's count of target spawns (HOME = target, ACTING 0). */
void DomK10CountSpawn(bool ok);

// The name-edge step driver's gate (build.sh NE_STEP; ne_step_x64.h), at SccRtDomIsdeadp's head: a statement, or
// empty without NE_STEP.
#if defined(KRAKEN_NE_STEP) && KRAKEN_NE_STEP
#include "ne_step_x64.h"
#define KRAKEN_NE_STEP_GATE(name, target) NeStepGate(name, target);
#else
#define KRAKEN_NE_STEP_GATE(name, target)
#endif

#endif  // KRAKEN_EFI_DOM_K10_X64_H_
