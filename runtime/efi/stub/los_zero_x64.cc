/*
 * Kraken EFI stub, x86-64: the large-object space's tag thread (LOS=1,
 * build.sh; heap_x64.h, L's frames). A kernel thread, spawned once beside
 * rule L's stack trimmer (runtime_x64.cc, on the boot CPU, before the
 * unit's threads run), homed on the boot CPU. Untrusted: it moves frames
 * only through the heap's own call (HeapLosReap), which checks every push.
 *
 * L's dirty frames are zeroed by the per-CPU zeroers (zero_x64.cc, StepLos:
 * HeapLosZeroOne on any CPU, L's waiters woken after a zeroer's last push of
 * a pass): a push on the dirty stack (a reap; heap_x64.cc calls the kick
 * HeapLosSetZeroKick registered) raises min(dirty, N) of them (ZeroKickL).
 * This thread keeps the reap for a waiting tag: raised by a short taker's
 * wait (LosZeroerWaitFor), if a taker waits for a tag and some frames are
 * held, one TlbLaggards for that tag, a spin until every CPU flushed (this
 * CPU gated each time round), and a reap (whose push raises the zeroers);
 * then it parks. Nothing else raises it: a release does not, so a retire's
 * tag is left alone until a reap or a waiter asks.
 *
 * The word it serves holds the largest tag any waiter asked for: tags are
 * one generation and TlbAllFlushedSince is monotone, so passing the largest
 * passes every waiter's. A waiter only raises the word (Cas64 against the
 * old word it read); this thread clears it only by Cas64 against the tag it
 * served, so a tag raised meanwhile fails the clear and is served next. Its
 * pass starts with a locked Xchg64 of the kick word: a plain store there may
 * sit in the store buffer past the word's load, and a waiter that armed
 * between them would read the stale kick and raise no one.
 */
#include "stack_x64.h"

#if defined(KRAKEN_LOS) && KRAKEN_LOS
#include "debug.h"        // cpu_relax
#include "heap_x64.h"
#include "ord_cpu_x64.h"  // TlbGateSelf
#include "ord_x64.h"      // Cas64, IrqSaveCli, IrqRestore, OrdLoad64, OrdStore64, Xadd64, Xchg64
#include "runtime_x64.h"  // SccTcb
#include "smp_ord_x64.h"  // ThreadUnparkTcb
#include "x64.h"          // TlbAllFlushedSince, TlbLaggards

#include "zero_x64.h"    // ZeroKickL, ZeroLPushes: the zeroers zero L's dirty frames

SccTcb* KernelSpawnDetached(const void* entry, uint64_t arg);  // thread_x64.cc
void WaitWakeLos();                                             // thread_x64.cc: L's waiters, after a raise
void TrimPark();                                                // stack_x64.cc: park through the slot entry

namespace {
SccTcb* gZeroer = nullptr;   // set once, before the unit's threads run
uint64_t gZeroPending = 0;   // 1 once a kick asked for a pass (Xchg64); 0 at a pass's start (Xchg64: a fence)
uint64_t gWaitTag = 0;       // the largest tag a short taker waits for (LosZeroerWaitFor), 0 if none waits
uint64_t gTagWaits = 0, gSpinMax = 0;  // tag spins run, and the longest one's TSC ticks (this thread's words only)

void Kick() {
  if (gZeroer != nullptr && Xchg64(&gZeroPending, 1) == 0) ThreadUnparkTcb(gZeroer);
}
void GateSelf() {
  const uint64_t rflags = IrqSaveCli();
  TlbGateSelf();
  IrqRestore(rflags);
}

#if defined(KRAKEN_LOS_SELFTEST) && KRAKEN_LOS_SELFTEST
/* LOS_SELFTEST=1: the tag re-arm drill's words (los_selftest_x64.cc). One hold, asked by the drill, between a
   pass's reap and its clear; the largest tag any waiter armed (raised after the word) and the largest this thread
   cleared; arms that met a lower nonzero word; parks. Before it parks, a waiter's tag above every tag cleared with
   the word 0 means a waiter's tag was dropped: the PANIC. Test words only: the product image has none of them. */
uint64_t gRearmAsk = 0, gRearmHeld = 0, gRearmGo = 0;
uint64_t gWantMax = 0, gServedMax = 0, gArmedOver = 0, gParks = 0;
void RaiseTo(uint64_t* p, uint64_t v) {
  for (uint64_t w = OrdLoad64(p); w < v;) {
    const uint64_t old = Cas64(p, w, v);
    if (old == w) break;
    w = old;
  }
}
void RearmHold(uint64_t tag) {  // one hold per ask, at the first pass serving the asked tag or a later one
  const uint64_t ask = OrdLoad64(&gRearmAsk);
  if (ask == 0 || tag < ask || Cas64(&gRearmAsk, ask, 0) != ask) return;
  OrdStore64(&gRearmHeld, tag);
  while (OrdLoad64(&gRearmGo) == 0) cpu_relax();
  OrdStore64(&gRearmGo, 0);
}
void RearmCleared(uint64_t tag, uint64_t was) {  // the largest tag this thread cleared (its word alone)
  if (was == tag && tag > gServedMax) OrdStore64(&gServedMax, tag);
}
void RearmPark() {
  const uint64_t want = OrdLoad64(&gWantMax);
  if (OrdLoad64(&gWaitTag) == 0 && want > OrdLoad64(&gServedMax)) {
    PANIC("los: the tag thread parked with a waiter's tag unserved");
  }
  Xadd64(&gParks, 1);
}
#define KRAKEN_LOS_REARM_HOLD(tag) RearmHold(tag);
#define KRAKEN_LOS_REARM_PARK() RearmPark();
#define KRAKEN_LOS_REARM_ARMED(was, tag) \
  if ((was) != 0 && (was) < (tag)) Xadd64(&gArmedOver, 1);
#define KRAKEN_LOS_REARM_WANT(tag) RaiseTo(&gWantMax, (tag));
#else
#define KRAKEN_LOS_REARM_HOLD(tag)
#define KRAKEN_LOS_REARM_PARK()
#define KRAKEN_LOS_REARM_ARMED(was, tag)
#define KRAKEN_LOS_REARM_WANT(tag)
#endif

[[noreturn]] KRAKEN_SCC_ABI void ZeroerMain(uint64_t) {
  for (;;) {
    Xchg64(&gZeroPending, 0);  // locked: visible before the word's load below
    const uint64_t tag = OrdLoad64(&gWaitTag);
    if (tag != 0) {
      if (HeapLosReadyCounts().held != 0) {
        GateSelf();
        TlbLaggards(tag);
        const uint64_t s0 = rdtsc();
        for (GateSelf(); !TlbAllFlushedSince(tag); GateSelf()) cpu_relax();
        const uint64_t spin = rdtsc() - s0;
        OrdStore64(&gTagWaits, gTagWaits + 1);
        if (spin > gSpinMax) OrdStore64(&gSpinMax, spin);
        HeapLosReap();  // its pushes raise the zeroers (ZeroKickL)
      }
      KRAKEN_LOS_REARM_HOLD(tag)
#if defined(KRAKEN_LOS_SELFTEST) && KRAKEN_LOS_SELFTEST
      RearmCleared(tag, Cas64(&gWaitTag, tag, 0));
#else
      Cas64(&gWaitTag, tag, 0);  // fails if a waiter raised the word meanwhile
#endif
      continue;  // a later waiter's tag before it parks
    }
    KRAKEN_LOS_REARM_PARK()
    TrimPark();
  }
}
}  // namespace

void LosZeroerStart() {
#if !(defined(KRAKEN_LOS_NEG_no_zeroer) && KRAKEN_LOS_NEG_no_zeroer)  // LOS_NEG=no_zeroer: never spawned
  gZeroer = KernelSpawnDetached(reinterpret_cast<const void*>(&ZeroerMain), 0);
  HeapLosSetZeroKick(&ZeroKickL);
#endif
  HeapLosSetFreeWake(&WaitWakeLos);  // a take that found a slot Reaping waits for its Free
}

const SccTcb* LosZeroerTcb() { return gZeroer; }
#if !(defined(KRAKEN_LOS_NEG_no_zeroer) && KRAKEN_LOS_NEG_no_zeroer)
uint64_t LosZeroerPushes() { return ZeroLPushes(); }  // L's frames pushed ready by any zeroer
#else
uint64_t LosZeroerPushes() { return 0; }  // LOS_NEG=no_zeroer: nobody zeroes L
#endif
void LosZeroerSpin(uint64_t* waits, uint64_t* max_ticks) {
  *waits = OrdLoad64(&gTagWaits);
  *max_ticks = OrdLoad64(&gSpinMax);
}
#if defined(KRAKEN_LOS_SELFTEST) && KRAKEN_LOS_SELFTEST
// LOS_SELFTEST=1: the re-arm drill's view of the words above (los_selftest_x64.cc).
void LosZeroerRearmAsk(uint64_t tag) { OrdStore64(&gRearmAsk, tag); }
uint64_t LosZeroerRearmHeld() { return OrdLoad64(&gRearmHeld); }
void LosZeroerRearmGo() { OrdStore64(&gRearmGo, 1); }
void LosZeroerRearmCounts(uint64_t out[4]) {
  out[0] = OrdLoad64(&gArmedOver);
  out[1] = OrdLoad64(&gParks);
  out[2] = OrdLoad64(&gServedMax);
  out[3] = OrdLoad64(&gWaitTag);
}
#endif

// A short take: one load, and a Cas64 only while its tag is above the word (again only if the word moved under it).
void LosZeroerWaitFor(uint64_t tag) {
#if defined(KRAKEN_LOS_NEG_rearm_first) && KRAKEN_LOS_NEG_rearm_first  // LOS_NEG=rearm_first: the first tag stays
  if (tag != 0) {
    const uint64_t old = Cas64(&gWaitTag, 0, tag);
    KRAKEN_LOS_REARM_ARMED(old, tag)
  }
#else
  for (uint64_t w = OrdLoad64(&gWaitTag); w < tag;) {
    const uint64_t old = Cas64(&gWaitTag, w, tag);
    if (old == w) {
      KRAKEN_LOS_REARM_ARMED(old, tag)
      break;
    }
    w = old;
  }
#endif
  KRAKEN_LOS_REARM_WANT(tag)
  Kick();
#if !(defined(KRAKEN_LOS_NEG_no_zeroer) && KRAKEN_LOS_NEG_no_zeroer)
  ZeroKickL();  // frames dirty or being zeroed: the zeroers' pass ends in L's waiter wake
#endif
}
#endif  // KRAKEN_LOS
