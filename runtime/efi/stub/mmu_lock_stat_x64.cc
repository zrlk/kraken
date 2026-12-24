// Kraken EFI stub, x86-64: the page-table lock's per-CPU counts, a test
// build's measurement (MMU_LOCK_STAT=1, build.sh; x64_mmu.h, KRAKEN_MMU_STAT_*).
// Its own translation unit, so x64_mmu.cc's stores stay the listed ones; this
// file is compiled only in that build.

#include "x64_mmu.h"

#include "debug.h"     // DisplayString, DisplayUint64
#include "ord_x64.h"   // OrdLoad64, OrdStore64, IrqSaveCli, IrqRestore
#include "x64.h"       // kMaxCpus, ThisCpuIndex

#if defined(KRAKEN_MMU_LOCK_STAT) && KRAKEN_MMU_LOCK_STAT
/* MMU_LOCK_STAT=1 (build.sh, a test build: a measurement of the lock's contention): per CPU, the page-table
   lock's takes, the takes that found it held, the CAS retries and pause spins before the take, the ticks
   from the first try to the take and from the take to the release (sums and maxima), and the takes per
   path (MmuPathScope: slot refill, StackMapKeep, its tier-2 caller, the trimmer; other). Written by the
   holder's own CPU with interrupts masked (MmuLock), so plain stores; counted only once MmuLockStatStart
   has run (unit start: every CPU then has its GS base, ThisCpuIndex). Read once, at the stack report. */
namespace {
struct alignas(64) MmuLockStat {
  uint64_t takes, contended, retries, spins, wait_ticks, wait_max, hold_ticks, hold_max;
  uint64_t path;                     // the innermost MmuPathScope's path on this CPU (0: other)
  uint64_t by_path[kMmuPaths];
  uint64_t slot_takes, slot_contended, slot_wait, slot_wait_max, slot_hold, slot_hold_max;
  uint64_t slot_acq;                 // the TSC at this CPU's take of the slot lock (0: not counted)
};
MmuLockStat gMmuLockStat[kMaxCpus];
uint64_t gMmuStatOn = 0;
MmuLockStat* MmuStatBlock() {
  if (OrdLoad64(&gMmuStatOn) == 0) return nullptr;
  const uint32_t i = ThisCpuIndex();
  return i < kMaxCpus ? &gMmuLockStat[i] : nullptr;
}
}  // namespace
void MmuLockStatStart() { OrdStore64(&gMmuStatOn, 1); }
void MmuStatTaken(uint64_t wait, uint64_t spins, uint64_t retries) {
  MmuLockStat* b = MmuStatBlock();
  if (b == nullptr) return;
  ++b->takes;
  b->contended += retries != 0 ? 1 : 0;
  b->retries += retries;
  b->spins += spins;
  b->wait_ticks += wait;
  if (wait > b->wait_max) b->wait_max = wait;
  ++b->by_path[b->path < kMmuPaths ? b->path : 0];
}
void MmuStatReleased(uint64_t hold) {
  MmuLockStat* b = MmuStatBlock();
  if (b == nullptr) return;
  b->hold_ticks += hold;
  if (hold > b->hold_max) b->hold_max = hold;
}
// The slot lock: "contended" is a take that found the lock word nonzero first (one load before
// SpinAcquireIrq32's first XCHG). Written after the take and before the release, with interrupts
// masked by the lock itself, on the holder's CPU.
uint64_t SlotStatAcquire(uint32_t* l) {
  const uint64_t t0 = rdtsc();
  const bool held = OrdLoad32(l) != 0;
  const uint64_t rflags = SpinAcquireIrq32(l);
  const uint64_t t1 = rdtsc();
  MmuLockStat* b = MmuStatBlock();
  if (b != nullptr) {
    ++b->slot_takes;
    b->slot_contended += held ? 1 : 0;
    b->slot_wait += t1 - t0;
    if (t1 - t0 > b->slot_wait_max) b->slot_wait_max = t1 - t0;
    b->slot_acq = t1;
  }
  return rflags;
}
void SlotStatRelease() {
  MmuLockStat* b = MmuStatBlock();
  if (b == nullptr || b->slot_acq == 0) return;
  const uint64_t hold = rdtsc() - b->slot_acq;
  b->slot_hold += hold;
  if (hold > b->slot_hold_max) b->slot_hold_max = hold;
  b->slot_acq = 0;
}
uint64_t MmuPathEnter(uint64_t p) {
  const uint64_t rflags = IrqSaveCli();
  MmuLockStat* b = MmuStatBlock();
  uint64_t was = 0;
  if (b != nullptr) {
    was = b->path;
    if (was == 0) b->path = p;  // the outermost scope names the path
  }
  IrqRestore(rflags);
  return was;
}
void MmuPathLeave(uint64_t was) {
  const uint64_t rflags = IrqSaveCli();
  MmuLockStat* b = MmuStatBlock();
  if (b != nullptr) b->path = was;
  IrqRestore(rflags);
}
void MmuLockStatReport() {
  uint64_t v[8] = {}, by[kMmuPaths] = {};
  for (uint32_t i = 0; i < kMaxCpus; ++i) {
    const MmuLockStat& b = gMmuLockStat[i];
    v[0] += OrdLoad64(&b.takes);
    v[1] += OrdLoad64(&b.contended);
    v[2] += OrdLoad64(&b.retries);
    v[3] += OrdLoad64(&b.spins);
    v[4] += OrdLoad64(&b.wait_ticks);
    if (OrdLoad64(&b.wait_max) > v[5]) v[5] = OrdLoad64(&b.wait_max);
    v[6] += OrdLoad64(&b.hold_ticks);
    if (OrdLoad64(&b.hold_max) > v[7]) v[7] = OrdLoad64(&b.hold_max);
    for (uint32_t p = 0; p < kMmuPaths; ++p) by[p] += OrdLoad64(&b.by_path[p]);
  }
  const char* const name[] = {"mmu lock: takes ", ", contended ", ", retries ", ", spins ", ", wait ticks ",
                              " (max ", "), hold ticks ", " (max "};
  for (int i = 0; i < 8; ++i) {
    DisplayString(name[i]);
    DisplayUint64(v[i]);
  }
  const char* const pname[] = {"); by path: other ", ", slot refill ", ", stack map ", ", tier-2 map ", ", trim "};
  for (uint32_t p = 0; p < kMmuPaths; ++p) {
    DisplayString(pname[p]);
    DisplayUint64(by[p]);
  }
  uint64_t sv[6] = {};
  for (uint32_t i = 0; i < kMaxCpus; ++i) {
    const MmuLockStat& b = gMmuLockStat[i];
    sv[0] += OrdLoad64(&b.slot_takes);
    sv[1] += OrdLoad64(&b.slot_contended);
    sv[2] += OrdLoad64(&b.slot_wait);
    if (OrdLoad64(&b.slot_wait_max) > sv[3]) sv[3] = OrdLoad64(&b.slot_wait_max);
    sv[4] += OrdLoad64(&b.slot_hold);
    if (OrdLoad64(&b.slot_hold_max) > sv[5]) sv[5] = OrdLoad64(&b.slot_hold_max);
  }
  const char* const sname[] = {"; slot lock: takes ", ", contended ", ", wait ticks ", " (max ", "), hold ticks ",
                               " (max "};
  for (int i = 0; i < 6; ++i) {
    DisplayString(sname[i]);
    DisplayUint64(sv[i]);
  }
  DisplayString(")\n");
}
#endif
