/*
 * Kraken EFI stub, x86-64: thread stacks for raw units (see stack_x64.h).
 */
#include "stack_x64.h"

#include "debug.h"
#include "gctab_x64.h"  // gRawUnitCode, SccGcDesc: the unit's scc_stackmap
#include "x64.h"
#include "windows_x64.h"  // AllocateStackWindow
#include "x64_mmu.h"

#ifndef KRAKEN_GROW_REPORT
#define KRAKEN_GROW_REPORT 0
#endif

extern uint64_t gTicksPerUsec;  // stub_x64.cc

namespace {

constexpr uint64_t kPage = 4096;
// The pool's granule: every tier-1 range starts at a multiple of it from the
// pool's base, since the bump cursor only moves by class sizes.
constexpr uint64_t kGranules = kStackPoolBytes / kSccStackBytes;

uint64_t gPoolBase = 0;  // 0 until StackPoolInit
uint64_t gPoolCursor = 0;  // offset of the first byte never handed out
// Per class k: how many released ranges wait in gFree[k], and their bases.
// Class k's array has room for every range of class k the pool can hold.
uint64_t gFreeCount[kStackTier1Classes];
uint64_t gFree0[kGranules], gFree1[kGranules / 2], gFree2[kGranules / 4], gFree3[kGranules / 8];
uint64_t* const gFree[kStackTier1Classes] = {gFree0, gFree1, gFree2, gFree3};
// Per granule: 1 + the class of the live range that starts there, else 0.
// What StackPoolRelease checks a release against.
uint8_t gLive[kGranules];
// The pool's lock: taken with an atomic exchange, released with a release
// store, as scc's pool lock.
uint32_t gPoolLock = 0;

// The class of a tier-1 size, or -1.
int ClassOf(uint64_t size) {
  for (unsigned k = 0; k < kStackTier1Classes; ++k) {
    if (size == kSccStackBytes << k) return static_cast<int>(k);
  }
  return -1;
}

void Lock() {
  while (__atomic_exchange_n(&gPoolLock, 1, __ATOMIC_ACQUIRE) != 0) cpu_relax();
}
void Unlock() { __atomic_store_n(&gPoolLock, 0, __ATOMIC_RELEASE); }

}  // namespace

void StackPoolInit() {
  if (gPoolBase != 0) PANIC("StackPoolInit: twice");
  uint64_t pages = kStackPoolBytes / kPage;
  uint64_t va = AllocateStackWindow(pages);
  uint64_t pa = AllocatePages(pages);  // zeroed
  for (uint64_t i = 0; i < pages; ++i) {
    Map4kPage(va + i * kPage, pa + i * kPage, PageType::kWriteBack);
  }
  gPoolBase = va;
  DisplayString("stack pool: ");
  DisplayUint64(va);
  DisplayString(" - ");
  DisplayUint64(va + kStackPoolBytes);
  DisplayString(", tier-1 classes 16 to 128 KiB\n");
  if (!StackPoolSelfTest()) PANIC("the stack pool's self-test failed");
}

uint64_t StackPoolTake(uint64_t size) {
  int k = ClassOf(size);
  if (k < 0 || gPoolBase == 0) return 0;
  uint64_t base = 0;
  Lock();
  if (gFreeCount[k] > 0) {
    base = gFree[k][--gFreeCount[k]];
  } else if (size <= kStackPoolBytes - gPoolCursor) {
    base = gPoolBase + gPoolCursor;
    gPoolCursor += size;
  }
  if (base != 0) gLive[(base - gPoolBase) / kSccStackBytes] = static_cast<uint8_t>(k + 1);
  Unlock();
  return base;
}

bool StackPoolRelease(uint64_t base, uint64_t size) {
  int k = ClassOf(size);
  if (k < 0 || gPoolBase == 0 || base < gPoolBase || base - gPoolBase >= kStackPoolBytes ||
      (base - gPoolBase) % kSccStackBytes != 0) {
    return false;
  }
  uint64_t g = (base - gPoolBase) / kSccStackBytes;
  Lock();
  bool ok = gLive[g] == k + 1;
  if (ok) {
    gLive[g] = 0;
    gFree[k][gFreeCount[k]++] = base;
  }
  Unlock();
  return ok;
}

bool StackPoolSelfTest() {
  uint64_t failures = 0;
  auto check = [&](bool ok) { failures += ok ? 0 : 1; };
  uint64_t a = StackPoolTake(kSccStackBytes);
  uint64_t b = StackPoolTake(kSccStackBytes * 2);
  check(a != 0 && b != 0);
  // Disjoint, each inside the pool.
  check(a + kSccStackBytes <= b || b + 2 * kSccStackBytes <= a);
  check(!StackPoolRelease(a, kSccStackBytes * 2));  // the wrong size
  check(!StackPoolRelease(a + kPage, kSccStackBytes));  // not a range's base
  check(!StackPoolTake(kSccStackBytes * 3));  // not a class size
  check(StackPoolRelease(a, kSccStackBytes));
  check(!StackPoolRelease(a, kSccStackBytes));  // twice
  check(StackPoolTake(kSccStackBytes) == a);  // handed out again
  check(StackPoolRelease(a, kSccStackBytes));
  check(StackPoolRelease(b, kSccStackBytes * 2));
  // Back to the state before the test, apart from the two ranges now on
  // their free lists: take them back off and rewind the cursor.
  uint64_t a2 = StackPoolTake(kSccStackBytes), b2 = StackPoolTake(kSccStackBytes * 2);
  check(a2 == a && b2 == b);
  Lock();
  gLive[(a - gPoolBase) / kSccStackBytes] = 0;
  gLive[(b - gPoolBase) / kSccStackBytes] = 0;
  gPoolCursor = 0;
  Unlock();
  DisplayString("stack pool self-test: failures ");
  DisplayUint64(failures);
  DisplayString("\n");
  return failures == 0;
}

KRAKEN_SCC_ABI uint64_t SccRtStackTake(uint64_t size) {
  uint64_t ret = UnitReturnAddress();
  if (ClassOf(size) < 0) UnitFault(kSccRtStackTake, ret, "not a tier-1 stack size class");
  uint64_t base = StackPoolTake(size);
  if (base == 0) UnitAbort(kAbortStack, ret);  // as scc's exhausted pool
  return base;
}

KRAKEN_SCC_ABI void SccRtStackRelease(uint64_t base, uint64_t size) {
  if (!StackPoolRelease(base, size)) {
    UnitFault(kSccRtStackRelease, UnitReturnAddress(),
              "not a range the kernel handed out with that size");
  }
}

uint64_t ThreadStackOffset() {
  static uint64_t offset = 0;
  if (offset == 0) offset = (sizeof(SccTcb) + XsaveAreaBytes() + 63) & ~uint64_t{63};
  return offset;
}

SccThreadStack* ThreadStackOf(SccTcb* tcb) {
  return reinterpret_cast<SccThreadStack*>(reinterpret_cast<uint64_t>(tcb) + ThreadStackOffset());
}

static SccTcb* CurrentTcb() {
  uint64_t self;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(self));  // SccTcb::self
  return reinterpret_cast<SccTcb*>(self);
}

/* ----------------------------------------------------------------------
 * scc_rt_grow (slot 10): tier 1
 *
 * The kernel's twin of scc's compiled growF (Scc/Lower/Runtime.lean:382-524
 * at cd4a2024; the protocol is Scc/IR/StackMap.lean, "The move"), step for
 * step, with the same entry and the same results. Entered from the unit's
 * scc_rt_morestack (Scc/Emit/X64Func.lean:538-557): fp = morestack's frame
 * record, need = the frame size that did not fit. Returns (delta, old base,
 * old bytes) in (rax, rdx, rcx); morestack then moves rbp and rsp by delta
 * and calls scc_rt_stack_release(old base, old bytes).
 *
 *   step                                         growF (Runtime.lean)
 *   1  base, top from the TCB; size = top - base   391-397
 *   2  want = (top - fp) + need + headroom + slack 398-400
 *   3  ns = the least size * 2^j >= want, j >= 1   401-407
 *   4  ns > cap: the stack abort (code 3)          408-411
 *   5  take a range of ns bytes                    412-418
 *   6  delta = new top - top                       419-420
 *   7  copy [fp, top) to [fp + delta, top + delta) 421-432
 *   8  walk the frame records from p = fp:         433-452
 *      s = [p]; stop unless base <= s < top;
 *      [p + delta] = s + delta
 *   9  the entry of ra = [p + 8] - text start,     453-484
 *      by bisection; none: go to step 11
 *  10  for each of its nStack offsets o: v =       485-515
 *      [s + o]; if base <= v < top,
 *      [s + o + delta] = v + delta
 *  11  p = s, back to step 8                       516-518
 *  12  the TCB: stack base, top, limit             519-524
 *
 * Reads go to the old range and writes to the new one, as in growF, so the
 * old range stays as it was until step 12, the one switch point: until then
 * the thread's TCB names the old range and the old range is whole. Between
 * step 5 and step 12 the thread's SccThreadStack::move says so (copying, old
 * range, new range, delta), for a collector that later needs to know; no
 * collection runs while a thread is in the stack routines (spec v3.6).
 *
 * Step 5 is where the tiers part: a new size below kStackTier2Bytes takes a
 * range of the pool (tier 1); one of kStackTier2Bytes or more reserves the
 * thread's tier-2 range (a guard page and kSccStackCapBytes) and takes all
 * of it, ns = the cap, committing the pages step 7 writes; the rest is
 * the same. A thread at tier 2 has size = the cap, so a further call has
 * ns > cap and takes the stack abort at step 4, as growF does at the cap.
 * Its prologue checks fail only when a frame does not fit in the cap less
 * the headroom, as Linux's do once its range is the cap: for a recursion
 * that grows a frame at a time, the abort comes at the same depth as on
 * Linux. (For a single frame of nearly half the cap the two can differ by
 * growSlack: Linux, below the cap, may abort a frame that tier 2 still
 * fits; tier 2 never aborts one that Linux fits.)
 * -------------------------------------------------------------------- */

namespace {

// scc's growSlack (Scc/Lower/Runtime.lean:380): bytes left free below the
// frame that did not fit, on top of the headroom.
constexpr uint64_t kSccGrowSlack = 256;
// scc_stackmap's entry: ret - text start, nStack, nHeap, first
// (Scc/IR/StackMap.lean, "Table format"; entryBytes = 32).
struct StackMapEntry {
  uint64_t ret;
  uint64_t n_stack;
  uint64_t n_heap;
  uint64_t first;
};
static_assert(sizeof(StackMapEntry) == 32);

// A descriptor word relative to its own address (gctab_x64.h).
uint64_t RelWord(const int64_t* w) {
  return reinterpret_cast<uint64_t>(w) + static_cast<uint64_t>(*w);
}

uint64_t Load(uint64_t a) { return *reinterpret_cast<const uint64_t*>(a); }
void Store(uint64_t a, uint64_t v) { *reinterpret_cast<uint64_t*>(a) = v; }

}  // namespace

extern "C" KRAKEN_SCC_ABI void GrowOnKernelStack(uint64_t fp, uint64_t need, uint64_t* out,
                                                 uint64_t ret) {
  uint64_t t0 = rdtsc();
  SccTcb* tcb = CurrentTcb();
  SccThreadStack* ts = ThreadStackOf(tcb);
  const SccGcDesc* desc = gRawUnitCode.desc;
  if (desc == nullptr || desc->stackmap == 0) {
    UnitFault(kSccRtGrow, ret, "the unit has no stack map (scc_stackmap)");
  }
  // 1-2
  uint64_t base = tcb->stack_base, top = tcb->stack_top;
  uint64_t size = top - base;
  if (fp < base || fp >= top) UnitFault(kSccRtGrow, ret, "fp is not on the thread's stack");
  uint64_t want = (top - fp) + need + kSccTcbHeadroom + kSccGrowSlack;
  // 3
  uint64_t ns = size << 1;
  while (ns < want) ns <<= 1;
  // 4
  if (ns > kSccStackCapBytes) UnitAbort(kAbortStack, ret);
  // 5
  bool tier2 = ns >= kStackTier2Bytes;
  uint64_t nb;
  if (!tier2) {
    nb = StackPoolTake(ns);
    if (nb == 0) UnitAbort(kAbortStack, ret);  // as scc's exhausted pool
  } else {
    if (ts->reserve_lo != 0) UnitFault(kSccRtGrow, ret, "a second tier-2 move");  // see above
    uint64_t res = AllocateStackWindow((kPage + kSccStackCapBytes) / kPage);
    ts->reserve_lo = res;
    ts->reserve_hi = res + kPage + kSccStackCapBytes;
    nb = res + kPage;  // above the guard page
    ns = kSccStackCapBytes;
  }
  // 6
  uint64_t ntop = nb + ns;
  uint64_t delta = ntop - top;  // mod 2^64, as growF's sub
  ts->move = {kStackMoveCopying, base, top, nb, ntop, delta};
  if (tier2) {  // the pages step 7 writes, so that the copy never faults
    uint64_t lo = (fp + delta) & ~(kPage - 1);
    for (uint64_t page = lo; page < ntop; page += kPage) {
      Map4kPage(page, AllocatePages(1), PageType::kWriteBack);
    }
    ts->committed_lo = lo;
  }
  // 7
  for (uint64_t src = fp; src < top; src += 8) Store(src + delta, Load(src));
  // 8-11
  const uint64_t* tab = reinterpret_cast<const uint64_t*>(RelWord(&desc->stackmap));
  uint64_t text_start = RelWord(&desc->text_start);
  uint64_t n = tab[0];
  const StackMapEntry* entries = reinterpret_cast<const StackMapEntry*>(tab + 1);
  const uint64_t* offs = tab + 1 + 4 * n;
  uint64_t frames = 0, unknown = 0, rewritten = 0;
  for (uint64_t p = fp;;) {
    uint64_t s = Load(p);
    if (s < base || s >= top) break;
    Store(p + delta, s + delta);
    ++frames;
    uint64_t ra = Load(p + 8) - text_start;
    uint64_t lo = 0, hi = n;
    const StackMapEntry* e = nullptr;
    while (lo < hi) {
      uint64_t mid = (lo + hi) >> 1;
      if (entries[mid].ret == ra) {
        e = &entries[mid];
        break;
      }
      if (entries[mid].ret < ra) {
        lo = mid + 1;
      } else {
        hi = mid;
      }
    }
    if (e == nullptr) {
      ++unknown;
    } else {
      for (uint64_t i = 0; i < e->n_stack; ++i) {
        uint64_t addr = s + offs[e->first + i];  // offsets are signed: mod 2^64
        uint64_t v = Load(addr);
        if (v >= base && v < top) {
          Store(addr + delta, v + delta);
          ++rewritten;
        }
      }
    }
    p = s;
  }
  // 12: the switch point.
  tcb->stack_base = nb;
  tcb->stack_top = ntop;
  tcb->stack_limit = nb + kSccTcbHeadroom;
  ts->move.state = kStackMoveNone;
  ++ts->moves;
  out[0] = delta;
  out[1] = base;
  out[2] = size;
  uint64_t cycles = rdtsc() - t0;
  if (tier2) ++ts->tier2_moves;
  if (top - fp > ts->max_live) ts->max_live = top - fp;
  if (frames > ts->max_frames) ts->max_frames = frames;
  if (cycles > ts->max_cycles) ts->max_cycles = cycles;
  ts->unlisted += unknown;
  (void)rewritten;  // printed only with GROW_REPORT
#if KRAKEN_GROW_REPORT
  DisplayString(tier2 ? "stack grow (tier 2): " : "stack grow: ");
  DisplayUint64(size);
  DisplayString(" -> ");
  DisplayUint64(ns);
  DisplayString(" bytes, live ");
  DisplayUint64(top - fp);
  DisplayString(", frames ");
  DisplayUint64(frames);
  DisplayString(", slots ");
  DisplayUint64(rewritten);
  DisplayString(", unlisted ");
  DisplayUint64(unknown);
  DisplayString(", tsc ");
  DisplayUint64(cycles);
  if (gTicksPerUsec != 0) {
    DisplayString(", us ");
    DisplayUint64(cycles / gTicksPerUsec);
  }
  DisplayString("\n");
#endif
}

extern "C" bool StackPageFault(uint64_t cr2, uint64_t error, uint64_t rip, uint64_t rsp) {
  (void)rip;
  // A fault on IST 1 itself (in an interrupt handler, the kernel's or a
  // unit's bound to a line): the CPU restarted IST 1 at its top, over the
  // interrupted handler's frames, so returning would resume on a clobbered
  // stack. Every such exception ends the unit (TrapStub), never returns.
  uint64_t ist_top = readgsqword(offsetof(Cpu, isr_stack_top));
  if (rsp < ist_top && rsp >= ist_top - gIsrStackBytes) return false;
  if ((error & 1) != 0) return false;  // the page is there: a protection fault
  uint64_t fs = rdmsr(kFsBaseMSR);
  if (fs == 0) return false;  // no thread on this CPU
  SccThreadStack* ts = ThreadStackOf(reinterpret_cast<SccTcb*>(fs));
  if (ts->reserve_lo == 0) return false;
  uint64_t page = cr2 & ~(kPage - 1);
  if (page < ts->reserve_lo + kPage || page >= ts->reserve_hi) return false;  // guard, or not it
  if (PageAllocatorBusy()) return false;
  Map4kPage(page, AllocatePages(1), PageType::kWriteBack);
  if (page < ts->committed_lo) ts->committed_lo = page;
  ++ts->commits;
  return true;
}

void StackReport() {
  SccThreadStack* ts = ThreadStackOf(CurrentTcb());
  if (ts->moves == 0) return;
  DisplayString("stack: moves ");
  DisplayUint64(ts->moves);
  DisplayString(" (tier 2 ");
  DisplayUint64(ts->tier2_moves);
  DisplayString("), most live ");
  DisplayUint64(ts->max_live);
  DisplayString(" bytes, frames ");
  DisplayUint64(ts->max_frames);
  DisplayString(", unlisted ");
  DisplayUint64(ts->unlisted);
  DisplayString(", slowest move tsc ");
  DisplayUint64(ts->max_cycles);
  if (gTicksPerUsec != 0) {
    DisplayString(", us ");
    DisplayUint64(ts->max_cycles / gTicksPerUsec);
  }
  DisplayString(", pages committed on touch ");
  DisplayUint64(ts->commits);
  if (ts->reserve_lo != 0) {
    DisplayString(", reservation ");
    DisplayUint64(ts->reserve_lo);
    DisplayString(" - ");
    DisplayUint64(ts->reserve_hi);
    DisplayString(", lowest committed ");
    DisplayUint64(ts->committed_lo);
  }
  DisplayString("\n");
}
