/*
 * Kraken EFI stub, x86-64: the record free veto (build.sh DOM_FREE_VETO=1, with DOM_FREE=1; a test image only,
 * refused with every BOARD_* knob). The carve return's walk (domain_x64.cc, DomReturnCarves) lists each record
 * DOM_FREE would free instead of freeing it; after the give mutex is released the walk calls DomFreeVetoScan,
 * which stops every other CPU in one round and, with the machine stopped, looks conservatively for any word
 * naming a listed record (colour, handle bit and niche stripped, as DomRecordOfName and DomRecordOfHandle do).
 * A hit PANICs with the word's address and kind; the walk then re-takes the mutex, re-tests each listed record and
 * frees it. A record that first passes between the steps waits for the next walk's scan. The words read:
 * - every mapped word of S, at an 8-byte stride (no object walk: young and dead objects alike);
 * - every slot thread's current stack range and its saved registers, except the threads the marker's walk skips
 *   (MarkDomWalk's own predicate); on the walk's own stack (a thread's or a CPU's) only its callers' frames, above
 *   DomReturnCarves's (whose locals held each record it tested); of the record free self-test's thread
 *   (DOM_FREE_TEST: its frames keep a killed record's address to observe it, never as a name; it may be the walker,
 *   driving the flip from its allocation) its TCB words less the saved registers alone;
 * - every slot TCB's name words: HOME, ACTING, the kernel words (kernel_spare2, the charge and slot words);
 * - every CPU's kernel stack, whole (a parked thread's frames may be on it), and the live part of its interrupt stack:
 *   from the stopped CPU's own stack pointer up, when it stopped there (the round's handler, over the frame it
 *   interrupted); none when it stopped elsewhere, as an interrupt stack holds a live frame only while a handler runs;
 * - every heal log entry of both sets;
 * - the marker's kernel roots: DomK7bChargeWords, the line slots' rec words, the timer domain's word;
 * - with LOS=1, every mapped 2 MiB page of each Live L slot (HeapLosHeaderOf: nonzero only there, and a slot leaves
 *   Live before its pages are unmapped), the bytes past the object's end in its last page too (a stale word there is
 *   a false hit: a PANIC, never a missed name); a Held, Retired or Reaping slot's object is already released.
 * Cost: O(mapped S + live L + stacks + logs) per walk that lists a record, with every CPU stopped: test only.
 */
#include "debug.h"
#include "dom_alloc_x64.h"
#include "domain_x64.h"
#include "heal_x64.h"
#include "heal_mark_x64.h"
#include "heap_x64.h"
#include "line_x64.h"
#include "marker_dom_x64.h"
#include "ord_x64.h"
#include "runtime_x64.h"
#include "windows_x64.h"
#include "x64.h"

extern "C" uint32_t gCpuCount;                      // stub_x64.cc: the CPUs started
extern Cpu gCpus[kMaxCpus];                         // stub_x64.cc
void DomK7bChargeWords(void (*f)(uint64_t name));  // dom_alloc_x64.cc
void CpuRound(void (*fn)(void*), void* arg);        // smp_x64.cc
extern "C" uint64_t SlotWindowMark();               // ord_x64.asm

namespace {
constexpr uint64_t kStackBytes = 0x10 * 4096, kIsrBytes = 0x20 * 4096;  // stub_x64.cc kStackPages, kIsrStackPages
const uint64_t* gList = nullptr;  // the walk's listed names (record addresses)
uint64_t gListN = 0;
uint64_t gIn = 0, gGo = 0;        // CPUs stopped; the scan's end
uint64_t gStopRsp[kMaxCpus];      // each CPU's stack pointer in the round (its live frames lie above it)
uint64_t gScans = 0, gWords = 0;  // statistics: scans run, words read
#if defined(KRAKEN_LOS) && KRAKEN_LOS
uint64_t gLPages = 0;  // statistics: L pages read
#endif

// The record a word names, by either encoding: 0 if none.
uint64_t Named(uint64_t w) {
  if ((w & kDomHandleBit) != 0) return w & ~uint64_t{0xF} & ~kColourMask;
  return w & ~kDomNicheMask & ~kColourMask;
}
const SccTcb* gTcbNow = nullptr;  // the slot thread being read, for a hit's line
const SccTcb* gWalker = nullptr;  // the walk's own thread
uint64_t gFrom = 0;               // the lowest address of the walk's callers' frames
void Hit(uint64_t where, const char* kind, uint64_t w) {
  DisplayString("dom free veto: a word names a record the walk would free: at ");
  DisplayHex(where, 16);
  DisplayString(" (");
  DisplayString(kind);
  if (gTcbNow != nullptr) {
    DisplayString(", tcb ");
    DisplayHex(reinterpret_cast<uint64_t>(gTcbNow), 16);
  }
  DisplayString(") value ");
  DisplayHex(w, 16);
  DisplayString("; walker ");
  DisplayHex(reinterpret_cast<uint64_t>(gWalker), 16);
  DisplayString(" from ");
  DisplayHex(gFrom, 16);
  DisplayString(" test thread ");
  DisplayHex(reinterpret_cast<uint64_t>(KRAKEN_DOM_FREE_TEST_SELF()), 16);  // as given
  DisplayString("\n");
  PANIC("dom free veto: a freed record is still named");
}
void Word(uint64_t where, const char* kind, uint64_t w) {
  ++gWords;
  if (w == 0) return;
  const uint64_t a = Named(w);
  for (uint64_t i = 0; i < gListN; ++i)
    if (gList[i] == a) Hit(where, kind, w);
}
void Range(uint64_t lo, uint64_t hi, const char* kind) {
  if (gFrom > lo && gFrom < hi) lo = gFrom;  // the walk's stack: its callers' frames only
  for (uint64_t p = lo & ~uint64_t{7}; p + 8 <= hi; p += 8)
    Word(p, kind, OrdLoad64(reinterpret_cast<const uint64_t*>(p)));
}
const char* gKindNow = "";
void NameWord(uint64_t name) { Word(0, gKindNow, name); }

// The record free self-test's thread, by its TCB address (a ThreadId carries its holder's colour); null without it.
const SccTcb* TestSelf() {
  return reinterpret_cast<const SccTcb*>(reinterpret_cast<uint64_t>(KRAKEN_DOM_FREE_TEST_SELF()) & ~kColourMask);
}

void ScanAll() {
  Range(HeapSBase(), HeapSBase() + HeapMappedBytes(), "heap S");
  for (uint64_t a = kSlotWindowBase, hi = SlotWindowMark(); a < hi; a += kSlotStride) {
    const SccTcb* t = reinterpret_cast<const SccTcb*>(a + kTcbPrefix);
    if (OrdLoad64(&t->self) == 0) continue;
    uint64_t rec = 0;
    if (t->kernel_code == 0 && !MarkDomWalk(t, true, &rec)) continue;  // a thread the marker skips
    gTcbNow = t;
    if (t == gWalker || t == TestSelf()) {  // its TCB less its saved registers (stale, or the test's)
      Range(reinterpret_cast<uint64_t>(t), reinterpret_cast<uint64_t>(&t->gpr[0]), "tcb");
      Range(reinterpret_cast<uint64_t>(&t->rip) + 8, reinterpret_cast<uint64_t>(t) + sizeof(SccTcb), "tcb");
      if (t != TestSelf() && OrdLoad64(&t->stack_base) != 0)  // the walker's callers' frames
        Range(OrdLoad64(&t->stack_base), OrdLoad64(&t->stack_top), "thread stack");
      gTcbNow = nullptr;
      continue;
    }
    Range(reinterpret_cast<uint64_t>(t), reinterpret_cast<uint64_t>(t) + sizeof(SccTcb), "tcb");
    if (OrdLoad64(&t->stack_base) != 0) Range(OrdLoad64(&t->stack_base), OrdLoad64(&t->stack_top), "thread stack");
    gTcbNow = nullptr;
  }
  for (uint32_t j = 0; j < gCpuCount; ++j) {
    Range(gCpus[j].stack_top - kStackBytes, gCpus[j].stack_top, "cpu stack");
    const uint64_t ist = gCpus[j].isr_stack_top, sp = OrdLoad64(&gStopRsp[j]);
    if (sp >= ist - kIsrBytes && sp < ist) Range(sp, ist, "cpu interrupt stack");
  }
  for (const HealMarkSet& s : gHealMark.sets)
    for (uint32_t c = 0; c < kHealCpus; ++c)
      if (s.logs[c] != nullptr) {
        const uint64_t lo = reinterpret_cast<uint64_t>(s.logs[c]);
        Range(lo, reinterpret_cast<uint64_t>(s.logs[c] + kHealLogEntries), "heal log");
      }
  gKindNow = "kernel charge word";
  DomK7bChargeWords(NameWord);
  for (uint64_t i = 0, n = LineSlotCount(); i < n; ++i)
    if (const LineSlot* s = LineSlotAt(i))
      Word(reinterpret_cast<uint64_t>(&s->rec), "line slot rec", OrdLoad64(&s->rec));
  gKindNow = "timer domain";
  KRAKEN_MARK_DOM_TIMER_WORD(NameWord)  // the alarm slots' timer domain (marker_dom_x64.h; nothing without them)
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  for (uint64_t va = HeapLBase(), hi = va + (va != 0 ? kLosLBytes : 0); va < hi; va += kHeapPageBytes)
    if (HeapLosHeaderOf(va) != 0) {
      Range(va, va + kHeapPageBytes, "large object");
      ++gLPages;
    }
#endif
}

// The round's function: every CPU counts in masked; the caller's CPU scans once all are in, then lets them go.
void StopFn(void* self) {
  const uint32_t me = ThisCpuIndex();
  OrdStore64(&gStopRsp[me], reinterpret_cast<uint64_t>(__builtin_frame_address(0)));
  const uint64_t n = Xadd64(&gIn, 1) + 1;
  if (me != *static_cast<const uint32_t*>(self)) {
    while (OrdLoad64(&gGo) == 0) cpu_relax();
    return;
  }
  uint64_t joined = 0;
  for (uint32_t j = 0; j < gCpuCount; ++j) joined += OrdLoad64(&gCpus[j].smp_joined) != 0 || j == me ? 1 : 0;
  for (uint64_t k = n; k < joined; k = OrdLoad64(&gIn)) cpu_relax();
  ScanAll();
  ++gScans;
  OrdStore64(&gGo, 1);
}
}  // namespace

void DomFreeVetoScan(const uint64_t* names, uint64_t n, uint64_t from) {
  if (n == 0) return;
  gList = names, gListN = n, gFrom = from;
  OrdStore64(&gIn, 0);
  OrdStore64(&gGo, 0);
  uint32_t self = ThisCpuIndex();
  gWalker = gCpus[self].current;
  CpuRound(&StopFn, &self);
  gList = nullptr, gListN = 0, gWalker = nullptr, gFrom = 0;
}
void DomFreeVetoReport() {
  DisplayString("dom free veto: scans ");
  DisplayUint64(gScans);
  DisplayString(", words read ");
  DisplayUint64(gWords);
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  DisplayString(", large pages read ");
  DisplayUint64(gLPages);
#endif
  DisplayString("\n");
}
