/*
 * Kraken EFI stub, x86-64: mark-and-verify at scc_rt_alloc and scc_rt_print
 * (gcmark_x64.h).
 */
#include "gcmark_x64.h"

#include "debug.h"
#include "devmem_x64.h"  // DevMemPoolRange
#include "gcroots_x64.h"
#include "heap_x64.h"    // HeapSBase, HeapMappedBytes, IsHeap
#include "ord_x64.h"     // OrdLoad64 (gBases, which every CPU sets)
#include "runtime_x64.h"  // SccTcb, KRAKEN_SCC_ABI
#include "smp_ord_x64.h"  // LfenceRdtsc
#include "stub.h"         // halt_forever
#include "line_x64.h"     // LineSlotOf: RuntimeBlock
#include "start.h"        // SccStartBlock
#include "windows_x64.h"  // kSlotWindowBase, kSlotWindowBytes, kSlotStride, kTcbPrefix, kColourMask
#include "x64.h"          // Cpu, readgsqword
#include "x64_mmu.h"      // AllocatePages
#if defined(KRAKEN_LOS) && KRAKEN_LOS
#include "los_geom_x64.h"  // LosHolds, LosSlotOfAddr, LosFirstOfSlot: L's objects by slot
#endif

#if !KRAKEN_GC_VERIFY
#error "gcmark_x64.cc is built only with GC_VERIFY=1 to 5 (build.sh)"
#endif

// The unit's start block (stub_x64.cc).
const SccStartBlock* SccGcStartBlock();

// The routines the wrappers run after verifying (runtime_x64.cc).
extern "C" KRAKEN_SCC_ABI uint64_t SccRtAlloc(uint64_t h, uint64_t k, uint64_t u);
KRAKEN_SCC_ABI void SccRtPrint(const uint8_t* p, uint64_t n);


/* ----------------------------------------------------------------------
 * The heap and the side bitmaps
 * -------------------------------------------------------------------- */

/* scc's object header (Scc/LAYOUT.md section 2; the same constants as
   runtime_x64.cc's): tag 3 bits (all ones), kind 2, gc 3, n 14, m 14,
   len 28. */
constexpr unsigned kHeaderNShift = 8, kHeaderMShift = 22, kHeaderLenShift = 36;
constexpr uint64_t kHeaderField14 = (uint64_t{1} << 14) - 1;
constexpr uint64_t kHeaderField28 = (uint64_t{1} << 28) - 1;

/* The header test (Scc/LAYOUT.md section 2, Scc.Obj.isHeader): a word is a
   header iff its low 3 bits are 111 and it is at least 2^8. No trace word
   passes it (by the trace word encoding): references and pinned addresses are 8-aligned or
   0, a niche slot is at most 6, a niche arm's index is below 256. O(1); it
   checks the word at base - 8 before the masks below read it. */
constexpr uint64_t kHeaderTag = 7, kHeaderFloor = uint64_t{1} << kHeaderNShift;
static bool IsHeader(uint64_t w) {
  return (w & kHeaderTag) == kHeaderTag && w >= kHeaderFloor;
}

/* The heap is where SccRtAlloc hands out objects: S's mapped part
   (heap_x64.h), [HeapSBase, + HeapMappedBytes), where every CPU's blocks
   and runs lie; which words are objects only gBases says (NoteAlloc). A
   bitmap has one bit per word:
   bit i stands for the object whose header is the word at start + 8i
   (its base is start + 8i + 8). Keyed by the header, not the base: an
   object with no scalar words has its base one past its last word, which
   may be the end of a block. The bitmaps are sized from S's mapped part at
   the first call and taken from their side-map slots, zeroed. */
static uint64_t* gBases;  // set: scc_rt_alloc returned this base
static uint64_t* gMarks;  // set: marked in this collection
static uint64_t gMapWords;  // words in each bitmap
static uint64_t gHeapLo;  // 0 until the first call

/* The bitmaps cover all of S, and every CPU's allocations are recorded
   (SccGcVerifyAlloc, NoteAlloc): under the per-CPU heap every CPU bumps in
   its own blocks and claims runs, all in S. gRecorded counts them per CPU
   (each CPU writes only its own entry). gHeapCpu is the CPU whose is_bsp
   flag is set, found at the first call from the Cpu records, whichever CPU
   makes the call (a kernel self-test's thread on an AP may collect first;
   GC_VERIFY_APFIRST tests it): the one CPU unit threads run on (GcLock,
   SccGcUnitDispatch). GC_VERIFY_ALLCPU=2 (a negative control) records the
   BSP's allocations only, as before the per-CPU heap. */
extern Cpu gCpus[kMaxCpus];  // stub_x64.cc
static uint32_t gHeapCpu;    // the BSP's dense index (Cpu::is_bsp)
static uint64_t gRecorded[kMaxCpus];  // bases recorded, per CPU (dense index)

static void HeapInit() {
  if (gHeapLo != 0) return;
  uint32_t b = 0;
  while (b < kMaxCpus && !gCpus[b].is_bsp) ++b;
  if (b == kMaxCpus) PANIC("gcverify: no CPU is the BSP");
  gHeapCpu = b;
  uint64_t lo = HeapSBase();
  uint64_t limit = lo + HeapMappedBytes();
  gMapWords = ((limit - lo) / 8 + 63) / 64;
  uint64_t pages = (gMapWords * 8 + 4095) / 4096;
  gBases = reinterpret_cast<uint64_t*>(SideMapSlot(kSmGcBases, pages));
  gMarks = reinterpret_cast<uint64_t*>(SideMapSlot(kSmGcMarks, pages));
  gHeapLo = lo;
}

/* The end of what the bitmaps cover: S's mapped end (fixed at setup). */
static uint64_t HeapHi() { return HeapSBase() + HeapMappedBytes(); }

/* One collection at a time: the collection's state is static (gMarks,
   gMarkStack, gIter, the counts), so GcLock holds gCollectLock, with
   interrupts masked, from HeapInit to the copy-back of the registers, and
   GcUnlock lets it go. A collection walks only the thread that calls it
   (the single-thread premise, gcmark_x64.h), so SccGcUnitDispatch (at the
   end) keeps every unit thread on the BSP, and a unit thread's collection
   on another CPU is refused all the same. A kernel-code thread
   (SccTcb::kernel_code) may collect on any CPU: its walk is skipped
   (Collect); what it allocates is recorded like any other allocation
   (SccGcVerifyAlloc). */
static uint32_t gCollectLock;
static uint64_t GcLock() {
  const uint64_t rflags = SpinAcquireIrq32(&gCollectLock);
  HeapInit(); KRAKEN_GC_DOM_CYCLE_BEGIN() KRAKEN_GC_DOM_START()
  uint64_t self;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(self));  // SccTcb::self
  if (ThisCpuIndex() != gHeapCpu && reinterpret_cast<const SccTcb*>(self)->kernel_code == 0) {
    PANIC("gcverify: a unit thread's collection on a CPU other than the BSP");
  }
  return rflags;
}
static void GcUnlock(uint64_t rflags) { KRAKEN_GC_DOM_CYCLE_END() SpinReleaseIrq32(&gCollectLock, rflags); }

#if defined(KRAKEN_LOS) && KRAKEN_LOS
/* L (LOS=1): an L object is named by its slot, one bit per slot in each of two fixed bitmaps: gLBases (set:
   scc_rt_alloc returned the object whose header is the slot's; every CPU records, a locked OR) and gLMarks
   (marked in this collection). A word is an L base only at a recorded slot's exact base whose header is the
   slot's recorded one (HeapLosHeaderOf(b - 8) == b - 8: a Live slot), so a word into a slot taken again
   after a release is a base only of the new object. */
constexpr uint64_t kLWords = (kLosSlots + 63) / 64;
static uint64_t gLBases[kLWords];
static uint64_t gLMarks[kLWords];
static uint64_t gLMarked;  // L objects this collection marked
// b's slot if b is an L object's exact base (its slot Live, its header the slot's), else kLosSlots.
static uint64_t LosBaseSlot(uint64_t b) {
  unsigned j = 0;
  uint64_t first = 0;
  const uint64_t s = b % 8 == 0 ? LosSlotOfAddr(b - 8, &j, &first) : kLosSlots;
  return s != kLosSlots && HeapLosHeaderOf(b - 8) == b - 8 ? s : kLosSlots;
}
static bool LBit(const uint64_t* map, uint64_t s) { return (OrdLoad64(&map[s / 64]) >> (s % 64)) & 1; }
// The reclaim's veto and release (reclaim_x64.cc ReclaimAtCollection): whether this collection marked slot s,
// and its recorded bit cleared before the release (no CPU records into a slot it does not hold).
bool SccGcOracleLMarked(uint64_t s) { return s < kLosSlots && LBit(gLMarks, s); }
void SccGcOracleLForget(uint64_t s) {
  if (s < kLosSlots) __atomic_fetch_and(&gLBases[s / 64], ~(uint64_t{1} << (s % 64)), __ATOMIC_SEQ_CST);
}
#endif

static bool TestBit(const uint64_t* map, uint64_t base) {
  uint64_t i = (base - 8 - gHeapLo) / 8;
  return (map[i / 64] >> (i % 64)) & 1;
}

static void SetBit(uint64_t* map, uint64_t base) {
  uint64_t i = (base - 8 - gHeapLo) / 8;
  map[i / 64] |= uint64_t{1} << (i % 64);
}

/* gBases' bit for base, read as one 64-bit load (OrdLoad64): other CPUs set
   bits in it while a collection reads it (NoteAlloc runs outside GcLock). */
static bool TestBaseBit(uint64_t base) {
  uint64_t i = (base - 8 - gHeapLo) / 8;
  return (OrdLoad64(&gBases[i / 64]) >> (i % 64)) & 1;
}

/* Whether v is a base that scc_rt_alloc returned (LOS=1: in S, or an L object's, LosBaseSlot). */
static bool IsBase(uint64_t v) { KRAKEN_IRM_CHECK(v);
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  if (LosHolds(v)) {
    const uint64_t s = LosBaseSlot(v);
    return s != kLosSlots && LBit(gLBases, s);
  }
#endif
  return v % 8 == 0 && v >= gHeapLo + 8 && v <= HeapHi() && TestBaseBit(v);
}

/* gBases' bit for base, by one locked OR: every CPU records into the same
   bitmap, and two CPUs' objects may share a bitmap word (64 words of S) where
   one CPU's block or run ends and another's begins. */
static void SetBitLocked(uint64_t* map, uint64_t base) {
  uint64_t i = (base - 8 - gHeapLo) / 8;
  __asm__ volatile("lock orq %1, %0" : "+m"(map[i / 64]) : "r"(uint64_t{1} << (i % 64)) : "memory");
}

static void NoteAlloc(uint64_t base) { KRAKEN_IRM_CHECK(base);
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  if (LosHolds(base)) {  // an L object: its slot's bit
    const uint64_t s = LosBaseSlot(base);
    if (s == kLosSlots) PANIC("gcverify: scc_rt_alloc returned an L base that is no Live slot's exact base");
    __atomic_fetch_or(&gLBases[s / 64], uint64_t{1} << (s % 64), __ATOMIC_SEQ_CST);
    ++gRecorded[ThisCpuIndex()];
    return;
  }
#endif
  if (base % 8 != 0 || base < gHeapLo + 8 || base > HeapHi()) {
    PANIC("gcverify: scc_rt_alloc returned a base outside S's mapped part");
  }
  SetBitLocked(gBases, base);
  ++gRecorded[ThisCpuIndex()];
}

/* ----------------------------------------------------------------------
 * Output
 * -------------------------------------------------------------------- */

static void Hex(uint64_t v) {
  DisplayString("0x");
  DisplayUint64(v);
}

static void Dec(uint64_t v) {
  char buf[21];
  int i = 20;
  buf[i] = 0;
  do {
    buf[--i] = static_cast<char>('0' + v % 10);
    v /= 10;
  } while (v != 0);
  DisplayString(buf + i);
}

static void SignedHex(int64_t v) {
  DisplayString(v < 0 ? "-" : "+");
  Hex(v < 0 ? uint64_t{0} - static_cast<uint64_t>(v) : static_cast<uint64_t>(v));
}

static const char* const kRegNames[16] = {
    "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi",
    "r8",  "r9",  "r10", "r11", "r12", "r13", "r14", "r15"};

/* At most this many failure and candidate lines per collection; the counts
   are always complete. */
constexpr uint64_t kMaxLines = 6;

struct Collection {
  uint64_t text_start;
  uint64_t errors, candidates;
  uint64_t roots, null_roots, heap_roots, stack_roots, runtime_roots, dropped;
  uint64_t devmem_roots, devmem_trace;  // into the device-memory pool
  uint64_t interior_args;
  uint64_t reg_roots, saved_reg_roots, pairs;
  uint64_t objects, bytes;
  uint64_t words, hits;
  uint64_t sp;
  uint64_t lines;
};

static bool Line(Collection* c) { return c->lines++ < kMaxLines; }

static void Where(const Collection* c, const SccGcRootLoc& l) {
  if (l.kind == kSccGcRootRoutineArg) {
    DisplayString(" routine argument reg ");
    DisplayString(kRegNames[l.reg]);
    DisplayString(" at return address ");
    Hex(l.pc);
    return;
  }
  DisplayString(" frame ");
  Dec(static_cast<uint64_t>(l.frame));
  DisplayString(" pc ");
  Hex(l.pc);
  DisplayString(" (text+");
  Hex(l.pc - c->text_start);
  DisplayString(")");
  if (l.kind == kSccGcRootSlot || (l.kind == kSccGcRootDerived && l.reg < 0)) {
    DisplayString(l.frameless ? " slot sp-8" : " slot fp");
    SignedHex(l.off);
  } else if (l.reg >= 0 && l.reg < 16) {
    DisplayString(" reg ");
    DisplayString(kRegNames[l.reg]);
  } else {
    DisplayString(" reg ");
    Dec(static_cast<uint64_t>(l.reg));
  }
}

static void Report(Collection* c, const char* level, const SccGcRootLoc* l,
                   const char* what, uint64_t v) {
  if (!Line(c)) return;
  DisplayString("gcverify:   ");
  DisplayString(level);
  DisplayString(" ");
  DisplayString(what);
  DisplayString(" ");
  Hex(v);
  if (l != nullptr) Where(c, *l);
  DisplayString("\n");
}

static void Fail(Collection* c, const SccGcRootLoc* l, const char* what,
                 uint64_t v) {
  ++c->errors;
  Report(c, "ERROR", l, what, v);
}

/* What a heap-tagged root that is not a recorded base may point at
   legitimately: memory the runtime owns and never moves or frees, which a
   collector does not trace (pinned). Returns its name, or nullptr. */
static const char* RuntimeBlock(const SccTcb* tcb, uint64_t v) {
  // A TCB, a pinned runtime block (Scc/LAYOUT.md section 7; a ThreadId is
  // its address with a colour): kTcbPrefix bytes into a slot of the slot
  // window (windows_x64.h), whatever the colour. Counted only (no marking
  // yet).
  (void)tcb;
  uint64_t a = (v >> 47) == 0 ? v & ~kColourMask : v;
  if (a >= kSlotWindowBase && a < kSlotWindowBase + kSlotWindowBytes &&
      (a - kSlotWindowBase) % kSlotStride == kTcbPrefix) {
    return "a TCB";
  }
  // The start block and the kernel's device objects (start.h).
  const SccStartBlock* sb = SccGcStartBlock();
  uint64_t s = reinterpret_cast<uint64_t>(sb);
  if (sb != nullptr && v >= s && v < s + 4096) return "the start block";
  if (sb != nullptr && v >= sb->devobj_lo && v < sb->devobj_hi) {
    return "a device object";
  }
  // A line slot (line_x64.h): a binding start's slot word, by rebind's own test.
  if (LineSlotOf(v) != nullptr) return "a line slot";
  return nullptr;
}

/* Whether v lies in the device-memory pool (devmem_x64.h): memory a unit
   creates with scc_rt_devmem_create and hands to devices. It is pinned and
   never collected, and its address may sit in a root or in a trace word (a
   `Ptr dev`): valid, not traced. */
static bool InDevMem(uint64_t v) {
  uint64_t plo, phi;
  DevMemPoolRange(&plo, &phi);
  return v >= plo && v < phi;
}

/* ----------------------------------------------------------------------
 * Mark
 * -------------------------------------------------------------------- */

/* The mark stack: bases marked but not yet scanned. When it is full, a
   newly marked base is not pushed; gOverflow says so, and Drain then
   rescans every marked object until no push was lost. */
constexpr uint64_t kMarkStackEntries = 4096;
static uint64_t gMarkStack[kMarkStackEntries];
static uint64_t gStackTop;  // entries in gMarkStack
static bool gOverflow;

/* Whether base b (IsBase) is marked in this collection. */
static bool Marked(uint64_t b) {
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  if (LosHolds(b)) return LBit(gLMarks, LosBaseSlot(b));
#endif
  return TestBit(gMarks, b);
}

static void Mark(uint64_t b) {
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  if (LosHolds(b)) {  // an L base (IsBase): its slot's bit
    const uint64_t s = LosBaseSlot(b);
    if (s == kLosSlots || LBit(gLMarks, s)) return;
    gLMarks[s / 64] |= uint64_t{1} << (s % 64);
    ++gLMarked;
    if (gStackTop == kMarkStackEntries) {
      gOverflow = true;
      return;
    }
    gMarkStack[gStackTop++] = b;
    return;
  }
#endif
  if (TestBit(gMarks, b)) return;
  SetBit(gMarks, b);
  if (gStackTop == kMarkStackEntries) {
    gOverflow = true;
    return;
  }
  gMarkStack[gStackTop++] = b;
}

/* Scans the object at base b: counts it, and marks what its trace words
   refer to. */
static void Scan(Collection* c, uint64_t b) {
  uint64_t h = reinterpret_cast<const uint64_t*>(b)[-1];
  if (!IsHeader(h)) {
    // A root's object is checked where the root is read (with its frame);
    // here the base came from a trace word.
    Fail(c, nullptr, "the word at base - 8 is not a header: object", b);
    return;
  }
  uint64_t n = (h >> kHeaderNShift) & kHeaderField14;
  uint64_t m = (h >> kHeaderMShift) & kHeaderField14;
  uint64_t len = (h >> kHeaderLenShift) & kHeaderField28;
  uint64_t trace = len * m;
  uint64_t lo = b - 8 - 8 * trace, hi = b + 8 * len * n;
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  uint64_t floor = gHeapLo, ceil = HeapHi();
  if (LosHolds(b)) {  // an L object lies in its slot
    unsigned j = 0;
    LosSlotOfAddr(b - 8, &j, &floor);
    ceil = floor + (uint64_t{1} << (21 + j));
  }
  if (lo < floor || hi > ceil) {
#else
  if (lo < gHeapLo || hi > HeapHi()) {
#endif
    Fail(c, nullptr, "object extends outside the heap: base", b);
    return;
  }
  ++c->objects;
  c->bytes += (hi - lo + 15) & ~uint64_t{15};
  for (uint64_t j = 0; j < trace; ++j) {
    uint64_t t0 = reinterpret_cast<const uint64_t*>(b - 16)[-static_cast<int64_t>(j)], t = KRAKEN_IRM(t0);
    if (t == 0) continue; KRAKEN_GC_COLOUR1(t0) KRAKEN_GC_DOM_PAIR(c, b, j, trace, t0)
    if (!IsBase(t) && InDevMem(t)) {
      ++c->devmem_trace;
      continue;
    }
    if (!IsBase(t)) {
      Fail(c, nullptr, "trace word is not a recorded base: object", b);
      continue;
    }
    Mark(t);
  }
}

/* Marks everything reachable from the marked objects: drains the mark
   stack, and while a push was lost to a full stack, rescans every marked
   object (marking twice is harmless; the object and byte counts are redone
   from scratch, an error found again in a rescan is counted again). */
static void Drain(Collection* c) {
  for (;;) {
    while (gStackTop != 0) Scan(c, gMarkStack[--gStackTop]);
    if (!gOverflow) return;
    gOverflow = false;
    c->objects = 0;
    c->bytes = 0;
    c->devmem_trace = 0;
    for (uint64_t w = 0; w < gMapWords; ++w) {
      for (uint64_t m = gMarks[w]; m != 0; m &= m - 1) {
        Scan(c, gHeapLo + 8 * (64 * w + __builtin_ctzll(m)) + 8);
        while (gStackTop != 0) Scan(c, gMarkStack[--gStackTop]);
      }
    }
#if defined(KRAKEN_LOS) && KRAKEN_LOS
    for (uint64_t w = 0; w < kLWords; ++w) {  // and every marked L object, by its slot's recorded header
      for (uint64_t m = gLMarks[w]; m != 0; m &= m - 1) {
        unsigned j = 0;
        const uint64_t hdr = HeapLosHeaderOf(LosFirstOfSlot(64 * w + __builtin_ctzll(m), &j));
        if (hdr != 0) Scan(c, hdr + 8);
        while (gStackTop != 0) Scan(c, gMarkStack[--gStackTop]);
      }
    }
#endif
    if (!gOverflow) return;
  }
}

/* ----------------------------------------------------------------------
 * The collection
 * -------------------------------------------------------------------- */

static uint64_t gCollections, gTotalErrors, gTotalCandidates;

/* GC_VERIFY_ALLCPU=1 (build.sh; a test build, needs --smp 2 or more for its
   chains): before the unit's thread starts (SmpTestJobsStart, via
   KRAKEN_GC_AP_FIRST), a kernel thread on every AP (TestThreadOn) allocates
   kAllCpuChain objects through scc_rt_alloc, each with one trace word, the
   previous object's base (the first's is null), and publishes the last one
   in gAllHead[its CPU]. The unit's first collection (on the BSP) marks every
   published head as a root (a test root): each must be a recorded base, and
   the drain must then mark every chain object, so the record covers the APs'
   blocks. GC_VERIFY_ALLCPU=2 (the negative control) is the same image with
   only the BSP's allocations recorded (SccGcVerifyAlloc): every test root is
   then an ERROR. */
#if defined(KRAKEN_GC_VERIFY_ALLCPU) && KRAKEN_GC_VERIFY_ALLCPU
constexpr uint64_t kAllCpuChain = 64;
static uint64_t gAllHead[kMaxCpus];  // OrdStore64 by the AP's job, read after all are done
static bool gAllDone;                // the test roots went into one unit collection
static uint64_t gAllRoots, gAllMarked, gAllErrors, gAllCollection;
static void AllCpuRoots(Collection* c, bool kernel_caller) {
  if (kernel_caller || gAllDone) return;
  gAllDone = true;
  gAllCollection = gCollections;
  const uint64_t before = c->errors;
  for (uint32_t i = 0; i < kMaxCpus; ++i) {
    const uint64_t v = KRAKEN_IRM(gAllHead[i]);
    if (v == 0) continue;
    ++gAllRoots;
    if (!IsBase(v)) {
      Fail(c, nullptr, "test root (a chain an AP allocated) is not a recorded base:", v);
      continue;
    }
    Mark(v);
  }
  gAllErrors = c->errors - before;
}
/* After the drain and the conservative scan: the chain objects marked, each
   chain followed from its head through its trace words while they are
   marked recorded bases. */
static void AllCpuCount(Collection* c) {
  (void)c;
  if (gAllCollection != gCollections) return;
  for (uint32_t i = 0; i < kMaxCpus; ++i) {
    uint64_t v = KRAKEN_IRM(gAllHead[i]);
    for (uint64_t n = 0; v != 0 && n < kAllCpuChain && IsBase(v) && Marked(v); ++n) {
      ++gAllMarked;
      v = KRAKEN_IRM(reinterpret_cast<const uint64_t*>(v - 16)[0]);
    }
  }
}
static void AllCpuSummary() {
  if (gAllCollection != gCollections) return;
  DisplayString("gcverify: allcpu: collection #");
  Dec(gCollections);
  DisplayString(" test roots ");
  Dec(gAllRoots);
  DisplayString(", chain objects marked ");
  Dec(gAllMarked);
  DisplayString(" of ");
  Dec(gAllRoots * kAllCpuChain);
  DisplayString(", test root errors ");
  Dec(gAllErrors);
  DisplayString("\n");
}
#define KRAKEN_GC_ALLCPU_ROOTS(c, k) AllCpuRoots(c, k);
#define KRAKEN_GC_ALLCPU_COUNT(c) AllCpuCount(c);
#define KRAKEN_GC_ALLCPU_SUMMARY() AllCpuSummary();
#else
#define KRAKEN_GC_ALLCPU_ROOTS(c, k)
#define KRAKEN_GC_ALLCPU_COUNT(c)
#define KRAKEN_GC_ALLCPU_SUMMARY()
#endif
static SccGcRootIter gIter, gPieceIter;

/* The frame that a stack word at a lies in, found up the frame-pointer
   chain from the thread's registers (the walk keeps no frame list): the
   innermost frame i with a < fp_i + 16 (its slots are below its saved fp
   and return address), its pc and fp; -1 above the outermost frame or if
   the chain leaves the stack. Frame 0 is at regs->pc with the thread's fp
   (the thread is blocked in a routine: its saved registers); frame i + 1 is at
   [fp_i + 8] with fp [fp_i]. The chain rises, so it ends. */
static int64_t FrameOf(const SccTcb* tcb, const SccGcThreadRegs* regs, uint64_t a,
                       uint64_t* pc, uint64_t* fp) {
  uint64_t f = regs->gpr[5], p = regs->pc;
  for (int64_t i = 0;; ++i) {
    if (f % 8 != 0 || f < tcb->stack_base || f > tcb->stack_top - 16) return -1;
    if (a < f + 16) {
      *pc = p;
      *fp = f;
      return i;
    }
    uint64_t up = reinterpret_cast<const uint64_t*>(f)[0];
    p = reinterpret_cast<const uint64_t*>(f)[1];
    if (up <= f) return -1;
    f = up;
  }
}

static void Candidate(Collection* c, const SccGcRootIter* it, uint64_t a,
                      int reg, uint64_t v) {
  ++c->candidates;
  if (!Line(c)) return;
  DisplayString("gcverify:   WARN candidate: unmarked base ");
  Hex(v);
  if (reg >= 0) {
    DisplayString(" in saved reg ");
    DisplayString(kRegNames[reg]);
  } else {
    DisplayString(" at ");
    Hex(a);
    uint64_t pc = 0, fp = 0;
    int64_t f = FrameOf(it->tcb, it->regs, a, &pc, &fp);
    if (f < 0) {
      DisplayString(" above the outermost frame");
    } else {
      DisplayString(" frame ");
      Dec(static_cast<uint64_t>(f));
      DisplayString(" pc ");
      Hex(pc);
      DisplayString(" (text+");
      Hex(pc - c->text_start);
      DisplayString(") slot fp");
      SignedHex(static_cast<int64_t>(a - fp));
    }
  }
  DisplayString("\n");
}

/* A derived pair (maps version 2): its base must be a recorded base (it is
   also one of the frame's heap roots, which marks it), and the derived
   address must lie in the base's object, from its first trace word to one
   past its last scalar word: [base - 8 - 8*len*m, base + 8*len*n]. */
static void CheckDerived(Collection* c, const SccGcRootLoc& l) {
  ++c->pairs;
  uint64_t b = KRAKEN_IRM(*l.base_where), d = KRAKEN_IRM(*l.where);
  if (!IsBase(b)) {
    Fail(c, &l, "derived pair: its base is not a recorded base:", b);
    return;
  }
  uint64_t h = reinterpret_cast<const uint64_t*>(b)[-1];
  if (!IsHeader(h)) {
    Fail(c, &l, "derived pair: the word at its base - 8 is not a header:", h);
    return;
  }
  uint64_t n = (h >> kHeaderNShift) & kHeaderField14;
  uint64_t m = (h >> kHeaderMShift) & kHeaderField14;
  uint64_t len = (h >> kHeaderLenShift) & kHeaderField28;
  if (d < b - 8 - 8 * len * m || d > b + 8 * len * n) {
    Fail(c, &l, "derived pair: the derived address is outside its base's object:", d);
  }
}

/* The time-stamp counter, ordered after earlier instructions (lfence). Under
   QEMU's TCG it counts emulated time, so only ratios and orders of
   magnitude mean anything there. */
static uint64_t Cycles() { return LfenceRdtsc(); }

/* A walk that only visits the roots (it reads each root word), for timing
   the walk alone: its cycles, and the frames it walked in *frames. With
   cache set the iterator's one-entry return-address cache is on. */
static uint64_t TimedWalk(const SccTcb* tcb, SccGcThreadRegs* regs, bool cache,
                          int64_t* frames) {
  SccGcRootIter* it = &gIter;
  it->ignore_saves = KRAKEN_GC_VERIFY == 3;
  it->pc_cache = cache;
  uint64_t t0 = Cycles(), sum = 0;
  int r = SccGcRootsBegin(it, tcb, regs);
  SccGcRootLoc l;
  while (r >= 0 && (r = SccGcRootsNext(it, &l)) > 0) {
    if (r == 1 && l.where != nullptr) sum += *l.where;
  }
  uint64_t t1 = Cycles();
  __asm__ volatile("" : : "r"(sum));  // keep the reads
  *frames = it->n_frames;
  return t1 - t0;
}

/* Whether the thread's frame-pointer chain, from its registers, has more
   than limit frames (or leaves the stack). Only for the timing below. */
static bool DeeperThan(const SccTcb* tcb, const SccGcThreadRegs* regs, int64_t limit) {
  uint64_t f = regs->gpr[5];
  for (int64_t i = 0; f != 0; ++i) {
    if (i >= limit || f % 8 != 0 || f < tcb->stack_base || f > tcb->stack_top - 16) return true;
    uint64_t up = reinterpret_cast<const uint64_t*>(f)[0];
    if (up != 0 && up <= f) return true;
    f = up;
  }
  return false;
}

static void PerFrame(uint64_t cycles, int64_t frames) {
  Dec(cycles);
  DisplayString(" (");
  Dec(frames > 0 ? cycles / static_cast<uint64_t>(frames) : 0);
  DisplayString("/frame)");
}

/* A root location's fingerprint for the multiset compare of GC_VERIFY=4:
   its frame, kind, places and the words they hold, mixed (splitmix64). */
static uint64_t Mix(uint64_t h, uint64_t v) {
  h += v + 0x9e3779b97f4a7c15ull;
  h = (h ^ (h >> 30)) * 0xbf58476d1ce4e5b9ull;
  h = (h ^ (h >> 27)) * 0x94d049bb133111ebull;
  return h ^ (h >> 31);
}

static uint64_t Fingerprint(const SccGcRootLoc& l) {
  uint64_t h = Mix(0, static_cast<uint64_t>(l.frame));
  h = Mix(h, static_cast<uint64_t>(l.kind) | static_cast<uint64_t>(l.tag) << 8 |
                 static_cast<uint64_t>(l.rl_done) << 9);
  h = Mix(h, static_cast<uint64_t>(l.reg));
  h = Mix(h, static_cast<uint64_t>(l.off));
  h = Mix(h, reinterpret_cast<uint64_t>(l.where));
  h = Mix(h, l.where != nullptr ? *l.where : 0);
  if (l.kind == kSccGcRootDerived) {
    h = Mix(h, reinterpret_cast<uint64_t>(l.base_where));
    h = Mix(h, l.base_where != nullptr ? *l.base_where : 0);
  }
  return h;
}

/* The multiset of a walk's root locations: their number, and the sum and
   xor of their fingerprints; and the frames walked. */
struct RootSet {
  uint64_t n, sum, x;
  int64_t frames;
  bool refused;
};

static void Add(RootSet* s, const SccGcRootLoc& l) {
  uint64_t h = Fingerprint(l);
  ++s->n;
  s->sum += h;
  s->x ^= h;
}

/* GC_VERIFY=4: the whole walk, then the same walk in pieces of 1 to 7
   frames (the size cycles from piece to piece and from collection to
   collection), each piece a new iterator started at the last one's resume
   point (SccGcRootsBeginAt). The two root multisets must be equal, else an
   ERROR. GC_VERIFY=5, its negative control: each piece starts with rl[]
   reset to the register block, as if the resume point had lost where the
   callee-saved registers were saved, so a walk with save words must then
   differ. */
static void CompareChunked(Collection* c, const SccTcb* tcb, SccGcThreadRegs* regs) {
  RootSet whole = {}, pieces = {};
  SccGcRootLoc l;
  SccGcRootIter* it = &gPieceIter;
  it->ignore_saves = false;
  it->pc_cache = false;
  int r = SccGcRootsBegin(it, tcb, regs);
  while (r >= 0 && (r = SccGcRootsNext(it, &l)) > 0) {
    if (r == 1) Add(&whole, l);
  }
  whole.frames = it->n_frames;
  whole.refused = r < 0;
  uint64_t size = gCollections % 7;
  uint64_t n_pieces = 1;
  r = SccGcRootsBegin(it, tcb, regs);
  it->budget = static_cast<int64_t>(size + 1);
  for (;;) {
    while (r >= 0 && (r = SccGcRootsNext(it, &l)) > 0 && r != kSccGcRootsPaused) {
      if (r == 1) Add(&pieces, l);
    }
    if (r != kSccGcRootsPaused) break;
    SccGcResume at;
    SccGcRootsResumePoint(it, &at);
    if (KRAKEN_GC_VERIFY == 5) {
      for (int n = 0; n < 16; ++n) at.rl[n] = &regs->gpr[n];
    }
    size = (size + 1) % 7;
    ++n_pieces;
    r = SccGcRootsBeginAt(it, tcb, regs, &at);
    it->budget = static_cast<int64_t>(size + 1);
  }
  pieces.frames = it->n_frames;
  pieces.refused = r < 0;
  if (whole.n == pieces.n && whole.sum == pieces.sum && whole.x == pieces.x &&
      whole.frames == pieces.frames && whole.refused == pieces.refused) {
    return;
  }
  ++c->errors;
  DisplayString("gcverify:   ERROR the walk in ");
  Dec(n_pieces);
  DisplayString(" pieces differs from the whole walk: roots ");
  Dec(pieces.n);
  DisplayString(" vs ");
  Dec(whole.n);
  DisplayString(", frames ");
  Dec(static_cast<uint64_t>(pieces.frames));
  DisplayString(" vs ");
  Dec(static_cast<uint64_t>(whole.frames));
  DisplayString(whole.sum == pieces.sum && whole.x == pieces.x
                    ? ", same fingerprints\n"
                    : ", fingerprints differ\n");
}

static void Collect(const SccTcb* tcb, SccGcThreadRegs* regs) {
  Collection c = {};
  c.sp = regs->gpr[4];
  for (uint64_t i = 0; i < gMapWords; ++i) gMarks[i] = 0;
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  for (uint64_t i = 0; i < kLWords; ++i) gLMarks[i] = 0;
  gLMarked = 0;
#endif
  gStackTop = 0;
  gOverflow = false;
  ++gCollections;
  // 0. The walk alone, timed, without and with the return-address cache.
  // The minimum of 5 alternating runs of each, since a single run under TCG
  // depends on what ran before it. Only for stacks of at most 256 frames:
  // deeper ones would take 10 more walks of the whole stack per collection.
  int64_t walk_frames = 0, cached_frames = 0;
  uint64_t walk_cycles = ~0ull, cached_cycles = ~0ull;
  // A kernel-code caller (a self-test's thread, SccTcb::kernel_code, at a
  // pc in the kernel's image) has no unit frames for the unit's tables to
  // describe: no walk, one NOTE. A unit thread at a pc outside the unit is
  // still refused (SccGcRootsBegin; GC_VERIFY_KNEG=unit_pc tests it).
  const bool kernel_caller = tcb->kernel_code != 0 && InKernelImage(regs->pc);
  bool timed = !kernel_caller && !DeeperThan(tcb, regs, 256);
  for (int k = 0; timed && k < 5; ++k) {
    uint64_t w = TimedWalk(tcb, regs, false, &walk_frames);
    uint64_t wc = TimedWalk(tcb, regs, true, &cached_frames);
    if (w < walk_cycles) walk_cycles = w;
    if (wc < cached_cycles) cached_cycles = wc;
  }
  // 1. The exact roots.
  uint64_t t_exact = Cycles();
  SccGcRootIter* it = &gIter;
  it->ignore_saves = KRAKEN_GC_VERIFY == 3;  // the second negative control
  it->pc_cache = false;
  if (kernel_caller) {
    it->tcb = tcb;  // for Candidate's frame search (FrameOf)
    it->regs = regs;
    it->n_frames = 0;
    DisplayString("gcverify:   NOTE kernel-code caller, no unit frames: walk skipped\n");
  }
  int r = kernel_caller ? 0 : KRAKEN_GC_ROOTS_BEGIN(it, tcb, regs);  // DOMAINS: frame pairs too
  c.text_start = kernel_caller ? 0 : it->unit.text_start;
  SccGcRootLoc l;
  while (!kernel_caller && r >= 0 && (r = SccGcRootsNext(it, &l)) > 0) {
    KRAKEN_GC_FRAME_EVENT(r, &c, it)  // a frame begins; DOMAINS: its pairs first (gcmark_x64.h)
    if (KRAKEN_GC_VERIFY == 2 && l.frame == 0) {  // the negative control
      ++c.dropped;
      continue;
    }
    if (l.kind == kSccGcRootVector) {
      Fail(&c, &l, "vector-register root (no vector registers are saved):", 0);
      continue;
    }
    if (l.rl_done) {
      // Dealt with by whoever started a partial walk (never here: this
      // walk starts at the thread's own registers).
      Fail(&c, &l, "a register root already dealt with, in a whole walk:", 0);
      continue;
    }
    if (l.kind == kSccGcRootDerived) {
      CheckDerived(&c, l);
      continue;
    }
    if (l.kind == kSccGcRootReg) {
      ++c.reg_roots;
      if (l.where < &regs->gpr[0] || l.where >= &regs->gpr[16]) ++c.saved_reg_roots;
    }
    ++c.roots;
    uint64_t v = KRAKEN_IRM(*l.where); KRAKEN_GC_COLOUR1(l.kind == kSccGcRootRoutineArg ? 0 : *l.where) KRAKEN_GC_HANDLE_ROOT(*l.where)
    if (l.tag == 1) {
      ++c.stack_roots;
      if (v < tcb->stack_base || v >= tcb->stack_top) {
        Fail(&c, &l, "stack-address root outside the stack:", v);
      }
    } else if (v == 0) {
      ++c.null_roots;
    } else if (IsBase(v)) {
      ++c.heap_roots;
      uint64_t h = reinterpret_cast<const uint64_t*>(v)[-1];
      if (!IsHeader(h)) {
        Fail(&c, &l, "heap root's word at base - 8 is not a header:", h);
        continue;
      }
      Mark(v);
    } else if (InDevMem(v)) {
      ++c.devmem_roots;
    } else if (RuntimeBlock(tcb, v) != nullptr) {
      // Pinned runtime memory (main's ThreadId, for one): valid, not
      // traced; counted only.
      ++c.runtime_roots;
#if defined(KRAKEN_LOS) && KRAKEN_LOS
    } else if (l.kind == kSccGcRootRoutineArg && ((v >= gHeapLo && v < HeapHi()) || LosHolds(v))) {
#else
    } else if (l.kind == kSccGcRootRoutineArg && v >= gHeapLo && v < HeapHi()) {
#endif
      // A slice handed to a routine: an address inside an object. Format 1
      // cannot say which object; the routine holds it only for the call.
      ++c.interior_args;
      Report(&c, "NOTE", &l, "routine argument inside an object, base unknown:", v);
    } else {
      Fail(&c, &l,
           v >= gHeapLo && v < HeapHi() ? "heap root inside the heap, not a base:"
                                        : "heap root outside the heap and runtime blocks:",
           v);
    }
  }
  if (r < 0) {
    ++c.errors;
    DisplayString("gcverify:   ERROR walk refused: ");
    DisplayString(it->error);
    DisplayString("\n");
  }
  int64_t n_frames = it->n_frames;
  if (KRAKEN_GC_VERIFY >= 4 && !kernel_caller) CompareChunked(&c, tcb, regs);
  KRAKEN_GC_ALLCPU_ROOTS(&c, kernel_caller) KRAKEN_GC_PEER_ROOTS(&c, tcb, kernel_caller)
  // 2. Mark.
  uint64_t t_mark = Cycles();
  Drain(&c);
  uint64_t t_scan = Cycles();
  // 3. The conservative scan: the unit's stack from its sp, and its
  // registers. Not for a kernel-code caller: with no unit frames nothing was
  // marked from roots, so every recorded base it holds would be a candidate
  // by construction, which shows no missed map or walk.
  if (kernel_caller) {
    DisplayString("gcverify:   NOTE kernel-code caller: candidate scan skipped\n");
  }
  for (uint64_t a = c.sp; !kernel_caller && a < tcb->stack_top; a += 8) {
    uint64_t v = KRAKEN_IRM_SCAN(*reinterpret_cast<const uint64_t*>(a));
    ++c.words;
    if (!IsBase(v)) continue; KRAKEN_GC_COLOUR1(*reinterpret_cast<const uint64_t*>(a))
    ++c.hits;
    if (!Marked(v)) Candidate(&c, it, a, -1, v);
  }
  for (int n = 0; !kernel_caller && n < 16; ++n) {  // the saved ones (SccGcVerifyAt)
    uint64_t v = KRAKEN_IRM(regs->gpr[n]);
    if (n == 4 || !IsBase(v)) continue;
    ++c.hits;
    if (!Marked(v)) Candidate(&c, it, 0, n, v);
  }
  // 4. The record against the heap: every recorded base's header in a region
  // that holds objects (HeapRegionState via IsHeap: a CPU's allocating or
  // allocated block, a run's regions). Read only; the table is the heap's.
  KRAKEN_RECLAIM_AT_COLLECTION(!kernel_caller, gMarks, gBases, gHeapLo) uint64_t recorded = 0, outside = 0;  // reclaim_x64.h: after the oracle's mark, before the record check
  for (uint64_t w = 0; w < gMapWords; ++w) {
    for (uint64_t m = OrdLoad64(&gBases[w]); m != 0; m &= m - 1) {
      uint64_t hdr = gHeapLo + 8 * (64 * w + __builtin_ctzll(m));
      ++recorded;
      if (!IsHeap(hdr)) {
        ++outside;
        Fail(&c, nullptr, "recorded base whose header is in no object region of the heap: base", hdr + 8);
      }
    }
  }
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  for (uint64_t w = 0; w < kLWords; ++w) {  // every recorded L slot Live (a release clears its bit first)
    for (uint64_t m = OrdLoad64(&gLBases[w]); m != 0; m &= m - 1) {
      unsigned j = 0;
      const uint64_t first = LosFirstOfSlot(64 * w + __builtin_ctzll(m), &j);
      ++recorded;
      if (HeapLosHeaderOf(first) == 0) {
        ++outside;
        Fail(&c, nullptr, "recorded L slot that is not Live: its first byte", first);
      }
    }
  }
#endif
  KRAKEN_GC_ALLCPU_COUNT(&c)
  uint64_t t_end = Cycles();
  gTotalErrors += c.errors;
  gTotalCandidates += c.candidates;
  // TCG's cycle counts depend on the image's layout (its softmmu TLB), so
  // they are not comparable across builds; under -icount shift=0 they
  // count guest instructions and are.
  DisplayString("gcverify:   cycles (TCG: not comparable across builds): walk ");
  if (timed) {
    PerFrame(walk_cycles, walk_frames);
    DisplayString(", walk with the pc cache ");
    PerFrame(cached_cycles, cached_frames);
  } else {
    DisplayString(kernel_caller ? "not timed (kernel-code caller)" : "not timed (more than 256 frames)");
  }
  DisplayString(", roots checked ");
  Dec(t_mark - t_exact);
  DisplayString(", mark ");
  Dec(t_scan - t_mark);
  DisplayString(", scan ");
  Dec(t_end - t_scan);
  DisplayString("\n");
  DisplayString("gcverify: #");
  Dec(gCollections);
  DisplayString(" pc +");
  Hex(regs->pc - c.text_start);
  DisplayString(" frames ");
  Dec(static_cast<uint64_t>(n_frames));
  DisplayString(" roots ");
  Dec(c.roots);
  DisplayString(" (heap ");
  Dec(c.heap_roots);
  DisplayString(", null ");
  Dec(c.null_roots);
  DisplayString(", stack ");
  Dec(c.stack_roots);
  DisplayString(", runtime ");
  Dec(c.runtime_roots);
  if (c.devmem_roots != 0) {
    DisplayString(", devmem ");
    Dec(c.devmem_roots);
  }
  if (c.interior_args != 0) {
    DisplayString(", interior args ");
    Dec(c.interior_args);
  }
  if (c.reg_roots != 0) {
    DisplayString(", regs ");
    Dec(c.reg_roots);
    DisplayString(" (");
    Dec(c.saved_reg_roots);
    DisplayString(" in save slots)");
  }
  if (c.pairs != 0) {
    DisplayString(", derived pairs ");
    Dec(c.pairs);
  }
  if (KRAKEN_GC_VERIFY == 2) {
    DisplayString(", dropped ");
    Dec(c.dropped);
  }
  DisplayString(") marked ");
  Dec(c.objects);
  DisplayString(" objects ");
  Dec(c.bytes);
  if (c.devmem_trace != 0) {
    DisplayString(" (devmem trace words ");
    Dec(c.devmem_trace);
    DisplayString(")");
  }
  DisplayString(" of S's ");
  Dec(HeapHi() - gHeapLo);  // S's mapped part: every CPU's blocks and runs (no counter says what is handed out)
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  DisplayString(" bytes, L objects ");
  Dec(gLMarked);
  DisplayString("; scan ");
#else
  DisplayString(" bytes; scan ");
#endif
  Dec(c.words);
  DisplayString(" words, hits ");
  Dec(c.hits);
  DisplayString(", candidates ");
  Dec(c.candidates);
  DisplayString("; errors ");
  Dec(c.errors);
  DisplayString("; totals: errors ");
  Dec(gTotalErrors);
  DisplayString(", candidates ");
  Dec(gTotalCandidates); KRAKEN_GC_COLOUR1_SUMMARY()
  DisplayString("\n");
  // The record (step 4), on its own line so the line above keeps its fields.
  DisplayString("gcverify: record: bases ");
  Dec(recorded);
  DisplayString(" (by CPU");
  for (uint32_t i = 0; i < kMaxCpus; ++i) {
    if (gRecorded[i] == 0) continue;
    DisplayString(" ");
    Dec(i);
    DisplayString(":");
    Dec(gRecorded[i]);
  }
  DisplayString("), outside the heap's object regions ");
  Dec(outside);
  DisplayString("\n");
  KRAKEN_GC_ALLCPU_SUMMARY()
}

/* A collection for the unit's call of the routine in slot `slot`, from
   the slot entry's record (tcb->gprs: the unit's callee-saved registers and
   its rsp, where [rsp] is its return address) and the routine's arguments.
   The walk's register block holds those registers and the arguments; the
   other caller-saved registers are dead across a call and stay 0. A
   collector that moved objects would rewrite register roots in the block;
   the callee-saved ones are copied back to tcb->gprs, which the slot entry
   reloads. */
static void SccGcVerifyAt(int slot, int nargs, const uint64_t* args) {
  const uint64_t rflags = GcLock();
  // GC_VERIFY_EVERY=N (build.sh): collect at every Nth call only.
  static uint64_t calls;
  if (++calls % KRAKEN_GC_VERIFY_EVERY != 0 && !KRAKEN_RECLAIM_DEMAND()) {  // GC_RECLAIM_TEST: or an armed list waits
    GcUnlock(rflags);
    return;
  }
  uint64_t self;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(self));  // SccTcb::self
  SccTcb* tcb = reinterpret_cast<SccTcb*>(self);
  GprBlock& g = tcb->gprs;
  SccGcThreadRegs regs = {};  // a local: each collection its own (a static was shared by every CPU)
  regs.gpr[3] = g.rbx;
  regs.gpr[5] = g.rbp;
  regs.gpr[12] = g.r12;
  regs.gpr[13] = g.r13;
  regs.gpr[14] = g.r14;
  regs.gpr[15] = g.r15;
  regs.pc = *reinterpret_cast<const uint64_t*>(g.rsp);
  regs.gpr[4] = g.rsp + 8;  // sp after the return
  static const int kArgRegs[6] = {7, 6, 2, 1, 8, 9};  // rdi rsi rdx rcx r8 r9
  for (int i = 0; i < nargs; ++i) regs.gpr[kArgRegs[i]] = args[i];
#if defined(KRAKEN_GC_VERIFY_KNEG) && KRAKEN_GC_VERIFY_KNEG == 1
  // GC_VERIFY_KNEG=unit_pc (build.sh, a negative control): the first
  // collection for a unit thread gets a pc in the kernel's image, which the
  // walk must refuse (the kernel-caller skip in Collect is not for it).
  static bool kneg_done;
  if (!kneg_done && tcb->kernel_code == 0) {
    kneg_done = true;
    regs.pc = reinterpret_cast<uint64_t>(&SccGcVerifyAlloc);
  }
#endif
  regs.blocked = true;
  regs.routine = slot == kSccRtAlloc ? "scc_rt_alloc" : "scc_rt_print";
  regs.routine_slot = slot;
  regs.routine_args = nargs;
  Collect(tcb, &regs);
  g.rbx = regs.gpr[3];
  g.rbp = regs.gpr[5];
  g.r12 = regs.gpr[12];
  g.r13 = regs.gpr[13];
  g.r14 = regs.gpr[14];
  g.r15 = regs.gpr[15];
  GcUnlock(rflags);
}

KRAKEN_SCC_ABI uint64_t SccGcVerifyAlloc(uint64_t h, uint64_t k, uint64_t u) {
  const uint64_t args[3] = {h, k, u};
  SccGcVerifyAt(kSccRtAlloc, 3, args);
  uint64_t base = SccRtAlloc(h, k, u);
  // Every CPU's object is recorded (off the BSP only a kernel-code caller
  // gets here, GcLock); GC_VERIFY_ALLCPU=2, the negative control, records
  // the BSP's only.
#if defined(KRAKEN_GC_VERIFY_ALLCPU) && KRAKEN_GC_VERIFY_ALLCPU == 2
  if (ThisCpuIndex() == gHeapCpu)
#endif
    NoteAlloc(KRAKEN_IRM(base)); KRAKEN_GC_KALLOC_SEEN()
  return base;
}

KRAKEN_SCC_ABI void SccGcVerifyPrint(const uint8_t* p, uint64_t n) {
  const uint64_t args[2] = {reinterpret_cast<uint64_t>(p), n};
  SccGcVerifyAt(kSccRtPrint, 2, args);
  SccRtPrint(p, n);
}

/* A collection at morestack's call of scc_rt_grow(fp, need) (gcmark_x64.h):
   fp is morestack's frame pointer, whose record holds the grow stub's frame
   pointer and the return address into the stub (scc_rt_morestack: pushq
   %rbp; movq %rsp, %rbp; ...; call scc_rt_grow). The thread counts as
   blocked in a routine called from the stub: the walk's first frame is the
   stub's call entry at that return address, with the stub's fp (the blocked
   case, at a grow stub's entry). Morestack itself has no root. Called by SccGcVerifyGrowEntry
   on the kernel stack, with the unit's callee-saved registers in tcb->gprs. */
extern "C" KRAKEN_SCC_ABI void SccGcVerifyGrow(uint64_t fp) {
  const uint64_t rflags = GcLock();
  uint64_t self;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(self));  // SccTcb::self
  SccTcb* tcb = reinterpret_cast<SccTcb*>(self);
  GprBlock& g = tcb->gprs;
  SccGcThreadRegs regs = {};  // a local: each collection its own (a static was shared by every CPU)
  regs.gpr[3] = g.rbx;
  regs.gpr[12] = g.r12;
  regs.gpr[13] = g.r13;
  regs.gpr[14] = g.r14;
  regs.gpr[15] = g.r15;
  const uint64_t* rec = reinterpret_cast<const uint64_t*>(fp);
  regs.gpr[5] = rec[0];   // the stub's fp
  regs.pc = rec[1];       // the return address into the stub
  regs.gpr[4] = fp + 16;  // sp in the stub after morestack returns
  regs.blocked = true;
  regs.routine = "scc_rt_morestack (scc_rt_grow)";
  regs.routine_slot = kSccRtGrow;
  regs.routine_args = 0;  // morestack's arguments are no roots
  Collect(tcb, &regs);
  g.rbx = regs.gpr[3];
  g.r12 = regs.gpr[12];
  g.r13 = regs.gpr[13];
  g.r14 = regs.gpr[14];
  g.r15 = regs.gpr[15];
  GcUnlock(rflags);
}

/* Breakpoint collections (gcmark_x64.h): GC_VERIFY_BP (build.sh) lists text
   offsets of the unit, KRAKEN_GC_BP_SITES. SccGcBpInstall puts an int3 at
   each before the unit runs (text is read-only, so under DisableWriteProtection,
   KRAKEN_UNIT_TEXT_WRITE) and points the IDT's vector 3 at SccGcBpEntry. A hit
   collects for the thread running at the site's pc (the trap case: not
   blocked, the trap frame's registers, sp and pc), on the interrupt stack
   (IST 1: SccGcBpInstall moves vector 3 there from the exceptions' IST 5),
   then puts the byte back (read back: "restored") and resumes there: each site fires once. */
#ifndef KRAKEN_GC_BP_SITES
#define KRAKEN_GC_BP_SITES
#endif
static const uint64_t kBpSites[] = {KRAKEN_GC_BP_SITES};
static constexpr int kBpN = sizeof(kBpSites) / sizeof(kBpSites[0]);
static uint64_t gBpAddr[kBpN > 0 ? kBpN : 1];
static uint8_t gBpByte[kBpN > 0 ? kBpN : 1];

extern InterruptDescriptor64* gLongModeIDT;  // stub_x64.cc
extern "C" void SccGcBpEntry();

extern "C" void SccGcBpInstall() {
  if (kBpN == 0) return;
  SccGcUnit u;
  if (SccGcFindUnit(gRawUnitCode.code_lo, &u) != 0) {
    DisplayString("gcverify: breakpoints: the unit's tables are refused; none planted\n");
    return;
  }
  for (int i = 0; i < kBpN; ++i) {
    uint8_t* a = reinterpret_cast<uint8_t*>(u.text_start + kBpSites[i]);
    gBpAddr[i] = reinterpret_cast<uint64_t>(a);
    gBpByte[i] = *a;
    { KRAKEN_UNIT_TEXT_WRITE *reinterpret_cast<volatile uint8_t*>(a) = 0xcc; }  // int3 (UNIT_PERMS: text is read-only)
    DisplayString("gcverify: breakpoint planted at text+");
    Hex(kBpSites[i]);
    DisplayString("\n");
  }
  uint64_t h = reinterpret_cast<uint64_t>(&SccGcBpEntry);
  InterruptDescriptor64& d = gLongModeIDT[3];
  d.offset_1 = h & 0xffff;
  d.offset_2 = (h >> 16) & 0xffff;
  d.offset_3 = static_cast<uint32_t>(h >> 32);
  // A collection needs the 128 KiB IST 1, not the exceptions' 16 KiB IST 5
  // (stub_x64.cc, kExceptionIst). Interrupts are off on entry (an interrupt
  // gate) and the breakpoint is reached only in unit code, never inside an
  // interrupt handler, so nothing on IST 1 is overwritten.
  d.ist = 1;
}

/* A breakpoint hit (SccGcBpEntry): g holds the 16 general registers in
   their numbering (g[4] unused), frame the CPU's frame (rip after the int3,
   cs, rflags, rsp, ss). Collects at the site, puts its byte back and moves
   rip back onto it. An int3 at no site halts. */
static void BpRestored(uint64_t pc, int i) {  // the byte read back after the restore
  if (*reinterpret_cast<volatile uint8_t*>(pc) != gBpByte[i]) {
    DisplayString("gcverify: breakpoint NOT restored at text+");
    Hex(kBpSites[i]);
    DisplayString("\n");
    halt_forever();
  }
  DisplayString("gcverify: breakpoint restored at text+");
  Hex(kBpSites[i]);
  DisplayString("\n");
}

extern "C" KRAKEN_SCC_ABI void SccGcBpHit(uint64_t* g, uint64_t* frame) {
  uint64_t pc = frame[0] - 1;
  int i = 0;
  while (i < kBpN && gBpAddr[i] != pc) ++i;
  if (i == kBpN) {
    DisplayString("gcverify: int3 at no breakpoint site: ");
    Hex(pc);
    DisplayString("\n");
    halt_forever();
  }
  { KRAKEN_UNIT_TEXT_WRITE *reinterpret_cast<volatile uint8_t*>(pc) = gBpByte[i]; } BpRestored(pc, i);
  frame[0] = pc;
  const uint64_t rflags = GcLock();
  uint64_t self;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(self));  // SccTcb::self
  SccTcb* tcb = reinterpret_cast<SccTcb*>(self);
  SccGcThreadRegs regs = {};  // a local: each collection its own (a static was shared by every CPU)
  for (int n = 0; n < 16; ++n) regs.gpr[n] = g[n];
  regs.gpr[4] = frame[3];
  regs.pc = pc;
  regs.blocked = false;
  DisplayString("gcverify: breakpoint at text+");
  Hex(kBpSites[i]);
  DisplayString(" sp ");
  Hex(frame[3]);
  DisplayString(" fp ");
  Hex(g[5]);
  DisplayString("\n");
  Collect(tcb, &regs);
  for (int n = 0; n < 16; ++n) {
    if (n != 4) g[n] = regs.gpr[n];
  }
  GcUnlock(rflags);
}

/* Vector 3 under GC_VERIFY_BP, on IST 1 (SccGcBpInstall; interrupts off): the general
   registers pushed in reverse numbering so that rsp points at g[0], then
   SccGcBpHit(g, frame) on a 16-aligned stack, and back with iretq. */
__asm__(".text\n"
        ".globl SccGcBpEntry\nSccGcBpEntry:\n"
        "  pushq %r15\n  pushq %r14\n  pushq %r13\n  pushq %r12\n"
        "  pushq %r11\n  pushq %r10\n  pushq %r9\n  pushq %r8\n"
        "  pushq %rdi\n  pushq %rsi\n  pushq %rbp\n  pushq $0\n"
        "  pushq %rbx\n  pushq %rdx\n  pushq %rcx\n  pushq %rax\n"
        "  movq %rsp, %rdi\n  leaq 128(%rsp), %rsi\n"
        "  movq %rsp, %rbx\n  andq $-16, %rsp\n"
        "  callq SccGcBpHit\n"
        "  movq %rbx, %rsp\n"
        "  popq %rax\n  popq %rcx\n  popq %rdx\n  popq %rbx\n  addq $8, %rsp\n"
        "  popq %rbp\n  popq %rsi\n  popq %rdi\n  popq %r8\n  popq %r9\n"
        "  popq %r10\n  popq %r11\n  popq %r12\n  popq %r13\n  popq %r14\n  popq %r15\n"
        "  iretq\n");

/* Slot 10's table word under GC_VERIFY: as a slot entry (runtime_x64.cc,
   SccKabiEntry<n>), store the unit's callee-saved registers and rsp in the
   TCB's block and call SccGcVerifyGrow(fp) from the kernel stack's top,
   keeping fp and need; then go back to the unit's stack, reload the
   registers and jump to SccRtGrow with the unit's arguments as they were. */
__asm__(".text\n"
        ".globl SccGcVerifyGrowEntry\nSccGcVerifyGrowEntry:\n"
        KRAKEN_KABI_GUARD(10)
        "  movq %rbx, %fs:184\n  movq %rbp, %fs:208\n  movq %r12, %fs:256\n"
        "  movq %r13, %fs:264\n  movq %r14, %fs:272\n  movq %r15, %fs:280\n"
        "  movq %rsp, %fs:216\n  movq %gs:0, %rsp\n"
        "  pushq %rdi\n  pushq %rsi\n"
        "  callq SccGcVerifyGrow\n"
        "  popq %rsi\n  popq %rdi\n"
        "  movq %fs:216, %rsp\n"
        "  movq %fs:184, %rbx\n  movq %fs:208, %rbp\n  movq %fs:256, %r12\n"
        "  movq %fs:264, %r13\n  movq %fs:272, %r14\n  movq %fs:280, %r15\n"
        "  jmp SccRtGrow\n");

#if defined(KRAKEN_COLOURS) && KRAKEN_COLOURS
/* The colour1 check (runtime_x64.h, KRAKEN_GC_COLOUR1), for every root and
   trace word the walk finds: a heap base (a recorded one, once its colour
   is stripped) and a ThreadId (a TCB of the slot window, runtime_x64.cc,
   ThreadIdOf) carry exactly one colour bit; anything else (null, device
   memory, the start block, record words, code) none. Every ThreadId counts
   in tid. An upper-half word has no colour bits. A routine's
   argument is not checked: the walk sees the kernel's copy, which the slot
   entry has already stripped (runtime_x64.h, KRAKEN_KABI_REFS_<n>). Each word
   of the unit's own stack that the conservative scan finds to be a base is
   checked too: the unit holds only the references it was given, coloured.
   The saved registers are not: they include the stripped arguments. The first
   eight failures are printed; the running counts follow each collection's
   line, on a line of their own. */
#if (defined(KRAKEN_COLOUR_NEG) && KRAKEN_COLOUR_NEG == 2) || (defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS)
#include "domain_x64.h"  // DomHandleOf, DomRoot, DomIsHandleWord (here, so no earlier line moves)
#endif
static uint64_t gColour1Checked, gColour1Bad, gColour1Heap, gColour1Tid;
void SccGcColour1(uint64_t raw) {
#if defined(KRAKEN_COLOUR_NEG) && KRAKEN_COLOUR_NEG == 2
  /* COLOUR_NEG=handle (a test build): before the first word, once, the root
     domain's handle bare and with two colour bits, both of which colour1 must
     count bad (a handle carries exactly one). Their lines stand on their own. */
  static bool handle_done;
  if (!handle_done) {
    handle_done = true;
    SccGcColour1(DomHandleOf(DomRoot())); SccGcColour1(DomHandleOf(DomRoot()) | (uint64_t{3} << kColourShift));
  }
#endif
  if (raw == 0) return;
  uint64_t c = (raw >> 47) == 0 ? raw & kColourMask : 0;
  uint64_t a = (raw >> 47) == 0 ? raw & ~kColourMask : raw;
  bool tcb = a >= kSlotWindowBase && a < kSlotWindowBase + kSlotWindowBytes &&
             (a - kSlotWindowBase) % kSlotStride == kTcbPrefix;
  bool want_one = ((raw >> 47) == 0 && (IsBase(a) KRAKEN_GC_HANDLE_OR(raw))) || tcb;  // a handle: in the heap bucket
  bool one = c != 0 && (c & (c - 1)) == 0;
  ++gColour1Checked;
  if (tcb) ++gColour1Tid; else if (want_one) ++gColour1Heap;
  if (want_one == one && (want_one || c == 0)) return;
  if (++gColour1Bad <= 8) {
    DisplayString(want_one ? KRAKEN_GC_HANDLE_FAIL_TEXT(raw) "gcverify: colour1 FAIL: a heap reference or ThreadId without exactly one colour bit: "
                           : "gcverify: colour1 FAIL: a word that is not a heap reference with a colour: ");
    Hex(raw);
    DisplayString("\n");
  }
}
void SccGcColour1Summary() {
  DisplayString("\ngcverify: colour1: checked ");
  Dec(gColour1Checked);
  DisplayString(" (heap ");
  Dec(gColour1Heap);
  DisplayString(", tid ");
  Dec(gColour1Tid);
  DisplayString(", none ");
  Dec(gColour1Checked - gColour1Heap - gColour1Tid);
  DisplayString("), bad ");
  Dec(gColour1Bad);
  uint64_t checked, bad, dispatches;
  PhaseThreadsCount(&checked, &bad, &dispatches);
  DisplayString("\ngcverify: colour phase: threads checked ");
  Dec(checked);
  DisplayString(", bad ");
  Dec(bad);
  DisplayString(", dispatches checked ");
  Dec(dispatches);
}
#endif

/* GC_VERIFY's one-CPU rule (thread_x64.h, KRAKEN_GC_ONE_CPU, in Resume): a
   collection walks only the thread that calls it, while the others are
   stopped (the single-thread premise, gcmark_x64.h). A unit thread (not kernel_code)
   dispatched on any other CPU breaks it, so it is refused here, before it
   runs (the bitmaps cover every CPU's allocations: that is not the reason). Kernel self-test
   threads may run anywhere: their collections skip the walk. A unit thread
   here is any thread with kernel_code 0, i.e. whose entry is not in the
   kernel's image (runtime_x64.cc, scc_rt_spawn), so a kernel thread started
   at an entry outside the image counts as one too and is refused (fails
   closed). The BSP is the CPU with is_bsp set (stub_x64.cc), not index 0
   by assumption. */
void SccGcUnitDispatch(const Cpu& c, const SccTcb* t) {
  if (t->kernel_code == 0 && !c.is_bsp) {
    PANIC("gcverify: a unit thread dispatched on a CPU other than the BSP (GC_VERIFY needs every unit thread on one CPU: --smp 1)");
  }
}

#if defined(KRAKEN_GC_VERIFY_ALLCPU) && KRAKEN_GC_VERIFY_ALLCPU
/* GC_VERIFY_ALLCPU's jobs (above, AllCpuRoots): one per AP, then the BSP
   waits for all of them (SccGcApFirst is the hook's name, KRAKEN_GC_AP_FIRST;
   build.sh refuses ALLCPU with APFIRST). */
#include "ord_x64.h"     // OrdLoad64, OrdStore64
#include "thread_x64.h"  // TestThreadOn
extern "C" uint32_t gCpuCount;  // stub_x64.cc: the CPUs started
static uint64_t gAllJobs;       // jobs finished (each adds one under gAllJobsLock)
static uint32_t gAllJobsLock;
static void AllCpuJob() {
  using AllocFn = KRAKEN_SCC_ABI uint64_t (*)(uint64_t, uint64_t, uint64_t);
  const AllocFn alloc = reinterpret_cast<AllocFn>(const_cast<void*>(gKabi.routine[kSccRtAlloc]));
  // One trace word and no scalar word: header tag 111, m = 1, len 1; 16 bytes.
  const uint64_t h = kHeaderTag | uint64_t{1} << kHeaderMShift;
  uint64_t prev = 0;
  for (uint64_t n = 0; n < kAllCpuChain; ++n) {
    const uint64_t base = alloc(h, 1, 1);
    reinterpret_cast<uint64_t*>(KRAKEN_IRM(base) - 16)[0] = prev;
    prev = base;
  }
  OrdStore64(&gAllHead[ThisCpuIndex()], prev);
  const uint64_t fl = SpinAcquireIrq32(&gAllJobsLock);
  OrdStore64(&gAllJobs, OrdLoad64(&gAllJobs) + 1);
  SpinReleaseIrq32(&gAllJobsLock, fl);
}
void SccGcApFirst() {
  uint32_t asked = 0;
  for (uint32_t i = 0; i < gCpuCount && i < kMaxCpus; ++i) {
    if (gCpus[i].is_bsp) continue;
    TestThreadOn(i, &AllCpuJob);
    ++asked;
  }
  while (OrdLoad64(&gAllJobs) != asked) cpu_relax();
  DisplayString("gcverify:   NOTE ALLCPU: chains of ");
  Dec(kAllCpuChain);
  DisplayString(" objects allocated on ");
  Dec(asked);
  DisplayString(" APs before the unit starts\n");
}
#endif

#if defined(KRAKEN_GC_VERIFY_APFIRST) && KRAKEN_GC_VERIFY_APFIRST
/* GC_VERIFY_APFIRST=1 (build.sh; a test build): before the unit's thread
   starts (SmpTestJobsStart, KRAKEN_GC_AP_FIRST), a kernel thread on CPU 1
   (TestThreadOn) calls scc_rt_alloc, so the first collection, which sets
   up the bitmaps, is a kernel-code caller's on an AP. The bitmaps must
   still cover the BSP's slab: the unit's collections on the BSP that
   follow run clean (bitmaps taken from the first caller's CPU would refuse
   them, or miss the unit's heap). */
#include "ord_x64.h"     // OrdLoad64, OrdStore64
#include "thread_x64.h"  // TestThreadOn
static uint64_t gApFirstDone;
static void ApFirstJob() {
  using AllocFn = KRAKEN_SCC_ABI uint64_t (*)(uint64_t, uint64_t, uint64_t);
  const uint64_t base =
      reinterpret_cast<AllocFn>(const_cast<void*>(gKabi.routine[kSccRtAlloc]))(1 | 7 << 8, 1, 4);
  DisplayString("gcverify:   NOTE APFIRST: a kernel caller on CPU ");
  Dec(ThisCpuIndex());
  DisplayString(" collected first; heap CPU ");
  Dec(gHeapCpu);
  DisplayString(", collections ");
  Dec(gCollections);
  DisplayString("; its object at ");
  Hex(base);
  DisplayString(" (recorded)\n");
  OrdStore64(&gApFirstDone, 1);
}
void SccGcApFirst() {
  TestThreadOn(1, &ApFirstJob);
  while (OrdLoad64(&gApFirstDone) == 0) cpu_relax();
}
#endif

#if defined(KRAKEN_GC_VERIFY_ALLTHREADS) && KRAKEN_GC_VERIFY_ALLTHREADS
/* GC_VERIFY_ALLTHREADS=1 (build.sh, with GC_RECLAIM_TEST=1): the oracle walks every unit thread, not
   the collector's alone, so reclaim releases after a spawn (reclaim_x64.h: the gate reads
   SccGcOracleIncomplete instead of the spawn count).

   Why no other CPU has to be stopped: under GC_VERIFY every unit thread runs on the BSP
   (SccGcUnitDispatch PANICs otherwise) and a collection holds the BSP from GcLock to GcUnlock with
   interrupts masked; the release (KRAKEN_RECLAIM_AT_COLLECTION, in Collect) is inside that section.
   So no unit thread runs, stores, spawns, exits or allocates between the first walk and the last
   release. Kernel threads on other CPUs do not hold unit references, except a kernel_code thread
   that allocated through scc_rt_alloc (SccGcKAllocNote): while one is live, the cycle is refused.

   The peers: every slot below SlotWindowMark (slots are never reused, windows_x64.h), each put in
   exactly one class, and the classes must add up to the slots (PANIC otherwise):
   - self (the %fs:0 TCB; walked by Collect itself), kernel_code (not walked: no unit maps),
     Allocated/Init (no roots yet: spawn writes them), Exited, Killed (DOMAINS is refused by build.sh);
   - Runnable or Blocked, by saved kind: AtCall and AtYield are walked as blocked at their call (the
     registers the slot entry saved; morestack's two calls as SccGcVerifyGrow builds them); a drive's
     stop (Preempted with drive bit 0) is walked from every saved register (SccGcRegsFromTcb);
     Preempted mid-block has no exact maps: refused (cause mid_block); Full (never run) is not walked,
     its roots are its spawn argument registers.
   - A unit thread Preempted at a pc in the kernel's image is impossible (ThreadPreemptCheck preempts
     a unit thread only on its own stack, outside the kernel's image): PANIC. So a peer is never
     stopped between SccRtAlloc's return and NoteAlloc: it yields at the routine's return, with the
     recorded base in rax.
   The peers' roots are checked as Collect checks the collector's (a copy of its loop body, with the
   stack-address test against the peer's own stack). Strict roots first (the walks and the line
   closures' env), then a drain and a copy of the bitmap (gStrict), then the conservative words: a
   never-run thread's argument registers and a yielded thread's results, marked when they are a
   recorded base, as the marker greys them (GreySpawnArgs and the yield results, marker_roots_x64.cc),
   so a scalar that equals a base is live to both. The register builder is this file's own; nothing
   here calls the marker.
   A collection with any walk refused or root failed (Collection::errors, the collector's included) is
   incomplete too (cause errors): the oracle may lack the roots past the failure.
   ALLTHREADS_NEG=self_only (a test build): the peers and line closures are not walked, and the cycle
   is still complete: the control that shows the peer walk is what catches a marker that drops a
   peer's root. */
#include "line_x64.h"  // LineSlotAt, LineSlotCount
extern "C" uint64_t SlotWindowMark();  // ord_x64.asm

constexpr uint64_t kAtMidBlock = 1, kAtKernelAlloc = 2, kAtErrors = 4;  // causes: reclaim's mask bits kGateWords + 1, + 2, + 3
constexpr uint64_t kKAllocSlots = 64;
static uint64_t gKAlloc[kKAllocSlots];  // kernel_code TCBs that allocated (Cas64 into a 0 slot)
static uint64_t gKAllocFull;           // a kernel_code allocator found no slot: every cycle refused
static uint64_t gAtIncomplete;         // this collection's causes (GcLock's holder writes it)
static uint64_t* gStrict;              // gMarks after the strict roots, before the conservative words
static SccGcRootIter gPeerIter;

struct AtCounts {
  uint64_t collections, complete, incomplete, mid_block, kernel_alloc, errors;  // per collection
  uint64_t slots, self, kernel, noroots, exited, killed, walked, cons, refused;  // the last collection
  uint64_t full_marked, full_other, yield_marked, yield_other, line_envs, morestack, peer_walks;  // running
};
static AtCounts gAt;

void SccGcKAllocNote() {
  uint64_t self;
  __asm__ volatile("movq %%fs:0, %0" : "=r"(self));  // SccTcb::self
  if (reinterpret_cast<const SccTcb*>(self)->kernel_code == 0) return;
  for (uint64_t i = 0; i < kKAllocSlots; ++i) {
    const uint64_t w = OrdLoad64(&gKAlloc[i]);
    if (w == self) return;
    if (w == 0 && (Cas64(&gKAlloc[i], 0, self) == 0 || OrdLoad64(&gKAlloc[i]) == self)) return;
  }
  OrdStore64(&gKAllocFull, 1);
}

uint64_t SccGcOracleIncomplete() { return gAtIncomplete; }
uint64_t SccGcOracleStrictWord(uint64_t w) { return gStrict != nullptr ? gStrict[w] : ~uint64_t{0}; }

static bool AtLive(uint64_t st) {
  return st == kThreadInit || st == kThreadRunnable || st == kThreadRunning || st == kThreadBlocked;
}

// The return address of one of morestack's two calls (gctab_x64.cc's template: call grow at +10,
// call release at +27, ret at +33 = ms_ret), in a unit with stack growth.
static bool AtMorestackCall(uint64_t pc) {
  SccGcUnit u = {};
  if (SccGcFindUnit(pc, &u) < 0 || u.ms_start == 0) return false;
  return pc == u.ms_start + 15 || pc == u.ms_ret - 1;
}

// A thread left at a routine call or at a yield at its return: the slot entry saved its callee-saved
// registers and rsp, which points at the return address (as SccGcVerifyAt builds the collector's).
static void AtCallRegs(const SccTcb* t, SccGcThreadRegs* r) {
  *r = {};
  const GprBlock& g = t->gprs;
  r->gpr[3] = g.rbx;
  r->gpr[5] = g.rbp;
  r->gpr[12] = g.r12;
  r->gpr[13] = g.r13;
  r->gpr[14] = g.r14;
  r->gpr[15] = g.r15;
  r->pc = *reinterpret_cast<const uint64_t*>(g.rsp);
  r->gpr[4] = g.rsp + 8;
  r->blocked = true;
  if (AtMorestackCall(r->pc)) {  // blocked in a routine called from the grow stub (SccGcVerifyGrow)
    const uint64_t* rec = reinterpret_cast<const uint64_t*>(g.rbp);
    r->gpr[5] = rec[0];
    r->pc = rec[1];
    r->gpr[4] = g.rbp + 16;
    ++gAt.morestack;
  }
}

// One heap word that must be null, a recorded base, device memory or a runtime block (Collect's rules).
static void AtStrictWord(Collection* c, const SccTcb* t, const SccGcRootLoc* l, uint64_t raw) {
  const uint64_t v = KRAKEN_IRM(raw);
  if (v == 0) {
    ++c->null_roots;
  } else if (IsBase(v)) {
    ++c->heap_roots;
    const uint64_t h = reinterpret_cast<const uint64_t*>(v)[-1];
    if (!IsHeader(h)) {
      Fail(c, l, "peer: heap root's word at base - 8 is not a header:", h);
      return;
    }
    Mark(v);
  } else if (InDevMem(v)) {
    ++c->devmem_roots;
  } else if (RuntimeBlock(t, v) != nullptr) {
    ++c->runtime_roots;
  } else {
    Fail(c, l,
         v >= gHeapLo && v < HeapHi() ? "peer: heap root inside the heap, not a base:"
                                      : "peer: heap root outside the heap and runtime blocks:",
         v);
  }
}

static void AtWalk(Collection* c, const SccTcb* t, SccGcThreadRegs* regs) {
  SccGcRootIter* it = &gPeerIter;
  it->ignore_saves = false;
  it->pc_cache = false;
  ++gAt.peer_walks;
  int r = KRAKEN_GC_ROOTS_BEGIN(it, t, regs);  // DOMAINS: it reads frame pairs (gcmark_x64.h)
  SccGcRootLoc l;
  while (r >= 0 && (r = SccGcRootsNext(it, &l)) > 0) {
    KRAKEN_GC_FRAME_EVENT(r, c, it)  // DOMAINS: the frame's pairs, then on (gcmark_x64.h)
    if (l.kind == kSccGcRootVector) {
      Fail(c, &l, "peer: vector-register root (no vector registers are saved):", 0);
      continue;
    }
    if (l.rl_done) {
      Fail(c, &l, "peer: a register root already dealt with, in a whole walk:", 0);
      continue;
    }
    if (l.kind == kSccGcRootDerived) {
      CheckDerived(c, l);
      continue;
    }
    if (l.kind == kSccGcRootReg) {
      ++c->reg_roots;
      if (l.where < &regs->gpr[0] || l.where >= &regs->gpr[16]) ++c->saved_reg_roots;
    }
    ++c->roots;
    if (l.tag == 1) {
      const uint64_t v = KRAKEN_IRM(*l.where);
      ++c->stack_roots;
      if (v < t->stack_base || v >= t->stack_top) Fail(c, &l, "peer: stack-address root outside its stack:", v);
      continue;
    }
    AtStrictWord(c, t, &l, *l.where);  // a routine argument is never listed: no routine is given
  }
  if (r < 0) {
    ++c->errors;
    DisplayString("gcverify:   ERROR peer walk refused: ");
    DisplayString(it->error);
    DisplayString("\n");
  }
}

// A conservative word: marked if it is a recorded base with a header, else only counted.
static void AtConsWord(uint64_t raw, uint64_t* marked, uint64_t* other) {
  const uint64_t v = KRAKEN_IRM(raw);
  if (v != 0 && IsBase(v) && IsHeader(reinterpret_cast<const uint64_t*>(v)[-1])) {
    Mark(v);
    ++*marked;
  } else {
    ++*other;
  }
}

static const SccTcb* AtSlot(uint64_t a) { return reinterpret_cast<const SccTcb*>(a + kTcbPrefix); }

void SccGcPeerRoots(Collection* c, const SccTcb* self, bool kernel_caller) {
  gAtIncomplete = 0;
  if (kernel_caller) return;  // no release follows a kernel-code caller's collection
  // SideMapSlot PANICs on a slot of another size (sidemap_x64.cc); it never returns 0.
  if (gStrict == nullptr) gStrict = reinterpret_cast<uint64_t*>(SideMapSlot(kSmGcStrict, (gMapWords * 8 + 4095) / 4096));
  ++gAt.collections;
  AtCounts n = {};
  const uint64_t hi = SlotWindowMark();
  // Pass 1: classify every slot; walk the walkable peers (strict roots).
  for (uint64_t a = kSlotWindowBase; a < hi; a += kSlotStride) {
    const SccTcb* t = AtSlot(a);
    ++n.slots;
    if (t == self) {
      ++n.self;
      continue;
    }
    if (t->kernel_code != 0) {
      ++n.kernel;
      continue;
    }
    const uint64_t st = OrdLoad64(reinterpret_cast<const uint64_t*>(&t->state));
    if (st == 0 || st == kThreadAllocated || st == kThreadInit) {
      ++n.noroots;
      continue;
    }
    if (st == kThreadExited) {
      ++n.exited;
      continue;
    }
    if (st == kThreadKilled) {
      ++n.killed;
      continue;
    }
    if (st == kThreadRunning) PANIC("gcverify: allthreads: a unit thread other than the collector is running");
    if (st != kThreadRunnable && st != kThreadBlocked) PANIC("gcverify: allthreads: a unit thread in an unknown state");
    SccGcThreadRegs regs = {};
    switch (t->saved) {
      case kSavedAtCall:
      case kSavedAtYield:
        ++n.walked;
#if !defined(KRAKEN_GC_ALLTHREADS_NEG) || KRAKEN_GC_ALLTHREADS_NEG != 1
        AtCallRegs(t, &regs);
        AtWalk(c, t, &regs); KRAKEN_GC_AT_RESULTS(c, t)  // DOMAINS: a yield's result pairs (gcmark_x64.h)
#endif
        break;
      case kSavedPreempted:
        SccGcRegsFromTcb(t, &regs);
        if (InKernelImage(regs.pc)) PANIC("gcverify: allthreads: a unit thread preempted in the kernel's image");
        if ((t->drive_flags & 1) == 0) {  // mid-block: no exact maps
          ++n.refused;
          gAtIncomplete |= kAtMidBlock;
          break;
        }
        ++n.walked;
#if !defined(KRAKEN_GC_ALLTHREADS_NEG) || KRAKEN_GC_ALLTHREADS_NEG != 1
        AtWalk(c, t, &regs);
#endif
        break;
      case kSavedFull:
        KRAKEN_GC_AT_FULL(c, t, regs, n)  // DOMAINS: walked from its entry at rip (gcmark_x64.h)
        break;
      default:
        PANIC("gcverify: allthreads: a stopped unit thread with no saved context");
    }
  }
  if (n.slots != n.self + n.kernel + n.noroots + n.exited + n.killed + n.walked + n.cons + n.refused) {
    PANIC("gcverify: allthreads: the slot classes do not add up");
  }
#if !defined(KRAKEN_GC_ALLTHREADS_NEG) || KRAKEN_GC_ALLTHREADS_NEG != 1
  // The line closures' env (one 16-byte load, as LineEntry reads it): strict.
  for (uint64_t i = 0, n = LineSlotCount(); i < n; ++i) {
    LineSlot* s = LineSlotAt(i);
    if (s == nullptr) break;
    uint64_t code = 0, env = 0;
    Load16(reinterpret_cast<uint64_t>(s->closure), &code, &env);
    if (code == 0) continue;
    ++gAt.line_envs;
    AtStrictWord(c, nullptr, nullptr, env);
  }
#endif
  // A live kernel_code thread that allocated may hold a unit object only on its stack.
  for (uint64_t i = 0; i < kKAllocSlots; ++i) {
    const uint64_t w = OrdLoad64(&gKAlloc[i]);
    if (w != 0 && AtLive(OrdLoad64(reinterpret_cast<const uint64_t*>(&reinterpret_cast<const SccTcb*>(w)->state)))) {
      gAtIncomplete |= kAtKernelAlloc;
    }
  }
  if (OrdLoad64(&gKAllocFull) != 0) gAtIncomplete |= kAtKernelAlloc;
  // A refused walk or a failed root (the collector's, a peer's or a line env's) may have left roots
  // unmarked: fail closed, nothing is released after it.
  if (c->errors != 0) gAtIncomplete |= kAtErrors;
#if defined(KRAKEN_GC_ALLTHREADS_NEG) && KRAKEN_GC_ALLTHREADS_NEG == 1
  gAtIncomplete = 0;  // self_only: the refusal is lifted though the peers were not walked
#endif
  // The strict marks drained and copied; then the conservative words.
  Drain(c);
  for (uint64_t i = 0; i < gMapWords; ++i) gStrict[i] = gMarks[i];
#if !defined(KRAKEN_GC_ALLTHREADS_NEG) || KRAKEN_GC_ALLTHREADS_NEG != 1
  for (uint64_t a = kSlotWindowBase; a < hi; a += kSlotStride) {
    const SccTcb* t = AtSlot(a);
    if (t == self || t->kernel_code != 0) continue;
    const uint64_t st = OrdLoad64(reinterpret_cast<const uint64_t*>(&t->state));
    if (st != kThreadRunnable && st != kThreadBlocked) continue;
    const GprBlock& g = t->gprs; KRAKEN_GC_AT_CONS(t)  // DOMAINS: what the strict walk did not take
    if (t->saved == kSavedFull) {
      const uint64_t w[6] = {g.rdi, g.rsi, g.rdx, g.rcx, g.r8, g.r9};
      for (uint64_t v : w) AtConsWord(v, &gAt.full_marked, &gAt.full_other);
    } else if (t->saved == kSavedAtYield) {
      const uint64_t w[3] = {g.rax, g.rdx, g.rcx};
      for (uint64_t v : w) AtConsWord(v, &gAt.yield_marked, &gAt.yield_other);
    }
  }
#endif
  if (gAtIncomplete != 0) {
    ++gAt.incomplete;
    if ((gAtIncomplete & kAtMidBlock) != 0) ++gAt.mid_block;
    if ((gAtIncomplete & kAtKernelAlloc) != 0) ++gAt.kernel_alloc;
    if ((gAtIncomplete & kAtErrors) != 0) ++gAt.errors;
  } else {
    ++gAt.complete;
  }
  gAt.slots = n.slots, gAt.self = n.self, gAt.kernel = n.kernel, gAt.noroots = n.noroots;
  gAt.exited = n.exited, gAt.killed = n.killed, gAt.walked = n.walked, gAt.cons = n.cons, gAt.refused = n.refused;
  const uint64_t line[] = {n.slots,  n.self,   n.kernel, n.noroots, n.exited, n.killed, n.walked, n.cons, n.refused,
                           gAt.collections, gAt.complete, gAt.incomplete, gAt.mid_block, gAt.kernel_alloc, gAt.errors,
                           gAt.full_marked, gAt.full_other, gAt.yield_marked, gAt.yield_other, gAt.line_envs};
  static const char* const kLabels[] = {
      "gcverify:   allthreads: slots ", " = self ", " + kernel ", " + noroots ", " + exited ", " + killed ",
      " + walked ", " + conservative ", " + refused ", "; collections ", " (complete ", ", incomplete ",
      ": mid_block ", ", kernel_alloc ", ", errors ", "); full words marked ", " other ", ", yield words marked ", " other ",
      ", line envs "};
  for (uint64_t i = 0; i < sizeof(line) / sizeof(line[0]); ++i) {
    DisplayString(kLabels[i]);
    Dec(line[i]);
  }
  KRAKEN_GC_DOM_REPORT() DisplayString("\n");
}
#endif

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
/* The oracle's pair classification (gcmark_x64.h), its own copy of the barrier's order. */
#include "domain_x64.h"  // DomInRecordSpace, DomRecordOfName, DomDeadAtStart, DomCycleStarts, kDomNicheMask
#if defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK
#include "heal_x64.h"  // heal_mark_x64.h: HealMarkSetOfColour, HealMarkSet::cstart
#include "runtime_x64.h"  // gGcPhase
#endif
static uint64_t gDomLive, gDomDead, gDomLast;
static uint64_t gDomFpLive, gDomFpDeadScoped, gDomFpDead, gDomFpNull;  // the oracle's frame pairs
static uint64_t gDomStart;  // this collection's start (GcLock's holder writes it)
/* Once per collection, under GcLock: the start of the heal set whose colour is the phase colour (one
   load of the phase word), the leaf's start for every heal the published colour serves. No unit
   thread runs while the collection holds the BSP, so no heal reads another start meanwhile. No set
   for the colour: 0, so no name is dead (every pair target followed: an over-mark). Without the
   marker: DomCycleStarts(). */
void SccGcDomStartNow() {
#if defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK
  const HealMarkSet* const s = HealMarkSetOfColour(HealLoad64(&gGcPhase) & kColourMask);
  gDomStart = s != nullptr ? HealLoad64(&s->cstart) : 0;
#else
  gDomStart = DomCycleStarts();
#endif
}
static uint64_t GcDomStart() { return gDomStart; }
uint64_t SccGcDomPair(Collection* c, uint64_t b, uint64_t j, uint64_t trace, uint64_t t0) {
  if ((t0 >> 47) != 0 || !DomInRecordSpace(t0 & ~kDomNicheMask & ~kColourMask)) return 0;
  if (DomIsHandleWord(t0)) return 1;  // a domain handle: one trace word, a name edge (colour1 judged it)
  if (j + 1 >= trace) {  // a name with no target word after it: no scc-dom layout makes one (malformed)
    ++gDomLast;
    Fail(c, nullptr, "a record-space trace word that is the object's last (a pair with no target): object", b);
    return 1;
  }
  const DomRecord* r = DomRecordOfName(t0 & ~kColourMask);
  if (r == nullptr) {
    Fail(c, nullptr, "a record-space trace word that is no record's name: object", b);
    return 2;
  }
  if (DomDeadAtStart(r, GcDomStart())) {  // the dead test before the target is read
    ++gDomDead;
    return 2;
  }
  ++gDomLive;
  const uint64_t t1 = reinterpret_cast<const uint64_t*>(b - 16)[-static_cast<int64_t>(j + 1)], t = KRAKEN_IRM(t1);
  if (t == 0) return 2;
  KRAKEN_GC_COLOUR1(t1)
  if (!IsBase(t)) {
    Fail(c, nullptr, "a live pair's target is not a recorded base: object", b);
    return 2;
  }
  Mark(t);
  return 2;
}
void SccGcDomReport() {
  DisplayString("; dom pairs live ");
  Dec(gDomLive);
  DisplayString(" dead ");
  Dec(gDomDead);
  DisplayString(" no target ");
  Dec(gDomLast);
  DisplayString("; frame pairs live ");
  Dec(gDomFpLive);
  DisplayString(" dead scoped ");
  Dec(gDomFpDeadScoped);
  DisplayString(" dead ");
  Dec(gDomFpDead);
  DisplayString(", null ");
  Dec(gDomFpNull);
}
/* The oracle's frame pairs (gcmark_x64.h, KRAKEN_GC_FRAME_EVENT; the collector's own walk and the
   all-thread peer walk) and a yield's result pairs (SccGcAtResults): its own copy of the order, as
   SccGcDomPair has for a heap pair. A null pair (name 0): its target word read as a plain root word
   (an over-mark if it is a base, conservative). Otherwise the name must be an allocated record's
   (a Fail if not); its dead test comes before the target is read; live, or dead and SCOPED: the
   target is marked, and must be 0 or a recorded base (a Fail if not); dead and not SCOPED: the
   target is not read. */
static void AtDomPair(Collection* c, const uint64_t* name_where, const uint64_t* target_where, bool scoped) {
  const uint64_t name = *name_where;
  if (name == 0) {
    ++gDomFpNull;
    const uint64_t v = KRAKEN_IRM(*target_where);
    if (v != 0 && IsBase(v)) Mark(v);
    return;
  }
  if ((name >> 47) != 0 || !DomInRecordSpace(name & ~kDomNicheMask & ~kColourMask)) {
    Fail(c, nullptr, "a frame pair's name word is not in record space: name", name);
    return;
  }
  const DomRecord* r = DomRecordOfName(name & ~kColourMask);
  if (r == nullptr) {
    Fail(c, nullptr, "a frame pair's name is no record's name: name", name);
    return;
  }
  if (DomDeadAtStart(r, GcDomStart())) {  // the dead test before the target is read
    KRAKEN_GC_DEAD_PAIR_TARGET(*target_where) if (!scoped) {
      ++gDomFpDead;
      KRAKEN_GC_VERIFY_DOM_NEG1_RETURN
    }
    KRAKEN_GC_VERIFY_DOM_NEG1_IF_SCOPED ++gDomFpDeadScoped;
  } else {
    ++gDomFpLive;
  }
  const uint64_t t1 = *target_where, t = KRAKEN_IRM(t1);
  if (t == 0) return;
  KRAKEN_GC_COLOUR1(t1)
  if (!IsBase(t)) {
    Fail(c, nullptr, "a followed frame pair's target is not a recorded base: target", t);
    return;
  }
  Mark(t);
}

int SccGcDomFramePairs(Collection* c, SccGcRootIter* it) {
  const uint64_t n = SccGcRootsFramePairCount(it);
  for (uint64_t i = 0; i < n; ++i) {
    SccGcPairLoc p;
    if (SccGcRootsFramePair(it, i, &p) < 0) return kSccGcWalkRefused;
    if (p.skipped) continue;
    AtDomPair(c, p.name_where, p.target_where, p.scoped);
  }
  return kSccGcRootsFrame;
}

#if defined(KRAKEN_GC_VERIFY_ALLTHREADS) && KRAKEN_GC_VERIFY_ALLTHREADS
/* The all-thread peer walk's yield results (gcmark_x64.h KRAKEN_GC_AT_RESULTS/KRAKEN_GC_AT_CONS, used only in
   GC_VERIFY_ALLTHREADS's walk above; their conservative words count in its gAt). */
/* The call entry a thread yielded at a routine's return was called from (the return address at its saved
   rsp), or nullptr: none, refused, or a return into morestack (grow and release return no pair). */
static const SccGcMapEntry* AtYieldEntry(const SccTcb* t, SccGcUnit* u) {
  const uint64_t ra = *reinterpret_cast<const uint64_t*>(t->gprs.rsp);
  const SccGcMapEntry* e = nullptr;
  bool so = false;
  if (SccGcFindUnit(ra, u) < 0 || (u->ms_start != 0 && (ra == u->ms_start + 15 || ra == u->ms_ret - 1))) {
    return nullptr;
  }
  return SccGcChooseEntry(u, ra, kSccGcBlockedInRoutine, &e, &so) == 1 ? e : nullptr;
}

/* A yielded thread's result pairs (rax, rcx, rdx: root-word registers 0-2): the registers that the call
   entry's pairs with both words there name; with c, each such pair classified and its target marked as a
   frame pair's (AtDomPair). An entry whose records are refused lists none here (its peer walk refuses). */
static uint64_t AtResultPairs(Collection* c, const SccTcb* t) {
  SccGcUnit u = {};
  const SccGcMapEntry* e = AtYieldEntry(t, &u);
  uint64_t n = 0;
  const int64_t* w = nullptr;
  if (e == nullptr || SccGcEntryPairs(&u, e, &n, &w) != 0) return 0;
  const uint64_t* const res[3] = {&t->gprs.rax, &t->gprs.rcx, &t->gprs.rdx};
  uint64_t taken = 0;
  for (uint64_t i = 0; i < n; ++i) {
    SccGcRootWord a, b;
    SccGcDecodeRoot(w[2 * i], &a);
    SccGcDecodeRoot(w[2 * i + 1], &b);
    if (a.is_slot || b.is_slot || !a.reg_ok || !b.reg_ok || a.reg < 0 || a.reg > 2 || b.reg < 0 || b.reg > 2) continue;
    taken |= (uint64_t{1} << a.reg) | (uint64_t{1} << b.reg);
    if (c != nullptr) AtDomPair(c, res[a.reg], res[b.reg], a.tag != 0);
  }
  return taken;
}

void SccGcAtResults(Collection* c, const SccTcb* t) {
  if (t->saved == kSavedAtYield) AtResultPairs(c, t);
}

bool SccGcAtConsDom(const SccTcb* t) {
  if (t->saved == kSavedFull) return true;  // walked strictly from its entry (KRAKEN_GC_AT_FULL)
  if (t->saved != kSavedAtYield) return false;
  const uint64_t taken = AtResultPairs(nullptr, t);
  const uint64_t w[3] = {t->gprs.rax, t->gprs.rcx, t->gprs.rdx};
  for (uint64_t i = 0; i < 3; ++i) {
    if (((taken >> i) & 1) == 0) AtConsWord(w[i], &gAt.yield_marked, &gAt.yield_other);
  }
  return true;
}
#endif  // KRAKEN_GC_VERIFY_ALLTHREADS
#endif
#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
bool SccGcHandleWord(uint64_t w) { return DomIsHandleWord(w); }
#endif
