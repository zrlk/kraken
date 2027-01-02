// Kraken EFI stub, x86-64: the collector's side maps from 2 MiB frames (sidemap_x64.h).

#include "sidemap_x64.h"

#if KRAKEN_SIDEMAP
#include "debug.h"
#include "frame_alloc_x64.h"  // kFrameBytes, FramesFree
#include "heap_x64.h"         // HeapMappedFor, HeapMappedBytes, kBlockBytes
#include "ord_x64.h"          // ZeroPages
#include "smp_ord_x64.h"      // Cas64, OrdLoad64
#include "x64.h"              // rdtsc, kMaxCpus
#if defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK
#include "heal_x64.h"  // kHealLogEntries, kHealCpus, HealLogEntry
#endif

namespace {

constexpr uint64_t kPg = 4096;
uint64_t Pages(uint64_t bytes) { return (bytes + kPg - 1) / kPg; }

const char* const kNames[kSmCount] = {"gc bases", "gc marks", "gc strict", "heal", "grey done",
                                      "mark bits", "mark live", "group gen", "term marks", "reclaim",
#if defined(KRAKEN_LOS) && KRAKEN_LOS
                                      "los",
#endif
                                      KRAKEN_SIDEMAP_MARKQ_NAME};
uint64_t gBase[kSmCount], gPagesOf[kSmCount], gTaken[kSmCount];
uint64_t gPool = 0, gPoolPages = 0, gFramesTaken = 0, gSizedS = 0, gZeroTicks = 0;
uint64_t gHealUsed = 0;  // pages of the heal slot carved so far (BSP, HealMarkSetup only)

// The pages of each slot this image compiles: each term is its site's own request, written here
// next to each other so that they can be read against the sites.
void Size(uint64_t s, uint32_t cpus) {
  const uint64_t map = Pages(s / 64);  // one bit per word of S, as each bitmap site computes it
  const uint64_t groups = s / kBlockBytes;
  const uint64_t grp = Pages(groups * 8);  // one word per group
  (void)map;
  (void)grp;
  (void)cpus; KRAKEN_SIDEMAP_MARKQ_PAGES(s, cpus)
#if defined(KRAKEN_GC_VERIFY) && KRAKEN_GC_VERIFY
  gPagesOf[kSmGcBases] = map;  // gcmark_x64.cc HeapInit: (gMapWords * 8 + 4095) / 4096
  gPagesOf[kSmGcMarks] = map;
#if defined(KRAKEN_GC_VERIFY_ALLTHREADS) && KRAKEN_GC_VERIFY_ALLTHREADS
  gPagesOf[kSmGcStrict] = map;  // gcmark_x64.cc, the strict copy
#endif
#endif
#if defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK
  // heal_mark_x64.cc HealMarkSetup, call by call: ythr, then each set's grey and logs, then both marks.
  // The heal's mark mode may be compiled without the marker (DOM_SELFTEST=7 with COLOURS=1).
  const uint64_t log = Pages(kHealLogEntries * sizeof(HealLogEntry));
  const uint64_t setup_cpus = cpus < kHealCpus ? cpus : kHealCpus;
  gPagesOf[kSmHeal] = grp + 2 * (map + setup_cpus * log) + 2 * map;
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  gPagesOf[kSmHeal] += Pages(kLosSlots * 8) + 2 * 2 * Pages((kLosSlots + 63) / 64 * 8);  // L: lyoung, then each set's lmarks and lgrey
#endif
#endif
#if defined(KRAKEN_MARKER) && KRAKEN_MARKER
#if defined(KRAKEN_HEAL_MARK) && KRAKEN_HEAL_MARK
  gPagesOf[kSmGreyDone] = map;  // marker_heal_x64.cc MarkHealInit
#else
  gPagesOf[kSmMarkBits] = map;  // marker_x64.cc MarkBitmapInit
#endif
  gPagesOf[kSmMarkLive] = grp;  // marker_x64.cc MarkBitmapInit
  gPagesOf[kSmGroupGen] = grp;  // marker_colour_x64.cc MarkColourInit
#if (defined(KRAKEN_GC_RECLAIM_TEST) && KRAKEN_GC_RECLAIM_TEST) || (defined(KRAKEN_GC_RECLAIM) && KRAKEN_GC_RECLAIM)
#if defined(KRAKEN_GC_VERIFY_ALLTHREADS) && KRAKEN_GC_VERIFY_ALLTHREADS == 2
  gPagesOf[kSmTermMarks] = map;  // reclaim_x64.cc ReclaimAuditTerm: groups x (kBlockBytes / 512) words
#endif
  gPagesOf[kSmReclaim] = Pages(3 * 2 * groups * 4 + (groups + 63) / 64 * 8);  // reclaim_x64.cc Tables
#endif
#endif
#if defined(KRAKEN_LOS) && KRAKEN_LOS
  gPagesOf[kSmLos] = LosTablePagesFor(uint64_t{KRAKEN_HEAP_MB} << 20);  // heap_x64.cc HeapSetup: L's slot tables
#endif
#if defined(KRAKEN_SIDEMAP_NEG) && KRAKEN_SIDEMAP_NEG == 1  // SIDEMAP_NEG=short: one slot a page short
  if (gPagesOf[kSmGreyDone] != 0) --gPagesOf[kSmGreyDone]; else if (gPagesOf[kSmMarkLive] != 0) --gPagesOf[kSmMarkLive];
#endif
}

}  // namespace

void SideMapInit(uint64_t heap_bytes, uint32_t cpus) {
  if (gPool != 0) PANIC("sidemap: SideMapInit twice");
  gSizedS = HeapMappedFor(heap_bytes, cpus);
  Size(gSizedS, cpus);
  for (uint32_t i = 0; i < kSmCount; ++i) gPoolPages += gPagesOf[i];
  if (gPoolPages == 0) return;
  const uint64_t n = (gPoolPages * kPg + kFrameBytes - 1) / kFrameBytes;
#if defined(KRAKEN_SIDEMAP_NEG) && KRAKEN_SIDEMAP_NEG == 2  // SIDEMAP_NEG=norun: the run take refused
  const uint64_t pa = 0;
#else
  const uint64_t pa = FrameAllocRunPermanent(n);
#endif
  if (pa == 0) {
    DisplayString("sidemap: no run of ");
    DisplayUint64(n);
    DisplayString(" frames in one block for ");
    DisplayUint64(gPoolPages * kPg);
    DisplayString(" bytes; free frames ");
    DisplayUint64(FramesFree());
    DisplayString("\n");
    PANIC("sidemap: no run of frames for the collector's side maps");
  }
  const uint64_t t0 = rdtsc();
  ZeroPages(reinterpret_cast<void*>(pa), n * (kFrameBytes / kPg));
  gZeroTicks = rdtsc() - t0;
  gPool = pa;
  gFramesTaken = n;
  uint64_t at = pa;
  for (uint32_t i = 0; i < kSmCount; ++i) {
    gBase[i] = gPagesOf[i] != 0 ? at : 0;
    at += gPagesOf[i] * kPg;
  }
  DisplayString("sidemap: ");
  DisplayUint64(gPoolPages * kPg);
  DisplayString(" bytes for S ");
  DisplayUint64(gSizedS);
  DisplayString(" and ");
  DisplayUint64(cpus);
  DisplayString(" CPUs, in ");
  DisplayUint64(n);
  DisplayString(" frames at ");
  DisplayUint64(pa);
  DisplayString("-");
  DisplayUint64(pa + n * kFrameBytes);
  DisplayString(", zeroed in ");
  DisplayUint64(gZeroTicks);
  DisplayString(" ticks\n");
}

void SideMapCheck() {
  if (gPoolPages != 0 && HeapMappedBytes() != gSizedS) PANIC("sidemap: S is not the S the pool was sized for");
}

uint64_t SideMapSlot(SideMapId id, uint64_t pages) {
  if (id >= kSmCount || gPagesOf[id] == 0 || gBase[id] == 0) PANIC("sidemap: a slot this image did not size");
  if (pages != gPagesOf[id]) {
    DisplayString("sidemap: slot ");
    DisplayString(kNames[id]);
    DisplayString(" asked ");
    DisplayUint64(pages);
    DisplayString(" pages, sized ");
    DisplayUint64(gPagesOf[id]);
    DisplayString("\n");
    PANIC("sidemap: a slot asked for another size than it was sized for");
  }
  if (Cas64(&gTaken[id], 0, 1) != 0) PANIC("sidemap: a slot taken twice");
  return gBase[id];
}

uint64_t SideMapHeal(uint64_t pages) {
  if (gPagesOf[kSmHeal] == 0 || gBase[kSmHeal] == 0) PANIC("sidemap: the heal slot is not sized");
  if (pages > gPagesOf[kSmHeal] - gHealUsed) {
    DisplayString("sidemap: slot heal asked ");
    DisplayUint64(pages);
    DisplayString(" pages, left ");
    DisplayUint64(gPagesOf[kSmHeal] - gHealUsed);
    DisplayString("\n");
    PANIC("sidemap: the heal slot overrun");
  }
  const uint64_t a = gBase[kSmHeal] + gHealUsed * kPg;
  gHealUsed += pages;
  OrdStore64(&gTaken[kSmHeal], 1);
  return a;
}

void SideMapReport() {
  for (uint32_t i = 0; i < kSmCount; ++i) {
    if (gPagesOf[i] == 0) continue;
    DisplayString("sidemap: slot ");
    DisplayString(kNames[i]);
    DisplayString(" bytes ");
    DisplayUint64(gPagesOf[i] * kPg);
    if (i == kSmHeal) {
      DisplayString(" used ");
      DisplayUint64(gHealUsed * kPg);
    }
    DisplayString(OrdLoad64(&gTaken[i]) != 0 ? " taken\n" : " untaken\n");
  }
}
#endif
