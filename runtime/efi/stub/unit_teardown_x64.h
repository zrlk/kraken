#ifndef KRAKEN_EFI_UNIT_TEARDOWN_X64_H_
#define KRAKEN_EFI_UNIT_TEARDOWN_X64_H_
/* The order of a unit's teardown, free of the kernel so that
   a host test can run it (runtime/efi/test/unit_teardown_test.sh).

   Before any page a dead unit's devices could reach is used again, three
   steps must have happened, in this order:
     1. bus mastering off for every function handed to the unit (no new
        request leaves the device);
     2. the IOMMU's IOTLB invalidated for the unit's domains, waited for
        (no cached translation of the unit's pages is left, and the
        requests already translated have drained);
     3. only then may the pages be handed to anyone else.
   A step out of order, or a reuse before step 2, is refused (false); the
   reuse check PANICs on it (AssertUnitPagesReusable, runtime_x64.cc), while
   HaltUnit ignores TeardownAdvance's result (it halts anyway). Today a
   unit's end halts the machine (HaltUnit) and no page is ever reused, so
   only step 1 happens and the reuse check is called by nothing; the unload
   path that units loaded and unloaded at run time need (open_item_unitgc)
   must record step 2 and pass the reuse check before it frees the unit's
   pages. */
#include <stdint.h>

enum class TeardownStep : uint32_t { kRunning = 0, kBusMasteringOff = 1, kIotlbFlushed = 2 };

/* Records step `next` after the unit is at `*at`: true (and *at = next) only
   for the next step in order, false (nothing changed) otherwise. */
inline bool TeardownAdvance(TeardownStep* at, TeardownStep next) {
  if (static_cast<uint32_t>(next) != static_cast<uint32_t>(*at) + 1) return false;
  *at = next;
  return true;
}

/* Whether the unit's pages may be used again: only after step 2. */
inline bool TeardownMayReusePages(TeardownStep at) { return at == TeardownStep::kIotlbFlushed; }

#endif  // KRAKEN_EFI_UNIT_TEARDOWN_X64_H_
