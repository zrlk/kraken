/* Host test of the teardown order (stub/unit_teardown_x64.h):
   bus mastering off, then the IOTLB flush, then page reuse; every other order
   is refused. Build and run: runtime/efi/test/unit_teardown_test.sh. With
   -DUNIT_TEARDOWN_MUTANT the reuse check only asks for bus mastering off (the
   gap this order closes), and the test must fail. */
#include <stdio.h>

#include "../stub/unit_teardown_x64.h"

#ifdef UNIT_TEARDOWN_MUTANT
static bool MayReuse(TeardownStep at) { return at != TeardownStep::kRunning; }
#else
static bool MayReuse(TeardownStep at) { return TeardownMayReusePages(at); }
#endif

static int failures = 0;
static void Check(bool ok, const char* what) {
  printf("%s %s\n", ok ? "ok  " : "FAIL", what);
  if (!ok) ++failures;
}

int main() {
  using S = TeardownStep;
  S at = S::kRunning;
  Check(!MayReuse(at), "a running unit's pages are not reused");
  Check(!TeardownAdvance(&at, S::kIotlbFlushed) && at == S::kRunning,
        "the IOTLB flush before bus mastering off is refused, nothing changed");
  Check(TeardownAdvance(&at, S::kBusMasteringOff) && at == S::kBusMasteringOff,
        "bus mastering off");
  Check(!MayReuse(at), "bus mastering off alone does not allow reuse");
  Check(!TeardownAdvance(&at, S::kBusMasteringOff), "bus mastering off twice is refused");
  Check(TeardownAdvance(&at, S::kIotlbFlushed) && at == S::kIotlbFlushed, "then the IOTLB flush");
  Check(MayReuse(at), "then the pages may be reused");
  Check(!TeardownAdvance(&at, S::kBusMasteringOff) && at == S::kIotlbFlushed,
        "no step back after the flush");
  printf("unit_teardown_test: %s (%d failing)\n", failures == 0 ? "ok" : "FAILED", failures);
  return failures == 0 ? 0 : 1;
}
