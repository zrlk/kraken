#!/usr/bin/env bash
# The park test (x64, QEMU): park5.w, a raw unit whose main thread parks five
# times (scc_rt_park), runs on an image whose BSP timer interrupt unparks it
# every PARK_TEST_TICKS ticks (build.sh); qemu_smoke.py must see the unit
# exit with status 0 and the stub's line "park: calls 6, ...", which also
# gives the spurious wakes (wakes that found no permit). The count is the boot CPU's: the unit's 5 parks and the stack trimmer's first park (a kernel thread homed there, stack_x64.cc StackTrimmerMain).
#
# park5_x64.s is `scc --host raw -o park5_x64.s park5.w` of the compiler of
# the next release (17 routine slots on x86-64); it is linked here as
# Scc/Test/elf.sh links hello1rawx64. Needs as and ld, what build.sh needs,
# and KRAKEN_QEMU_DIR for qemu_smoke.py. Builds .lake/efi/x64/ with the
# unit in it: rebuild without RAW_UNIT for the other tests.
#
# Usage: runtime/efi/park/run.sh [TICKS]   (default 50)
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../../.." && pwd)
OUT=$ROOT/.lake/park
mkdir -p "$OUT"
as -o "$OUT/park5.o" "$HERE/park5_x64.s"
# The unit link script of record (Scc/Test/rtl/board/raw.ld, the compiler's
# pinned copy: .scc_kabi first in the writable segment); refuse any other.
RAW_LD=$ROOT/Scc/Test/rtl/board/raw.ld
echo "40b9cd3c8dae028936045b94bd8f8a19  $RAW_LD" | md5sum -c --quiet - ||
  { echo "$0: $RAW_LD is not the pinned link script" >&2; exit 1; }
ld -static -T "$RAW_LD" -z max-page-size=65536 -z noexecstack \
  -o "$OUT/park5" "$OUT/park5.o"
# A test unit on the image that collects nothing (build.sh's NOCOLLECT_TEST recipe; the default image collects).
NOCOLLECT_TEST=1 RAW_UNIT=$OUT/park5 PARK_TEST_TICKS=${1:-50} bash "$ROOT/runtime/efi/build.sh" x64
python3 "$ROOT/runtime/efi/qemu_smoke.py" x64 --nocollect-test --unit-out '' --park-calls 6
