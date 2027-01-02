#!/usr/bin/env bash
# The window start under QEMU (x64): links the stage R-a unit as
# rtl_irq_test.sh does, builds the image with it and RAW_UNIT_START=fnpkg
# (no TSC_CHECK_TEST: a window start has no rate word, so nothing gates it
# on the TSC), and runs fnpkg_test.py with
# tools/rtldev. Builds .lake/efi/x64/ with the unit in it: rebuild without
# RAW_UNIT for the other tests.
#
# RTL_IRQ=msix and RAW_UNIT_LINES=1 go to build.sh and fnpkg_test.py.
#
# Usage: RTLDEV=<rtldev binary> KRAKEN_QEMU_DIR=<dir> [RTL_IRQ=msix] \
#          [RAW_UNIT_LINES=1] runtime/efi/fnpkg_test.sh [CASE...]
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../.." && pwd)
: "${RTLDEV:?set RTLDEV to a built tools/rtldev (build/rtldev)}"
OUT=$ROOT/.lake/fnpkg
python3 "$HERE/fnpkg_test.py" --socket-check "$OUT/runs" "$@"
mkdir -p "$OUT"
as -o "$OUT/rtl_a.o" "$ROOT/Scc/Test/rtl/board/rtl_a_x64.s"
# The unit link script of record (Scc/Test/rtl/board/raw.ld, the compiler's
# pinned copy: .scc_kabi first in the writable segment); refuse any other.
RAW_LD=$ROOT/Scc/Test/rtl/board/raw.ld
echo "40b9cd3c8dae028936045b94bd8f8a19  $RAW_LD" | md5sum -c --quiet - ||
  { echo "$0: $RAW_LD is not the pinned link script" >&2; exit 1; }
ld -static -T "$RAW_LD" -z max-page-size=65536 -z noexecstack \
  -o "$OUT/rtl_a" "$OUT/rtl_a.o"
NOCOLLECT_TEST=1 RAW_UNIT=$OUT/rtl_a RAW_UNIT_START=fnpkg bash "$ROOT/runtime/efi/build.sh" x64
python3 "$HERE/fnpkg_test.py" "$RTLDEV" "$ROOT/.lake/efi" "$OUT/runs" "$@"
