#!/usr/bin/env bash
# The RTL8168's message interrupts under QEMU (x64): links the stage R-a unit
# (Scc/Test/rtl/board/rtl_a_x64.s, the committed scc text) as Scc/Test/elf.sh
# links hello1rawx64, builds the image with it and RAW_UNIT_START=rtl8168,
# and runs rtl_irq_test.py with tools/rtldev (not in this tree: give its
# binary). Builds .lake/efi/x64/ with the unit in it: rebuild without
# RAW_UNIT for the other tests.
#
# RTL_IRQ=msix builds the image with MSI-X (build.sh) and checks that
# instead; the default is msi. RAW_UNIT_LINES=1 builds it with the
# RTL8168's interrupt as a line and runs the lines case only.
# IR_SELFTEST=2 builds the forge image (.lake/efi/x64-irforge/) and runs
# the forge case only.
#
# The image is built with TSC_CHECK_TEST=1 (build.sh): QEMU's TCG does not
# offer the invariant TSC flag, and without it the stub hands the RTL8168
# unit no TSC rate and does not start it. A test image only; the board
# images (Scc/Test/rtl/Makefile) never set it.
#
# Usage: RTLDEV=<rtldev binary> KRAKEN_QEMU_DIR=<dir> [RTL_IRQ=msix] \
#          runtime/efi/rtl_irq_test.sh [CASE...]
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../.." && pwd)
: "${RTLDEV:?set RTLDEV to a built tools/rtldev (build/rtldev)}"
OUT=$ROOT/.lake/rtl-irq
python3 "$HERE/rtl_irq_test.py" --socket-check "$OUT/runs" "$@"
mkdir -p "$OUT"
as -o "$OUT/rtl_a.o" "$ROOT/Scc/Test/rtl/board/rtl_a_x64.s"
# The unit link script of record (Scc/Test/rtl/board/raw.ld, the compiler's
# pinned copy: .scc_kabi first in the writable segment); refuse any other.
RAW_LD=$ROOT/Scc/Test/rtl/board/raw.ld
echo "40b9cd3c8dae028936045b94bd8f8a19  $RAW_LD" | md5sum -c --quiet - ||
  { echo "$0: $RAW_LD is not the pinned link script" >&2; exit 1; }
ld -static -T "$RAW_LD" -z max-page-size=65536 -z noexecstack \
  -o "$OUT/rtl_a" "$OUT/rtl_a.o"
NOCOLLECT_TEST=1 TSC_CHECK_TEST=1 RAW_UNIT=$OUT/rtl_a RAW_UNIT_START=rtl8168 bash "$ROOT/runtime/efi/build.sh" x64
python3 "$HERE/rtl_irq_test.py" "$RTLDEV" "$ROOT/.lake/efi" "$OUT/runs" "$@"
