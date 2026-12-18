#!/usr/bin/env bash
# Assembles and links the board unit of the USB storage runs (B-U5 large reads, B-U6 FAT walk) from
# the committed text in this directory, into $OUT/bu6.unit, and prints its md5. The text is scc's
# output for the xHCI test unit xhc_q3.u with its storage steps on, HID off: mscOn, mscBig and fatOn
# each get a new body `ret 1` (the old one kept under the name mscOnOff, mscBigOff, fatOnOff), by the
# edits the unit's QEMU script makes for FAT=<layout>:<type>:
#   scc --host raw --start fnpkg --arch x64 -I Scc/Test/ping -I Scc/Test/rtl -I Scc/Test/xhc/q2 -o bu6_x64.s xhc_q3_bu6.u
# One image runs the unit's small reads (Q-5), then the two large reads into a lent buffer (Q-5b),
# then the read-only FAT walk of five files (Q-6). Every command it sends is INQUIRY, TEST UNIT READY,
# REQUEST SENSE, READ CAPACITY(10) or READ(10) (scan_nowrite.sh checks this on the text and its source).
# With SCC=<scc>, UNIT=<that xhc_q3_bu6.u> and SRCROOT=<the tree that holds the unit's imports> set,
# the text is first recompiled that way in SRCROOT and compared (stops on a difference).
# Run from the repository root. Then build the image in a runtime checkout with
#   RAW_UNIT=$OUT/bu6.unit RAW_UNIT_START=fnpkg RAW_UNIT_LINES=1 TIMER_LINE_US=1000 \
#   FNPKG_FUNCTION=00:14.0 runtime/efi/build.sh x64
# (every x64 image is SMP; THREADS_SMP must be unset).
set -euo pipefail
D=Scc/Test/xhc/q3/board
[ -n "${OUT:-}" ] || { echo "usage: OUT=DIR [SCC=scc UNIT=xhc_q3_bu6.u SRCROOT=DIR] $0 (set OUT to the output directory)" >&2; exit 2; }
mkdir -p "$OUT/bu6"
if [ -n "${SCC:-}" ]; then
  : "${UNIT:?set UNIT with SCC}" "${SRCROOT:?set SRCROOT with SCC}"
  OUTA=$(cd "$OUT" && pwd)
  (cd "$SRCROOT" && "$SCC" --host raw --start fnpkg --arch x64 -I Scc/Test/ping -I Scc/Test/rtl -I Scc/Test/xhc/q2 \
    -o "$OUTA/bu6.s" "$UNIT" 2>/dev/null)
  cmp -s "$OUT/bu6.s" "$D/bu6_x64.s" || { echo "bu6: $SCC's text differs from $D/bu6_x64.s" >&2; exit 1; }
fi
# The object is named u.o in a directory of its own: ld records the object's name in the unit's
# symbol table, so the name is part of the unit's bytes.
as -o "$OUT/bu6/u.o" "$D/bu6_x64.s"
ld -static -T Scc/Test/elf/raw.ld -z max-page-size=65536 -z noexecstack -o "$OUT/bu6.unit" "$OUT/bu6/u.o"
echo "bu6 $(md5sum < "$OUT/bu6.unit" | cut -c1-32)"
