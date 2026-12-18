#!/usr/bin/env bash
# Assembles and links the board unit of the USB HID run from the committed text in this directory,
# into $OUT/bu4.unit, and prints its md5. The text is scc's output for the xHCI test
# unit xhc_q3.u with the HID step on at the board settings, mass storage off (mscOn 0): hidReps 8
# reports per interface, by the edit the unit's QEMU script makes for HID=<n> (a new body `ret 8`,
# the old one kept under the name hidRepsOff), and hidWaits 60 event waits per report (its body
# `ret 30` replaced by `ret 60`):
#   scc --host raw --start fnpkg --arch x64 -I Scc/Test/ping -I Scc/Test/rtl -I Scc/Test/xhc/q2 -o bu4_x64.s xhc_q3_board.u
# With SCC=<scc>, UNIT=<that xhc_q3_board.u> and SRCROOT=<the tree that holds the unit's imports> set,
# the text is first recompiled that way in SRCROOT and compared (stops on a difference).
# Run from the repository root. Then build the image in a runtime checkout with
#   RAW_UNIT=$OUT/bu4.unit RAW_UNIT_START=fnpkg RAW_UNIT_LINES=1 TIMER_LINE_US=1000 \
#   THREADS_SMP=0 FNPKG_FUNCTION=00:14.0 runtime/efi/build.sh x64
set -euo pipefail
D=Scc/Test/xhc/q3/board
[ -n "${OUT:-}" ] || { echo "usage: OUT=DIR [SCC=scc UNIT=xhc_q3_board.u SRCROOT=DIR] $0 (set OUT to the output directory)" >&2; exit 2; }
mkdir -p "$OUT/bu4"
if [ -n "${SCC:-}" ]; then
  : "${UNIT:?set UNIT with SCC}" "${SRCROOT:?set SRCROOT with SCC}"
  OUTA=$(cd "$OUT" && pwd)
  (cd "$SRCROOT" && "$SCC" --host raw --start fnpkg --arch x64 -I Scc/Test/ping -I Scc/Test/rtl -I Scc/Test/xhc/q2 \
    -o "$OUTA/bu4.s" "$UNIT" 2>/dev/null)
  cmp -s "$OUT/bu4.s" "$D/bu4_x64.s" || { echo "bu4: $SCC's text differs from $D/bu4_x64.s" >&2; exit 1; }
fi
# The object is named u.o in a directory of its own: ld records the object's name in the unit's
# symbol table, so the name is part of the unit's bytes.
as -o "$OUT/bu4/u.o" "$D/bu4_x64.s"
ld -static -T Scc/Test/elf/raw.ld -z max-page-size=65536 -z noexecstack -o "$OUT/bu4.unit" "$OUT/bu4/u.o"
echo "bu4 $(md5sum < "$OUT/bu4.unit" | cut -c1-32)"
