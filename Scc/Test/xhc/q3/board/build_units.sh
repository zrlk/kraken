#!/usr/bin/env bash
# Assembles and links the board units of the USB storage runs from the committed text in this
# directory and prints their md5s:
# - $OUT/bu4.unit from bu4_x64.s: the HID run's unit, scc's output for the same xhc_q3.u with the HID
#   step on at the board settings and mass storage off: hidReps gets a new body `ret 8` (the old one
#   kept as hidRepsOff, the edit the unit's QEMU script makes for HID=8) and hidWaits `ret 60`
#   instead of `ret 30`; mscOn 0, so the storage device is only enumerated. It runs before any
#   storage read, and asks for a mouse click (its prompt follows a mouse's "hidgo" line).
# - $OUT/bu6.unit from bu6_x64.s (large reads, FAT walk). The text is scc's
# output for the xHCI test unit xhc_q3.u with its storage steps on, HID off: mscOn, mscBig and fatOn
# each get a new body `ret 1` (the old one kept under the name mscOnOff, mscBigOff, fatOnOff), by the
# edits the unit's QEMU script makes for FAT=<layout>:<type>:
#   scc --host raw --start fnpkg --arch x64 -I Scc/Test/ping -I Scc/Test/rtl -I Scc/Test/xhc/q2 -o bu6_x64.s xhc_q3_bu6.u
# One image runs the unit's small reads, then the two large reads into a lent buffer,
# then the read-only FAT walk of five files, held still on the screen for 2 s before and after.
# Every command it sends is INQUIRY, TEST UNIT READY, REQUEST SENSE, READ CAPACITY(10) or READ(10)
# (scan_nowrite.sh checks this on the text and its source).
# With SCC=<scc>, UNIT=<that xhc_q3_bu6.u> and SRCROOT=<the tree that holds the unit's imports> set,
# bu6's text is first recompiled that way in SRCROOT and compared (stops on a difference); with
# UNIT4=<that HID copy, xhc_q3_board.u> also set, bu4's text likewise.
# Both units print every line as "usb: <tag> <hex>", first "usb: all numbers are hex" and last one
# line "KRAKEN USB SUMMARY: hid <n> storage <mscOn><mscBig><fatOn> unit ok" (or "unit FAIL err <code>").
# Run from the repository root. Then build the image in a runtime checkout with
#   RAW_UNIT=$OUT/bu6.unit (or bu4.unit) RAW_UNIT_START=fnpkg RAW_UNIT_LINES=1 TIMER_LINE_US=1000 \
#   FNPKG_FUNCTION=00:14.0 runtime/efi/build.sh x64
# (every x64 image is SMP; THREADS_SMP must be unset).
set -euo pipefail
D=Scc/Test/xhc/q3/board
[ -n "${OUT:-}" ] || { echo "usage: OUT=DIR [SCC=scc UNIT=xhc_q3_bu6.u SRCROOT=DIR] $0 (set OUT to the output directory)" >&2; exit 2; }
mkdir -p "$OUT/bu4" "$OUT/bu6"
if [ -n "${SCC:-}" ]; then
  : "${UNIT:?set UNIT with SCC}" "${SRCROOT:?set SRCROOT with SCC}"
  OUTA=$(cd "$OUT" && pwd)
  (cd "$SRCROOT" && "$SCC" --host raw --start fnpkg --arch x64 -I Scc/Test/ping -I Scc/Test/rtl -I Scc/Test/xhc/q2 \
    -o "$OUTA/bu6.s" "$UNIT" 2>/dev/null)
  cmp -s "$OUT/bu6.s" "$D/bu6_x64.s" || { echo "bu6: $SCC's text differs from $D/bu6_x64.s" >&2; exit 1; }
  if [ -n "${UNIT4:-}" ]; then
    (cd "$SRCROOT" && "$SCC" --host raw --start fnpkg --arch x64 -I Scc/Test/ping -I Scc/Test/rtl -I Scc/Test/xhc/q2 \
      -o "$OUTA/bu4.s" "$UNIT4" 2>/dev/null)
    cmp -s "$OUT/bu4.s" "$D/bu4_x64.s" || { echo "bu4: $SCC's text differs from $D/bu4_x64.s" >&2; exit 1; }
  fi
fi
# The object is named u.o in a directory of its own: ld records the object's name in the unit's
# symbol table, so the name is part of the unit's bytes.
as -o "$OUT/bu4/u.o" "$D/bu4_x64.s"
ld -static -T Scc/Test/elf/raw.ld -z max-page-size=65536 -z noexecstack -o "$OUT/bu4.unit" "$OUT/bu4/u.o"
echo "bu4 $(md5sum < "$OUT/bu4.unit" | cut -c1-32)"
as -o "$OUT/bu6/u.o" "$D/bu6_x64.s"
ld -static -T Scc/Test/elf/raw.ld -z max-page-size=65536 -z noexecstack -o "$OUT/bu6.unit" "$OUT/bu6/u.o"
echo "bu6 $(md5sum < "$OUT/bu6.unit" | cut -c1-32)"
