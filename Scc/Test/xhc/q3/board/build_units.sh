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
mkdir -p "$OUT/bu4" "$OUT/bu6" "$OUT/bu7"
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
# - $OUT/bu7.unit from bu7_x64.s (the B-U7 desk unit): bu6's knobs plus fatSha `ret 1` (the old body
#   kept as fatShaOff), so each file the FAT walk reads also prints "fsha <index> <its SHA-256>".
#   The text is scc's output (the C5/C6 kit's scc, sha256 72c676bccab6f55d2f0149257a9d6814533a644f0c0c8dea2023ac4e8f28d2fa)
#   for xhc_q3.u at compiler commit 16c8c2e6 with mscOn, mscBig, fatOn and fatSha edited to `ret 1`
#   (each old body kept under the name ...Off), compiled from that tree's root as bu6's is.
#   With SCC, UNIT7=<that xhc_q3_bu7.u> and SRCROOT7=<its tree> (default SRCROOT) set, bu7's text
#   is first recompiled and compared, as bu6's.
if [ -n "${SCC:-}" ] && [ -n "${UNIT7:-}" ]; then
  mkdir -p "$OUT/bu7"
  OUTA=$(cd "$OUT" && pwd)
  (cd "${SRCROOT7:-$SRCROOT}" && "$SCC" --host raw --start fnpkg --arch x64 -I Scc/Test/ping -I Scc/Test/rtl -I Scc/Test/xhc/q2 \
    -o "$OUTA/bu7.s" "$UNIT7" 2>/dev/null)
  cmp -s "$OUT/bu7.s" "$D/bu7_x64.s" || { echo "bu7: $SCC's text differs from $D/bu7_x64.s" >&2; exit 1; }
fi
mkdir -p "$OUT/bu7"
as -o "$OUT/bu7/u.o" "$D/bu7_x64.s"
ld -static -T Scc/Test/elf/raw.ld -z max-page-size=65536 -z noexecstack -o "$OUT/bu7.unit" "$OUT/bu7/u.o"
echo "bu7 $(md5sum < "$OUT/bu7.unit" | cut -c1-32)"
# - $OUT/bu7b.unit from bu7b_x64.s (B-U7b, the loader shape): bu7's knobs plus fatOne `ret 1` (the
#   old body kept as fatOneOff): after the five files, UNIT.BIN in KRAKEN is read whole into the
#   lendable buffer (each run at its offset in the file), hashed ("fsha 06"), copied into a new pub
#   LanesU8 array of ceil(size/8) words with the count its exact size, and the copy hashed ("fpub
#   <count>", "fpsh 06 <sha256>"). The text is scc's output (the same scc as bu7's) for xhc_q3.u at
#   compiler commit 555c0e91 (after bu7's 16c8c2e6) with mscOn, mscBig, fatOn, fatSha
#   and fatOne edited to `ret 1`, compiled as bu7's. With SCC, UNIT7B=<that xhc_q3_bu7b.u> and
#   SRCROOT7B=<its tree> (default SRCROOT7, then SRCROOT) set, the text is first recompiled and
#   compared.
if [ -n "${SCC:-}" ] && [ -n "${UNIT7B:-}" ]; then
  mkdir -p "$OUT/bu7b"
  OUTA=$(cd "$OUT" && pwd)
  (cd "${SRCROOT7B:-${SRCROOT7:-$SRCROOT}}" && "$SCC" --host raw --start fnpkg --arch x64 -I Scc/Test/ping -I Scc/Test/rtl -I Scc/Test/xhc/q2 \
    -o "$OUTA/bu7b.s" "$UNIT7B" 2>/dev/null)
  cmp -s "$OUT/bu7b.s" "$D/bu7b_x64.s" || { echo "bu7b: $SCC's text differs from $D/bu7b_x64.s" >&2; exit 1; }
fi
mkdir -p "$OUT/bu7b"
as -o "$OUT/bu7b/u.o" "$D/bu7b_x64.s"
ld -static -T Scc/Test/elf/raw.ld -z max-page-size=65536 -z noexecstack -o "$OUT/bu7b.unit" "$OUT/bu7b/u.o"
echo "bu7b $(md5sum < "$OUT/bu7b.unit" | cut -c1-32)"
# - $OUT/bu4d.unit from bu4d_x64.s (the hidDesc unit): bu4's HID knobs (hidReps `ret 8`, the old body
#   kept as hidRepsOff; hidWaits `ret 60`) plus hidDesc `ret 1`, so before each HID port's "hidgo"
#   line it prints "hdlen <port><interface><length>", the report descriptor as "hdesc" lines (two
#   dwords each, zero-padded) and "hdsum". mscOn 0. The text is scc's output (the same scc, sha256
#   72c676bc...) for xhc_q3.u at compiler commit ab5c9145 (its hidDesc knob) with those three edits,
#   compiled from that tree's root as bu6's is. With SCC, UNIT4D=<that xhc_q3_bu4d.u> and
#   SRCROOT4D=<its tree> (default SRCROOT) set, bu4d's text is first recompiled and compared.
if [ -n "${SCC:-}" ] && [ -n "${UNIT4D:-}" ]; then
  mkdir -p "$OUT/bu4d"
  OUTA=$(cd "$OUT" && pwd)
  (cd "${SRCROOT4D:-$SRCROOT}" && "$SCC" --host raw --start fnpkg --arch x64 -I Scc/Test/ping -I Scc/Test/rtl -I Scc/Test/xhc/q2 \
    -o "$OUTA/bu4d.s" "$UNIT4D" 2>/dev/null)
  cmp -s "$OUT/bu4d.s" "$D/bu4d_x64.s" || { echo "bu4d: $SCC's text differs from $D/bu4d_x64.s" >&2; exit 1; }
fi
mkdir -p "$OUT/bu4d"
as -o "$OUT/bu4d/u.o" "$D/bu4d_x64.s"
ld -static -T Scc/Test/elf/raw.ld -z max-page-size=65536 -z noexecstack -o "$OUT/bu4d.unit" "$OUT/bu4d/u.o"
echo "bu4d $(md5sum < "$OUT/bu4d.unit" | cut -c1-32)"
# - $OUT/bu4e0.unit and $OUT/bu4e2.unit from bu4e0_x64.s / bu4e2_x64.s (the live touch-capture units):
#   xhc_q3.u at compiler commit 2be44329 (its hidQ and hidBint knobs) with bu4d's three edits (hidReps `ret 8`, the
#   old body kept as hidRepsOff; hidWaits `ret 60`; hidDesc `ret 1`) plus hidLive `ret 120000` (each HID port's
#   step lasts 120000 timer-line runs, ~120 s at TIMER_LINE_US=1000, then "hidend") and hidBint `ret 1` ("bint"
#   per endpoint); bu4e2 also hidQ `ret 2` (two Normal TRBs out per interface), bu4e0 one. mscOn 0. The texts are
#   scc's output (the same scc, sha256 72c676bc...), compiled from that tree's root as bu4d's is. With SCC,
#   UNIT4E0/UNIT4E2=<the two edited copies of xhc_q3.u> and SRCROOT4E=<their tree> (default SRCROOT) set, each
#   text is first recompiled and compared.
for e in bu4e0 bu4e2; do
  uv=UNIT4${e#bu4}; uv=${uv^^}
  if [ -n "${SCC:-}" ] && [ -n "${!uv:-}" ]; then
    mkdir -p "$OUT/$e"
    OUTA=$(cd "$OUT" && pwd)
    (cd "${SRCROOT4E:-$SRCROOT}" && "$SCC" --host raw --start fnpkg --arch x64 -I Scc/Test/ping -I Scc/Test/rtl -I Scc/Test/xhc/q2 \
      -o "$OUTA/$e.s" "${!uv}" 2>/dev/null)
    cmp -s "$OUT/$e.s" "$D/${e}_x64.s" || { echo "$e: $SCC's text differs from $D/${e}_x64.s" >&2; exit 1; }
  fi
  mkdir -p "$OUT/$e"
  as -o "$OUT/$e/u.o" "$D/${e}_x64.s"
  ld -static -T Scc/Test/elf/raw.ld -z max-page-size=65536 -z noexecstack -o "$OUT/$e.unit" "$OUT/$e/u.o"
  echo "$e $(md5sum < "$OUT/$e.unit" | cut -c1-32)"
done
