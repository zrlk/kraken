#!/usr/bin/env bash
# The xHCI driver unit xhc_q3 and its variants (xhc_q3_evro, xhc_q3_fat, xhc_q3_fat_wneg), from the committed text
# xhc_q3.s and one diff per variant (README.md).
# Usage, from the repository root:
#   runtime/efi/units/xhc/mk.sh            assembles and links xhc_q3.s into xhc_q3, and xhc_q3.s with each
#                                          variant's diff (<variant>.diff) applied into that variant, and prints
#                                          their sha256;
#   runtime/efi/units/xhc/mk.sh --check    relinks all and compares them with the committed units, byte for
#                                          byte (no compiler: xhc_q3.s is the pinned compiler's output, kept).
# Each object is always named <unit>.o: ld records the object's name in the symbol table.
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd); LD_SCRIPT=$D/../../../../Scc/Test/rtl/board/raw.ld
echo "40b9cd3c8dae028936045b94bd8f8a19  $LD_SCRIPT" | md5sum -c --quiet - ||
  { echo "$0: $LD_SCRIPT is not the pinned link script" >&2; exit 1; }  # .scc_kabi first in the writable segment
echo "929ab9c4acb9019cab039462080ebb4f  $D/xhc_q3.s" | md5sum -c --quiet - ||
  { echo "$0: $D/xhc_q3.s is not the pinned text" >&2; exit 1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
UNITS="xhc_q3 xhc_q3_evro xhc_q3_fat xhc_q3_fat_wneg"
(cd "$T" && cp "$D/xhc_q3.s" xhc_q3.s)
for u in $UNITS; do
  [ $u = xhc_q3 ] && continue
  (cd "$T" && cp "$D/xhc_q3.s" $u.s && patch -s --no-backup-if-mismatch $u.s < "$D/$u.diff")
done
for u in $UNITS; do
  (cd "$T" && as --64 -o $u.o $u.s && ld -static -T "$LD_SCRIPT" -z max-page-size=65536 -z noexecstack -o $u $u.o)
done
if [ "${1:-}" = --check ]; then
  bad=0
  for u in $UNITS; do
    if cmp -s "$T/$u" "$D/$u"; then echo "same     $u (relinked)"; else echo "differs  $u (relinked; toolchain drift?)"; bad=1; fi
  done
  [ $bad = 0 ] && { echo "mk.sh: check ok"; exit 0; }
  echo "mk.sh: check FAILED"; exit 1
fi
for u in $UNITS; do cp "$T/$u" "$D/$u"; done
(cd "$D" && sha256sum $UNITS)
