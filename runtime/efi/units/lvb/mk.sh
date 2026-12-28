#!/usr/bin/env bash
# The lvb test units (README.md). From the repository root:
#   runtime/efi/units/lvb/mk.sh --check
#       relinks each committed <unit>/raw.s and compares it with the committed <unit>/raw, byte for byte (no compiler);
#   SCC=<the scc named in README.md> runtime/efi/units/lvb/mk.sh --check
#       also recompiles each unit's .w and compares the .s texts;
#   SCC=... runtime/efi/units/lvb/mk.sh
#       rewrites each <unit>/raw.s and its linked raw.
# The linked file names its source file, so each text stays <unit>/raw.s.
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd); LD_SCRIPT=$D/../../../../Scc/Test/rtl/board/raw.ld
echo "40b9cd3c8dae028936045b94bd8f8a19  $LD_SCRIPT" | md5sum -c --quiet - ||
  { echo "$0: $LD_SCRIPT is not the pinned link script" >&2; exit 1; }
UNITS="lvbloop2k lvbloop cas_ptr spawni retain big4g neg4g neg4gt lvbbig lvbbigt"
SRC_lvbloop2k=lvbloop2k.w; SRC_lvbloop=lvbloop.w; SRC_cas_ptr=cas_ptr.w; SRC_spawni=spawni.w; SRC_retain=retain.w
SRC_big4g=big4g.w; SRC_neg4g=neg4g.w; SRC_neg4gt=neg4gt.w; SRC_lvbbig=lvbbig.w; SRC_lvbbigt=lvbbigt.w
link() { (cd "$1" && as -o raw.o raw.s && ld -static -T "$LD_SCRIPT" -z max-page-size=65536 -z noexecstack -o raw raw.o && rm -f raw.o); }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
if [ "${1:-}" = --check ]; then
  bad=0
  for u in $UNITS; do
    W=$T/$u; C=$D/$u; mkdir -p "$W"; cp "$C"/raw.s "$W"/; link "$W"
    cmp -s "$W"/raw "$C"/raw && echo "same     $u raw (relinked)" || { echo "differs  $u raw (relinked; toolchain drift?)"; bad=1; }
    s=SRC_$u
    if [ -n "${SCC:-}" ] && [ -n "${!s:-}" ]; then
      (cd "$W" && "$SCC" --host raw --gc lvb --lvb-raw-test -o recompiled.s "$C/${!s}" && cmp -s recompiled.s "$C"/raw.s) && echo "same     $u raw.s (recompiled)" || { echo "differs  $u raw.s (recompiled)"; bad=1; }
    fi
  done
  [ $bad = 0 ] && echo "mk.sh: check ok" || { echo "mk.sh: check FAILED"; exit 1; }
  exit 0
fi
: "${SCC:?set SCC to the scc named in README.md}"
for u in $UNITS; do
  s=SRC_$u; (cd "$D/$u" && "$SCC" --host raw --gc lvb --lvb-raw-test -o raw.s "${!s}"); link "$D/$u"
done
md5sum "$D"/*/raw | sed "s#$D/##"
