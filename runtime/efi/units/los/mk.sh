#!/usr/bin/env bash
# The large-object test units (README.md). From the repository root:
#   runtime/efi/units/los/mk.sh --check
#       relinks each committed <unit>/raw.s and compares it with the committed <unit>/raw, byte for byte (no compiler);
#   SCC=<the scc named in README.md> runtime/efi/units/los/mk.sh --check
#       also recompiles each unit's .w and compares the .s texts;
#   SCC=... runtime/efi/units/los/mk.sh
#       rewrites each <unit>/raw.s and its linked raw.
# Product raws (`--gc lvb`, no --lvb-raw-test): magic SCCKABV1, which a plain LOS=1 image loads.
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd); LD_SCRIPT=$D/../../../../Scc/Test/rtl/board/raw.ld
echo "40b9cd3c8dae028936045b94bd8f8a19  $LD_SCRIPT" | md5sum -c --quiet - ||
  { echo "$0: $LD_SCRIPT is not the pinned link script" >&2; exit 1; }
UNITS="lp lq lr lq2 lqr lbig lqh lqb lqbc"
link() { (cd "$1" && as -o raw.o raw.s && ld -static -T "$LD_SCRIPT" -z max-page-size=65536 -z noexecstack -o raw raw.o && rm -f raw.o); }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
if [ "${1:-}" = --check ]; then
  bad=0
  for u in $UNITS; do
    W=$T/$u; C=$D/$u; mkdir -p "$W"; cp "$C"/raw.s "$W"/; link "$W"
    cmp -s "$W"/raw "$C"/raw && echo "same     $u raw (relinked)" || { echo "differs  $u raw (relinked; toolchain drift?)"; bad=1; }
    if [ -n "${SCC:-}" ]; then
      (cd "$W" && "$SCC" --host raw --gc lvb -o recompiled.s "$C/$u.w" && cmp -s recompiled.s "$C"/raw.s) && echo "same     $u raw.s (recompiled)" || { echo "differs  $u raw.s (recompiled)"; bad=1; }
    fi
  done
  [ $bad = 0 ] && echo "mk.sh: check ok" || { echo "mk.sh: check FAILED"; exit 1; }
  exit 0
fi
: "${SCC:?set SCC to the scc named in README.md}"
for u in $UNITS; do
  (cd "$D/$u" && "$SCC" --host raw --gc lvb -o raw.s "$u.w"); link "$D/$u"
done
md5sum "$D"/*/raw | sed "s#$D/##"
