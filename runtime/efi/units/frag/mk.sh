#!/usr/bin/env bash
# The frag raw units (README.md). From the repository root:
#   runtime/efi/units/frag/mk.sh --check
#       relinks each committed <unit>/raw.s and compares it with the committed <unit>/raw, byte for byte (no compiler);
#   SCC=<the scc named in README.md> runtime/efi/units/frag/mk.sh --check
#       also recompiles each unit's .w and compares the .s texts;
#   SCC=... runtime/efi/units/frag/mk.sh
#       rewrites each <unit>/raw.s and its linked raw.
# Unit names after the mode (or alone) limit it to those units: the units are compiled by more than one scc
# (README.md names each unit's), so a recompiling check or a rewrite names the units of one compiler.
# The linked file names its source file, so each text stays <unit>/raw.s.
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd); LD_SCRIPT=$D/../../../../Scc/Test/rtl/board/raw.ld
echo "40b9cd3c8dae028936045b94bd8f8a19  $LD_SCRIPT" | md5sum -c --quiet - ||
  { echo "$0: $LD_SCRIPT is not the pinned link script" >&2; exit 1; }
UNITS="fragmix fraggrow fragctl lfmix lfone"
# Product units (SCCKABV1, `--host raw --gc lvb`): every kernel runs them. The others are test units (SCCKABT1,
# `--lvb-raw-test`), which only a kernel built with LVB_RAW_TEST=1 runs.
PRODUCT=" fragmix fraggrow lfmix lfone "
SRC_fragmix=fragmix.w; SRC_fraggrow=fraggrow.w; SRC_fragctl=fragctl.w; SRC_lfmix=lfmix.w; SRC_lfone=lfone.w
form() { case "$PRODUCT" in *" $1 "*) echo "--host raw --gc lvb" ;; *) echo "--host raw --gc lvb --lvb-raw-test" ;; esac; }
link() { (cd "$1" && as -o raw.o raw.s && ld -static -T "$LD_SCRIPT" -z max-page-size=65536 -z noexecstack -o raw raw.o && rm -f raw.o); }
CHECK=0; if [ "${1:-}" = --check ]; then CHECK=1; shift; fi
if [ $# -gt 0 ]; then
  for u in "$@"; do case " $UNITS " in *" $u "*) ;; *) echo "$0: no unit $u" >&2; exit 2 ;; esac; done
  UNITS="$*"
fi
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
if [ $CHECK = 1 ]; then
  bad=0
  for u in $UNITS; do
    W=$T/$u; C=$D/$u; mkdir -p "$W"; cp "$C/"raw.s "$W"/; link "$W"
    cmp -s "$W"/raw "$C"/raw && echo "same     $u raw (relinked)" || { echo "differs  $u raw (relinked; toolchain drift?)"; bad=1; }
    s=SRC_$u
    if [ -n "${SCC:-}" ] && [ -n "${!s:-}" ]; then
      (cd "$W" && "$SCC" $(form "$u") -o recompiled.s "$C/${!s}" && cmp -s recompiled.s "$C/"raw.s) && echo "same     $u raw.s (recompiled)" || { echo "differs  $u raw.s (recompiled)"; bad=1; }
    fi
  done
  [ $bad = 0 ] && echo "mk.sh: check ok" || { echo "mk.sh: check FAILED"; exit 1; }
  exit 0
fi
: "${SCC:?set SCC to the scc named in README.md}"
for u in $UNITS; do
  s=SRC_$u; (cd "$D/$u" && "$SCC" $(form "$u") -o raw.s "${!s}"); link "$D/$u"
done
md5sum "$D"/*/raw | sed "s#$D/##"
