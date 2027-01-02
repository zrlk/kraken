#!/usr/bin/env bash
# The lvb raw units (README.md). From the repository root:
#   runtime/efi/units/lvb/mk.sh --check
#       relinks each committed <unit>/raw.s and compares it with the committed <unit>/raw, byte for byte (no compiler);
#   SCC=<the scc named in README.md> runtime/efi/units/lvb/mk.sh --check
#       also recompiles each unit's .w and compares the .s texts;
#   SCC=... runtime/efi/units/lvb/mk.sh
#       rewrites each <unit>/raw.s and its linked raw.
# Unit names after the mode (or alone) limit it to those units: the units are compiled by more than one scc
# (README.md names each unit's), so a recompiling check or a rewrite names the units of one compiler.
# The linked file names its source file, so each text stays <unit>/raw.s.
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd); LD_SCRIPT=$D/../../../../Scc/Test/rtl/board/raw.ld
echo "40b9cd3c8dae028936045b94bd8f8a19  $LD_SCRIPT" | md5sum -c --quiet - ||
  { echo "$0: $LD_SCRIPT is not the pinned link script" >&2; exit 1; }
UNITS="lvbloop2k lvbloop cas_ptr spawni spawnalloc spawn4 retake retain big4g neg4g neg4gt lvbbig lvbbigt lf64q lf64h lf64t lf1kq lf1kh lf1kt tideq casflip casx2 tidcur hello hellomin stackw box boxt hbr mqar"
# Product units (SCCKABV1, `--host raw --gc lvb`): every kernel runs them. The others are test units (SCCKABT1,
# `--lvb-raw-test`), which only a kernel built with LVB_RAW_TEST=1 runs.
PRODUCT=" cas_ptr tideq casflip casx2 tidcur spawnalloc spawn4 retake lf64q lf64h lf64t lf1kq lf1kh lf1kt hello hellomin stackw box hbr mqar "
SRC_lvbloop2k=lvbloop2k.w; SRC_lvbloop=lvbloop.w; SRC_cas_ptr=cas_ptr.w; SRC_spawni=spawni.w; SRC_spawnalloc=spawnalloc.w; SRC_spawn4=spawn4.w; SRC_retake=retake.w; SRC_retain=retain.w
SRC_big4g=big4g.w; SRC_neg4g=neg4g.w; SRC_neg4gt=neg4gt.w; SRC_lvbbig=lvbbig.w; SRC_lvbbigt=lvbbigt.w
SRC_lf64q=lf64q.w; SRC_lf64h=lf64h.w; SRC_lf64t=lf64t.w; SRC_lf1kq=lf1kq.w; SRC_lf1kh=lf1kh.w; SRC_lf1kt=lf1kt.w
SRC_tideq=tideq.w; SRC_casflip=casflip.w; SRC_casx2=casx2.w; SRC_tidcur=tidcur.w; SRC_hello=hello.w; SRC_hellomin=hellomin.w; SRC_stackw=stackw.w
SRC_box=box.w; SRC_boxt=boxt.w; SRC_hbr=hbr.w; SRC_mqar=mqar.w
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
    W=$T/$u; C=$D/$u; mkdir -p "$W"; cp "$C"/raw.s "$W"/; link "$W"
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
