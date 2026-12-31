#!/usr/bin/env bash
# The domain test units (README.md). From the repository root:
#   runtime/efi/units/dom/mk.sh --check
#       relinks each committed <unit>/raw.s, remakes each patched unit's raw.s from dl6/raw.s with mkpair.py, and
#       compares them with the committed files byte for byte, then checks SHA256SUMS (no compiler);
#   SCC=<the scc-dom named in README.md> runtime/efi/units/dom/mk.sh --check
#       also recompiles dl6, dl5 and dl7 and compares the .s texts;
#   SCC=... runtime/efi/units/dom/mk.sh
#       rewrites every <unit>/raw.s and raw and prints their sha256s (for SHA256SUMS).
# The linked file names its source file, so each text stays <unit>/raw.s.
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd); LD_SCRIPT=$D/../../../../Scc/Test/rtl/board/raw.ld
echo "40b9cd3c8dae028936045b94bd8f8a19  $LD_SCRIPT" | md5sum -c --quiet - ||
  { echo "$0: $LD_SCRIPT is not the pinned link script" >&2; exit 1; }
COMPILED="dl6 dl5 dl7"
TEXT=raw.s  # each unit's text, <unit>/raw.s
# Patched units: mkpair.py arguments applied to dl6/raw.s. Entry 53 is .Lwc_step.x6 (the call of wc_churn, kind 1),
# whose one pair record is the frame copy of the B pointer, (-222, -254); every other entry loses its pair records.
PATCHED="dl6_c dl6_n5 dl6_n6"
PAIR_dl6_c="--entry 53 --kind 1 --record 0 --name -222 --target -254"
PAIR_dl6_n5="--entry 53 --kind 1 --record 0 --name 65 --target -254"
PAIR_dl6_n6="--entry 53 --kind 1 --record 0 --name 13 --target 0"
compile() { (cd "$1" && "$SCC" --arch x64 --host raw --gc lvb --lvb-raw-test -o raw.s "$2"); }
patch() { local p=PAIR_$2; python3 "$D/mkpair.py" ${!p} "$1/$TEXT" "$3/$TEXT" > /dev/null; }
link() { (cd "$1" && as --64 -o raw.o raw.s && ld -static -T "$LD_SCRIPT" -z max-page-size=65536 -z noexecstack -o raw raw.o &&
  rm -f raw.o); }
if [ "${1:-}" = --check ]; then
  T=$(mktemp -d); [ -d "${T:?}" ] || exit 2; trap 'rm -rf "${T:?}"' EXIT
  bad=0
  for u in $COMPILED $PATCHED; do
    W=$T/$u; C=$D/$u; mkdir -p "$W"
    case " $PATCHED " in
      *" $u "*) patch "$D/dl6" "$u" "$W"
        cmp -s "$W/$TEXT" "$C/$TEXT" && echo "same     $u raw.s (mkpair)" || { echo "differs  $u raw.s (mkpair)"; bad=1; } ;;
      *) cp "$C"/raw.s "$W"/
        if [ -n "${SCC:-}" ]; then
          compile "$W" "$C/$u.w" && cmp -s "$W/$TEXT" "$C/$TEXT" && echo "same     $u raw.s (recompiled)" ||
            { echo "differs  $u raw.s (recompiled)"; bad=1; }
        fi ;;
    esac
    cp "$C"/raw.s "$W"/; link "$W"
    cmp -s "$W"/raw "$C"/raw && echo "same     $u raw (relinked)" || { echo "differs  $u raw (relinked; toolchain drift?)"; bad=1; }
  done
  (cd "$D" && sha256sum -c --quiet SHA256SUMS) || bad=1
  [ $bad = 0 ] && echo "mk.sh: check ok" || { echo "mk.sh: check FAILED"; exit 1; }
  exit 0
fi
: "${SCC:?set SCC to the scc-dom named in README.md}"
for u in $COMPILED; do compile "$D/$u" "$u.w"; link "$D/$u"; done
for u in $PATCHED; do mkdir -p "$D/$u"; patch "$D/dl6" "$u" "$D/$u"; link "$D/$u"; done
(cd "$D" && for u in $COMPILED $PATCHED; do sha256sum "$u/raw.s" "$u/raw"; done)
