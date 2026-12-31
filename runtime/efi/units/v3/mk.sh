#!/usr/bin/env bash
# The P-C reader's hand-made maps-v3 test units (README.md). Usage, from the repository root:
#   runtime/efi/units/v3/mk.sh
#       writes each unit's .s with mkv3.py from its committed scc source, assembles and links it (raw.ld),
#       and prints the sha256s (for SHA256SUMS);
#   runtime/efi/units/v3/mk.sh --check
#       regenerates every .s and relinks every unit in a scratch directory and compares them with the committed
#       ones byte for byte, then checks SHA256SUMS.
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd); R=$D/../../../..; LD_SCRIPT=$R/Scc/Test/rtl/board/raw.ld
echo "40b9cd3c8dae028936045b94bd8f8a19  $LD_SCRIPT" | md5sum -c --quiet - ||
  { echo "$0: $LD_SCRIPT is not the pinned link script" >&2; exit 1; }  # .scc_kabi first in the writable segment
HELLO=$R/Scc/Test/elf/hello1rawx64/hello1.s      # scc --host raw hello1 (no slot calls)
DOM=$D/src/store_only_v2.x64.s  # scc-dom --host raw, a .scc_dom unit: the maps-v2 text frozen from test/dom_unit (test/dom_unit/README)
P2=store_only_p2.x64.s; DOMP2=$D/src/$P2  # the same text with an SCCDOMP2 descriptor (mkp2.py, made from $DOM first)
HEAL=$R/runtime/efi/units/e11/f24h.s               # the E11 bridge's unit: one heal call through slot 38
DTQ=$R/runtime/efi/units/dtime/dtime_q.s          # the dtime unit (scc r20; units/dtime/README.md): parks, a driven loop
# unit  source  mkv3 arguments (- : none, the unit stays maps version 2)  [mkcall arguments, applied first]
# [mkext arguments, applied last]
UNITS=(
  "v3_f0|$HELLO|--flags 0|"
  "v3_f1|$DOM|--flags 1|"
  "v3_n1|$HELLO|--flags 2|"
  "v3_n2|$HELLO|--flags 0 --entry 0 --pairs 1|"
  "v3_n3|$HELLO|--flags 0 --entry 0 --handles 1|"
  "v3_n5|$HELLO|--flags 0 --version 4|"
  "v3_f0_s26|$HELLO|--flags 0|--block 26"
  "v3_f1_s27s26|$DOM|--flags 1|--block 27-26"
  "v3_n2b|$HELLO|--flags 0 --entry 0 --pairs 1 --extra-roots 0,0,0,0,0,0,0,0|"
  "v3_n10|$DOM|--flags 1|--block 27-26 --strip-dom"
  "v3_h0|$HEAL|--flags 0|"
  "v3_n4|$HELLO|--flags 1 --entry 0 --pairs 1000|"
  "v3_n4b|$HELLO|--flags 1 --entry-last --pairs 1 --extra-roots 0,1|"
  "v3_f1p|$DOM|--flags 1 --entry-last --pairs 1 --extra-roots 1,0|"
  "v3_n10b|$HELLO|--flags 1|"
  "v3_n4c|$HELLO|--flags 1 --entry-last --pairs 1 --extra-roots 161,0|"
  "v3_n4d|$HELLO|--flags 1 --entry-last --pairs 1 --extra-roots 1,256|"
  "v3_n4e|$DOM|--flags 1 --entry-last --pairs 1 --extra-roots 65,0|"
  "v3_n4f|$DOM|--flags 1 --entry-last --pairs 1 --extra-roots 1,124|"
  "v2_s27s26|$DOM|-|--block 27-26"
  "dtime_q3|$DTQ|--flags 0|"
  "v3_x1|$HELLO|--flags 0||--move maps"
  "v3_x2|$HELLO|--flags 0||--move succs"
  "v3_x3|$HELLO|--flags 0||--move stackmap"
  "v3_x4|$HELLO|--flags 0||--roots-plus 1048576"
  "v3_x5|$HELLO|--flags 0||--ms-ret-out"
  "v3_n8|$DOM|--flags 0|"
  "v3_f1_p2|$DOMP2|--flags 1|"
)
# The object is always named <unit>.o in the output directory: ld records its path in the symbol table.
build() { local out=$1 u src args cargs xargs p2=$1/$P2; shift
  if [ "$out" = "$D" ]; then p2=$DOMP2; fi
  python3 "$D/mkp2.py" "$DOM" "$p2" > /dev/null
  for x in "${UNITS[@]}"; do IFS='|' read -r u src args cargs xargs <<< "$x"
    if [ -n "$cargs" ]; then python3 "$D/mkcall.py" $cargs "$src" "$out/$u.c.s" > /dev/null; src=$out/$u.c.s; fi
    if [ "$args" = - ]; then cp "$src" "$out/$u.s"; else python3 "$D/mkv3.py" $args "$src" "$out/$u.s" > /dev/null; fi
    rm -f "$out/$u.c.s"
    if [ -n "$xargs" ]; then python3 "$D/mkext.py" $xargs "$out/$u.s" "$out/$u.x.s" && mv "$out/$u.x.s" "$out/$u.s"; fi
    (cd "$out" && as --64 -o "$u.o" "$u.s" && ld -static -T "$LD_SCRIPT" -z max-page-size=65536 -z noexecstack -o "$u" "$u.o" && rm -f "$u.o")
  done; }
if [ "${1:-}" = --check ]; then
  T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
  build "$T"; bad=0
  cmp -s "$T/$P2" "$DOMP2" && echo "same     src/store_only_p2.x64.s" ||
    { echo "differs  src/store_only_p2.x64.s"; bad=1; }
  for x in "${UNITS[@]}"; do u=${x%%|*}
    for f in "$u.s" "$u"; do cmp -s "$T/$f" "$D/$f" && echo "same     $f" || { echo "differs  $f"; bad=1; }; done
  done
  (cd "$D" && sha256sum -c --quiet SHA256SUMS) || bad=1
  [ $bad = 0 ] && echo "mk.sh: check ok" || { echo "mk.sh: check FAILED"; exit 1; }
  exit 0
fi
build "$D"
(cd "$D" && sha256sum src/store_only_p2.x64.s && for x in "${UNITS[@]}"; do u=${x%%|*}; sha256sum "$u.s" "$u"; done)
