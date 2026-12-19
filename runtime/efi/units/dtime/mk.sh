#!/usr/bin/env bash
# The dtime unit's two texts from dtime.w.in (README.md). Usage, from the repository root:
#   SCC=<scc-x64 of the compiler release named in README.md> runtime/efi/units/dtime/mk.sh
#       writes dtime_q.w/dtime_b.w, compiles them with scc --host raw, assembles and links them (raw.ld);
#   runtime/efi/units/dtime/mk.sh --check
#       relinks the committed dtime_q.s/dtime_b.s and compares the results with the committed dtime_q/dtime_b,
#       byte for byte, and regenerates dtime_q.w/dtime_b.w from dtime.w.in and compares them (no compiler needed);
#       with SCC set it also recompiles both and compares the .s texts.
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd); LD_SCRIPT=$D/../../../../Scc/Test/elf/raw.ld
CONSTS_q="4 400 20000 60000"   # threads rounds warmIters coldDepth: the QEMU text
CONSTS_b="8 40000 20000 60000" # the board text
gen() { set -- $2; sed "s/@NTHR@/$1/; s/@NROUND@/$2/; s/@NWARM@/$3/; s/@NCOLD@/$4/" "$D/dtime.w.in"; }
link() { as -o "$2.o" "$1" && ld -static -T "$LD_SCRIPT" -z max-page-size=65536 -z noexecstack -o "$2" "$2.o" && rm -f "$2.o"; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
if [ "${1:-}" = --check ]; then
  bad=0
  for v in q b; do
    c=CONSTS_$v; gen $v "${!c}" > "$T/dtime_$v.w"
    cmp -s "$T/dtime_$v.w" "$D/dtime_$v.w" && echo "same     dtime_$v.w" || { echo "differs  dtime_$v.w"; bad=1; }
    link "$D/dtime_$v.s" "$T/dtime_$v"
    cmp -s "$T/dtime_$v" "$D/dtime_$v" && echo "same     dtime_$v (relinked)" || { echo "differs  dtime_$v (relinked; toolchain drift?)"; bad=1; }
    if [ -n "${SCC:-}" ]; then
      "$SCC" --host raw -o "$T/dtime_$v.s" "$D/dtime_$v.w"
      cmp -s "$T/dtime_$v.s" "$D/dtime_$v.s" && echo "same     dtime_$v.s (recompiled)" || { echo "differs  dtime_$v.s (recompiled)"; bad=1; }
    fi
  done
  [ $bad = 0 ] && echo "mk.sh: check ok" || { echo "mk.sh: check FAILED"; exit 1; }
  exit 0
fi
: "${SCC:?set SCC to the scc-x64 named in README.md}"
for v in q b; do
  c=CONSTS_$v; gen $v "${!c}" > "$D/dtime_$v.w"
  "$SCC" --host raw -o "$D/dtime_$v.s" "$D/dtime_$v.w"
  link "$D/dtime_$v.s" "$D/dtime_$v"
done
sha256sum "$D/dtime_q" "$D/dtime_b" | sed "s#$D/##"
