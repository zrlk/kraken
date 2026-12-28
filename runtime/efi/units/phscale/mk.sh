#!/usr/bin/env bash
# The phscale unit's five texts from phscale.w.in (README.md). Usage, from the repository root:
#   SCC=<scc-x64 named in README.md> runtime/efi/units/phscale/mk.sh
#       writes phscale_{e2,e4,3e4,e4l,33e3}.w, compiles them with scc --host raw, assembles and links them (raw.ld);
#   runtime/efi/units/phscale/mk.sh --check
#       relinks the committed phscale_{e2,e4,3e4,e4l,33e3}.s and compares the results with the committed linked files,
#       byte for byte, and regenerates the .w texts from phscale.w.in and compares them (no compiler needed);
#       with SCC set it also recompiles them and compares the .s texts.
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd); LD_SCRIPT=$D/../../../../Scc/Test/rtl/board/raw.ld
echo "40b9cd3c8dae028936045b94bd8f8a19  $LD_SCRIPT" | md5sum -c --quiet - ||
  { echo "$0: $LD_SCRIPT is not the pinned link script" >&2; exit 1; }  # .scc_kabi first in the writable segment
CONSTS_e2="100 60 20000"   # threads rounds warmIters: 10^2 runnable threads
CONSTS_e4="10000 6 2000"   # 10^4
CONSTS_3e4="30000 2 2000"  # 3x10^4 (below the stack pool's cap of 32768 live threads; README)
CONSTS_e4l="10000 600 2000"  # 10^4, 100x the rounds of e4: a long real-clock run (README)
CONSTS_33e3="33000 2 2000"  # 3.3x10^4: more live threads than a 512 MiB pool of 16 KiB stacks holds (README)
gen() { set -- $2; sed "s/@NTHR@/$1/; s/@NROUND@/$2/; s/@NWARM@/$3/" "$D/phscale.w.in"; }
link() { (cd "$(dirname "$2")" && as -o "$(basename "$2").o" "$1" &&
          ld -static -T "$LD_SCRIPT" -z max-page-size=65536 -z noexecstack -o "$(basename "$2")" "$(basename "$2").o"); }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
if [ "${1:-}" = --check ]; then
  bad=0
  for v in e2 e4 3e4 e4l 33e3; do
    c=CONSTS_$v; gen $v "${!c}" > "$T/phscale_$v.w"
    cmp -s "$T/phscale_$v.w" "$D/phscale_$v.w" && echo "same     phscale_$v.w" || { echo "differs  phscale_$v.w"; bad=1; }
    link "$D/phscale_$v.s" "$T/phscale_$v"
    cmp -s "$T/phscale_$v" "$D/phscale_$v" && echo "same     phscale_$v (relinked)" || { echo "differs  phscale_$v (relinked; toolchain drift?)"; bad=1; }
    if [ -n "${SCC:-}" ]; then
      "$SCC" --host raw -o "$T/phscale_$v.s" "$D/phscale_$v.w"
      cmp -s "$T/phscale_$v.s" "$D/phscale_$v.s" && echo "same     phscale_$v.s (recompiled)" || { echo "differs  phscale_$v.s (recompiled)"; bad=1; }
    fi
  done
  [ $bad = 0 ] && echo "mk.sh: check ok" || { echo "mk.sh: check FAILED"; exit 1; }
  exit 0
fi
: "${SCC:?set SCC to the scc-x64 named in README.md}"
for v in e2 e4 3e4 e4l 33e3; do
  c=CONSTS_$v; gen $v "${!c}" > "$T/phscale_$v.w"
  "$SCC" --host raw -o "$T/phscale_$v.s" "$T/phscale_$v.w"
  link "$T/phscale_$v.s" "$T/phscale_$v"
  for x in .w .s ""; do cp "$T/phscale_$v$x" "$D/phscale_$v$x"; done
done
sha256sum "$D/phscale_e2" "$D/phscale_e4" "$D/phscale_3e4" "$D/phscale_e4l" "$D/phscale_33e3" | sed "s#$D/##"
