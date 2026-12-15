#!/usr/bin/env bash
# fnpkg2 with both functions picked by address (FNPKG_FUNCTION, FNPKG_FUNCTION2)
# under QEMU (x64): builds the xHC test unit in mode 3 (Scc/Test/xhc/board/
# xhc_x64.s: a start of version 6, prints both functions' IDs) and mode 4 (the
# same, and each of two edu functions raises one MSI) and each case's
# image into $OUT, checks the build-time refusals, then runs fnpkg2_test.py on
# each case and negative control, each under $QEMU_GATE (a command prefix that
# runs one QEMU job, e.g. a slot gate; default none). Prints one PASS/FAIL line
# per run and exits 0 when all pass.
#
# Usage: KRAKEN_QEMU_DIR=<dir> [OUT=dir] [QEMU_GATE=cmd] runtime/efi/fnpkg2_test.sh [RUN...]
# RUN is a case name (two_xhc, mixed, absent, same, msi2), a negative control
# (neg-first, neg-noraise, neg-nounit) or "refusals"; default: all.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../.." && pwd)
OUT=${OUT:-$ROOT/.lake/fnpkg2}
GATE=${QEMU_GATE:-}
mkdir -p "$OUT/unit" "$OUT/runs"
for m in 3 4 4n; do
  as --defsym XHC_MODE=${m%n} $([ "$m" = 4n ] && echo --defsym EDU_NORAISE=1) -o "$OUT/unit/xhc$m.o" \
    "$ROOT/Scc/Test/xhc/board/xhc_x64.s"
  ld -static -T "$ROOT/Scc/Test/rtl/board/raw.ld" -z max-page-size=65536 -z noexecstack \
    -o "$OUT/unit/xhc$m" "$OUT/unit/xhc$m.o"
done
FN=(RAW_UNIT_START=fnpkg2 RAW_UNIT_LINES=1 FNPKG_FUNCTION=00:05.0 RAW_UNIT="$OUT/unit/xhc3")
want=" $* "
rc=0
# Build-time refusals: name|expected stderr text|build.sh settings
REFUSALS=(
  "same|FNPKG_FUNCTION2: the same function as FNPKG_FUNCTION|${FN[*]} FNPKG_FUNCTION2=00:05.0"
  "same_case|FNPKG_FUNCTION2: the same function as FNPKG_FUNCTION|RAW_UNIT_START=fnpkg2 FNPKG_FUNCTION=0a:05.0 FNPKG_FUNCTION2=0A:05.0"
  "with_rtl2|RTL_FUNCTION2: not with FNPKG_FUNCTION|${FN[*]} FNPKG_FUNCTION2=00:06.0 RTL_FUNCTION2=00:07.0"
  "mixed_mode|RTL_FUNCTION2: not with FNPKG_FUNCTION|${FN[*]} RTL_FUNCTION2=00:06.0"
  "no_fn2|FNPKG_FUNCTION2: required with RAW_UNIT_START=fnpkg2 and FNPKG_FUNCTION|${FN[*]}"
  "no_fn1|FNPKG_FUNCTION2: only with RAW_UNIT_START=fnpkg2 and FNPKG_FUNCTION|RAW_UNIT_START=fnpkg2 RTL_FUNCTION2=00:06.0 FNPKG_FUNCTION2=00:06.0"
  "fnpkg|FNPKG_FUNCTION2: only with RAW_UNIT_START=fnpkg2 and FNPKG_FUNCTION|RAW_UNIT_START=fnpkg FNPKG_FUNCTION=00:05.0 FNPKG_FUNCTION2=00:06.0"
  "msix|FNPKG_FUNCTION: only with RAW_UNIT_START=fnpkg or fnpkg2 and RTL_IRQ=msi|${FN[*]} FNPKG_FUNCTION2=00:06.0 RTL_IRQ=msix"
  "storm|LINE_STORM_LIMIT: only with RAW_UNIT_START=fnpkg|${FN[*]} FNPKG_FUNCTION2=00:06.0 LINE_STORM_LIMIT=64"
  "neg_alone|FNPKG2_NEG: only with FNPKG_FUNCTION2|RAW_UNIT_START=fnpkg2 RTL_FUNCTION2=00:06.0 FNPKG2_NEG=first"
)
if [ $# -eq 0 ] || [[ "$want" == *" refusals "* ]]; then
  for r in "${REFUSALS[@]}"; do
    IFS='|' read -r name text settings <<<"$r"
    log="$OUT/runs/refuse-$name.log"
    brc=0
    env KRAKEN_EFI_OUT="$OUT/img/refuse-$name" $settings bash "$ROOT/runtime/efi/build.sh" x64 >"$log" 2>&1 || brc=$?
    if [ "$brc" = 0 ]; then
      echo "refuse-$name: FAIL (the build was not refused)"; rc=1
    elif [ "$brc" = 2 ] && [[ "$(<"$log")" == *"$text"* ]]; then
      echo "refuse-$name: PASS (rc 2, $text)"
    else
      echo "refuse-$name: FAIL (see $log)"; rc=1
    fi
  done
fi
# name|case|expect (pass or fail)|build.sh settings
RUNS=(
  "two_xhc|two_xhc|pass|${FN[*]} FNPKG_FUNCTION2=00:06.0"
  "mixed|mixed|pass|${FN[*]} FNPKG_FUNCTION2=00:06.0"
  "absent|absent|pass|${FN[*]} FNPKG_FUNCTION2=00:07.0"
  "same|same|pass|${FN[*]} FNPKG_FUNCTION2=00:06.0 FNPKG2_NEG=first"
  "neg-first|two_xhc|fail|${FN[*]} FNPKG_FUNCTION2=00:06.0 FNPKG2_NEG=first"
  "msi2|msi2|pass|${FN[*]} FNPKG_FUNCTION2=00:06.0 RAW_UNIT=$OUT/unit/xhc4"
  "neg-noraise|msi2|fail|${FN[*]} FNPKG_FUNCTION2=00:06.0 RAW_UNIT=$OUT/unit/xhc4n"
  "neg-nounit|msi2|fail|${FN[*]} FNPKG_FUNCTION2=00:06.0"
)
sel=()
for r in "${RUNS[@]}"; do
  IFS='|' read -r name case expect settings <<<"$r"
  [ $# -eq 0 ] || [[ "$want" == *" $name "* ]] || continue
  sel+=("$r")
  # The builds one at a time; the runs below in parallel, each through $GATE.
  env KRAKEN_EFI_OUT="$OUT/img/$name" $settings bash "$ROOT/runtime/efi/build.sh" x64 >"$OUT/runs/$name.build.log" 2>&1 ||
    { echo "$name: build FAILED (see $OUT/runs/$name.build.log)"; exit 1; }
done
pids=() names=()
for r in "${sel[@]}"; do
  IFS='|' read -r name case expect settings <<<"$r"
  img=$(dirname "$(ls "$OUT/img/$name"/x64*/esp.img)")
  neg=(); [ "$expect" = fail ] && neg=(--neg)
  $GATE python3 "$HERE/fnpkg2_test.py" "$case" "$img" "$OUT/runs/$name" "${neg[@]}" >"$OUT/runs/$name.log" 2>&1 &
  pids+=($!) names+=("$name")
done
for i in "${!pids[@]}"; do
  if wait "${pids[$i]}"; then r=PASS; else r=FAIL; rc=1; fi
  echo "${names[$i]}: $r ($(tail -n 1 "$OUT/runs/${names[$i]}.log" 2>/dev/null))"
done
exit $rc
