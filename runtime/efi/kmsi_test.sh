#!/usr/bin/env bash
# K-MSI under QEMU (x64): builds the xHC test unit (Scc/Test/xhc/board/
# xhc_x64.s, one link per mode) and each case's image into $OUT, then runs
# kmsi_test.py on each case and negative control, each under $QEMU_GATE (a
# command prefix that runs one QEMU job, e.g. a slot gate; default none).
# Prints one PASS/FAIL line per run and exits 0 when all pass; a reference
# run (expect "ref") prints its result as REF-PASS/REF-FAIL and does not
# count. Reference runs are opt-in: named on the command line, or all of
# them with KMSI_REF=1.
#
# The self-test, END and storm images count over a 20 ms storm window
# (STORM_US): with the build's default of 1 ms, a host busy enough to stall
# QEMU's TCG between two deliveries ends the window early, and a check that
# wants N deliveries in one window fails without any fault in the code.
# selftest-1ms (opt-in) keeps the default as a reference for that effect only;
# neg-st_no_mask shows that the self-test's mask checks still fail without
# the storm mask at 20 ms.
#
# A run stops at its case's last line, after 120 s with no serial output, or
# after 900 s (kmsi_test.py, QUIET_S and WAIT_S). A timeout in QEMU_GATE must
# be longer than 900 s, or it stops kmsi_test.py before its verdict.
#
# Usage: KRAKEN_QEMU_DIR=<dir> [OUT=dir] [QEMU_GATE=cmd] runtime/efi/kmsi_test.sh [RUN...]
# RUN is a case name (selftest, rearm_race, bind_race, torn_rearm, noop,
# storm, report, forge, linestop) or a negative control (neg-<name>);
# default: all.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../.." && pwd)
OUT=${OUT:-$ROOT/.lake/kmsi}
GATE=${QEMU_GATE:-}
mkdir -p "$OUT/unit" "$OUT/runs"
for m in 0 1 2; do
  as --defsym XHC_MODE=$m -o "$OUT/unit/xhc$m.o" "$ROOT/Scc/Test/xhc/board/xhc_x64.s"
  ld -static -T "$ROOT/Scc/Test/rtl/board/raw.ld" -z max-page-size=65536 -z noexecstack \
    -o "$OUT/unit/xhc$m" "$OUT/unit/xhc$m.o"
done
FN=(RAW_UNIT_START=fnpkg RAW_UNIT_LINES=1 FNPKG_FUNCTION=00:05.0)
# The rows that name no collector-class knob name the image that collects nothing: the xhc units are --gc none.
FNT=("${FN[@]}" NOCOLLECT_TEST=1)
STORM_US=20000
ST1=("${FN[@]}" RAW_UNIT="$OUT/unit/xhc0" LINE_STORM_LIMIT=64 LINE_STORM=enforce DOMAINS=1 DOMAINS_K6=1 KMSI_SELFTEST=1)
ST=("${ST1[@]}" LINE_STORM_US=$STORM_US)
ENF=("${FNT[@]}" LINE_STORM_LIMIT=64 LINE_STORM=enforce LINE_STORM_US=$STORM_US)
# name|case|expect (pass, fail or ref)|build.sh settings
RUNS=(
  "selftest|selftest|pass|${ST[*]}"
  "selftest-1ms|selftest|ref|${ST1[*]}"
  "rearm_race|rearm_race|pass|${ST[*]} KMSI_END=rearm_race"
  "bind_race|bind_race|pass|${ST[*]} KMSI_END=bind_race"
  "torn_rearm|torn_rearm|pass|${ST[*]} KMSI_END=torn_rearm"
  "noop|noop|pass|${FNT[*]} RAW_UNIT=$OUT/unit/xhc0"
  "storm|storm|pass|${ENF[*]} RAW_UNIT=$OUT/unit/xhc1"
  "report|report|pass|${FNT[*]} LINE_STORM_LIMIT=64 RAW_UNIT=$OUT/unit/xhc2"
  "forge|forge|pass|${FNT[*]} RAW_UNIT=$OUT/unit/xhc0 IR_SELFTEST=2"
  "linestop|linestop|pass|${FNT[*]} RAW_UNIT=$OUT/unit/xhc0 LINE_STOP_TEST=1"
  "neg-linestop_bare|linestop|fail|${FNT[*]} RAW_UNIT=$OUT/unit/xhc0 LINE_STOP_TEST=2"
  "neg-no_msi_off|selftest|fail|${ST[*]} KMSI_NEG=no_msi_off"
  "neg-no_step2b|selftest|fail|${ST[*]} KMSI_NEG=no_step2b"
  "neg-allow_raise|selftest|fail|${ST[*]} KMSI_NEG=allow_raise"
  "neg-count_wake|selftest|fail|${ST[*]} KMSI_NEG=count_wake"
  "neg-st_no_mask|selftest|fail|${ST[*]} KMSI_NEG=no_mask"
  "neg-rearm_no_torn|rearm_race|fail|${ST[*]} KMSI_END=rearm_race KMSI_NEG=rearm_no_torn"
  "neg-keep_closure|bind_race|fail|${ST[*]} KMSI_END=bind_race KMSI_NEG=keep_closure"
  "neg-no_owner_check|torn_rearm|fail|${ST[*]} KMSI_END=torn_rearm K6_NEG=no_owner_check"
  "neg-no_mask|storm|fail|${ENF[*]} RAW_UNIT=$OUT/unit/xhc1 KMSI_NEG=no_mask"
  "neg-maskbit_only|storm|fail|${ENF[*]} RAW_UNIT=$OUT/unit/xhc1 KMSI_NEG=maskbit_only"
  "neg-no_strip|storm|fail|${ENF[*]} RAW_UNIT=$OUT/unit/xhc1 KMSI_NEG=no_strip"
  "neg-vendor_walk|noop|fail|${FNT[*]} RAW_UNIT=$OUT/unit/xhc0 KMSI_NEG=vendor_walk"
  "neg-stop_no_msi_off|noop|fail|${FNT[*]} RAW_UNIT=$OUT/unit/xhc0 STOP_NEG=no_msi_off"
)
want=" $* "
sel=()
for r in "${RUNS[@]}"; do
  IFS='|' read -r name case expect settings <<<"$r"
  [ $# -eq 0 ] || [[ "$want" == *" $name "* ]] || continue
  [ "$expect" != ref ] || [ "${KMSI_REF:-0}" = 1 ] || [[ "$want" == *" $name "* ]] || continue
  sel+=("$r")
  # The builds one at a time; the runs below in parallel, each through $GATE.
  env KRAKEN_EFI_OUT="$OUT/img/$name" $settings bash "$ROOT/runtime/efi/build.sh" x64 >"$OUT/runs/$name.build.log" 2>&1 ||
    { echo "$name: build FAILED (see $OUT/runs/$name.build.log)"; exit 1; }
done
pids=() names=() refs=()
for r in "${sel[@]}"; do
  IFS='|' read -r name case expect settings <<<"$r"
  img=$(dirname "$(ls "$OUT/img/$name"/x64*/esp.img)")
  neg=(); [ "$expect" = fail ] && neg=(--neg)
  $GATE python3 "$HERE/kmsi_test.py" "$case" "$img" "$OUT/runs/$name" "${neg[@]}" >"$OUT/runs/$name.log" 2>&1 &
  pids+=($!) names+=("$name") refs+=("$expect")
done
rc=0
for i in "${!pids[@]}"; do
  if wait "${pids[$i]}"; then r=PASS; else r=FAIL; fi
  if [[ "${refs[$i]}" == ref ]]; then r=REF-$r; elif [ $r = FAIL ]; then rc=1; fi
  echo "${names[$i]}: $r ($(tail -n 1 "$OUT/runs/${names[$i]}.log" 2>/dev/null))"
done
exit $rc
