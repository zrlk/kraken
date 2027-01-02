#!/usr/bin/env bash
# The frame-pair dead-branch rows (x64; qemu_smoke.py --dead-branch ROW): builds each row's image from this
# directory's committed units, runs it, one at a time, and ends with a table. A row reads its verdict line,
# "dead branch ROW: MET | NOT MET (why) | VOID (why)"; a VOID re-boots the same image, up to 3 boots. NL1 is run
# only after KL0 reads MET, NL2 only after KL0s does (else VOID: its control is not MET).
#
# Usage: KRAKEN_QEMU_DIR=<dir> [QEMU_WRAP=<command>] runtime/efi/units/dom/rows.sh [ROW...]
#
#   QEMU_WRAP   a command put in front of each qemu_smoke.py run (for example a lock that bounds how many QEMUs a
#               shared machine runs at once). Default: none.
#   ROW         the rows below (default: all, in this order).
#
# Rows (unit; knob; MET iff):
#   "K1"  dl7_k;  -;                          exit 3; marker frame pairs dead scoped 0, dead >= 1; oracle dead >= 1
#   "K2"  dl7_ks; -;                          exit 3; marker and oracle dead scoped >= 1, dead 0
#   "N3"  dl7_k;  MARKER_DOM_NEG=fp_skip_dead; the marker's dead 0 while the oracle's dead >= 1 (VOID if it is 0)
#   "KL0" dl7_kl; -;                          exit 3; the audit's A, C and N >= 1 (exit 8 is NOT MET)
#   "KL0s" dl7_kls; -;                        as KL0
#   "NL1" dl7_kl; GC_VERIFY_DOM_NEG=fp_skip_dead;     the strict audit PANIC, no other (VOID: the veto, no end, A/C/N 0)
#   "NL2" dl7_kls; MARKER_DOM_NEG=fp_scoped_as_dead;  as NL1
# Every row also wants 0 ERROR and, but for NL1/NL2, 0 PANIC. Logs: .lake/dom-rows/<row>_<boot>.{build,qemu}.log.
# Exit status 0 when every row reads MET.
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../../../.." && pwd)
EFI=$ROOT/runtime/efi
: "${KRAKEN_QEMU_DIR:?set KRAKEN_QEMU_DIR (see qemu_smoke.py)}"
L=$ROOT/.lake/dom-rows
mkdir -p "$L"
ALL=(K1 K2 N3 KL0 KL0s NL1 NL2)
ROWS=("$@")
[ ${#ROWS[@]} -gt 0 ] || ROWS=("${ALL[@]}")
DAT="DOMAINS=1 HELD_STACK_CAP=131072 COLOURS=1 GC_MARKER_TEST=2 PHASE_HS=1 PHASE_SELFTEST=1 DRIVE_POLICY=always"
DAT+=" PHASE_FLIPS=2000 PHASE_FLIP_US=100 LVB_RAW_TEST=1 HEAP_MB=32 GC_VERIFY=1 GC_RECLAIM_TEST=1"
DAT+=" GC_VERIFY_ALLTHREADS=2 GC_VERIFY_EVERY=1000"
F="--domains --drive --phase --colours --lvb-raw-test --gc-marker-image --gc-verify --reclaim --phase-flips 2000"
F+=" --phase-flip-us 100 --smp 4 --unit-out '' --allthreads 2 --unit-end exit:3 --wait 1400"
# row | unit | build knob | qemu_smoke.py flag | the row that must read MET first
spec() {
  case "$1" in
    K1) echo "dl7_k|||" ;;
    K2) echo "dl7_ks|||" ;;
    N3) echo "dl7_k|MARKER_DOM_NEG=fp_skip_dead|--marker-dom-neg 9|" ;;
    KL0) echo "dl7_kl|||" ;;
    KL0s) echo "dl7_kls|||" ;;
    NL1) echo "dl7_kl|GC_VERIFY_DOM_NEG=fp_skip_dead|--gc-verify-dom-neg 1|KL0" ;;
    NL2) echo "dl7_kls|MARKER_DOM_NEG=fp_scoped_as_dead|--marker-dom-neg 10|KL0s" ;;
    *) return 1 ;;
  esac
}
for r in "${ROWS[@]}"; do spec "$r" > /dev/null || { echo "rows.sh: no row $r (rows: ${ALL[*]})" >&2; exit 2; }; done
declare -A V
TABLE=()
bad=0
for r in "${ROWS[@]}"; do
  IFS='|' read -r unit knob flag gate <<< "$(spec "$r")"
  v="VOID (not run)"
  if [ -n "$gate" ] && [ "${V[$gate]:-}" != MET ]; then
    v="VOID (its control $gate is not MET${V[$gate]:+: ${V[$gate]}})"
  elif ! env $DAT $knob RAW_UNIT="$HERE/$unit/raw" bash "$EFI/"build.sh x64 > "$L/$r.build.log" 2>&1 < /dev/null; then
    v="NOT MET (build failed)"
  else
    for b in 1 2 3; do
      eval "set -- $F $flag --dead-branch $r"
      ${QEMU_WRAP:-} python3 "$EFI/"qemu_smoke.py x64 "$@" > "$L/${r}_$b.qemu.log" 2>&1 < /dev/null
      v=$(tr -d '\r' < "$L/${r}_$b.qemu.log" | sed -n "s/^dead branch $r: \(MET\|NOT MET.*\|VOID.*\)$/\1/p" | tail -1)
      [ -n "$v" ] || v="VOID (no verdict line)"
      echo "$r boot $b: $v"
      case "$v" in VOID*) ;; *) break ;; esac
    done
  fi
  V[$r]=$v
  [ "$v" = MET ] || bad=1
  TABLE+=("$(printf '%-5s %s' "$r" "$v")")
done
echo "== dom rows"
printf '%s\n' "${TABLE[@]}"
exit $bad
