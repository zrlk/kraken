#!/usr/bin/env bash
# The safe-point drive's QEMU suite (x64; DRIVE_POLICY and SCHED_DRIVE in build.sh, the
# --drive* flags of qemu_smoke.py): builds each case's image and runs it, one at a time,
# and ends with a table of the cases, each PASS when qemu_smoke.py's exit status is the
# one the case expects (0, or 1 for the negative control, which must trip the watchdog).
#
# Usage: UNITS=<dir> KRAKEN_QEMU_DIR=<dir> [QEMU_WRAP=<command>] \
#          runtime/efi/drive_suite.sh [CASE...]
#
#   UNITS       a directory with the raw units spin7 and grow3, each
#               `scc --host raw` output linked with Scc/Test/rtl/board/raw.ld (not built here).
#               spinN runs N compute threads and exits with 2N+3; grow3 runs threads whose
#               recursion grows their stacks through morestack and exits with 1152288000.
#   QEMU_WRAP   a command put in front of each qemu_smoke.py run (for example a lock that
#               bounds how many QEMUs a shared machine runs at once). Default: none.
#   CASE        the cases below (default: all). Each builds into its own image directory
#               (build.sh's suffixes), so a later case does not overwrite an earlier one's.
#
# Cases (name: image; what PASS asks):
#   grow_sched grow3, SCHED_DRIVE=1: stops at morestack's ret label, and a successor
#             of a stop at that ret label armed only at a safe point (a stop elsewhere
#             stops the system).
#   sched     spin7, SCHED_DRIVE=1: the scheduler drive goes on from block to block,
#             and the watchdog never fires.
#   noredrive (negative) spin7, SCHED_DRIVE=1 + THREAD_NEG=drive_no_redrive: the
#             watchdog fires in unit code with no kernel skip before it (its line
#             must be in the log).
#   wd_kspin  (named only, not in the default list: a test image) grow3,
#             SCHED_DRIVE=1 + SCHED_WD_KSPIN=1: 250 ms of kernel work under a live
#             drive; the watchdog's marks there are skipped (at least 1), and the
#             run passes.
# Logs: .lake/drive-suite/<case>.{build,qemu}.log. Exit status 0 when every case passes.
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../.." && pwd)
: "${UNITS:?set UNITS to a directory with the raw units spin7 grow3}"
: "${KRAKEN_QEMU_DIR:?set KRAKEN_QEMU_DIR (see qemu_smoke.py)}"
L=$ROOT/.lake/drive-suite
mkdir -p "$L"
ALL=(grow_sched sched noredrive)
CASES=("$@")
[ ${#CASES[@]} -gt 0 ] || CASES=("${ALL[@]}")
G=1152288000
# name | expected status | build variables | qemu_smoke.py flags [| a line the log must hold (ERE)]
spec() {
  case "$1" in
    grow_sched) echo "0|RAW_UNIT=$UNITS/grow3 DRIVE_POLICY=always SCHED_DRIVE=1|--drive --sched-drive --drive-min-ms-ret 1 --unit-out '' --unit-end exit:$G --wait 1400" ;;
    sched) echo "0|RAW_UNIT=$UNITS/spin7 DRIVE_POLICY=always SCHED_DRIVE=1|--drive --sched-drive --unit-out '' --unit-end exit:17 --wait 400" ;;
    wd_kspin) echo "0|RAW_UNIT=$UNITS/grow3 DRIVE_POLICY=always SCHED_DRIVE=1 SCHED_WD_KSPIN=1|--drive --sched-drive --sched-wd-kspin --drive-min-ms-ret 1 --unit-out '' --unit-end exit:$G --wait 1400" ;;
    noredrive) echo "1|RAW_UNIT=$UNITS/spin7 DRIVE_POLICY=always SCHED_DRIVE=1 THREAD_NEG=drive_no_redrive|--drive --sched-drive --sched-no-redrive --unit-out '' --unit-end exit:17 --wait 200|^drive: SCHED_DRIVE watchdog: no stop in 100 ms; rip [0-9a-f]+ in unit code, kernel skips 0\$" ;;
    *) return 1 ;;
  esac
}
for c in "${CASES[@]}"; do spec "$c" > /dev/null || { echo "drive_suite: no case $c (cases: ${ALL[*]} wd_kspin)" >&2; exit 2; }; done
TABLE=()
bad=0
for c in "${CASES[@]}"; do
  IFS='|' read -r want vars flags must <<< "$(spec "$c")"
  env $vars bash "$HERE/build.sh" x64 > "$L/$c.build.log" 2>&1 < /dev/null
  brc=$?
  if [ $brc != 0 ]; then
    TABLE+=("$(printf '%-10s FAIL  build rc %s' "$c" "$brc")"); bad=1; continue
  fi
  eval "set -- $flags"
  ${QEMU_WRAP:-} python3 "$HERE/qemu_smoke.py" x64 "$@" > "$L/$c.qemu.log" 2>&1 < /dev/null
  rc=$?
  if [ "$rc" = "$want" ]; then r=PASS; else r=FAIL; bad=1; fi
  note=""
  if [ -n "$must" ] && ! tr -d '\r' < "$L/$c.qemu.log" | grep -Eq -- "$must"; then
    r=FAIL; bad=1; note=", its line missing"
  fi
  TABLE+=("$(printf '%-10s %s  qemu_smoke rc %s (want %s)%s' "$c" "$r" "$rc" "$want" "$note")")
  echo "${TABLE[-1]}"
done
echo "== drive suite"
printf '%s\n' "${TABLE[@]}"
exit $bad
