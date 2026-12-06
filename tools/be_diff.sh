#!/usr/bin/env bash
# Differential test of scc-be-x64 against scc (x86-64; untrusted test script).
#
# Usage: tools/be_diff.sh [--text] [--keep DIR]
#
# Compiles every accepted test program with both compilers: Scc/Test/*.w and
# Scc/Test/restricted/*.w (reject_* skipped), the back end's own tests Scc/Be/test/*.w, the Wi-Fi tests wifi/*/test_*.u (with the
# import path of wifi/run_tests.sh) and the ping tests Scc/Test/ping/t_*.u (compiled from
# the .u, in their directory). With --text, the two assembler texts must be byte-identical
# (the spill-all passthrough). Otherwise each program is assembled (GNU as), linked
# (ld -static) and run from both texts: the standard output and the exit status of the
# scc-be-x64 binary must equal those of the scc binary, and the expected files where they
# exist (T.out, T.code for Scc/Test; exit 0 and t.out for ping; exit 0 for Wi-Fi).
# A program run T.runs times (T.runs) is run that many times. In both modes the stack-map
# tables must list the same slots per function (tools/be_maps.py), and with SCC_BASE set
# (another scc, e.g. one built at the base commit) scc's text must equal SCC_BASE's.
#
# Environment: SCC_ARGS (extra arguments of both compilers, e.g. "--gc lvb --lvb-force", the
# barrier mode; a program scc refuses under them is skipped),
# SCC (default .lake/build/bin/scc), BE (default .lake/build/bin/scc-be-x64),
# BE_ARGS (extra arguments of scc-be-x64, e.g. "--be-level 2 --be-check"),
# WORK (default /tmp/kraken-be-diff-$USER), TIMEOUT seconds per run (default 120).
set -u
ROOT=$(cd "$(dirname "$0")/.." && pwd)
cd "$ROOT" || exit 2
SCC=${SCC:-$ROOT/.lake/build/bin/scc}
BE=${BE:-$ROOT/.lake/build/bin/scc-be-x64}
WORK=${WORK:-/tmp/kraken-be-diff-$USER}
TIMEOUT=${TIMEOUT:-120}
TEXT=0
while [ $# -gt 0 ]; do
  case "$1" in
    --text) TEXT=1; shift ;;
    --keep) WORK="$2"; shift 2 ;;
    *) echo "usage: $0 [--text] [--keep DIR]" >&2; exit 2 ;;
  esac
done
mkdir -p "$WORK"
# level 5 keeps references in registers: their slots leave the maps (tools/be_maps.py --refs)
MAPS_FLAGS=
case " ${BE_ARGS:-} " in *" --be-level 5 "*) MAPS_FLAGS=--refs ;; esac
pass=0; fail=0

# one program: name, directory to compile in, source (relative to it), expected code,
# expected stdout file (or empty), runs, extra scc arguments
one() {
  local name=$1 dir=$2 src=$3 code=$4 outf=$5 runs=$6; shift 6
  local w="$WORK/$name"
  if ! (cd "$dir" && "$SCC" ${SCC_ARGS:-} --arch x64 "$@" -o "$w.ref.s" "$src") >"$w.ref.log" 2>&1; then
    echo "SKIP $name: scc refuses: $(head -1 "$w.ref.log")"; return
  fi
  if ! (cd "$dir" && "$BE" ${BE_ARGS:-} ${SCC_ARGS:-} --arch x64 "$@" -o "$w.be.s" "$src") >"$w.be.log" 2>&1; then
    echo "FAIL $name: scc-be-x64: $(head -3 "$w.be.log" | tr '\n' ' ')"; fail=$((fail + 1)); return
  fi
  if [ -n "${SCC_BASE:-}" ]; then
    (cd "$dir" && "$SCC_BASE" ${SCC_ARGS:-} --arch x64 "$@" -o "$w.base.s" "$src") >/dev/null 2>&1
    cmp -s "$w.ref.s" "$w.base.s" || { echo "FAIL $name: scc's text differs from SCC_BASE's"; fail=$((fail + 1)); return; }
  fi
  if ! python3 "$ROOT/tools/be_maps.py" $MAPS_FLAGS "$w.ref.s" "$w.be.s" >"$w.maps.log" 2>&1; then
    echo "FAIL $name: stack maps: $(head -2 "$w.maps.log" | tr '\n' ' ')"; fail=$((fail + 1)); return
  fi
  if [ "$TEXT" = 1 ]; then
    if cmp -s "$w.ref.s" "$w.be.s"; then pass=$((pass + 1)); echo "ok   $name (text)"
    else echo "FAIL $name: texts differ"; fail=$((fail + 1)); fi
    return
  fi
  local k
  for k in ref be; do
    as -o "$w.$k.o" "$w.$k.s" && ld -static -o "$w.$k" "$w.$k.o" \
      || { echo "FAIL $name: link ($k)"; fail=$((fail + 1)); return; }
  done
  local i rc1 rc2
  for i in $(seq 1 "$runs"); do
    timeout "$TIMEOUT" "$w.ref" >"$w.ref.out" 2>/dev/null; rc1=$?
    timeout "$TIMEOUT" "$w.be" >"$w.be.out" 2>/dev/null; rc2=$?
    if [ "$rc1" != "$rc2" ]; then echo "FAIL $name: exit $rc2, scc's binary $rc1 (run $i)"; fail=$((fail + 1)); return; fi
    if ! cmp -s "$w.ref.out" "$w.be.out"; then echo "FAIL $name: stdout differs from scc's binary (run $i)"; fail=$((fail + 1)); return; fi
    if [ -n "$code" ] && [ "$rc2" != "$code" ]; then echo "FAIL $name: exit $rc2, expected $code"; fail=$((fail + 1)); return; fi
    if [ -n "$outf" ] && ! cmp -s "$outf" "$w.be.out"; then echo "FAIL $name: stdout differs from $outf"; fail=$((fail + 1)); return; fi
  done
  pass=$((pass + 1)); echo "ok   $name (exit $rc2)"
}

for t in Scc/Test/*.w Scc/Test/restricted/*.w; do
  b=$(basename "$t" .w); case "$b" in reject_*) continue ;; esac
  d=$(dirname "$t"); code=0; [ -f "$d/$b.code" ] && code=$(cat "$d/$b.code")
  outf=/dev/null; [ -f "$d/$b.out" ] && outf="$ROOT/$d/$b.out"
  runs=1; [ -f "$d/$b.runs" ] && runs=$(cat "$d/$b.runs")
  one "$b" "$ROOT/$d" "$b.w" "$code" "$outf" "$runs"
done
for t in Scc/Be/test/*.w; do
  b=$(basename "$t" .w)
  one "be_$b" "$ROOT/Scc/Be/test" "$b.w" "" "" 1
done
for t in wifi/*/test_*.u; do
  d=$(dirname "$t"); b=$(basename "$t" .u)
  one "wifi_$b" "$ROOT" "$t" 0 "" 1 -I "$d" -I wifi/crypto -I wifi/frame
done
for t in Scc/Test/ping/t_*.u; do
  b=$(basename "$t" .u)
  one "ping_$b" "$ROOT/Scc/Test/ping" "$b.u" 0 "$ROOT/Scc/Test/ping/$b.out" 1
done
echo "be_diff: $pass passed, $fail failed"
[ $fail -eq 0 ]
