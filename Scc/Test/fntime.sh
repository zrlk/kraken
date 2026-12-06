#!/usr/bin/env bash
# A compile-time guard for scc on a program of many small functions (untrusted), both ISAs.
#
# The program: N functions (default 200), each a branch and three calls of the one before, and
# `main` calling the last (about 37000 lines of assembly). Before the GC tables' stage built its
# label map once per text (`Scc.Cert.MapsX64.emitTables` / `MapsA64.emitTables` rebuilt
# `Scc.Cert.Maps.labelMap` on every label lookup), and before the AArch64 frame sizes computed
# the argument areas once (`Scc.Lower.A64.framesOf` ran `Scc.IR.StackMap.argAreas` per
# function), scc needed 10.8 s (x64) and 12.8 s (arm) of user CPU time for it; after, 3.8 s and
# 4.5 s. Both grow with the square of N, so the bound sits between them, near their geometric
# mean: BOUND_X64_MS 6500 and BOUND_ARM_MS 7500 by default, each about 1.7 times the time after
# and 1.7 times below the time before.
#
# The bound is on the compiler's user CPU time (bash's `time`, which counts the `scc` driver and
# the `scc-x64`/`scc-arm` it waits for), not on wall time, so that a loaded machine does not fail
# it. It passes if any of 3 attempts is within the bound (it stops at the first that is). The
# program is generated here; nothing is committed for it.
#
# Usage: Scc/Test/fntime.sh [--arch x64|arm|both]
# Exit status 0 when every architecture compiles the program within its bound, 1 otherwise.
# `scc` is built first (`lake` from `$LAKE`), unless SCC names a driver to time instead (with
# its `scc-x64` and `scc-arm` next to it).
set -u
LAKE=${LAKE:-lake}
N=${N:-200}
BOUND_X64_MS=${BOUND_X64_MS:-6500}
BOUND_ARM_MS=${BOUND_ARM_MS:-7500}
ARCHES="x64 arm"
case "${1:-}" in
  "") ;;
  --arch) case "${2:-}" in x64|arm) ARCHES=$2 ;; both) ;; *) echo "usage: $0 [--arch x64|arm|both]" >&2; exit 2 ;; esac ;;
  *) echo "usage: $0 [--arch x64|arm|both]" >&2; exit 2 ;;
esac
cd "$(dirname "$0")/../.."
if [ -z "${SCC:-}" ]; then
  "$LAKE" build scc scc_x64 scc_arm >/dev/null || { echo "fntime: lake build scc failed"; exit 1; }
  SCC=.lake/build/bin/scc
fi
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT

# The program: f0 returns its argument; f_i branches on its argument and calls f_{i-1} once on
# one side and twice on the other; main calls f_{N-1}.
{
  printf 'def f0(x : Int) : Int =\n  ret x\n\n'
  for ((i = 1; i < N; i++)); do
    printf 'def f%d(x : Int) : Int =\n  if x = %d then\n    let y = f%d(x)\n    ret y\n' "$i" "$i" $((i - 1))
    printf '  else\n    let z = f%d(x)\n    let w = f%d(z)\n    ret w\n\n' $((i - 1)) $((i - 1))
  done
  printf 'def main(me : ThreadId) : Int =\n  let r = f%d(0)\n  ret r\n' $((N - 1))
} >"$T/fns.u"

# User CPU and wall time of one compilation for architecture `$1`, in ms (`TIMEFORMAT` gives
# seconds with three decimals); the compiler's status in `st`.
attempt() {
  local TIMEFORMAT='%3U %3R' u r
  { time "$SCC" --arch "$1" -o "$T/fns.s" "$T/fns.u" >"$T/err" 2>&1; } 2>"$T/time"; st=$?
  read -r u r <"$T/time"
  user_ms=$((10#${u/./})); wall_ms=$((10#${r/./}))
}

fail=0
for a in $ARCHES; do
  if [ "$a" = x64 ]; then bound=$BOUND_X64_MS; else bound=$BOUND_ARM_MS; fi
  done_a=""
  for k in 1 2 3; do
    attempt "$a"
    if [ "$st" != 0 ]; then
      echo "FAIL fntime $a: scc exited $st: $(head -n 1 "$T/err")"; done_a=fail; break
    fi
    if [ "$user_ms" -le "$bound" ]; then
      echo "fntime $a: ok ($user_ms ms user, $wall_ms ms wall on $N functions, bound $bound ms user; attempt $k)"
      done_a=ok; break
    fi
  done
  if [ -z "$done_a" ]; then
    echo "FAIL fntime $a: scc took $user_ms ms user, $wall_ms ms wall on $N functions (bound $bound ms user; 3 attempts)"
    done_a=fail
  fi
  [ "$done_a" = ok ] || fail=1
done
exit $fail
