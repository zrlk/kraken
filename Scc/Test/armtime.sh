#!/usr/bin/env bash
# A compile-time guard for `scc --arch arm` on one long function (untrusted).
#
# The program: `main` fills a 256-byte buffer with one `xchg` per byte (the
# shape of a big byte literal: about 2300 AArch64 instructions in one
# function, no loop). Before the frame-record fix in `Scc.Cert.MapsA64.classifyOp`
# (the epilogue's `ldr x29, [sp, #R]` / `ldr x30, [sp, #R + 8]` counted as reads
# of slots 0 and 8, so the GC tables' slot liveness, `Scc.Cert.Maps.liveSlots`,
# took a round per instruction) scc-arm needed 3.8 s of user CPU time for it, and
# its time grew with the square of the function's length; after it, 0.39 s
# (median of 7 runs), as scc-x64.
#
# The bound is on the compiler's user CPU time (bash's `time`, which counts the
# `scc` driver and the `scc-arm` it waits for), not on wall time, so that a
# loaded or oversubscribed machine does not fail it: 4 times that median,
# rounded up (BOUND_MS, default 1600 ms). It passes if any of 3 attempts is
# within the bound (it stops at the first that is), for the rest of the noise.
# The program is generated here, nothing is committed for it.
#
# Usage: Scc/Test/armtime.sh
# Exit status 0 when scc-arm compiles the program within the bound, 1 when it
# fails or takes longer. `scc` is built first (`lake` from `$LAKE`), unless
# SCC names a driver to time instead (with its `scc-arm` next to it).
set -u
LAKE=${LAKE:-lake}
N=${N:-256}
BOUND_MS=${BOUND_MS:-1600}
cd "$(dirname "$0")/../.."
if [ -z "${SCC:-}" ]; then
  "$LAKE" build scc >/dev/null || { echo "armtime: lake build scc failed"; exit 1; }
  SCC=.lake/build/bin/scc
fi
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT

# The program: N one-byte `xchg`s into a fresh N-byte buffer, then one load.
{
  printf 'def main(me : ThreadId) : Int =\n'
  printf '  let «s.n» = nameI %d  let s = newBuf[U8] «s.n»\n' "$N"
  printf '   '
  for ((i = 0; i < N; i++)); do
    printf ' let «s.%d» = xchg s[%d] (cvt U8 %d)' "$i" "$i" $((i % 256))
  done
  printf '\n  let x = load s[1]\n  ret (toInt x)\n'
} >"$T/long.u"

# User CPU and wall time of one compilation, in ms (`TIMEFORMAT` gives seconds
# with three decimals); the compiler's status in `st`.
attempt() {
  local TIMEFORMAT='%3U %3R' u r
  { time "$SCC" --arch arm -o "$T/long.s" "$T/long.u" >"$T/err" 2>&1; } 2>"$T/time"; st=$?
  read -r u r <"$T/time"
  user_ms=$((10#${u/./})); wall_ms=$((10#${r/./}))
}

for k in 1 2 3; do
  attempt
  if [ "$st" != 0 ]; then
    echo "FAIL armtime: scc --arch arm exited $st: $(head -n 1 "$T/err")"; exit 1
  fi
  if [ "$user_ms" -le "$BOUND_MS" ]; then
    echo "armtime: ok ($user_ms ms user, $wall_ms ms wall on a $N-byte literal, bound $BOUND_MS ms user; attempt $k)"
    exit 0
  fi
done
echo "FAIL armtime: scc --arch arm took $user_ms ms user, $wall_ms ms wall on a $N-byte literal (bound $BOUND_MS ms user; 3 attempts)"
exit 1
