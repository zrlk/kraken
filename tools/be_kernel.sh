#!/usr/bin/env bash
# Kernel cost of scc-be-x64's refusal checks over the Wi-Fi tests (untrusted measurement).
#
# Usage: tools/be_kernel.sh [LEVEL] [JOBS]   (default level 2, 4 jobs)
#
# For each wifi/*/test_*.u, scc-be-lean writes one decide +kernel file per checked function;
# each file is elaborated with `lake env lean` (one process per file, JOBS at a time), and its
# wall time and peak RSS are recorded in WORK/times.txt (test function instructions seconds KB).
# Prints the totals, the largest and the slowest. A file that fails to elaborate is a FAIL.
# Environment: WORK (default /tmp/kraken-be-kernel-$USER).
set -u
ROOT=$(cd "$(dirname "$0")/.." && pwd)
cd "$ROOT" || exit 2
LEVEL=${1:-2}; JOBS=${2:-4}
WORK=${WORK:-/tmp/kraken-be-kernel-$USER}
rm -rf "$WORK"; mkdir -p "$WORK"
: > "$WORK/list.txt"
for t in wifi/*/test_*.u; do
  b=$(basename "$t" .u)
  .lake/build/bin/scc-be-lean --be-level "$LEVEL" -I "$(dirname "$t")" -I wifi/crypto -I wifi/frame \
    "$WORK/$b" "$t" 2>/dev/null | while read -r f n; do echo "$b $f $n" >> "$WORK/list.txt"; done
done
export ROOT WORK
xargs -P "$JOBS" -L 1 bash -c '
  b=$0; f=$1; n=$2
  if /usr/bin/time -f "%e %M" -o "$WORK/$b/$f.time" lake env lean "$WORK/$b/$f.lean" > "$WORK/$b/$f.log" 2>&1; then
    echo "$b $f $n $(cat "$WORK/$b/$f.time")"
  else
    echo "FAIL $b $f $n $(tail -1 "$WORK/$b/$f.time")"
  fi' < "$WORK/list.txt" > "$WORK/times.txt"
awk '$1 != "FAIL" { n++; t += $4; if ($5 > m) { m = $5; mf = $1 " " $2 } if ($4 > s) { s = $4; sf = $1 " " $2 } }
     $1 == "FAIL" { f++ }
     END { printf "files %d, failed %d, total %.0f s, peak RSS %.2f GB (%s), slowest %.1f s (%s)\n", n, f, t, m / 1048576, mf, s, sf }' "$WORK/times.txt"
