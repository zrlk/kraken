#!/usr/bin/env bash
# The dispatch bench's board image (x64; M-a and
# M-c): THREAD_SELFTEST=8 with DISPATCH_BENCH=0 (today's switch) or 1
# (Resume publishes running[cpu] with xchg), on a board. The self-test
# runs instead of the unit; the raw unit is loaded all the same and must be
# one this kernel accepts, so it is f24 (f24_x64.s: scc's text of the unit
# the threads' identity builds use; linked here as drive/board.sh links its unit,
# byte-identical to the f24 those builds used). After the self-test the
# screen shows the "bench:" rows (one per result, each with chk = the row's
# sum mod 97) and "bench: done table N" (the sum mod 9973).
#
# Usage: runtime/efi/bench/board.sh [0|1]   (default 0)
#        the image is .lake/efi/x64-threadtest8/ (0) or x64-threadtest8-dbench1/ (1).
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../../.." && pwd)
B=${1:-0}
case "$B" in 0|1) ;; *) echo "board.sh: 0 or 1, not $B" >&2; exit 2 ;; esac
OUT=$ROOT/.lake/bench
mkdir -p "$OUT"
as -o "$OUT/f24.o" "$HERE/f24_x64.s"
ld -static -T "$ROOT/Scc/Test/elf/raw.ld" -z max-page-size=65536 -z noexecstack \
  -o "$OUT/f24" "$OUT/f24.o"
RAW_UNIT=$OUT/f24 THREAD_SELFTEST=8 DISPATCH_BENCH=$B bash "$ROOT/runtime/efi/build.sh" x64
