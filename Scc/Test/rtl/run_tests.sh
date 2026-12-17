#!/usr/bin/env bash
# The host tests of the RTL8168 unit's decoding (untrusted test script): each t_*.u here
# is compiled straight from .u by scc (-I Scc/Test/ping for Out.u, -I here for RtlDec.u),
# assembled and linked as Scc/Test/ping/run_tests.sh does (x64: GNU as and ld -static;
# arm: clang and lld, run under qemu-aarch64 -cpu max), and run; standard output must
# equal t.out (written by ref.py, the independent reference) and the exit status 0.
# Nothing is built.
#
# Usage: SCC=<scc> Scc/Test/rtl/run_tests.sh [--arch x64|arm]... (default: x64)
# Environment: SCC (default .lake/build/bin/scc), WORK (default /tmp/kraken-rtl-test-$USER).
set -u

HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../../.." && pwd)
SCC=${SCC:-$ROOT/.lake/build/bin/scc}
WORK=${WORK:-/tmp/kraken-rtl-test-$USER}
A64_CC="clang --target=aarch64-linux-gnu -march=armv8.4-a -nostdlib -static -fuse-ld=lld"
ARCHES=""
while [ $# -gt 0 ]; do
  case "$1" in
    --arch) ARCHES="$ARCHES $2"; shift 2 ;;
    *) echo "usage: $0 [--arch x64|arm]..." >&2; exit 2 ;;
  esac
done
[ -z "$ARCHES" ] && ARCHES="x64"
mkdir -p "$WORK"
python3 "$HERE/ref.py" | cmp -s - "$HERE/t_dec.out" ||
  { echo "FAIL: t_dec.out is not ref.py's output"; exit 1; }
pass=0; fail=0
for src in "$HERE"/t_*.u; do
  t=$(basename "$src" .u)
  for arch in $ARCHES; do
    b="$WORK/$t.$arch"
    if ! "$SCC" --arch "$arch" -I "$ROOT/Scc/Test/ping" -I "$HERE" -o "$b.s" "$src" 2>"$b.scc.err"; then
      echo "FAIL $t ($arch): scc: $(cat "$b.scc.err")"; fail=$((fail + 1)); continue
    fi
    if [ "$arch" = x64 ]; then
      as -o "$b.o" "$b.s" && ld -static -o "$b" "$b.o"
    else
      $A64_CC -o "$b" "$b.s"
    fi 2>"$b.link.err" || { echo "FAIL $t ($arch): link: $(cat "$b.link.err")"; fail=$((fail + 1)); continue; }
    if [ "$arch" = x64 ]; then timeout 20 "$b" >"$b.out"; else timeout 60 qemu-aarch64 -cpu max "$b" >"$b.out"; fi
    rc=$?
    if [ $rc -ne 0 ]; then echo "FAIL $t ($arch): exit $rc"; fail=$((fail + 1)); continue; fi
    if ! cmp -s "$b.out" "$HERE/$t.out"; then
      echo "FAIL $t ($arch): stdout differs from $t.out"; diff "$b.out" "$HERE/$t.out" | head -5
      fail=$((fail + 1)); continue
    fi
    echo "ok   $t ($arch): $(wc -l <"$b.out") lines"; pass=$((pass + 1))
  done
done
echo "$pass passed, $fail failed"
[ $fail -eq 0 ]
