#!/usr/bin/env bash
# Build and run every Wi-Fi library test (wifi/*/test_*.u) on x86-64 and AArch64, and print one
# line per test and architecture: `ok   ARCH AREA/TEST (SECONDS s)` when the program exits 0, else
# `FAIL ARCH AREA/TEST: …` with the exit status (each test encodes which vector and word failed
# in it; see the test's header comment).
#
# Usage: wifi/run_tests.sh [--arch x64|arm|both] [TEST.u ...]
#
# SCC is the scc driver (default: .lake/build/bin/scc).  x86-64 programs are assembled with GNU
# `as` and linked with `ld -static`; AArch64 programs are linked with clang and lld and run under
# `qemu-aarch64` (QEMU overrides it).  The import path of a test is its own directory, then
# wifi/crypto, then wifi/frame.
#
# First, a step of its own: the unchecked-status lint (tools/z5_lint.py: no checked write's status
# is dropped) on the same tests, and its fixture test (tools/z5_test/test.sh); one line, `ok   lint`
# or `FAIL lint: …`, counted with the tests.  LINT=0 skips it.
set -u

ROOT=$(cd "$(dirname "$0")/.." && pwd)
cd "$ROOT" || exit 2
SCC=${SCC:-$ROOT/.lake/build/bin/scc}
QEMU=${QEMU:-qemu-aarch64}
A64_CC="clang --target=aarch64-linux-gnu -march=armv8.4-a -nostdlib -static -fuse-ld=lld"
WORK="$ROOT/.lake/wifi-test"

ARCHES="x64 arm"
while [ $# -gt 0 ]; do
  case "$1" in
    --arch) case "$2" in both) ARCHES="x64 arm" ;; x64|arm) ARCHES="$2" ;; *) echo "unknown arch $2" >&2; exit 2 ;; esac; shift 2 ;;
    -*) echo "usage: $0 [--arch x64|arm|both] [TEST.u ...]" >&2; exit 2 ;;
    *) break ;;
  esac
done
if [ $# -gt 0 ]; then TESTS="$*"; else TESTS=$(ls wifi/*/test_*.u 2>/dev/null); fi

pass=0; fail=0
if [ "${LINT:-1}" = 1 ]; then
  mkdir -p "$WORK"
  if SCC="$SCC" python3 tools/z5_lint.py $TESTS >"$WORK/lint.out" 2>&1 &&
     SCC="$SCC" bash tools/z5_test/test.sh >>"$WORK/lint.out" 2>&1; then
    echo "ok   lint ($(tail -2 "$WORK/lint.out" | tr '\n' ' '))"; pass=$((pass + 1))
  else
    echo "FAIL lint: $(head -5 "$WORK/lint.out" | tr '\n' ' ')"; fail=$((fail + 1))
  fi
fi
for t in $TESTS; do
  dir=$(dirname "$t"); base=$(basename "$t" .u); area=$(basename "$dir")
  for a in $ARCHES; do
    w="$WORK/$a/$area"; mkdir -p "$w"; out="$w/$base"
    if ! "$SCC" --arch "$a" -I "$dir" -I wifi/crypto -I wifi/frame -o "$out.s" "$t" >"$out.scc" 2>&1; then
      echo "FAIL $a $area/$base: scc: $(head -3 "$out.scc" | tr '\n' ' ')"; fail=$((fail + 1)); continue
    fi
    if [ "$a" = x64 ]; then
      as -o "$out.o" "$out.s" && ld -static -o "$out" "$out.o" || { echo "FAIL $a $area/$base: link"; fail=$((fail + 1)); continue; }
      run=("$out")
    else
      $A64_CC -o "$out" "$out.s" || { echo "FAIL $a $area/$base: link"; fail=$((fail + 1)); continue; }
      run=("$QEMU" "$out")
    fi
    t0=$(date +%s.%N)
    "${run[@]}" >"$out.out" 2>"$out.err"; rc=$?
    t1=$(date +%s.%N)
    secs=$(echo "$t0 $t1" | awk '{ printf "%.2f", $2 - $1 }')
    if [ $rc -eq 0 ]; then
      echo "ok   $a $area/$base ($secs s)"; pass=$((pass + 1))
    else
      echo "FAIL $a $area/$base: exit $rc ($secs s)"; fail=$((fail + 1))
    fi
  done
done
echo "wifi tests: $pass passed, $fail failed"
[ $fail -eq 0 ]
