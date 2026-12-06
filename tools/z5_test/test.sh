#!/usr/bin/env bash
# Tests of the unchecked-status lint and the aborting writes:
# - tools/z5_lint.py on neg.u: its findings must be neg.expected's, with exit status 1;
# - abort_misfit.u must abort with "Int addition overflow" (exit 101) and abort_fit.u exit 0, on
#   x86-64 and AArch64 (built as wifi/run_tests.sh builds a test).
# SCC is the scc driver (default: .lake/build/bin/scc); QEMU runs AArch64 programs.
set -u
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
cd "$ROOT" || exit 2
SCC=${SCC:-$ROOT/.lake/build/bin/scc}; export SCC
QEMU=${QEMU:-qemu-aarch64}
A64_CC="clang --target=aarch64-linux-gnu -march=armv8.4-a -nostdlib -static -fuse-ld=lld"
W="$ROOT/.lake/z5-test"; mkdir -p "$W"
out=$(python3 tools/z5_lint.py -I tools/z5_test -I wifi/crypto tools/z5_test/neg.u 2>"$W/lint.err"); rc=$?
if [ $rc -eq 2 ]; then echo "z5_test: FAIL: $(head -1 "$W/lint.err")"; exit 1; fi
if [ $rc -ne 1 ]; then echo "z5_test: FAIL: exit status $rc, expected 1"; exit 1; fi
if ! diff <(echo "$out") tools/z5_test/neg.expected; then echo "z5_test: FAIL: findings differ"; exit 1; fi
n=$(echo "$out" | wc -l)
for a in x64 arm; do
  for p in abort_fit:0 abort_misfit:101; do
    t=${p%:*}; want=${p#*:}; o="$W/$t.$a"
    "$SCC" --arch "$a" -I wifi/crypto -o "$o.s" "tools/z5_test/$t.u" >"$o.scc" 2>&1 ||
      { echo "z5_test: FAIL: scc $a $t: $(head -2 "$o.scc" | tr '\n' ' ')"; exit 1; }
    if [ "$a" = x64 ]; then
      { as -o "$o.o" "$o.s" && ld -static -o "$o" "$o.o"; } || { echo "z5_test: FAIL: link $a $t"; exit 1; }
      "$o" >"$o.out" 2>"$o.err"; rc=$?
    else
      $A64_CC -o "$o" "$o.s" || { echo "z5_test: FAIL: link $a $t"; exit 1; }
      "$QEMU" "$o" >"$o.out" 2>"$o.err"; rc=$?
    fi
    [ "$rc" = "$want" ] || { echo "z5_test: FAIL: $a $t exit $rc, expected $want"; exit 1; }
    if [ "$want" = 101 ] && ! grep -q 'Int addition overflow' "$o.err"; then
      echo "z5_test: FAIL: $a $t: no \"Int addition overflow\" message"; exit 1
    fi
  done
done
echo "z5_test: ok ($n findings as expected; aborting writes abort on misfit, x64 and arm)"
