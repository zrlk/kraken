#!/usr/bin/env bash
# Host test of stub/timer_queue_x64.h (the queue owner check). Builds the test and its
# mutant (the unlink before the fix), runs both: the test must pass and the
# mutant must fail. Needs clang++ (or CXX).
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
OUT=${OUT:-$HERE/../../../.lake/timer_queue_test}
CXX=${CXX:-clang++}
mkdir -p "$OUT"
"$CXX" -std=c++20 -O1 -Wall -Wextra -Werror -o "$OUT/t" "$HERE/timer_queue_test.cc" || exit 2
"$CXX" -std=c++20 -O1 -Wall -Wextra -Werror -DTIMER_QUEUE_MUTANT_OLD -o "$OUT/m" "$HERE/timer_queue_test.cc" || exit 2
timeout 20 "$OUT/t"; rt=$?
timeout 20 "$OUT/m" > "$OUT/m.out"; rm_=$?
echo "mutant (old unlink): exit $rm_, $(grep -c '^FAIL' "$OUT/m.out") failing checks"
if [ $rt -eq 0 ] && [ $rm_ -ne 0 ]; then echo "timer_queue_test: PASS"; exit 0; fi
echo "timer_queue_test: FAIL"; exit 1
