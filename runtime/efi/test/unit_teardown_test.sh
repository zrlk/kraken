#!/usr/bin/env bash
# Host test of stub/unit_teardown_x64.h (the order). Builds the test and
# its mutant (reuse allowed after bus mastering off alone), runs both: the
# test must pass and the mutant must fail. Needs clang++ (or CXX).
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
OUT=${OUT:-$HERE/../../../.lake/unit_teardown_test}
CXX=${CXX:-clang++}
mkdir -p "$OUT"
"$CXX" -std=c++20 -O1 -Wall -Wextra -Werror -o "$OUT/t" "$HERE/unit_teardown_test.cc" || exit 2
"$CXX" -std=c++20 -O1 -Wall -Wextra -Werror -DUNIT_TEARDOWN_MUTANT \
  -o "$OUT/m" "$HERE/unit_teardown_test.cc" || exit 2
timeout 20 "$OUT/t"; rt=$?
timeout 20 "$OUT/m" > "$OUT/m.out"; rm_=$?
nf=$(grep -c '^FAIL' "$OUT/m.out")
echo "mutant (reuse after bus mastering off alone): exit $rm_, $nf failing checks"
if [ $rt -eq 0 ] && [ $rm_ -ne 0 ]; then echo "unit_teardown_test: PASS"; exit 0; fi
echo "unit_teardown_test: FAIL"; exit 1
