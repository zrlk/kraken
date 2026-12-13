#!/usr/bin/env bash
# The EEVDF run queue's host-side unit test (sched_eevdf_test.cc), with the
# host's clang++ (or $CXX): the queue as built must pass, and each mutant
# (KRAKEN_RQ_MUTANT 1: no eligibility test; 2: lag kept across a leave and
# a join; 3: negative lag dropped at a leave; 4: a wake joins without
# charging the running thread first; 5: a delayed thread woken after its
# debt was paid keeps its now positive lag; 6: a weight change keeps the
# virtual lag, so the lag in service scales; 7: the running node is never
# charged; 8: it is charged twice) must fail. "0p" is the queue as built
# with Div's portable (non-x86) path, KRAKEN_RQ_PORTABLE_DIV, and must pass
# too. Exit status 0 when all ten come out so.
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
OUT=${OUT:-$HERE/../../../.lake/sched_eevdf_test}
CXX=${CXX:-clang++}
mkdir -p "$OUT"
rc=0
for m in 0 0p 1 2 3 4 5 6 7 8; do
  defs=(-DKRAKEN_RQ_MUTANT=${m%p})
  [ "$m" = 0p ] && defs+=(-DKRAKEN_RQ_PORTABLE_DIV=1)
  "$CXX" -std=c++20 -O2 -Wall -Wextra -Werror "${defs[@]}" -o "$OUT/t$m" "$HERE/sched_eevdf_test.cc" ||
    { echo "mutant $m: build FAILED"; rc=1; continue; }
  "$OUT/t$m" > "$OUT/t$m.out" 2>&1; got=$?
  case $m in 0|0p) want=0 ;; *) want=1 ;; esac
  if [ $got = $want ]; then verdict=ok; else verdict=WRONG; rc=1; fi
  echo "mutant $m: exit $got, $( [ $want = 0 ] && echo 'must pass' || echo 'must fail'): $verdict | $(tail -1 "$OUT/t$m.out")"
done
echo "sched_eevdf_test.sh: $( [ $rc = 0 ] && echo PASS || echo FAIL )"
exit $rc
