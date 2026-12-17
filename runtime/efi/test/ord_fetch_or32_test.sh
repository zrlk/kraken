#!/usr/bin/env bash
# Host test of stub/ord_x64.asm OrdFetchOr32 (see ord_fetch_or32_test.cc),
# plus mutants of the routine: the LOCK prefix dropped, and the retry after
# a failed CMPXCHG dropped. The test must pass and each mutant must fail
# (on a host with at least 2 CPUs). Needs nasm and clang++ (or CXX).
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
OUT=${OUT:-$HERE/../../../.lake/ord_fetch_or32_test}
CXX=${CXX:-clang++}
A="$HERE/../stub/ord_x64.asm"
build() {  # build NAME SED-EXPR: the routine file through sed, then the test against it
  local d="$OUT/$1"
  mkdir -p "$d"
  sed -e "$2" "$A" > "$d/ord_x64.asm"
  if [ "$1" != test ] && cmp -s "$A" "$d/ord_x64.asm"; then echo "$1: mutant anchor missing"; exit 2; fi
  nasm -f elf64 -o "$d/ord_x64.o" "$d/ord_x64.asm" || exit 2
  "$CXX" -std=c++20 -O1 -Wall -Wextra -Werror -pthread -no-pie -o "$d/t" "$HERE/ord_fetch_or32_test.cc" "$d/ord_x64.o" || exit 2
}
build test ''
build m_nolock '/^OrdFetchOr32:/,/^  ret/s/  lock cmpxchg \[rdi\], ecx/  cmpxchg [rdi], ecx/'
build m_noretry '/^OrdFetchOr32:/,/^  ret/{/  jnz \.again/d}'
timeout 120 "$OUT/test/t"; rt=$?
rc=0
[ $rt -eq 0 ] || rc=1
for m in m_nolock m_noretry; do
  timeout 120 "$OUT/$m/t" > "$OUT/$m.out"; r=$?
  echo "$m: exit $r, $(awk '/^FAIL/{n++} END{print n+0}' "$OUT/$m.out") failing checks; $(awk '/^rounds/' "$OUT/$m.out")"
  [ $r -ne 0 ] || rc=1
done
if [ $rc -eq 0 ]; then echo "ord_fetch_or32_test: PASS"; exit 0; fi
echo "ord_fetch_or32_test: FAIL"; exit 1
