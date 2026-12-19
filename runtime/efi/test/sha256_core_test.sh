#!/bin/sh
# Host test of sha256_core.h (IMG-B's SHA-256): sha256_core_test.cc, with
# random files of 335360 (the GuC blob's size), 4096, 13, 16, 1 and 0 bytes
# checked against sha256sum. With SHA256_LEAN=<path of
# Scc/Cert/Sha256.lean> (the compiler repository's), the header's round
# constants and initial hash value are also compared, in order, with the
# Lean file's k and h0.
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
CXX=${HOSTCXX:-clang++}
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
"$CXX" -std=c++17 -Wall -Wextra -Werror -O1 -o "$T/t" "$HERE/sha256_core_test.cc"
set --
for n in 335360 4096 13 16 1 0; do
  head -c "$n" /dev/urandom >"$T/r$n"
  set -- "$@" "$T/r$n" "$(sha256sum <"$T/r$n" | cut -d' ' -f1)"
done
"$T/t" "$@"
if [ -n "${SHA256_LEAN:-}" ]; then
  # Every 8-digit hex constant, in file order: the 64 round constants, then
  # the 8 words of the initial hash value.
  consts() { awk '{ while (match($0, /0x[0-9a-fA-F]{8}/)) { print tolower(substr($0, RSTART, 10)); $0 = substr($0, RSTART + 10) } }' "$1"; }
  consts "$HERE/../stub/sha256_core.h" >"$T/c"
  awk '/^def k |^def h0 /{on=1} on&&/\]/{print; on=0; next} on' "$SHA256_LEAN" >"$T/lean_kh"
  consts "$T/lean_kh" >"$T/l"
  if [ "$(wc -l <"$T/c")" = 72 ] && cmp -s "$T/c" "$T/l"; then
    echo "ok sha256 round constants and initial hash = Sha256.lean k and h0 (72 constants)"
  else
    echo "FAIL sha256 round constants or initial hash differ from Sha256.lean (header $(wc -l <"$T/c"), lean $(wc -l <"$T/l"))"
    exit 1
  fi
fi
