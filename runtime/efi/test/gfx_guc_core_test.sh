#!/bin/sh
# Host test of the GuC test image's pure helpers (gfx_guc_core.h,
# gfx_sha256_core.h): gfx_guc_core_test.cc, with random files of 335360
# (the board blob's size), 13, 16 and 1 bytes checked against sha256sum.
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
CXX=${HOSTCXX:-clang++}
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
"$CXX" -std=c++17 -Wall -Wextra -Werror -O1 -o "$T/t" "$HERE/gfx_guc_core_test.cc"
set --
for n in 335360 13 16 1; do
  head -c "$n" /dev/urandom >"$T/r$n"
  set -- "$@" "$T/r$n" "$(sha256sum <"$T/r$n" | cut -d' ' -f1)"
done
"$T/t" "$@"
