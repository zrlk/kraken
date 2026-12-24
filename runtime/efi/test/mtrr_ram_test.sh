#!/bin/sh
# Host test of the RAM MTRR-type core (stub/mtrr_ram_core.h) against the
# bare-metal kit's mtrr_type_of, extracted unchanged from
# runtime/board/hwval/bm/src/paging.c (its struct from bm.h); then a mutant
# core in which UC does not win an overlap, which the test must fail.
# Runs from the repository's top (git rev-parse).
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$HERE"
cd "$(git rev-parse --show-toplevel)"
KIT=runtime/board/hwval/bm/src
EFI=runtime/efi
CXX=${HOSTCXX:-clang++}
T=$(mktemp -d)
M=$(mktemp -d)
trap 'rm -rf "$T" "$M"' EXIT
{
  echo '#include <stdint.h>'
  echo 'typedef uint32_t u32; typedef uint64_t u64;'
  awk '/^struct mtrr_state \{/,/^\};/' "$KIT/bm.h"
  echo 'static uint64_t kit_phys_mask_value;'
  echo 'static u64 phys_mask(void) { return kit_phys_mask_value; }'
  awk '/^int mtrr_type_of\(/,/^\}/' "$KIT/paging.c"
} | (cd "$T" && cat >kit_ref.h)
(cd "$T" && grep -q 'return -1;' kit_ref.h) || { echo "mtrr_ram_test: FAIL: kit evaluator not extracted"; exit 1; }
"$CXX" -std=c++17 -nostdlib++ -fno-exceptions -fno-rtti -Wall -Wextra -Werror -Wno-unused-function -O1 \
  -I "$T" -I "$EFI/stub" -o "$T/t" "$EFI/test/mtrr_ram_test.cc"
"$T/t" >"$T/out" || { cat "$T/out"; exit 1; }
tail -1 "$T/out"
sed 's|  if (any_uc) return kUc;|  (void)any_uc;|' "$EFI/stub/mtrr_ram_core.h" | (cd "$M" && cat >mtrr_ram_core.h)
(cd "$M" && grep -q '(void)any_uc;' mtrr_ram_core.h) || { echo "mtrr_ram_test: FAIL: mutant not applied"; exit 1; }
"$CXX" -std=c++17 -nostdlib++ -fno-exceptions -fno-rtti -O1 -Wno-unused-function \
  -I "$M" -I "$T" -o "$T/m" "$EFI/test/mtrr_ram_test.cc"
if "$T/m" >"$T/mout"; then
  echo "mtrr_ram_test: FAIL: a core in which UC does not win passed"; exit 1
fi
echo "mutant UC-does-not-win: caught ($(grep -c '  FAIL' "$T/mout") failures) (ok)"
