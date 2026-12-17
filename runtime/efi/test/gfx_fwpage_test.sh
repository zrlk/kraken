#!/bin/sh
# Host test of the GFX forcewake-page core: the fake-machine cases, then two
# mutants that must fail (an Io with a write member must not compile; a core
# that reads PAT before the request must trip the "no GT read with the ack
# clear" check).
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
CXX=${HOSTCXX:-clang++}
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
"$CXX" -std=c++17 -Wall -Wextra -Werror -O1 -o "$T/t" "$HERE/gfx_fwpage_test.cc"
"$T/t" >"$T/out" || { cat "$T/out"; exit 1; }
tail -1 "$T/out"
if "$CXX" -std=c++17 -fsyntax-only -DGFXFW_MUTANT_WRITE "$HERE/gfx_fwpage_test.cc" 2>"$T/m1"; then
  echo "gfx_fwpage_test: FAIL: an Io with Write32 compiled"; exit 1
fi
grep -q "must have no general write member" "$T/m1" && echo "mutant Io.Write32: refused at compile time (ok)"
mkdir "$T/stub" "$T/test"
cp "$HERE/../stub/gfx_readout_core.h" "$T/stub/"
sed 's|  // From here the release follows the request on every path.|  (void)io.Mmio32(bar0 + kPat); // From here the release follows the request on every path.|' \
  "$HERE/../stub/gfx_fwpage_core.h" >"$T/stub/gfx_fwpage_core.h"
grep -q '(void)io.Mmio32(bar0 + kPat);' "$T/stub/gfx_fwpage_core.h" || { echo "gfx_fwpage_test: FAIL: mutant 2 not applied"; exit 1; }
cp "$HERE/gfx_fwpage_test.cc" "$T/test/"
"$CXX" -std=c++17 -O1 -o "$T/m2" "$T/test/gfx_fwpage_test.cc"
if "$T/m2" >"$T/m2out"; then
  echo "gfx_fwpage_test: FAIL: a GT read before the request passed"; exit 1
fi
grep -q "no GT read with the ack clear" "$T/m2out" && echo "mutant early PAT read: caught (ok)"
