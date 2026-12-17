#!/bin/sh
# Host test of the GFX read-out core: the fake-machine test, then two
# mutants that must not compile (an Io with a write member; a core that
# calls a write).
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
CXX=${HOSTCXX:-clang++}
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
"$CXX" -std=c++17 -Wall -Wextra -Werror -O1 -o "$T/t" "$HERE/gfx_readout_test.cc"
"$T/t" >"$T/out" || { cat "$T/out"; exit 1; }
tail -1 "$T/out"
if "$CXX" -std=c++17 -fsyntax-only -DGFXRO_MUTANT_WRITE "$HERE/gfx_readout_test.cc" 2>"$T/m1"; then
  echo "gfx_readout_test: FAIL: an Io with Write32 compiled"; exit 1
fi
grep -q "must have no write member" "$T/m1" && echo "mutant Io.Write32: refused at compile time (ok)"
# A core that calls a write: the fake Io has no such member, so it cannot compile.
sed 's/  Page2(io, r);/  io.Write32(r->bar0, 0); Page2(io, r);/' "$HERE/../stub/gfx_readout_core.h" >"$T/gfx_readout_core.h"
sed 's|"../stub/gfx_readout_core.h"|"gfx_readout_core.h"|' "$HERE/gfx_readout_test.cc" >"$T/m2.cc"
grep -q 'io.Write32' "$T/gfx_readout_core.h" || { echo "gfx_readout_test: FAIL: mutant 2 not applied"; exit 1; }
if "$CXX" -std=c++17 -fsyntax-only "$T/m2.cc" 2>/dev/null; then
  echo "gfx_readout_test: FAIL: a core calling Write32 compiled"; exit 1
fi
echo "mutant core io.Write32: does not compile (ok)"
