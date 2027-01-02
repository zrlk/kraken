#!/usr/bin/env bash
# Source check of the runtime's 16-byte pairs (x64): a line slot's closure
# and a heap pair read by the marker are accessed only whole, by one aligned
# 16-byte load or locked exchange (entry.asm LineXchgClosure / LineEntry, x64.h
# Load16), never word by word. A torn pair cannot be shown by a run under
# QEMU: the window between two 8-byte accesses is a few instructions and no
# single-threaded test can land a reader in it. So this checks the text.
#
# Usage: w16_runtime_check.sh [STUB_DIR]   (default: runtime/efi/stub)
# Then it builds mutants of the checked files in a scratch copy (each puts
# one fixed access back as two 8-byte ones, or as a bare swap without the
# bind lock) and wants each refused.
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
STUB=${1:-$HERE/../stub}
check() {  # check DIR: prints each offending line, returns 1 if any
  local d=$1 bad=0
  # (1) no closure word by index in C/C++ (the declaration is closure[2]).
  awk '/closure\[[01]\]/ {print FILENAME ":" FNR ": " $0; n++} END {exit n > 0}' "$d"/*.cc "$d"/*.h || bad=1
  # (2) the marker reads a pair's target only through its 16-byte load.
  awk '/static_cast<int64_t>\(j \+ 1\)\]/ {print FILENAME ":" FNR ": " $0; n++} END {exit n > 0}' "$d"/domgc_x64.cc || bad=1
  # (3) the unit-end quiesce stops each line it handed out through LineUnbind
  # (the bind lock, then the locked exchange), not an exchange without the lock or a word store.
  local u
  u=$(awk '/^ *if \((gFnLine|gD2\[1\]\.line) != nullptr\) LineUnbind\((gFnLine|gD2\[1\]\.line)\);/ {n++} END {print n + 0}' "$d"/stub_x64.cc)
  if [ "$u" != 2 ]; then echo "$d/stub_x64.cc: $u unit-end LineUnbind stops, not 2"; bad=1; fi
  return $bad
}
check "$STUB"; rc=$?
echo "check: $([ $rc = 0 ] && echo clean || echo REFUSED)"
T=${OUT:-$HERE/../../../.lake/w16_runtime_check}
rm -rf "$T"; mkdir -p "$T"
mutant() {  # mutant NAME FILE SED
  local d=$T/$1
  mkdir -p "$d"; cp "$STUB"/*.cc "$STUB"/*.h "$d"/
  sed -i -e "$3" "$d/$2"
  if cmp -s "$STUB/$2" "$d/$2"; then echo "$1: mutant anchor missing"; return 2; fi
  if check "$d" > "$d.out"; then echo "$1: NOT refused"; return 1; fi
  echo "$1: refused ($(wc -l < "$d.out") lines)"
}
mrc=0
mutant m_r8_split stub_x64.cc 's/LineUnbind(gFnLine);/__atomic_store_n(\&gFnLine->closure[0], 0, __ATOMIC_RELAXED);/' || mrc=1
mutant m_r9_bareswap stub_x64.cc 's/LineUnbind(gD2\[1\]\.line);/{ uint64_t w[2]; LineXchg(gD2[1].line->closure, 0, 0, w); }/' || mrc=1
mutant m_r10_split line_x64.cc 's/{ uint64_t was\[2\]; LineXchg(s->closure, 0, 0, was); }/s->closure[0] = s->closure[1] = 0;/' || mrc=1
mutant m_r6_split domgc_x64.cc 's/Load16(g, &tg, &tn);/tg = reinterpret_cast<const uint64_t*>(b - 16)[-static_cast<int64_t>(j + 1)]; tn = t;/' || mrc=1
mutant m_kmsi_fixture kmsi_selftest_x64.cc 's/Load16(reinterpret_cast<uint64_t>(gS->closure), &c, &e);/c = gS->closure[0]; e = gS->closure[1];/' || mrc=1
if [ $rc = 0 ] && [ $mrc = 0 ]; then echo "w16_runtime_check: PASS"; exit 0; fi
echo "w16_runtime_check: FAIL"; exit 1
