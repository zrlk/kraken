#!/usr/bin/env bash
# Host test of stub/msi_mask_x64.h (the MSI vector unmask at teardown).
# Builds the test and mutants of the header: the bit not cleared, the
# 32-bit and 64-bit offsets swapped, the MSI Enable check dropped; and for
# the torn re-arm's undo, the mask bit set again (masking, as MsiGate
# does), the mask bit left as it is, and MSI Enable not cleared. The test
# must pass and each mutant must fail. Needs clang++ (or CXX).
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
OUT=${OUT:-$HERE/../../../.lake/msi_mask_test}
CXX=${CXX:-clang++}
H="$HERE/../stub/msi_mask_x64.h"
build() {  # build NAME SED-EXPR: the header through sed, then the test against it
  local d="$OUT/$1"
  mkdir -p "$d/stub" "$d/test"
  cp "$HERE/../stub/pci.h" "$HERE/../stub/acpi.h" "$d/stub/"
  cp "$HERE/msi_mask_test.cc" "$d/test/"
  sed -e "$2" "$H" > "$d/stub/msi_mask_x64.h"
  if [ "$1" != test ] && cmp -s "$H" "$d/stub/msi_mask_x64.h"; then echo "$1: mutant anchor missing"; exit 2; fi
  "$CXX" -std=c++20 -O1 -Wall -Wextra -Werror -o "$d/t" "$d/test/msi_mask_test.cc" || exit 2
}
build test ''
build m_noclear 's/c\.r32(at) & ~1u/c.r32(at)/'
build m_offset 's/? 0x10 : 0x0C/? 0x0C : 0x10/'
build m_enabled '/if ((control \& kPCIMSIEnable) != 0) return false;/d'
build m_undo_setmask 's/  return MsiVectorUnmasked(c, cap, control);/  c.w32(MsiMaskBitsAt(cap, control), c.r32(MsiMaskBitsAt(cap, control)) | 1u);\n  return true;/'
build m_undo_keepmask 's/  return MsiVectorUnmasked(c, cap, control);/  return true;/'
build m_undo_noenable '/  c.w16(cap + 2, c.r16(cap + 2) \& ~kPCIMSIEnable);/d'
timeout 20 "$OUT/test/t"; rt=$?
rc=0
[ $rt -eq 0 ] || rc=1
for m in m_noclear m_offset m_enabled m_undo_setmask m_undo_keepmask m_undo_noenable; do
  timeout 20 "$OUT/$m/t" > "$OUT/$m.out"; r=$?
  echo "$m: exit $r, $(awk '/^FAIL/{n++} END{print n+0}' "$OUT/$m.out") failing checks"
  [ $r -ne 0 ] || rc=1
done
if [ $rc -eq 0 ]; then echo "msi_mask_test: PASS"; exit 0; fi
echo "msi_mask_test: FAIL"; exit 1
