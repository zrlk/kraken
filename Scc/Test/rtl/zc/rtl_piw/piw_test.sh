#!/usr/bin/env bash
# rtl_piw on scc's .u path (the window start, --start fnpkg): `scc --emit-w` of rtl_piw.u must equal the
# committed ../rtl_piw.w, and the text compiled from the .u must equal the text compiled from the .w.
# The negative controls are rtl_piw.u edited where the window's typing must refuse it: exit 1, no text.
# Status 70 (bar_off != 0) and 71 (piece shorter than 0xf4) are run-time checks that tools/rtldev cannot
# reach (its BAR 2 is one 4096-byte piece at offset 0); here the length check is shown to be what makes
# the carve type (short_guard, no_pin), and the carve's widths to be checked (wide_reg).
# Usage, from the tree's root: Scc/Test/rtl/zc/rtl_piw/piw_test.sh SCC OUT
#   SCC: the scc-x64 binary; OUT: an empty directory for the outputs.
set -u
SCC=$(realpath "${1:?usage: piw_test.sh SCC OUT}")
OUT=$(realpath "${2:?usage: piw_test.sh SCC OUT}")
H=$(realpath "$(dirname "$0")")
Z=$(realpath "$H/..")
R=$(realpath "$Z/..")
P=$(realpath "$Z/../../ping")
FLAGS=(--host raw --start fnpkg)
fails=0
ok() { echo "ok: $*"; }
bad() { echo "FAIL: $*"; fails=$((fails + 1)); }

(cd "$H" && "$SCC" "${FLAGS[@]}" -I "$P" -I "$R" --emit-w "$OUT/rtl_piw.w" -o "$OUT/rtl_piw_u.s" rtl_piw.u) \
  || bad "rtl_piw.u: scc exit $?"
cmp -s "$OUT/rtl_piw.w" "$Z/rtl_piw.w" && ok "rtl_piw: --emit-w equals rtl_piw.w" || bad "rtl_piw: --emit-w differs from rtl_piw.w"
"$SCC" "${FLAGS[@]}" -o "$OUT/rtl_piw_w.s" "$Z/rtl_piw.w" || bad "rtl_piw.w: scc exit $?"
cmp -s "$OUT/rtl_piw_u.s" "$OUT/rtl_piw_w.s" && ok "rtl_piw: the .u's text equals the .w's" || bad "rtl_piw: texts differ"

# neg NAME OLD NEW LINE: rtl_piw.u with the one occurrence of OLD replaced by NEW (and ../Bind.i next to
# it, as bind_root_test.sh does); scc must exit 1, write no text, and name line LINE of the edited file
neg() {
  local d="$OUT/$1"
  mkdir -p "$d"
  python3 -B - "$H/rtl_piw.u" "$d/rtl_piw.u" "$2" "$3" << 'PY' || { bad "$1: the edit does not apply"; return; }
import sys
u = open(sys.argv[1]).read()
assert u.count(sys.argv[3]) == 1, "not exactly one occurrence"
open(sys.argv[2], "w").write(u.replace(sys.argv[3], sys.argv[4]))
PY
  cp "$R/Bind.i" "$d/Bind.i"
  (cd "$d" && "$SCC" "${FLAGS[@]}" -I "$P" -I "$R" -o "$d/out.s" rtl_piw.u > "$d/log" 2>&1)
  local rc=$?
  # the refusal must name the edited line, so the control has teeth.  The elaborator's generic "import Bind
  # has an interface ... but no implementation" line comes with it: bindRoot? declines a root with an error
  # (zc/README.md), so that line alone is not the refusal.
  if [ $rc = 1 ] && [ ! -e "$d/out.s" ] && python3 -B - "$d/log" "$4" << 'PY'
import sys
log = open(sys.argv[1]).read()
sys.exit(0 if ("rtl_piw.u:%s:" % sys.argv[2]) in log else 1)
PY
  then
    ok "$1: refused ($(awk -v l="rtl_piw.u:$4:" 'index($0, l) == 1' "$d/log" | head -c 200))"
  else
    bad "$1: exit $rc (want 1, nothing written, a diagnostic at line $4): $(head -c 160 "$d/log" | tr '\n' ' ')"
  fi
}
# the length guard one short: len = 243 + z_d, so the 244-byte head does not split off
neg short_guard 'iflt 243 < len as z then
      if z = 243 then' 'iflt 242 < len as z then
      if z = 242 then' 693
# the guard without pinning z: len = z + z_d + 1 with z unknown
neg no_pin '      if z = 243 then' '      if 0 = 0 then' 693
# misc (the last 4 bytes) carved as a 64-bit register: wider than its window
neg wide_reg 'winReg[d, 4, 3, rw, 64, 32, rw] s21' 'winReg[d, 4, 3, rw, 64, 64, rw] s21' 856
echo "fails $fails"
[ $fails = 0 ]
