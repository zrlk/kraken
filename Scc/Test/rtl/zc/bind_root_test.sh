#!/usr/bin/env bash
# The binding start's roots on scc's .u path (Scc/UFront.lean, `bindRoot?`): rtl_pi.u and rtl_pzi.u
# call `rebind`, which the interface Bind (../Bind.i) declares. `scc --emit-w` of each must equal the
# committed .w, and the text compiled from the .u must equal the text compiled from the .w. The
# negative controls must be refused: exit 1, no text written.
# Usage, from the tree's root: Scc/Test/rtl/zc/bind_root_test.sh SCC OUT
#   SCC: the scc-x64 binary; OUT: an empty directory for the outputs.
set -u
SCC=$(realpath "${1:?usage: bind_root_test.sh SCC OUT}")
OUT=$(realpath "${2:?usage: bind_root_test.sh SCC OUT}")
Z=$(realpath "$(dirname "$0")")
R=$(realpath "$Z/..")
P=$(realpath "$Z/../../ping")
FLAGS=(--host raw --start rtl8168)
fails=0
ok() { echo "ok: $*"; }
bad() { echo "FAIL: $*"; fails=$((fails + 1)); }

for u in rtl_pi rtl_pzi; do
  (cd "$Z/$u" && "$SCC" "${FLAGS[@]}" -I "$P" -I "$R" --emit-w "$OUT/$u.w" -o "$OUT/${u}_u.s" "$u.u") \
    || { bad "$u.u: scc exit $?"; continue; }
  cmp -s "$OUT/$u.w" "$Z/$u.w" && ok "$u: --emit-w equals $u.w" || bad "$u: --emit-w differs from $u.w"
  "$SCC" "${FLAGS[@]}" -o "$OUT/${u}_w.s" "$Z/$u.w" || { bad "$u.w: scc exit $?"; continue; }
  cmp -s "$OUT/${u}_u.s" "$OUT/${u}_w.s" && ok "$u: the .u's text equals the .w's" || bad "$u: texts differ"
done

# neg NAME EDIT: rtl_pi.u with ../Bind.i next to it, edited by the python snippet EDIT (on u and i);
# scc must exit 1 and write no text (without --emit-w, which is written before scc's frontend runs)
neg() {
  local d="$OUT/$1"
  mkdir -p "$d"
  cp "$Z/rtl_pi/rtl_pi.u" "$d/rtl_pi.u"
  cp "$R/Bind.i" "$d/Bind.i"
  python3 - "$d/rtl_pi.u" "$d/Bind.i" <<PY
import sys
u = open(sys.argv[1]).read(); i = open(sys.argv[2]).read()
$2
open(sys.argv[1], "w").write(u); open(sys.argv[2], "w").write(i)
PY
  (cd "$d" && "$SCC" "${FLAGS[@]}" -I "$P" -I "$R" -o "$d/out.s" rtl_pi.u > "$d/log" 2>&1)
  local rc=$?
  if [ $rc = 1 ] && [ ! -e "$d/out.s" ]; then
    ok "$1: refused ($(head -c 120 "$d/log" | tr '\n' ' '))"
  else
    bad "$1: exit $rc (want 1, nothing written)"
  fi
}
neg wrong_type 'i = i.replace("restricted 8 4", "restricted 8 5")'
neg extra_sig 'i += "def extra(x : Int) : Int\n"'
neg mkdefault 'i += "def mkDefault(u : Unit) : exists (E : {share, noOwn}). Code(Ptr pub E, Unit; restricted 8 4) * Ptr pub E\n"
u += "\ndef useMk(u : Unit) : Unit =\n  let h = mkDefault(u)\n  ret ()\n"'
neg user_rebind 'u += "\ndef rebind(x : Int) : Int =\n  ret x\n"'
neg no_bind 'u = u.replace("import Bind\n", "")'

echo "fails $fails"
[ $fails = 0 ]
