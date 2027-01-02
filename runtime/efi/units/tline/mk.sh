#!/usr/bin/env bash
# The tline unit's texts (README.md). Usage, from the repository root:
#   SCC=<scc-x64 named in README.md> runtime/efi/units/tline/mk.sh
#       compiles tline.w with scc --host raw --gc lvb --start rtl8168 into tline.s, writes tline_gsneg.s
#       from it (below), and assembles and links both (raw.ld);
#   runtime/efi/units/tline/mk.sh --check
#       rewrites tline_gsneg.s from the committed tline.s and compares it, relinks both committed .s
#       texts and compares the results with the committed tline and tline_gsneg, byte for byte (no
#       compiler needed); with SCC set it also recompiles tline.w and compares tline.s.
# tline_gsneg is the handler's %gs tooth: tline.s with the handler's loads of the CPU's mask,
# `movq %gs:992, %r11`, rewritten to the thread's, `movq %fs:48, %r11`. No compiler option emits it,
# so it never passes the gate; the rewrite is checked by count (every such load in wc_h, and none
# elsewhere in the text).
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd); LD_SCRIPT=$D/../../../../Scc/Test/rtl/board/raw.ld
echo "40b9cd3c8dae028936045b94bd8f8a19  $LD_SCRIPT" | md5sum -c --quiet - ||
  { echo "$0: $LD_SCRIPT is not the pinned link script" >&2; exit 1; }
GS_LOADS=2  # the handler's barrier test and its heal loop's re-test (one traced load)
gsneg() {
  python3 - "$1" "$GS_LOADS" << 'PY'
import sys
p, want = sys.argv[1], int(sys.argv[2])
L = open(p).read().split("\n")
gs, fs = "\tmovq %gs:992, %r11", "\tmovq %fs:48, %r11"
s = L.index("wc_h:")
e = next(j for j in range(s + 1, len(L)) if L[j].startswith("\t.size wc_h,"))
inside = [j for j in range(s, e) if L[j] == gs]
outside = [j for j, l in enumerate(L) if "%gs:" in l and not s <= j < e]
assert len(inside) == want and not outside, (len(inside), len(outside))
assert not any("%fs:48" in l for l in L[s:e])
for j in inside:
    L[j] = fs
sys.stdout.write("\n".join(L))
PY
}
link() { as -o "$2.o" "$1" && ld -static -T "$LD_SCRIPT" -z max-page-size=65536 -z noexecstack -o "$2" "$2.o" && rm -f "$2.o"; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
if [ "${1:-}" = --check ]; then
  bad=0
  gsneg "$D/tline.s" > "$T/tline_gsneg.s"
  cmp -s "$T/tline_gsneg.s" "$D/tline_gsneg.s" && echo "same     tline_gsneg.s" || { echo "differs  tline_gsneg.s"; bad=1; }
  for v in tline tline_gsneg; do
    link "$D/$v.s" "$T/$v"
    cmp -s "$T/$v" "$D/$v" && echo "same     $v (relinked)" || { echo "differs  $v (relinked; toolchain drift?)"; bad=1; }
  done
  if [ -n "${SCC:-}" ]; then
    "$SCC" --host raw --gc lvb --start rtl8168 -o "$T/tline.s" "$D/tline.w"
    cmp -s "$T/tline.s" "$D/tline.s" && echo "same     tline.s (recompiled)" || { echo "differs  tline.s (recompiled)"; bad=1; }
  fi
  [ $bad = 0 ] && echo "mk.sh: check ok" || { echo "mk.sh: check FAILED"; exit 1; }
  exit 0
fi
: "${SCC:?set SCC to the scc-x64 named in README.md}"
"$SCC" --host raw --gc lvb --start rtl8168 -o "$D/tline.s" "$D/tline.w"
gsneg "$D/tline.s" > "$D/tline_gsneg.s"
for v in tline tline_gsneg; do link "$D/$v.s" "$D/$v"; done
(cd "$D" && sha256sum tline tline_gsneg)
