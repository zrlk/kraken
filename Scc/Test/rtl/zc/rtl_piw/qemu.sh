#!/usr/bin/env bash
# rtl_piw under QEMU (untrusted, manual): compiles rtl_piw.u with maxReplies() = 1 + 3 (the
# ARP reply and qemu.py's three echo requests), links it with Scc/Test/elf/raw.ld, builds the
# runtime's image from RT_REV (git archive of RT_GIT) with RAW_UNIT_START=fnpkg and
# RAW_UNIT_LINES=1 (and RTL_IRQ), builds tools/rtldev in the work directory, and runs qemu.py.
# Usage: SCC=<scc-x64> RT_GIT=<runtime repo> RT_REV=<rev> EFI_ASSETS=<dir> KRAKEN_QEMU_DIR=<dir>
#          WORK=<empty dir> [RTL_IRQ=msi|msix] [WAIT=600] [CONTROL=1] Scc/Test/rtl/zc/rtl_piw/qemu.sh [CASE...]
#   CONTROL=1: the same run with the fixed-start rtl_pi (zc/rtl_pi/rtl_pi.u, --start rtl8168,
#   RAW_UNIT_START=rtl8168, TSC_CHECK_TEST=1 as rtl_irq_test.sh), the baseline for the counts.
#   NOWAKE=1: the negative control: rtl_piw with the handler's unpark removed (the bind stays); the
#   driver's first park is never woken, so the unit must not finish (qemu.py EXPECT=stall).
#   SWAP=1: the carve negative: rtl_piw with the carved ERI data and address registers (dr 0x70,
#   ar 0x74) swapped where carve hands them on; the run must not pass (qemu.py EXPECT=fail).
#   NOREBIND=1: rtl_piw with main's `rebind` call removed (scc accepts it: the bind is not
#   structural); no handler is bound to the line, so the run must not pass (EXPECT=fail).
#   EFI_ASSETS: a tree with .lake/efi/fw/, .lake/efi/font/ and runtime/efi/stub/unifont_all-17.0.05.hex.gz.
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
CT=${CT:-$(cd "$HERE/../../../../.." && pwd)}
for v in SCC RT_GIT RT_REV EFI_ASSETS KRAKEN_QEMU_DIR WORK; do
  [ -n "${!v:-}" ] || { echo "qemu.sh: set $v (see the header)" >&2; exit 2; }
done
RTL_IRQ=${RTL_IRQ:-msi}
WAIT=${WAIT:-600}
die() { echo "FAIL $1"; exit 1; }
step() { echo "== $1"; }
mkdir -p "$WORK/unit" "$WORK/rt/.lake/efi" "$WORK/runs" || exit 1
if [ "${CONTROL:-0}" = 1 ]; then
  NAME=rtl_pi SRCU="$CT/Scc/Test/rtl/zc/rtl_pi/rtl_pi.u" START=rtl8168 RT_ENV="TSC_CHECK_TEST=1" SB="4 15"
else
  NAME=rtl_piw SRCU="$HERE/rtl_piw.u" START=fnpkg RT_ENV="" SB="5 3c"
fi
U="$WORK/unit/$NAME"
step "$NAME.u with maxReplies() = 4"
NOWAKE=${NOWAKE:-0}
[ "$NOWAKE" = 1 ] && NAME=$NAME-nowake && U="$WORK/unit/$NAME"
SWAP=${SWAP:-0}
[ "$SWAP" = 1 ] && NAME=$NAME-swap && U="$WORK/unit/$NAME"
NOREBIND=${NOREBIND:-0}
[ "$NOREBIND" = 1 ] && NAME=$NAME-norebind && U="$WORK/unit/$NAME"
NOREBIND=$NOREBIND SWAP=$SWAP NOWAKE=$NOWAKE python3 - "$SRCU" "$U.u" << 'PY' || die "maxReplies edit"
import os, sys
L = open(sys.argv[1]).read().split("\n")
if os.environ["NOWAKE"] == "1":
    i = L.index("  let w = unpark t")
    assert L[i - 1].startswith("  let t = load acq") and L[i + 1] == "  ret ()"
    del L[i]
if os.environ["NOREBIND"] == "1":
    i = L.index("  let res = rebind{r, l}(a2)")
    del L[i]
if os.environ["SWAP"] == "1":
    k = [j for j, l in enumerate(L) if l.startswith("  tail chip{d}(") and "m0, m4, dr, ar, cal" in l]
    assert len(k) == 1 and L[k[0]].startswith("  tail chip{d}(")
    L[k[0]] = L[k[0]].replace("m0, m4, dr, ar, cal", "m0, m4, ar, dr, cal")
i = L.index("def maxReplies(u : Unit) : Int =")
assert L[i + 1].startswith("  ret ")
L[i + 1] = "  ret 4"
open(sys.argv[2], "w").write("\n".join(L))
PY
step "scc --host raw --start $START"
("$SCC" --host raw --start "$START" --arch x64 -I "$CT/Scc/Test/ping" -I "$CT/Scc/Test/rtl" \
  -o "$U.s" "$U.u") 2> "$WORK/unit/scc.err" || die "scc: $(head -c 300 "$WORK/unit/scc.err")"
step "link with raw.ld"
{ as -o "$U.o" "$U.s" &&
  ld -static -T "$CT/Scc/Test/elf/raw.ld" -z max-page-size=65536 -z noexecstack -o "$U" "$U.o"; } \
  > "$WORK/unit/link.log" 2>&1 || die "link (see $WORK/unit/link.log)"
if [ ! -f "$WORK/rt/runtime/efi/build.sh" ]; then
  step "runtime tree from $RT_REV"
  git -C "$RT_GIT" archive "$RT_REV" runtime third_party/gnu-efi | tar -x -C "$WORK/rt" || die "git archive $RT_REV"
  cp -r "$EFI_ASSETS/.lake/efi/fw" "$EFI_ASSETS/.lake/efi/font" "$WORK/rt/.lake/efi/" &&
    cp "$EFI_ASSETS/runtime/efi/stub/unifont_all-17.0.05.hex.gz" "$WORK/rt/runtime/efi/stub/" ||
    die "copying EFI_ASSETS"
fi
step "build.sh x64 (RAW_UNIT_START=$START RAW_UNIT_LINES=1 RTL_IRQ=$RTL_IRQ $RT_ENV)"
env $RT_ENV RAW_UNIT="$U" RAW_UNIT_START="$START" RAW_UNIT_LINES=1 RTL_IRQ="$RTL_IRQ" bash "$WORK/rt/runtime/efi/build.sh" x64 \
  > "$WORK/build-$NAME-$RTL_IRQ.log" 2>&1 || die "build.sh (see $WORK/build-$NAME-$RTL_IRQ.log)"
if [ ! -x "$WORK/tools/rtldev/build/rtldev" ]; then
  step "rtldev"
  mkdir -p "$WORK/tools/gfxdev" && cp -r "$CT/tools/rtldev" "$WORK/tools/rtldev" &&
    cp -r "$CT/tools/gfxdev/third_party" "$WORK/tools/gfxdev/third_party" &&
    make -s -C "$WORK/tools/rtldev" build/rtldev > "$WORK/rtldev-make.log" 2>&1 || die "make rtldev (see $WORK/rtldev-make.log)"
fi
if [ "$NOWAKE" = 1 ]; then EXPECT=stall NEG=nowake
elif [ "$SWAP" = 1 ]; then EXPECT=fail NEG=swap
elif [ "$NOREBIND" = 1 ]; then EXPECT=fail NEG=norebind
else EXPECT=pass NEG=none
fi
step "QEMU with rtldev ($RTL_IRQ)"
NEG=$NEG EXPECT=$EXPECT START_BLOCK="$SB" python3 -B "$HERE/qemu.py" "$CT/Scc/Test/rtl/run_qemu.py" "$WORK/tools/rtldev/build/rtldev" "$KRAKEN_QEMU_DIR" \
  "$WORK/rt/.lake/efi" "$WORK/runs/$NAME-$RTL_IRQ" "$WORK/rt/runtime/efi/qemu_smoke.py" "$WAIT" "$@"
