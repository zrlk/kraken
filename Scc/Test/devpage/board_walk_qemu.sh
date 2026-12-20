#!/usr/bin/env bash
# The window walk under QEMU (untrusted test): board_walk_qemu.w, compiled with
# `scc --host raw --start fnpkg --arch x64`, linked with Scc/Test/elf/raw.ld, embedded in the
# runtime's x64 image (runtime/efi/build.sh, RAW_UNIT=..., RAW_UNIT_START=fnpkg, RAW_UNIT_LINES=1)
# and run with
# tools/rtldev as the RTL8168 by the runtime's own QEMU runner (runtime/efi/rtl_irq_test.py,
# `boot`). Passes when:
#   * the stub hands the unit a version 5 start block of 3ch words (the package, L = 1, one line);
#   * the unit ends with status 0 (board_walk_qemu.w's header gives the other codes);
#   * rtldev, which runs --strict (an access outside its register table ends the run), logs
#     exactly one write of 5a5aa5a5, a 32-bit write at BAR 2 offset 0ch, and its read back there.
# The negative control (NEG=1) compiles a copy whose run-time offset is 08h (MAR0) instead of
# 0ch, so the rtldev check fails on the offset.
#
# Usage: RT=<runtime tree> RTLDEV=<rtldev binary> KRAKEN_QEMU_DIR=<dir> [NEG=1] \
#          Scc/Test/devpage/board_walk_qemu.sh [WORK]
# QEMU runs inside this script; on a shared machine run the whole script under the machine's
# QEMU slot gate.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../../.." && pwd)
: "${RT:?set RT to a runtime tree with the window start (start.h version 5)}"
: "${RTLDEV:?set RTLDEV to a built tools/rtldev}"
: "${KRAKEN_QEMU_DIR:?set KRAKEN_QEMU_DIR}"
NEG=${NEG:-0}
WORK=${1:-$ROOT/.lake/scc-test/board_walk}
SCC="$ROOT/.lake/build/bin/scc"
rm -rf "$WORK"; mkdir -p "$WORK"
SRC="$HERE/board_walk_qemu.w"
if [ "$NEG" = 1 ]; then
  sed 's/let off = bits and vi 12/let off = bits and vi 8/' "$SRC" > "$WORK/board_walk_neg.w"
  cmp -s "$SRC" "$WORK/board_walk_neg.w" && { echo "FAIL: the negative copy is unchanged"; exit 1; }
  SRC="$WORK/board_walk_neg.w"
fi
"$SCC" --host raw --start fnpkg --arch x64 -o "$WORK/walk.s" "$SRC"
as -o "$WORK/walk.o" "$WORK/walk.s"
ld -static -T "$ROOT/Scc/Test/elf/raw.ld" -z max-page-size=65536 -z noexecstack \
  -o "$WORK/walk" "$WORK/walk.o"
# The 64-bit form, compiled only (rtldev has no 64-bit register): the same walk at alignment 2^3
# with an 8-byte register must write it with one 8-byte store and read it with one 8-byte load.
python3 - "$SRC" "$WORK/walk64.w" <<'PY'
import sys
s = open(sys.argv[1]).read()
for a, b in [("align 2", "align 3"), ("winSplitD[d, n, 2, rw, 64, 2]", "winSplitD[d, n, 3, rw, 64, 3]"),
             ("winSplitD[i, bn, 3, rw, 64, 2]", "winSplitD[i, bn, 3, rw, 64, 3]"),
             ("iflt 3 < tn as z then", "iflt 7 < tn as z then"), ("if z = 3 then", "if z = 7 then"),
             ("let q2 = (tw, 4)", "let q2 = (tw, 8)"),
             ("winSplit[d, 4, z_d, 2, rw, 64]", "winSplit[d, 8, z_d, 3, rw, 64]"),
             ("winReg[d, 4, 2, rw, 64, 32, rw]", "winReg[d, 8, 3, rw, 64, 64, rw]"),
             ("cvt U32 1515890085", "cvt U64 1515890085"),
             ("mmioWriteD[d, 32, rw, plain]", "mmioWriteD[d, 64, rw, plain]"),
             ("mmioReadD[d, 32, rw, plain]", "mmioReadD[d, 64, rw, plain]")]:
    if a not in s:
        sys.exit("walk64: '%s' not found" % a)
    s = s.replace(a, b)
open(sys.argv[2], "w").write(s)
PY
"$SCC" --host raw --start fnpkg --arch x64 -o "$WORK/walk64.s" "$WORK/walk64.w"
# the constant's register is stored through the carved register's address with one movq, and the
# walk's blocks (setup's 32-bit configuration read aside) hold no 32-bit access through %rcx
if [ "$(awk '/movq \$1515890085, %rax/{getline; print; exit}' "$WORK/walk64.s")" = $'\tmovq %rax, (%rcx)' ] &&
   [ "$(awk '/^[A-Za-z_.][A-Za-z0-9_.%]*:$/{w = index($0, "walk") > 0} w && /movl %eax, \(%rcx\)|movl \(%rcx\), %eax/' "$WORK/walk64.s" | wc -l)" = 0 ]; then
  echo "ok   64-bit register: one movq store, no 32-bit halves"
else
  echo "FAIL: 64-bit register store is not one movq (see $WORK/walk64.s)"; exit 1
fi
python3 "$ROOT/Scc/Test/rawcheck.py" x64 "$WORK/walk" - "$WORK/walk.s" "$ROOT/Scc/Test/elf/raw.ld" \
  > "$WORK/rawcheck.txt" 2>&1 || { echo "FAIL: rawcheck (see $WORK/rawcheck.txt)"; exit 1; }
(cd "$RT" && RAW_UNIT="$WORK/walk" RAW_UNIT_START=fnpkg RAW_UNIT_LINES=1 bash runtime/efi/build.sh x64) \
  > "$WORK/image_build.log" 2>&1 || { echo "FAIL: image build (see $WORK/image_build.log)"; exit 1; }
python3 - "$RT" "$WORK" <<'PY'
import importlib.util, os, re, sys
rt, work = sys.argv[1], sys.argv[2]
spec = importlib.util.spec_from_file_location("rtl_irq_test", os.path.join(rt, "runtime/efi/rtl_irq_test.py"))
RIT = importlib.util.module_from_spec(spec); spec.loader.exec_module(RIT)
text, out, log, status = RIT.boot(os.environ["RTLDEV"], os.environ["KRAKEN_QEMU_DIR"],
                                  os.path.join(rt, ".lake/efi"), os.path.join(work, "run"),
                                  ["--mac", RIT.MAC], 240)
open(os.path.join(work, "stub.txt"), "w").write(text)
open(os.path.join(work, "rtldev.txt"), "w").write(log)
bad = []
if not re.search(r"^start block at [0-9a-f]+: version 5, 3c words$", text, re.M):
    bad.append("no version 5 start block of 3ch words")
m = re.search(r"scc_rt_exit_process: status ([0-9a-fx]+)", text)
if not m:
    bad.append("the unit did not exit")
elif int(m.group(1), 0) != 0:
    bad.append("the unit's status is %s" % m.group(1))
# rtldev --verbose: "BAR<n> W off=0x<off> size=<n> val=0x<v>" (tools/rtldev/src/rtldev.c)
acc = re.findall(r"BAR(\d) ([WR]) off=0x([0-9a-f]+) size=(\d+) val=0x5a5aa5a5\b", log)
print("rtldev accesses with 5a5aa5a5:", acc)
if [a for a in acc if a[1] == "W"] != [("2", "W", "0c", "4")]:
    bad.append("rtldev did not log exactly one write of 5a5aa5a5, a 32-bit one at BAR 2 offset 0ch")
if ("2", "R", "0c", "4") not in acc:
    bad.append("rtldev did not log the read back of 5a5aa5a5 at BAR 2 offset 0ch")
for b in bad:
    print("FAIL:", b)
print("PASS" if not bad else "FAIL (%d)" % len(bad))
sys.exit(1 if bad else 0)
PY
