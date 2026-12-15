#!/usr/bin/env python3
"""fnpkg2 with both functions picked by address under QEMU (x64).

The build: RAW_UNIT_START=fnpkg2, RAW_UNIT_LINES=1, FNPKG_FUNCTION=00:05.0,
FNPKG_FUNCTION2 as the case says, and the xHC test unit in mode 3
(Scc/Test/xhc/board/xhc_x64.s), which checks its start block of version 6
and prints the first dword of each function's configuration window. The
machine: q35, 4 CPUs, intel-iommu with interrupt remapping (as
kmsi_test.py), a qemu-xhci with msi=on, msix=off at 00:05.0 and a second
function at 00:06.0. Cases:
  two_xhc  a second qemu-xhci (other port counts) at 00:06.0, picked by
           FNPKG_FUNCTION2=00:06.0: both "selected by its address" lines,
           naming their own knob; two "fn MSI" lines; two "fnpkg2: function"
           lines with distinct domains and vectors; the unit sees 1b36:000d
           twice and exits 0; a unit-end stop line with bus mastering off
           for each function.
  mixed    as two_xhc with an edu device (1234:11e8) at 00:06.0: mixed IDs,
           both picked by address.
  absent   FNPKG_FUNCTION2=00:07.0, where there is no function: the
           refusal naming FNPKG_FUNCTION2, the second function not handed
           out, the unit never sees two functions.
  same     FNPKG2_NEG=first: the boot-time same-function refusal naming
           FNPKG_FUNCTION2, the second function not handed out.
  msi2     two edu devices (00:05.0 and 00:06.0) and the unit in mode 4:
           as two_xhc, and each function raises one MSI: on each line the
           handler's run count grows across the raise (a bind wakes its line
           once, so a run alone shows nothing), and the stub counts on each
           vector more interrupts taken than the handler ran: one per run,
           and the unbind's wake, whose closure is code 0 and runs nothing.
           Without the raise the count is the bind's wake and the unbind's
           (2), with it 3, so the stub's count alone tells the two apart.
Exit status 0 when the case passes (or, with --neg, fails).
"""

import importlib.util
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("kmsi_test", os.path.join(HERE, "kmsi_test.py"))
KMSI = importlib.util.module_from_spec(spec)
spec.loader.exec_module(KMSI)

SECOND = {"two_xhc": ["-device", "qemu-xhci,msi=on,msix=off,p2=2,p3=2,addr=06.0"],
          "mixed": ["-device", "edu,addr=06.0"], "absent": ["-device", "qemu-xhci,msi=on,msix=off,p2=2,p3=2,addr=06.0"],
          "same": ["-device", "qemu-xhci,msi=on,msix=off,p2=2,p3=2,addr=06.0"],
          "msi2": ["-device", "edu,addr=06.0"]}
FIRST = {"msi2": "edu,addr=05.0"}
IDS = {"two_xhc": (0x000d1b36, 0x000d1b36), "mixed": (0x000d1b36, 0x11e81234), "msi2": (0x11e81234, 0x11e81234)}
IRQ_LINE = re.compile(r"^irq: fn MSI, vector ([0-9a-f]+): interrupts taken ([0-9a-f]+), pending at exit", re.M)


def out_ids(out, i):
    return [int(v, 16) for v in re.findall(r"^xhc: fn%d id ([0-9a-f]{16})$" % i, out, re.M)]


def handed_out_check(case, text, out):
    bad = []
    for knob, addr in (("FNPKG_FUNCTION", "05"), ("FNPKG_FUNCTION2", "06")):
        if not re.search(r"^fnpkg: function 00:%s\.0 \([0-9a-f]{4}:[0-9a-f]{4}\), selected by its address \(%s\)$"
                         % (addr, knob), text, re.M):
            bad.append("no 'fnpkg: function 00:%s.0 ..., selected by its address (%s)' line" % (addr, knob))
    if not re.search(r"^fnpkg: second function \(FNPKG_FUNCTION2\)$", text, re.M):
        bad.append("no 'fnpkg: second function (FNPKG_FUNCTION2)' line")
    msi = re.findall(r"^fn: MSI capability at [0-9a-f]+: control [0-9a-f]+ \(on, .*\(remappable, handle", text, re.M)
    if len(msi) != 2:
        bad.append("%d 'fn: MSI' lines (on, remappable), not 2" % len(msi))
    fns = re.findall(r"^fnpkg2: function ([01]) 00:(0[56])\.0: domain ([0-9]+), vector ([0-9]+), package word 0 dev",
                     text, re.M)
    if [(f[0], f[1]) for f in fns] != [("0", "05"), ("1", "06")]:
        bad.append("fnpkg2 function lines %s, not function 0 at 00:05.0 and 1 at 00:06.0" % fns)
    elif fns[0][2] == fns[1][2] or fns[0][3] == fns[1][3]:
        bad.append("the two functions share a domain or a vector: %s" % fns)
    want = IDS[case]
    if (out_ids(out, 0), out_ids(out, 1)) != ([want[0]], [want[1]]):
        bad.append("the unit saw IDs %s and %s, not %08x and %08x"
                   % (out_ids(out, 0), out_ids(out, 1), want[0], want[1]))
    if KMSI.out_values(out, "status") != [0] or not re.search(r"^scc_rt_exit_process: status 0$", text, re.M):
        bad.append("the unit did not exit with status 0")
    for addr in ("05", "06"):
        if not re.search(r"^stop: 00:%s\.0 MSI off, .*bus mastering off" % addr, text, re.M):
            bad.append("no unit-end stop line for 00:%s.0 with MSI off and bus mastering off" % addr)
    for l in re.findall(r"^.*(?:INTx ON|no handler|stray|spurious vector [0-9a-f]+ taken|\*\*\* PANIC).*$", text, re.M):
        bad.append("unexpected line: " + l)
    return bad


def msi2_check(text, out):
    bad = handed_out_check("msi2", text, out)
    runs_after = []
    for i in (0, 1):
        runs = [int(v, 16) for v in re.findall(r"^xhc: fn%d handler runs ([0-9a-f]{16})$" % i, out, re.M)]
        pre = [int(v, 16) for v in re.findall(r"^xhc: fn%d runs before the raise ([0-9a-f]{16})$" % i, out, re.M)]
        if len(runs) != 1 or len(pre) != 1 or runs[0] <= pre[0]:
            bad.append("function %d's handler runs %s after the raise, %s before: no run from the raise" % (i, runs, pre))
        else:
            runs_after.append(runs[0])
    fns = re.findall(r"^fnpkg2: function [01] 00:0[56]\.0: domain [0-9a-f]+, vector ([0-9a-f]+),", text, re.M)
    taken = {int(v, 16): int(n, 16) for v, n in IRQ_LINE.findall(text)}
    if len(fns) != 2:
        bad.append("no two fnpkg2 function lines to take the vectors from")
    for i, v in enumerate(fns):
        # Both lines print the vector in hex (DisplayUint64).
        n = taken.get(int(v, 16))
        least = (runs_after[i] if i < len(runs_after) else 2) + 1
        if n is None or n < least:
            bad.append("vector %s: interrupts taken %s, not >= %d" % (v, n, least))
    return bad


def refused_check(text, out, why):
    bad = []
    if not re.search(r"^fnpkg: function refused: %s$" % re.escape(why), text, re.M):
        bad.append("no 'fnpkg: function refused: %s' line" % why)
    if not re.search(r"^fnpkg2: the second function was not handed out$", text, re.M):
        bad.append("no 'fnpkg2: the second function was not handed out' line")
    if re.search(r"^fnpkg2: function 1 ", text, re.M) or out_ids(out, 1):
        bad.append("a second function was handed out")
    return bad


CHECKS = {"two_xhc": lambda t, o: handed_out_check("two_xhc", t, o),
          "mixed": lambda t, o: handed_out_check("mixed", t, o),
          "absent": lambda t, o: refused_check(t, o, "there is no function at the selected address (FNPKG_FUNCTION2)"),
          "same": lambda t, o: refused_check(t, o, "refused: same function (FNPKG_FUNCTION2 is the first function)"),
          "msi2": msi2_check}


def main():
    case, image_dir, work = sys.argv[1:4]
    neg = "--neg" in sys.argv[4:]
    text, out = KMSI.boot(image_dir, work, False, 600, extra=SECOND[case], first=FIRST.get(case))
    bad = CHECKS[case](text, out)
    for b in bad:
        print("  FAIL: " + b)
    passed = not bad
    print("%s %s: %s%s" % (case, image_dir, "PASS" if passed else "FAIL",
                           " (negative control: the case must fail)" if neg else ""))
    sys.exit(0 if passed != neg else 1)


if __name__ == "__main__":
    main()
