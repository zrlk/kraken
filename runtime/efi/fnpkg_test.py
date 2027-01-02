#!/usr/bin/env python3
"""The window start under QEMU (x64): the stub must hand the Realtek function
that tools/rtldev emulates to the unit as a window package in a version 5
start block (stub/start.h, SccFnPkg; build.sh, RAW_UNIT_START=fnpkg).

Usage: [RTL_IRQ=msix] [RAW_UNIT_LINES=1] fnpkg_test.py RTLDEV EFI_DIR WORK [CASE...]

RTLDEV, EFI_DIR, WORK and QEMU ($KRAKEN_QEMU_DIR) as rtl_irq_test.py, with
x64/esp.img built with RAW_UNIT_START=fnpkg and the stage R-a unit, which
reads only version 3 blocks: it must refuse the version 5 block (abort code
6), which shows the block reached it. runtime/efi/fnpkg_test.sh builds the
unit and the image and runs this.

Cases (default: all):
  fnpkg  Needs: a BAR line and a mapping line for each usable BAR; every
         piece 8-byte aligned, inside its BAR, at its BAR's alias plus its
         offset, and outside the MSI-X table and PBA; the pieces and those
         holes covering each BAR exactly; cfg page-aligned, 4096 bytes,
         read-only; interrupt remapping on with an entry for the function;
         the start block version 5 with 0x3a words (0x3c with
         RAW_UNIT_LINES=1, its slot and line word the line's); the unit's
         abort 6; bus mastering off at the unit's end.
  intx   The negative control: rtldev --intx-only. The stub must refuse the
         function and not run the unit, and the fnpkg check must FAIL on
         the run.
Exit status 0 when every case passes.
"""

import importlib.util
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("rtl_irq_test", os.path.join(HERE, "rtl_irq_test.py"))
RIT = importlib.util.module_from_spec(spec)
spec.loader.exec_module(RIT)

MAC = RIT.MAC
CASES = {"fnpkg": ["--mac", MAC], "intx": ["--mac", MAC, "--intx-only"]}
MSIX = os.environ.get("RTL_IRQ", "msi") == "msix"
LINES = os.environ.get("RAW_UNIT_LINES", "0") == "1"

H = r"([0-9a-f]+)"
BAR_LINE = re.compile(r"^fnpkg: BAR ([0-5]) \((?:64|32)-bit\) at %s size %s$" % (H, H), re.M)
MAP_LINE = re.compile(r"^fnpkg: BAR ([0-5]) mapped for the unit at %s \(%s of %s pages\), %s "
                      r"pieces?$" % (H, H, H, H), re.M)
PIECE_LINE = re.compile(r"^fnpkg: package words %s-%s BAR ([0-5]) piece ([0-2]): base %s len %s "
                        r"bar_off %s$" % (H, H, H, H, H), re.M)
CFG_LINE = re.compile(r"^fnpkg: package words 55-56 cfg: base %s len %s \(read-only\)$" % (H, H),
                      re.M)
MSIX_LINE = re.compile(r"^fnpkg: MSI-X table BAR ([0-5]) \[%s, %s\), PBA BAR ([0-5]) \[%s, %s\)$"
                       % (H, H, H, H), re.M)
START5 = re.compile(r"^start block: lines ([012])((?:[:;] slot [0-9a-f]+, line [0-9a-f]+)*)\n"
                    r"start block at [0-9a-f]+: version 5, %s words$" % H, re.M)
PAIR = re.compile(r"slot ([0-9a-f]+), line ([0-9a-f]+)")
# TIMER_LINE_US != 0 (build.sh): a timer line, the block's last (slot, line) pair.
TIMER_LINE = RIT.TIMER_LINE
TIMER_LINE_LINE = RIT.TIMER_LINE_LINE
LINE_LINE = re.compile(r"^line: rtl8168 MSI(?:-X)?, vector [0-9a-f]+, slot %s, CPU [0-9a-f]+, line %s$" % (H, H),
                       re.M)


def fnpkg_check(text):
    """(failures, lines to show) for a fnpkg run."""
    bad, show = [], []
    bars = {int(m.group(1)): (int(m.group(2), 16), int(m.group(3), 16))
            for m in BAR_LINE.finditer(text)}
    maps = {int(m.group(1)): (int(m.group(2), 16), int(m.group(5), 16))
            for m in MAP_LINE.finditer(text)}
    show += [m.group(0) for m in BAR_LINE.finditer(text)] + [m.group(0) for m in MAP_LINE.finditer(text)]
    if not maps:
        bad.append("no BAR mapped for the unit")
    holes = {}
    mx = MSIX_LINE.search(text)
    if mx:
        show.append(mx.group(0))
        holes.setdefault(int(mx.group(1)), []).append((int(mx.group(2), 16), int(mx.group(3), 16)))
        holes.setdefault(int(mx.group(4)), []).append((int(mx.group(5), 16), int(mx.group(6), 16)))
    elif MSIX:
        bad.append("RTL_IRQ=msix, and no MSI-X table line")
    pieces = {}
    for m in PIECE_LINE.finditer(text):
        show.append(m.group(0))
        i, j = int(m.group(3)), int(m.group(4))
        base, ln, off = (int(m.group(k), 16) for k in (5, 6, 7))
        w0 = int(m.group(1), 16)
        if w0 != 1 + 3 * (3 * i + j):
            bad.append("BAR %d piece %d: wrong word numbers" % (i, j))
        pieces.setdefault(i, []).append((off, off + ln))
        if i not in maps or i not in bars:
            bad.append("BAR %d has a piece and no BAR or mapping line" % i)
            continue
        if base % 8 or ln == 0 or base != maps[i][0] + off or off + ln > bars[i][1]:
            bad.append("BAR %d piece %d: misaligned, empty, not at its alias or outside its BAR"
                       % (i, j))
        for lo, hi in holes.get(i, []):
            if off < hi and lo < off + ln:
                bad.append("BAR %d piece %d overlaps the MSI-X table or PBA" % (i, j))
    for i, (va, n) in maps.items():
        ps = sorted(pieces.get(i, []))
        if len(ps) != n:
            bad.append("BAR %d: %d piece lines, the mapping line says %d" % (i, n, len(ps)))
        cover = sorted(ps + [h for h in holes.get(i, []) if h[0] < bars.get(i, (0, 0))[1]])
        at, ok = 0, True
        for lo, hi in cover:
            if lo > at:
                ok = False
            at = max(at, hi)
        if not ok or at < bars.get(i, (0, 0))[1]:
            bad.append("BAR %d: its pieces and holes do not cover it" % i)
    c = CFG_LINE.search(text)
    show.append(c.group(0) if c else "cfg line MISSING")
    if c is None or int(c.group(1), 16) % 4096 or int(c.group(2), 16) != 4096:
        bad.append("no read-only cfg window of one aligned page")
    remap = RIT.REMAP_LINE.search(text)
    irte = RIT.IRTE_LINE.search(text)
    show += [remap.group(0) if remap else "irq remap line MISSING",
             irte.group(0) if irte else "IRTE line MISSING"]
    if remap is None or not remap.group(1).startswith("on") or irte is None:
        bad.append("interrupt remapping not on, or no entry for the function")
    sb = START5.search(text)
    show.append(sb.group(0).replace("\n", " / ") if sb else "version 5 start block lines MISSING")
    nlines = int(LINES) + int(TIMER_LINE)
    want = 0x3a + 2 * nlines
    pairs = PAIR.findall(sb.group(2)) if sb else []
    if sb is None or int(sb.group(3), 16) != want or int(sb.group(1)) != nlines or len(pairs) != nlines:
        bad.append("no version 5 start block of %#x words with %d lines" % (want, nlines))
    else:
        if LINES:
            ln = LINE_LINE.search(text)
            show.append(ln.group(0) if ln else "line line MISSING")
            if ln is None or pairs[0] != (ln.group(1), ln.group(2)):
                bad.append("the start block's slot or line word is not the line's")
        if TIMER_LINE:
            tl = TIMER_LINE_LINE.search(text)
            show.append(tl.group(0) if tl else "timer line line MISSING")
            if tl is None or pairs[-1] != (tl.group(1), tl.group(2)):
                bad.append("the start block's last pair is not the timer line's")
    ab = re.search(r"^scc_rt_abort: code 6: [^\n]*$", text, re.M)
    show.append(ab.group(0) if ab else "abort 6 MISSING")
    if ab is None:
        bad.append("the version 3 unit did not refuse the version 5 block (abort 6)")
    on = re.search(r"^pci: bus mastering on for ([0-9a-f]{2}:[0-9a-f]{2}\.[0-7]) ", text, re.M)
    off = on and re.search(r"^pci: bus mastering off for %s at the unit's end \(command "
                           r"([0-9a-f]{4})\)$" % re.escape(on.group(1)), text, re.M)
    show.append(off.group(0) if off else "bus-mastering-off line MISSING")
    if not off or int(off.group(1), 16) & 4:
        bad.append("bus mastering not off for the function at the unit's end")
    return bad, show


def main():
    # --socket-check WORK [CASE...]: only the socket paths' check, before anything is built.
    if sys.argv[1:2] == ["--socket-check"] and len(sys.argv) >= 3:
        refusal = RIT.SMOKE.socket_path_refusal(RIT.socket_paths(sys.argv[2], sys.argv[3:] or list(CASES)))
        if refusal:
            print("fnpkg_test: " + refusal)
            return 2
        return 0
    if len(sys.argv) < 4:
        print(__doc__)
        return 2
    rtldev, efi, work = sys.argv[1:4]
    cases = sys.argv[4:] or list(CASES)
    refusal = RIT.SMOKE.socket_path_refusal(RIT.socket_paths(work, cases))
    if refusal:
        print("fnpkg_test: " + refusal)
        return 2
    qdir = os.environ.get("KRAKEN_QEMU_DIR")
    if not qdir:
        print("fnpkg_test: set KRAKEN_QEMU_DIR")
        return 2
    wait = int(os.environ.get("WAIT", "180"))
    ok = True
    for case in cases:
        text, _out, rlog, status = RIT.boot(rtldev, qdir, efi, os.path.join(work, case),
                                            CASES[case], wait)
        bad, show = fnpkg_check(text)
        if case == "intx":
            refused = re.search(r"^fnpkg: function refused: %s$" % (
                r"no MSI-X capability \(RTL_IRQ=msix\)" if MSIX else "no MSI capability"),
                text, re.M)
            show = [refused.group(0) if refused else "refusal MISSING"]
            neg = []
            if refused is None or "RawUnit not run" not in text:
                neg.append("the function without MSI was not refused, or the unit ran")
            if not bad:
                neg.append("the fnpkg check passed on it (no teeth)")
            bad = neg
        if status == 3 or "REFUSED" in rlog or "strict violation" in rlog:
            bad.append("rtldev refused an access (exit status %d)" % status)
        print("%s %s" % ("PASS" if not bad else "FAIL", case))
        for s in show:
            print("  " + s)
        for b in bad:
            print("  FAIL: " + b)
        ok = ok and not bad
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
