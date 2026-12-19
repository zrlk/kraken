#!/usr/bin/env python3
"""K-MSI under QEMU (x64): a line for an MSI function picked by its address,
its teardown on a kill, and the storm bound (stub/line_x64.h,
stub/line_storm_x64.cc, stub/kmsi_selftest_x64.cc).

Usage: kmsi_test.py CASE IMAGE_DIR WORK [--neg]

IMAGE_DIR holds the case's esp.img (build.sh's output directory for it);
QEMU is $KRAKEN_QEMU_DIR's (11.0.5), with its fw/edk2-*.fd. WORK receives
serial.txt and the decoded text. runtime/efi/kmsi_test.sh builds each image
and runs each case under the machine's QEMU slot gate. --neg: the image is a
negative control, and the case must FAIL (exit 0 when it does).

The machine: q35, 4 CPUs, intel-iommu with interrupt remapping (as
rtl_irq_test.py), and one qemu-xhci with msi=on, msix=off at 00:05.0 with
nothing attached (the build's FNPKG_FUNCTION=00:05.0); the forge case adds
an edu device. Cases:
  selftest     KMSI_SELFTEST=1: every "kmsi: ..." check ok, "done, failures 0".
  rearm_race   KMSI_END=rearm_race: the probe's teardown line, then the
               rebind's own TORN line with closure 0, 0, MSI Enable 0 and
               "re-arm undone", then the unit fault of slot 17 "the device
               was torn down during the rebind"; never "rebind returned".
  bind_race    KMSI_END=bind_race: as rearm_race without a re-arm.
  torn_rearm   KMSI_END=torn_rearm: the gate's unit fault of slot 17, "the
               device is torn down"; no TORN line from after the swap.
  noop         the xHC unit (Scc/Test/xhc/board/xhc_x64.s, mode 0): 8 No Op
               completions, status 0, the "fn MSI" line not maskable and
               remappable, the unit-end stop line with MSI off, and the
               vector's count within [handler runs, handler runs + 1].
  storm        LINE_STORM=enforce, mode 1 (never consumes its ring): 4 mask
               lines by MSI Enable at limit + 1, each with Interrupt Disable 1
               and MSI Enable 0, every rebind result with bit 63, the
               returned closure re-armed as it is, limit + 2 runs per round.
  report       LINE_STORM=report, mode 2: one report line, never masked.
  forge        IR_SELFTEST=2 with an edu forger: rtl_irq_test.py's forge
               checks (its own entry delivered, the victim's handle blocked
               with fault 26h), the victim being the xHC.
Exit status 0 when the case passes (or, with --neg, fails).
"""

import importlib.util
import os
import re
import shutil
import socket
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("qemu_smoke", os.path.join(HERE, "qemu_smoke.py"))
SMOKE = importlib.util.module_from_spec(spec)
spec.loader.exec_module(SMOKE)

XHC_ADDR = "05.0"
# A run ends at the case's last line (STOPS), after QUIET_S seconds with no new
# serial output, or after WAIT_S in all. Keep the slot gate's timeout above
# WAIT_S (kmsi_test.sh), or the gate stops this script before its verdict.
WAIT_S = 900
QUIET_S = 120
STOPS = (b"kmsi: done, failures", b"kmsi: END rebind returned", b"scc_rt_exit_process: status",
         b"RawUnit not run", b"scc_rt_abort: code", b"scc_rt_fault: slot", b"*** PANIC ***")


def quit_qemu(mon):
    s = socket.socket(socket.AF_UNIX)
    s.settimeout(5)
    try:
        s.connect(mon)
        s.sendall(b"quit\n")
        s.recv(4096)
    except OSError:
        pass
    finally:
        s.close()


def boot(image_dir, d, forge, wait):
    """Runs QEMU on image_dir/esp.img; returns (the stub's text, the frames)."""
    qdir = os.environ["KRAKEN_QEMU_DIR"]
    fw = os.path.join(qdir, "fw")
    shutil.rmtree(d, ignore_errors=True)
    os.makedirs(d)
    vars_copy = os.path.join(d, "vars.fd")
    shutil.copy(os.path.join(fw, "edk2-i386-vars.fd"), vars_copy)
    mon, serial = os.path.join(d, "mon.sock"), os.path.join(d, "serial.txt")
    argv = ([os.path.join(qdir, "qemu-system-x86_64"), "-M", "q35", "-cpu", "max", "-smp", "4",
             "-device", "intel-iommu,caching-mode=on,intremap=on,eim=off", "-device", "VGA",
             "-drive", "if=pflash,format=raw,readonly=on,file=" + os.path.join(fw, "edk2-x86_64-code.fd"),
             "-drive", "if=pflash,format=raw,file=" + vars_copy,
             "-L", fw, "-nodefaults", "-nic", "none", "-accel", "tcg", "-display", "none",
             "-serial", "file:" + serial, "-m", "256M", "-no-user-config",
             "-monitor", "unix:%s,server,nowait" % mon,
             "-drive", "if=none,id=esp,format=raw,snapshot=on,file=" + os.path.join(image_dir, "esp.img"),
             "-device", "virtio-blk-pci,drive=esp",
             "-device", "qemu-xhci,msi=on,msix=off,addr=" + XHC_ADDR] +
            (["-device", "edu"] if forge else []))
    log = open(os.path.join(d, "qemu.log"), "w")
    p = subprocess.Popen(argv, stdout=log, stderr=subprocess.STDOUT)
    t0 = time.time()
    size, grew = 0, t0
    while time.time() - t0 < wait and p.poll() is None:
        time.sleep(1)
        data = open(serial, "rb").read() if os.path.exists(serial) else b""
        if any(s in data for s in STOPS):
            time.sleep(3)
            break
        # Silence: once the stub has printed, no new output for QUIET_S
        # seconds ends the run (a negative control that livelocks, e.g. an
        # unmasked storm, prints nothing more); the case's checks then score it.
        if len(data) != size:
            size, grew = len(data), time.time()
        elif size and time.time() - grew > QUIET_S:
            print("  stopped: no serial output for %d s" % QUIET_S)
            break
    if p.poll() is None:
        quit_qemu(mon)
        for _ in range(20):
            if p.poll() is not None:
                break
            time.sleep(0.5)
    if p.poll() is None:
        p.kill()
    p.wait()
    log.close()
    data = open(serial, "rb").read() if os.path.exists(serial) else b""
    text, frames, _ = SMOKE.parse_frames(data)
    text = text.replace("\r\n", "\n")
    out = b"".join(p for k, p in frames if k == "out").decode("ascii", "replace")
    open(os.path.join(d, "text.txt"), "w").write(text)
    open(os.path.join(d, "out.txt"), "w").write(out)
    return text, out


def selftest_check(text, out):
    """Every self-test check ok and the summary line (an END case's too)."""
    bad = []
    checks = re.findall(r"^kmsi: (.*): (ok|FAILED)$", text, re.M)
    if not checks:
        bad.append("no kmsi check lines")
    bad += ["check FAILED: " + w for w, r in checks if r != "ok"]
    if not re.search(r"^kmsi: done, failures 0$", text, re.M):
        bad.append("no 'kmsi: done, failures 0'")
    return bad


FAULT17 = r"^scc_rt_fault: slot 11 from [0-9a-f]+: %s$"
TORN_LINE = re.compile(r"^line [0-9a-f]+: its device was torn down during the rebind: closure ([0-9a-f]+), "
                       r"([0-9a-f]+)(?:, MSI control ([0-9a-f]+))?(, re-arm undone)?$", re.M)


def end_check(text, rearm):
    """rearm_race (rearm) and bind_race: the read of TORN after the swap."""
    bad = selftest_check(text, "")
    if not re.search(r"^kmsi: END probe: torn down inside the gate window$", text, re.M):
        bad.append("no probe teardown line")
    m = TORN_LINE.search(text)
    if not m:
        bad.append("no TORN line from after the swap")
    else:
        if (m.group(1), m.group(2)) != ("0", "0"):
            bad.append("closure %s, %s after the TORN read, not 0, 0" % (m.group(1), m.group(2)))
        if m.group(3) is None or int(m.group(3), 16) & 1:
            bad.append("MSI Enable not read back 0 after the TORN read: %s" % m.group(3))
        if bool(m.group(4)) != rearm:
            bad.append("'re-arm undone' %s" % ("missing" if rearm else "unexpected"))
    if not re.search(FAULT17 % "the device was torn down during the rebind", text, re.M):
        bad.append("no slot 17 fault 'the device was torn down during the rebind'")
    if "kmsi: END rebind returned" in text:
        bad.append("rebind returned")
    return bad


def torn_rearm_check(text, out):
    bad = selftest_check(text, out)
    if not re.search(FAULT17 % r"the device is torn down \(its return is pending\)", text, re.M):
        bad.append("no gate fault of slot 17 'the device is torn down'")
    if TORN_LINE.search(text):
        bad.append("the rebind passed the gate (a TORN line from after the swap)")
    return bad


def irq_count(text):
    m = re.search(r"^irq: fn MSI, vector [0-9a-f]+: interrupts taken ([0-9a-f]+), pending at exit", text, re.M)
    return int(m.group(1), 16) if m else None


def out_values(out, name):
    return [int(v, 16) for v in re.findall(r"^xhc: %s ([0-9a-f]{16})$" % name, out, re.M)]


def unit_common(text, out):
    bad = []
    if out_values(out, "status") != [0] or not re.search(r"^scc_rt_exit_process: status 0$", text, re.M):
        bad.append("the unit did not exit with status 0")
    if not re.search(r"^fn: MSI capability at [0-9a-f]+: control [0-9a-f]+ \(on, (?:64|32)-bit, not maskable\).*"
                     r"\(remappable, handle", text, re.M):
        bad.append("no 'fn: MSI' line: on, not maskable, remappable (interrupt remapping on)")
    if not re.search(r"^stop: 00:05\.0 MSI off, no MSI-X, IRTEs cleared [1-9a-f][0-9a-f]*$", text, re.M):
        bad.append("no unit-end stop line for 00:05.0 with MSI off")
    if not re.search(r"^pci: bus mastering off for 00:05\.0 at the unit's end \(command [0-9a-f]{3}[0-389ab]\)$", text, re.M):
        bad.append("no unit-end bus-mastering-off line for 00:05.0")
    for l in re.findall(r"^.*(?:INTx ON|no handler|stray|spurious vector [0-9a-f]+ taken).*$", text, re.M):
        bad.append("unexpected interrupt line: " + l)
    if irq_count(text) is None:
        bad.append("no 'irq: fn MSI' count line")
    bad += msi_gate_pairs(text)
    return bad


def msi_gate_pairs(text):
    """The storm gate's verified MSI Enable write (pci_x64.cc, MsiGate): each
    "pci: MSI to be turned on|off for BDF" line is followed by that
    function's "pci: MSI on|off for BDF (control ...)" before its next start
    line, and the control word shows MSI Enable as asked. A start line
    without it is where the wait did not end."""
    bad = []
    lines = re.findall(r"^pci: MSI (?:to be turned (?:on|off) for|o(?:n|ff) for) [^\n]*$", text, re.M)
    want = None
    for l in lines + [None]:
        pre = l and re.match(r"^pci: MSI to be turned (on|off) for ([0-9a-f:.]+)$", l)
        res = l and re.match(r"^pci: MSI (on|off) for ([0-9a-f:.]+) \(control ([0-9a-f]{4})\)$", l)
        if want is not None:
            if res and res.group(1, 2) == want:
                if (int(res.group(3), 16) & 1) != (want[0] == "on"):
                    bad.append("MSI gate: control %s does not show MSI %s" % (res.group(3), want[0]))
                want = None
                continue
            bad.append("MSI gate: MSI to be turned %s for %s, no result line (the wait did not end)" % want)
            want = None
        if pre:
            want = pre.group(1, 2)
        elif l is not None:
            bad.append("MSI gate: a line not in the expected form or order: " + l)
    return bad


def noop_check(text, out):
    bad = unit_common(text, out)
    done, runs = out_values(out, "completions"), out_values(out, "handler runs")
    if done != [8]:
        bad.append("completions %s, not 8" % done)
    n = irq_count(text)
    # Every delivery runs the handler except the unbind's wake (code 0); a
    # wake and a message can coalesce into one delivery.
    if runs and n is not None and not runs[-1] <= n <= runs[-1] + 1:
        bad.append("interrupts taken %d outside [runs %d, runs + 1]" % (n, runs[-1]))
    return bad


MASK_LINE = re.compile(r"^line [0-9a-f]+ masked: storm \(0x([0-9a-f]+) in window, limit 0x([0-9a-f]+), by MSI Enable\), "
                       r"command ([0-9a-f]+), MSI control ([0-9a-f]+)$", re.M)


def storm_check(text, out):
    bad = unit_common(text, out)
    masks = MASK_LINE.findall(text)
    if len(masks) != 4:
        bad.append("%d mask lines, not 4 (3 re-arms + the last)" % len(masks))
    for count, limit, command, control in masks:
        if int(count, 16) != int(limit, 16) + 1:
            bad.append("masked at %s in a window, limit %s" % (count, limit))
        if not int(command, 16) & 0x400:
            bad.append("Interrupt Disable 0 while masked (command %s)" % command)
        if int(control, 16) & 1:
            bad.append("MSI Enable reads 1 after the mask (control %s)" % control)
    rearm = out_values(out, "rebind returned") + out_values(out, "unbind returned")
    if len(rearm) != 4 or any(not v >> 63 for v in rearm):
        bad.append("rebind results without bit 63: %s" % [hex(v) for v in rearm])
    if out_values(out, "masks seen") != [4]:
        bad.append("masks seen %s, not 4" % out_values(out, "masks seen"))
    runs = out_values(out, "handler runs")
    steps = [b - a for a, b in zip([0] + runs, runs)]
    # Each round: limit + 1 counted deliveries, plus the re-arm's wake.
    if masks and any(st != int(masks[0][1], 16) + 2 for st in steps):
        bad.append("handler runs per round %s, not limit + 2 (no delivery while masked)" % steps)
    return bad


def report_check(text, out):
    bad = unit_common(text, out)
    rep = re.findall(r"^line [0-9a-f]+ storm: 0x([0-9a-f]+) in window \(limit 0x([0-9a-f]+)\), report-only$", text, re.M)
    if len(rep) != 1:
        bad.append("%d report lines, not 1" % len(rep))
    if MASK_LINE.search(text) or "masked: storm" in text:
        bad.append("masked in report mode")
    if any(v >> 63 for v in out_values(out, "unbind returned")):
        bad.append("bit 63 returned in report mode")
    return bad


def forge_check(text, out):
    """rtl_irq_test.py's forge checks, with the xHC as the victim."""
    spec = importlib.util.spec_from_file_location("rtl_irq_test", os.path.join(HERE, "rtl_irq_test.py"))
    rit = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(rit)
    bad, _ = rit.forge_check(text)
    if not re.search(r"^irq forge: forger edu .*; victim 00:05\.0 handle 0 vector [0-9a-f]+$", text, re.M):
        bad.append("the forger's victim is not the xHC 00:05.0")
    return bad


def linestop_check(text, out):
    """LINE_STOP_TEST: the unit's No Op run, and the end's stop of its line
    against CPU 1 holding the line's bind lock (stub_x64.cc)."""
    bad = noop_check(text, out)
    if not re.search(r"^line stop test: CPU 1 holds the line's bind lock$", text, re.M):
        bad.append("CPU 1 did not hold the line's bind lock")
    if not re.search(r"^line stop test: closure after the stop and CPU 1's swap: 0, 0: ok$", text, re.M):
        bad.append("the closure after the stop and CPU 1's swap is not {0, 0}")
    for l in re.findall(r"^line stop test: .*BAD$", text, re.M):
        bad.append(l)
    return bad


CHECKS = {"selftest": selftest_check, "linestop": linestop_check, "rearm_race": lambda t, o: end_check(t, True),
          "bind_race": lambda t, o: end_check(t, False), "torn_rearm": torn_rearm_check,
          "noop": noop_check, "forge": forge_check, "storm": storm_check, "report": report_check}


def main():
    case, image_dir, work = sys.argv[1:4]
    neg = "--neg" in sys.argv[4:]
    text, out = boot(image_dir, work, case == "forge", WAIT_S)
    bad = CHECKS[case](text, out)
    for b in bad:
        print("  FAIL: " + b)
    passed = not bad
    print("%s %s: %s%s" % (case, image_dir, "PASS" if passed else "FAIL",
                           " (negative control: the case must fail)" if neg else ""))
    sys.exit(0 if passed != neg else 1)


if __name__ == "__main__":
    main()
