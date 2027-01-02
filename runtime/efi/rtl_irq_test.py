#!/usr/bin/env python3
"""The RTL8168's message interrupts under QEMU (x64): the stub must turn the
function's MSI on, and each interrupt tools/rtldev sends must reach the BSP
and be counted.

Usage: [RTL_IRQ=msix] rtl_irq_test.py RTLDEV EFI_DIR WORK [CASE...]

RTLDEV is a built tools/rtldev (build/rtldev; that tool is not in this
tree); EFI_DIR is .lake/efi with x64/esp.img built with RAW_UNIT_START=rtl8168
and the stage R-a unit (Scc/Test/rtl/board/rtl_a_x64.s) as RAW_UNIT, and
fw/edk2-*.fd; QEMU is $KRAKEN_QEMU_DIR's (11.0.5, with vfio-user-pci). WORK
receives one directory per case with serial.txt and rtldev.log.
runtime/efi/rtl_irq_test.sh builds the unit and the image and runs this.

The unit sets IntrMask := LinkChg and polls IntrStatus until the link is up,
so rtldev sends one message when its link comes up (more if the link
changes again). Cases (default: all):
  msi      rtldev --strict --verbose. Needs the stub's MSI line (capability on,
           INTx off, address 0xFEE00000 | the BSP's APIC id << 12, data = the
           vector), its interrupt-remapping status line, the unit's exit with
           status 0, MSI as the interrupt QEMU set up for rtldev last,
           rtldev's "interrupt" lines, at least one and none "not sent",
           the stub's count at the unit's end plus its pending bit (an
           interrupt accepted after the unit's end, held in the IRR) equal
           to them, with at least one taken, the unit-end quiesce's mask
           (MSI off, or the MSI-X Function Mask) on the function and read
           back, rtldev's raises after it logged as masked (the tools/rtldev
           that logs them: "irq-masked-raise (...)"), none before it, at
           most one of them counted by the stub (the boundary: QEMU applies
           the mask after rtldev stored it), and bus mastering off again
           for the function at the unit's end.
  msi-edge as msi, with --irq-unmask-edge on.
  intx     the negative control: rtldev --intx-only, a function without MSI.
           The stub must refuse it ("no MSI capability") and not run the
           unit, rtldev must send nothing, and the msi check must FAIL on the
           run (the check has teeth).
With RTL_IRQ=msix (an image built with build.sh's RTL_IRQ=msix) the same
cases check MSI-X instead: the table's BAR outside the unit's windows, the
capability on and the function unmasked, entry 0's address and data for the
BSP and the vector and its Mask Bit clear, every other entry masked, MSI
off; intx must then be refused for its missing MSI-X capability.
With RAW_UNIT_LINES=1 (an image built with build.sh's RAW_UNIT_LINES=1) the
only case is lines: the RTL8168's vector must be a line (its slot printed),
the start block version 4 with 0x15 words (the package, 1, the slot, the
line word, 0x100 + the slot's index), and the stage R-a unit, compiled for version 3,
must refuse it: abort code 6.
With IR_SELFTEST=2 (build.sh's forge image, .lake/efi/x64-irforge/) the
only case is forge: QEMU also gets an edu device, which the stub makes
forge interrupts (stub/ir_forge_x64.h). Needs the msi checks, the forge's
lines in order (its own entry delivered, the victim's handle blocked with
fault 26h, its own entry again delivered; the compatibility-format one BAD,
as QEMU does not model CFIS, so "failures 1"), exactly that one fault, and
the summary screen's lines.
With RTL_IRQ=msix the stub's "quiesce: messages held for BB:DD.F: N of E
pending (entries ...)" line (the Pending Bit Array after the unit-end
window) is read: entry 0 (the vector's entry) pending counts as one message
held, so the count rule is sent <= taken + pending + held; held must be 1
when rtldev logged a raise after the mask (QEMU holds it), and nothing may
be pending when no raise was masked and the counts already agree. A "not
read" line makes held unknown: the run is inconclusive (exit status 4).
Exit status 0 when every case passes.
"""

import importlib.util
import os
import re
import shutil
import socket
import subprocess
import sys
import time

MAC = "02:00:00:81:68:00"
CASES = {
    "msi": ["--mac", MAC],
    "msi-edge": ["--mac", MAC, "--irq-unmask-edge", "on"],
    "intx": ["--mac", MAC, "--intx-only"],
    "lines": ["--mac", MAC],
    "forge": ["--mac", MAC],
}
# A message's meaning as the stub prints it: remappable with its interrupt
# remapping entry's handle, or (remapping off) the compatibility-format
# vector and APIC id.
KIND = r"\((?:remappable, handle ([0-9a-f]+)|vector ([0-9a-f]+), fixed, edge, to APIC id ([0-9a-f]+))\)"
MSI_LINE = re.compile(
    r"^rtl8168: MSI capability at ([0-9a-f]+): control ([0-9a-f]{4}) \(on, (?:64|32)-bit, "
    r"(?:not )?maskable\), address ([0-9a-f]{16}), data ([0-9a-f]{4}) " + KIND +
    r", command ([0-9a-f]{4}) \(INTx off\), MSI-X (?:off|was on: turned off)$", re.M)
# The interrupt remapping entry (stub/dmar_x64.cc, DmarRemapInterrupt).
IRTE_LINE = re.compile(
    r"^dmar: IRTE ([0-9a-f]+): vector ([0-9a-f]+), fixed, edge, physical, to APIC id ([0-9a-f]+), "
    r"source ([0-9a-f]{2}:[0-9a-f]{2}\.[0-7]) verified \(SVT 01b, SQ 00b\)$", re.M)
REMAP_LINE = re.compile(r"^irq remap: (on: [^\n]*|OFF \([^()\n]+\): interrupts NOT confined)$", re.M)
IR_LINE = re.compile(r"^dmar: GSTS [0-9a-f]{8}: interrupt remapping \(IRES\) (on|off), "
                     r"compatibility-format interrupts \(CFIS\) (allowed|not allowed)$", re.M)
# QEMU is given intremap=on: the msi cases need interrupt remapping on.
REMAPPED = True
MSIX_TABLE_LINE = re.compile(
    r"^rtl8168: MSI-X table in BAR ([0-4]) at [0-9a-f]+ size [0-9a-f]+: outside the unit's windows "
    r"\(registers [0-9a-f]+ - [0-9a-f]+, device memory [0-9a-f]+ - [0-9a-f]+\)$", re.M)
MSIX_LINE = re.compile(
    r"^rtl8168: MSI-X capability at ([0-9a-f]+): control ([0-9a-f]{4}) \(on, function unmasked, "
    r"([0-9a-f]+) entries\), table BAR [0-4] \+ [0-9a-f]+, PBA BAR [0-4] \+ [0-9a-f]+\n"
    r"rtl8168: MSI-X entry 0: address ([0-9a-f]{16}), data ([0-9a-f]{8}) " + KIND +
    r", vector control [0-9a-f]{8} \(unmasked\); "
    r"other entries masked ([0-9a-f]+) of ([0-9a-f]+); command [0-9a-f]{4} \(INTx off\), "
    r"MSI (?:off|was on: turned off)$", re.M)
MSIX = os.environ.get("RTL_IRQ", "msi") == "msix"
LINES = os.environ.get("RAW_UNIT_LINES", "0") == "1"
# IR_SELFTEST=2 (build.sh): the forge image, .lake/efi/x64-irforge/.
FORGE = os.environ.get("IR_SELFTEST", "0") == "2"
# The image's directory, as build.sh names it (DMAR_ALL_UNITS=1: -allunits).
# TIMER_LINE_US != 0 (build.sh): the image has a timer line (-tline), handed to the unit as the
# last (slot, line) pair of its version 4 block.
TIMER_LINE = os.environ.get("TIMER_LINE_US", "0").lstrip("0") != ""
IMAGE_DIR = ("x64" + ("-irforge" if FORGE else "") +
             ("-allunits" if os.environ.get("DMAR_ALL_UNITS", "0") == "1" else "") +
             ("-tline" if TIMER_LINE else "") +
             ("-stopneg-" + os.environ["STOP_NEG"]
              if os.environ.get("STOP_NEG", "none") != "none" else ""))
TIMER_LINE_LINE = re.compile(r"^line: timer, vector [0-9a-f]+, slot ([0-9a-f]+), CPU [0-9a-f]+, line ([0-9a-f]+)$",
                             re.M)
# The forge's case lines (stub/ir_forge_x64.cc), in order, and whether each
# must be ok under QEMU: its intel-iommu does not model CFIS, so the
# compatibility-format message is delivered there, not blocked.
FORGE_LINES = [
    ("control: forger through its own entry: delivered, no fault", True),
    ("forger with the victim's handle: blocked, fault 26h", True),
    ("forger in compatibility format: blocked, fault 25h", False),
    ("control again: delivered, no fault", True),
]
LINE_LINE = re.compile(r"^line: rtl8168 MSI(?:-X)?, vector [0-9a-f]+, slot ([0-9a-f]+), CPU "
                       r"[0-9a-f]+, line ([0-9a-f]+)$", re.M)
START4 = re.compile(r"^start block: lines %d: slot ([0-9a-f]+), line ([0-9a-f]+)%s\n"
                    r"start block at [0-9a-f]+: version 4, %x words$"
                    % ((2, r"; slot ([0-9a-f]+), line ([0-9a-f]+)", 0x17) if TIMER_LINE else
                       (1, "", 0x15)), re.M)
COUNT_LINE = re.compile(r"^irq: rtl8168 %s, vector ([0-9a-f]+): interrupts taken ([0-9a-f]+), "
                        r"pending at exit ([01])$" % ("MSI-X" if MSIX else "MSI"), re.M)
HELD_LINE = re.compile(r"^quiesce: messages held for ([0-9a-f]{2}:[0-9a-f]{2}\.[0-7]): "
                       r"(?:([0-9a-f]+) of ([0-9a-f]+) pending \(entries([ 0-9a-f]*)\)|not read \(([^()\n]+)\))$", re.M)
EXIT_LINE = re.compile(r"^scc_rt_exit_process: status ([0-9a-f]+)$", re.M)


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


def load_smoke():
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "qemu_smoke.py")
    spec = importlib.util.spec_from_file_location("qemu_smoke", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


SMOKE = load_smoke()


def boot(rtldev, qdir, efi, d, opts, wait):
    """Runs QEMU under rtldev; returns (the stub's text, the unit's output,
    rtldev's log, rtldev's exit status)."""
    shutil.rmtree(d, ignore_errors=True)
    os.makedirs(d)
    vars_copy = os.path.join(d, "vars.fd")
    shutil.copy(os.path.join(efi, "fw", "edk2-i386-vars.fd"), vars_copy)
    sock, mon, serial = (os.path.join(d, n) for n in ("s.sock", "mon.sock", "serial.txt"))
    dev = ('{"driver":"vfio-user-pci","bus":"rp1","socket":{"type":"unix","path":"%s"}}'
           % sock)
    argv = (["unshare", "-rn", rtldev, "--strict", "--verbose", "--socket", sock] + opts +
            ["--", os.path.join(qdir, "qemu-system-x86_64"), "-M", "q35,memory-backend=m0",
             # As qemu_smoke.py: EnterRuntime needs XSAVE, and the stub starts 4 CPUs.
             "-cpu", "max", "-smp", "4",
             "-object", "memory-backend-memfd,id=m0,size=256M,share=on",
             "-device", "intel-iommu,caching-mode=on,intremap=on,eim=off", "-device", "VGA",
             "-drive", "if=pflash,format=raw,readonly=on,file=" +
             os.path.join(efi, "fw", "edk2-x86_64-code.fd"),
             "-drive", "if=pflash,format=raw,file=" + vars_copy,
             "-L", os.path.join(qdir, "fw"), "-nodefaults", "-nic", "none", "-accel", "tcg",
             "-display", "none", "-serial", "file:" + serial, "-m", "256M",
             "-no-user-config", "-monitor", "unix:%s,server,nowait" % mon,
             "-drive", "if=none,id=esp,format=raw,snapshot=on,file=" +
             os.path.join(efi, IMAGE_DIR, "esp.img"),
             "-device", "virtio-blk-pci,drive=esp"] +
            # The forge case's forger, on the root bus, under the same unit.
            (["-device", "edu"] if FORGE else []) + [
             "-device", "pcie-root-port,id=rp1,chassis=1,slot=1", "-device", dev])
    log = open(os.path.join(d, "rtldev.log"), "w")
    p = subprocess.Popen(argv, stdout=log, stderr=subprocess.STDOUT)
    t0 = time.time()
    while time.time() - t0 < wait and p.poll() is None:
        time.sleep(1)
        if os.path.exists(serial):
            raw = open(serial, "rb").read()
            if (b"scc_rt_exit_process: status" in raw or b"RawUnit not run" in raw or
                    b"scc_rt_abort: code" in raw or b"scc_rt_fault: slot" in raw or
                    b"*** PANIC ***" in raw):
                time.sleep(2)
                break
    if p.poll() is None:
        quit_qemu(mon)
        for _ in range(20):
            if p.poll() is not None:
                break
            time.sleep(0.5)
    if p.poll() is None:
        p.kill()
    status = p.wait()
    log.close()
    data = open(serial, "rb").read() if os.path.exists(serial) else b""
    # The unit's output comes in binary frames (debug.h, "Serial frames")
    # between the stub's lines; qemu_smoke.py's reader separates them.
    text, frames, _ = SMOKE.parse_frames(data)
    out = b"".join(p for k, p in frames if k == "out").decode("ascii", "replace")
    text = text.replace("\r\n", "\n")
    return text, out, open(os.path.join(d, "rtldev.log"), errors="replace").read(), status


def message_check(text, show, bad, address, data, handle, vector, apic):
    """The message the stub programmed: remappable, through an entry for the
    function itself, the BSP and a device vector (with interrupt remapping
    on, as REMAPPED requires); or, with it off, compatibility format for the
    BSP and the vector. Appends to show and bad; returns the vector."""
    remap = REMAP_LINE.search(text)
    show.append(remap.group(0) if remap else "irq remap line MISSING")
    if remap is None:
        bad.append("no irq remap line (on, or OFF with its reason)")
    if handle is None:
        if REMAPPED or remap is None or not remap.group(1).startswith("OFF"):
            bad.append("the message is in compatibility format, and remapping is not reported OFF")
        vector, apic = int(vector, 16), int(apic, 16)
        if address != 0xFEE00000 | (apic << 12) or data != vector or not 0x40 <= vector <= 0xFE:
            bad.append("the message's address or data is not the one for the BSP and the vector")
        return vector
    h = int(handle, 16)
    e = IRTE_LINE.search(text)
    show.append(e.group(0) if e else "IRTE line MISSING")
    fn = re.search(r"^pci: bus mastering on for ([0-9a-f]{2}:[0-9a-f]{2}\.[0-7]) ", text, re.M)
    want = 0xFEE00000 | (h & 0x7FFF) << 5 | 1 << 4 | 1 << 3 | (h >> 15) << 2
    if remap is None or not remap.group(1).startswith("on"):
        bad.append("a remappable message, and remapping is not reported on")
    if address != want or data != 0:
        bad.append("the message is not the remappable one for its handle (5.1.5.2)")
    if e is None or int(e.group(1), 16) != h:
        bad.append("no interrupt remapping entry line for the message's handle")
        return None
    v = int(e.group(2), 16)
    if not 0x40 <= v <= 0xFE or fn is None or e.group(4) != fn.group(1):
        bad.append("the entry's vector is not a device vector, or its source is not the function")
    return v


def msi_check(text, out, rlog, status):
    """The msi case's check: (list of failures, lines to show)."""
    bad, show = [], []
    vector = None
    if MSIX:
        tm = MSIX_TABLE_LINE.search(text)
        show.append(tm.group(0) if tm else "MSI-X table line MISSING")
        if tm is None:
            bad.append("no MSI-X table line, or its BAR not outside the unit's windows")
        m = MSIX_LINE.search(text)
        show += m.group(0).split("\n") if m else ["MSI-X lines MISSING"]
        if m is None:
            bad.append("no MSI-X lines, or MSI-X not on, the function or entry 0 masked, INTx on")
        else:
            vector = message_check(text, show, bad, int(m.group(4), 16), int(m.group(5), 16),
                                   m.group(6), m.group(7), m.group(8))
            if m.group(9) != m.group(10) or int(m.group(3), 16) != int(m.group(10), 16) + 1:
                bad.append("not every other entry is masked")
    else:
        m = MSI_LINE.search(text)
        show.append(m.group(0) if m else "MSI line MISSING")
        if m is None:
            bad.append("no MSI line, or MSI not on with INTx off")
        else:
            vector = message_check(text, show, bad, int(m.group(3), 16), int(m.group(4), 16),
                                   m.group(5), m.group(6), m.group(7))
    ir = IR_LINE.search(text)
    show.append(ir.group(0) if ir else "interrupt-remapping line MISSING")
    if ir is None:
        bad.append("no interrupt-remapping status line")
    elif REMAPPED and (ir.group(1) != "on" or ir.group(2) != "not allowed"):
        bad.append("interrupt remapping on, but IRES off or compatibility format allowed")
    elif (not REMAPPED and ir.group(1) == "on" and
          "interrupt remapping was on at hand-over: turned off" not in text):
        bad.append("interrupt remapping on and not turned off")
    e = EXIT_LINE.search(text)
    show.append(e.group(0) if e else "exit line MISSING")
    if e is None or int(e.group(1), 16) != 0:
        bad.append("the unit did not exit with status 0")
    # Bus mastering turned off again for the function at the unit's end
    # (stub/pci_x64.h, StopHandedOutBusMastering): Bus Master Enable (bit 2)
    # read back clear.
    on = re.search(r"^pci: bus mastering on for ([0-9a-f]{2}:[0-9a-f]{2}\.[0-7]) ", text, re.M)
    off = on and re.search(r"^pci: bus mastering off for %s at the unit's end \(command "
                           r"([0-9a-f]{4})\)$" % re.escape(on.group(1)), text, re.M)
    show.append(off.group(0) if off else "bus-mastering-off line MISSING")
    if not off or int(off.group(1), 16) & 4:
        bad.append("bus mastering not off for the function at the unit's end")
    # The unit-end stop before it (stub/pci_x64.h, StopHandedOutInterrupts):
    # MSI and MSI-X off and the function's remapping entries cleared (at
    # least the one its message used).
    # (Bus Master Enable: the "at the unit's end" line above, the one write.)
    stop = on and re.search(r"^stop: %s (no MSI|MSI off|MSI on), (no MSI-X|MSI-X off|MSI-X on), "
                            r"IRTEs cleared (\d+)$" % re.escape(on.group(1)), text, re.M)
    show.append(stop.group(0) if stop else "stop line MISSING")
    used = stop and (stop.group(2) if MSIX else stop.group(1))
    if (not stop or used != ("MSI-X off" if MSIX else "MSI off") or "on" in stop.group(1) or
            "on" in stop.group(2)):
        bad.append("the unit-end stop did not turn MSI and MSI-X off")
    elif REMAPPED and int(stop.group(3)) < 1:
        bad.append("the unit-end stop cleared no remapping entry")
    show.append("unit: " + (out.strip().splitlines() or ["(no output)"])[-1])
    if not out.endswith("link up 1000 full\n"):
        bad.append("the unit's output does not end with the link up")
    # The unit-end quiesce (QuiesceHandedOutInterrupts) masks the function's
    # messages in configuration space (MSI-X Function Mask, or MSI Enable :=
    # 0) and says so; rtldev logs that write (CFG W, --verbose). QEMU applies
    # the mask on its side of vfio-user, so rtldev still raises what its
    # link does after it and logs it as "irq-masked-raise (...)": those are
    # counted apart, and the rest of the check reads rtldev's log up to the
    # mask write (MSI off also makes QEMU set up INTx after it).
    q = on and re.search(r"^quiesce: messages masked for %s \((MSI-X function mask|MSI off), "
                         r"control ([0-9a-f]{4})\)$" % re.escape(on.group(1)), text, re.M)
    show.append(q.group(0) if q else "quiesce line MISSING")
    want_how = "MSI-X function mask" if MSIX else "MSI off"
    if not q or q.group(1) != want_how:
        bad.append("the quiesce did not mask the function's messages (%s)" % want_how)
    elif (int(q.group(2), 16) & 0x4000) == 0 if MSIX else (int(q.group(2), 16) & 1) != 0:
        bad.append("the quiesce's read back does not show the mask")
    # The quiesce's mask write: the first write that leaves the messages
    # masked after the last one that unmasks them. Masking: MSI-X control
    # (0xb2, Enable and Function Mask set; or its high byte at 0xb3), or MSI
    # control (0x52, Enable clear). Unmasking: MSI-X Enable set with Function
    # Mask clear, or MSI Enable set. Setup's own masked writes come before
    # its enable; the unit-end stop's verified MSI Enable clear
    # (DisableMsiAndMsix) comes after the quiesce and writes the same value
    # again, after QEMU has already set up INTx for the first one.
    cut = None
    for w in re.finditer(r"^rtldev\[[0-9.]+\]: CFG W off=0x([0-9a-f]{3}) size=[0-9]+ "
                         r"val=0x([0-9a-f]+)$", rlog, re.M):
        off, val = int(w.group(1), 16), int(w.group(2), 16)
        if MSIX:
            masks = (off == 0xb2 and val & 0xc000 == 0xc000) or (off == 0xb3 and val & 0xc0 == 0xc0)
            unmasks = (off == 0xb2 and val & 0xc000 == 0x8000) or (off == 0xb3 and val & 0xc0 == 0x80)
        else:
            masks = off == 0x52 and val & 1 == 0
            unmasks = off == 0x52 and val & 1 == 1
        if unmasks:
            cut = None
        elif masks and cut is None:
            cut = w.end()
    if cut is None:
        bad.append("rtldev logged no write that masks the messages")
        cut = len(rlog)
    before, after = rlog[:cut], rlog[cut:]
    # Which interrupt QEMU set up for rtldev last before the mask
    # (libvfio-user's log line).
    kinds = re.findall(r"setting IRQ (MSI-X|MSI|INTx) flags", before)
    want = "MSI-X" if MSIX else "MSI"
    show.append("rtldev: interrupt set up last before the mask: %s" % (kinds[-1] if kinds else "none"))
    if not kinds or kinds[-1] != want:
        bad.append("QEMU did not set up %s for rtldev last" % want)
    sent = len(re.findall(r"^rtldev\[[0-9.]+\]: interrupt$", rlog, re.M))
    lost = len(re.findall(r"interrupt not sent", rlog))
    masked = len(re.findall(r"^rtldev\[[0-9.]+\]: irq-masked-raise \(", rlog, re.M))
    early = len(re.findall(r"^rtldev\[[0-9.]+\]: irq-masked-raise \(", before, re.M))
    late = len(re.findall(r"^rtldev\[[0-9.]+\]: interrupt$", after, re.M))
    show.append("rtldev: interrupts sent %d, not sent %d, masked by the quiesce %d" % (sent, lost, masked))
    if sent == 0 or lost != 0:
        bad.append("rtldev sent no interrupt, or could not send one")
    if early != 0 or late != 0:
        bad.append("rtldev's log has a masked raise before the mask write, or an unmasked one after it")
    c = COUNT_LINE.search(text)
    show.append(c.group(0) if c else "count line MISSING")
    if c is None or (vector is not None and int(c.group(1), 16) != vector):
        bad.append("no count line, or one for another vector")
    else:
        # The stub counts what the BSP dispatched before the unit's end and
        # then masks interrupts; one the local APIC accepted after that is
        # held in its IRR (pending at exit 1), not lost. rtldev counts what
        # it handed to QEMU unmasked, so a message sent just before the
        # unit's end can be pending there. Its masked raises (after the
        # quiesce's mask write) are not messages, except at the boundary:
        # rtldev stores the mask when QEMU forwards the write, and QEMU
        # applies it after that write returns, so the first masked raise
        # can still reach the stub. Rule: sent <= taken + pending + held <=
        # sent + min(masked, 1) (one function per run; held: MSI-X entry 0
        # pending after the window, a message the mask holds), with at
        # least one taken or held.
        # Anything else fails, a message still on its way (not yet in the
        # IRR) included: it cannot be told from a lost one.
        taken, pending = int(c.group(2), 16), int(c.group(3))
        if pending:
            show.append("in flight at the unit's end: 1, pending in the IRR (accepted, not taken)")
        held = 0
        if MSIX:
            h = on and HELD_LINE.search(text)
            show.append(h.group(0) if h else "held line MISSING")
            if not h:
                bad.append("no held line for the function (MSI-X)")
            elif h.group(5) is not None:
                bad.append("oracle INCONCLUSIVE (held not read: %s)" % h.group(5))
            else:
                ents = [int(x, 16) for x in h.group(4).split()]
                if len(ents) != int(h.group(2), 16):
                    bad.append("the held line's count is not its entries")
                held = 1 if 0 in ents else 0
                if [e for e in ents if e != 0]:
                    bad.append("an entry other than 0 (all masked, never raised) is pending: %s" % ents)
                if masked and not held:
                    bad.append("rtldev raised %d after the mask, and entry 0 is not pending" % masked)
                if not masked and taken + pending == sent and held:
                    bad.append("entry 0 pending, with no raise after the mask and the counts already equal")
        if taken == 0 and held == 0 or not sent <= taken + pending + held <= sent + min(masked, 1):
            why = "the stub's count is not rtldev's: taken %d, pending %d, held %d, sent %d, masked %d" % (
                taken, pending, held, sent, masked)
            if sent - taken - pending - held == 1:
                why += " (one short: lost, or not at the local APIC by the unit's end)"
            bad.append(why)
    if status == 3 or "REFUSED" in rlog or "strict violation" in rlog:
        bad.append("rtldev refused an access (exit status %d)" % status)
    return bad, show


def lines_check(text):
    """The lines case: (failures, lines to show)."""
    bad, show = [], []
    ln = LINE_LINE.search(text)
    sb = START4.search(text)
    ab = re.search(r"^scc_rt_abort: code 6: [^\n]*$", text, re.M)
    show += [ln.group(0) if ln else "line line MISSING",
             sb.group(0).replace("\n", " / ") if sb else "version 4 start block lines MISSING",
             ab.group(0) if ab else "abort 6 MISSING"]
    if ln is None or sb is None:
        bad.append("no line, or no version 4 start block with it")
    elif sb.group(1) != ln.group(1) or sb.group(2) != ln.group(2):
        bad.append("the start block's slot or line word is not the line's")
    elif TIMER_LINE:
        tl = TIMER_LINE_LINE.search(text)
        show.append(tl.group(0) if tl else "timer line line MISSING")
        if tl is None or sb.group(3) != tl.group(1) or sb.group(4) != tl.group(2):
            bad.append("the start block's last pair is not the timer line's")
    if ab is None:
        bad.append("the version 3 unit did not refuse the version 4 block (abort 6)")
    return bad, show


def forge_check(text):
    """The forge case: (failures, lines to show)."""
    bad, show = [], []
    got = re.findall(r"^irq forge: (.*): (ok|BAD)$", text, re.M)
    show += ["irq forge: %s: %s" % g for g in got]
    if [w for w, _ in got] != [w for w, _ in FORGE_LINES]:
        bad.append("the forge's case lines are not the expected ones, in order")
    elif [o == "ok" for _, o in got] != [ok for _, ok in FORGE_LINES]:
        bad.append("a forge case other than QEMU's unmodelled 25h one is BAD, or 25h is ok")
    want_fail = sum(1 for _, ok in FORGE_LINES if not ok)
    done = re.search(r"^irq forge: done, failures ([0-9a-f]+)$", text, re.M)
    show.append(done.group(0) if done else "forge done line MISSING")
    if done is None or int(done.group(1), 16) != want_fail:
        bad.append("the forge's failure count is not %d" % want_fail)
    forger = re.search(r"^irq forge: forger edu 00:[0-9a-f]{2}\.0, registers at [0-9a-f]+; "
                       r"victim ([0-9a-f]{2}:[0-9a-f]{2}\.[0-7]) handle 0 vector [0-9a-f]+$",
                       text, re.M)
    show.append(forger.group(0) if forger else "forger line MISSING")
    if forger is None:
        bad.append("no forger line (edu, the victim with handle 0)")
    f26 = re.findall(r"^dmar: fault: source 0:[0-9a-f]+\.0 reason 26 interrupt index 0$", text,
                     re.M)
    if len(f26) != 1 or len(re.findall(r"^dmar: fault: ", text, re.M)) != 1:
        bad.append("not exactly one fault, the 26h one with the victim's index")
    for l in ("KRAKEN IRQ REMAP FORGE", "FORGE FAIL"):
        if not re.search(r"^%s$" % l, text, re.M):
            bad.append("the summary screen's %r line is missing" % l)
    units = re.findall(r"^dmar: unit at [0-9a-f]+, version \d+\.\d+, reserved memory identity "
                       r"maps 0\nirq remap: on$", text, re.M)
    show.append("summary units with remapping on: %d" % len(units))
    if len(units) != 1:
        bad.append("the summary does not show the one unit with remapping on")
    return bad, show


def socket_paths(work, cases):
    """The sockets boot makes for each case: rtldev's (s.sock) and QEMU's monitor (mon.sock)."""
    return [os.path.join(work, c, n) for c in cases for n in ("s.sock", "mon.sock")]


def default_cases():
    return (["lines"] if LINES else ["forge"] if FORGE else
            [c for c in CASES if c not in ("lines", "forge")])


def main():
    # --socket-check WORK [CASE...]: only the socket paths' check, before anything is built.
    if sys.argv[1:2] == ["--socket-check"] and len(sys.argv) >= 3:
        refusal = SMOKE.socket_path_refusal(socket_paths(sys.argv[2], sys.argv[3:] or default_cases()))
        if refusal:
            print("rtl_irq_test: " + refusal)
            return 2
        return 0
    if len(sys.argv) < 4:
        print(__doc__)
        return 2
    rtldev, efi, work = sys.argv[1:4]
    cases = sys.argv[4:] or default_cases()
    refusal = SMOKE.socket_path_refusal(socket_paths(work, cases))
    if refusal:
        print("rtl_irq_test: " + refusal)
        return 2
    qdir = os.environ.get("KRAKEN_QEMU_DIR")
    if not qdir:
        print("rtl_irq_test: set KRAKEN_QEMU_DIR")
        return 2
    wait = int(os.environ.get("WAIT", "180"))
    ok = True
    only_inc = True
    for case in cases:
        text, out, rlog, status = boot(rtldev, qdir, efi, os.path.join(work, case), CASES[case],
                                       wait)
        bad, show = msi_check(text, out, rlog, status)
        if case == "lines":
            bad, show = lines_check(text)
        elif case == "forge":
            fbad, fshow = forge_check(text)
            bad, show = fbad + bad, fshow + show
        elif case == "intx":
            refused = re.search(r"^rtl8168: function refused: %s$" % (
                r"no MSI-X capability \(RTL_IRQ=msix\)" if MSIX else "no MSI capability"), text, re.M)
            show = [refused.group(0) if refused else "refusal MISSING"] + show
            neg = []
            if refused is None or "RawUnit not run" not in text:
                neg.append("the function without MSI was not refused, or the unit ran")
            if re.search(r"^rtldev\[[0-9.]+\]: interrupt", rlog, re.M):
                neg.append("rtldev sent or tried to send an interrupt")
            if not bad:
                neg.append("the msi check passed on it (no teeth)")
            show.append("msi check on this run: FAIL as it must (%s)" % "; ".join(bad)
                        if bad else "msi check on this run: PASSED")
            bad = neg
        print("=== %s%s: rtldev --strict --verbose %s" % (case, " (MSI-X)" if MSIX else "",
                                                       " ".join(CASES[case])))
        for l in show:
            print("  " + l)
        print("%s: %s%s" % (case, "PASS" if not bad else "FAIL",
                            "" if not bad else " (" + "; ".join(bad) + ")"))
        ok = ok and not bad
        only_inc = only_inc and all(b.startswith("oracle INCONCLUSIVE") for b in bad)
    return 0 if ok else 4 if only_inc else 1


if __name__ == "__main__":
    sys.exit(main())
