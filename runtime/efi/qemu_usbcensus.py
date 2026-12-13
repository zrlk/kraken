#!/usr/bin/env python3
"""The board USB census (B-U1, stub/usb_census_x64.h) under QEMU.

Usage: runtime/efi/qemu_usbcensus.py CASE [--cm on|off]
  CASE base:  two qemu-xhci controllers (msi=on,msix=off; the first with
              1 USB2 + 2 USB3 ports on a root port, the second with 4 + 4
              behind a pci-bridge), usb-kbd and usb-mouse on the second,
              usb-storage (a GPT image, one basic-data partition at LBA
              2048, FAT32, label EFIBOOT) on the second; during the live
              table a usb-kbd is plugged into the first controller's port 1
              and pulled again.
  CASE hub:   as base, plus a usb-hub: the census must name it (HUB).

Boots .lake/efi/x64-usbcensus/esp.img (BOARD_IOMMU_CHECK=1
BOARD_IOMMU_DEVICE=1af4:1041 BOARD_USB_CENSUS=1 BOARD_COUNTDOWN_S=1
BOARD_USB_LIVE_S=8 runtime/efi/build.sh x64) on qemu_smoke.py's machine
(TCG, unshare -rn, the same firmware), and checks the serial output:
every census line's check value, page 0's devices, each controller's
protocol ranges and port count, the hand-off line (QEMU has no legacy
capability), the plug and unplug events on the right port, both resets,
B-U1 RESULT: PASS, and that the board check after it still reaches its
summaries. Run it under qemu_slot_v3 (one case per launch).
"""
import os
import re
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import qemu_smoke  # noqa: E402

LINE = re.compile(r"^(U1\.\d+ .*) c (\d\d)$", re.M)


def chk_ok(text):
    lines = LINE.findall(text)
    bad = [l for l, c in lines if sum(l.encode()) % 97 != int(c)]
    return lines, bad


def storage_image(path):
    """64 MiB, GPT, one basic-data partition at 2048..129023, FAT32 EFIBOOT
    (the Pi gadget's layout, B/board/s4_1213/pi_fdisk_blkid.txt)."""
    with open(path, "wb") as f:
        f.truncate(64 << 20)
    subprocess.run(["sgdisk", "-n", "1:2048:129023", "-t", "1:0700", "-c", "1:EFIBOOT", path],
                   check=True, capture_output=True)
    part = path + ".p1"
    with open(part, "wb") as f:
        f.truncate((129023 - 2048 + 1) * 512)
    subprocess.run(["mkfs.vfat", "-F", "32", "-n", "EFIBOOT", part], check=True, capture_output=True)
    with open(part, "rb") as src, open(path, "r+b") as dst:
        dst.seek(2048 * 512)
        dst.write(src.read())
    os.remove(part)


def argv_for(case, tmp, mon, cm):
    # The board check's own machine with its xHCI and NIC behind a pxb-pcie
    # (qemu_smoke "board-separate": the display bypasses the IOMMU), plus two
    # census controllers behind the same pxb.
    base = qemu_smoke.cmdline("x64", tmp, mon, "board-separate", cm)
    img = os.path.join(qemu_smoke.EFI, "x64", "esp.img")
    new = os.path.join(qemu_smoke.EFI, "x64-usbcensus", "esp.img")
    base = [a.replace("file=" + img, "file=" + new) for a in base]
    disk = os.path.join(tmp, "pg.img")
    storage_image(disk)
    extra = ["-device", "pcie-root-port,id=rpx1,bus=pxb1,chassis=3,slot=3",
             "-device", "qemu-xhci,id=xa,bus=rpx1,msi=on,msix=off,p2=1,p3=2",
             "-device", "pcie-root-port,id=rpx2,bus=pxb1,chassis=4,slot=4",
             "-device", "pcie-pci-bridge,id=br1,bus=rpx2",
             "-device", "qemu-xhci,id=xb,bus=br1,addr=1,msi=on,msix=off,p2=4,p3=4",
             "-device", "usb-kbd,bus=xb.0,port=2",
             "-device", "usb-mouse,bus=xb.0,port=4",
             "-drive", "if=none,id=pg,format=raw,file=" + disk,
             "-device", "usb-storage,bus=xb.0,port=3,drive=pg"]
    if case == "hub":
        extra += ["-device", "usb-hub,bus=xb.0,port=1"]
    return ([] if qemu_smoke.MACOS else ["unshare", "-rn"]) + base + extra


def serial_text(tmp):
    raw = open(os.path.join(tmp, "serial.txt"), "rb").read()
    return re.sub(r"\r\n?", "\n", raw.decode(errors="replace"))


def main():
    args = sys.argv[1:]
    cm = None
    if "--cm" in args:
        k = args.index("--cm")
        cm = args[k + 1]
        del args[k:k + 2]
    if len(args) != 1 or args[0] not in ("base", "hub") or cm not in (None, "on", "off"):
        sys.exit(__doc__.split("\n\n")[0])
    case = args[0]
    if not qemu_smoke.QDIR:
        sys.exit("qemu_usbcensus: set KRAKEN_QEMU_DIR (see qemu_smoke.py)")
    tmp = tempfile.mkdtemp(prefix="kraken-usbcensus-")
    mon = os.path.join(tmp, "mon.sock")
    p = subprocess.Popen(argv_for(case, tmp, mon, cm), stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT)
    plugged = unplugged = False
    t0 = time.time()
    try:
        while time.time() - t0 < 900 and p.poll() is None:
            time.sleep(1)
            s = serial_text(tmp) if os.path.exists(os.path.join(tmp, "serial.txt")) else ""
            if not plugged and "live port table: plug now" in s:
                time.sleep(2)
                qemu_smoke.monitor(mon, ["device_add usb-kbd,id=hot,bus=xa.0,port=1"])
                plugged = True
                tp = time.time()
            elif plugged and not unplugged and time.time() - tp > 3:
                qemu_smoke.monitor(mon, ["device_del hot"])
                unplugged = True
            if re.search(r"^C17 R-RESULT: ", s, re.M) or "C10 C-RESULT: NOT RUN" in s:
                time.sleep(1)
                break
    finally:
        if p.poll() is None:
            p.kill()
        p.wait()
    s = serial_text(tmp)
    lines, bad = chk_ok(s)
    # Read-only pages are shown twice: one line per U1 number.
    seen, uniq = set(), []
    for l, c in lines:
        n = l.split()[0]
        if n not in seen:
            seen.add(n)
            uniq.append((l, c))
    lines = uniq
    text = "\n".join(l for l, _ in lines)
    fails = []

    def need(cond, what):
        if not cond:
            fails.append(what)

    need(lines, "no census lines")
    need(not bad, "bad check values: %s" % bad[:3])
    need(re.search(r"boot device: (acpi / )?pci [0-9a-f]{2}\.\d", text), "boot device path")
    need(re.search(r"USB I/O handles: [3-9]", text), "the firmware's USB devices")
    need(re.search(r"dev [0-9a-f]{4}:[0-9a-f]{4} class 00 if 03/01/01 ", text), "keyboard in page 0")
    need(re.search(r" if 08/06/50 ", text), "storage (BOT) in page 0")
    if case == "hub":
        need("HUB: unsupported" in text and re.search(r"hubs: [1-9]", text), "hub named")
    else:
        need("hubs: 0" in text and "HUB" not in text, "no hub")
    # Three controllers: the board check's (p2=4,p3=4), then the census's two.
    need(len(re.findall(r"xHCI [0-9a-f:.]+ 1b36:000d ", text)) == 3, "three controllers")
    need(re.search(r"MaxPorts 3 ", text) and len(re.findall(r"MaxPorts 8 ", text)) == 2, "port counts")
    # qemu-xhci numbers its USB3 ports first (p3), then the USB2 ones.
    need(re.search(r"protocol USB  02\.00 ports 3\.\.3 ", text) and
         re.search(r"protocol USB  03\.00 ports 1\.\.2 ", text), "protocol ranges of the 1+2 controller")
    need(text.count("hand-off: no legacy support capability") == 3, "hand-off line")
    need(re.search(r"PP 1 OCA 0 OCC 0 advisory", text), "advisory PP/OCA")
    need(plugged and unplugged, "hot plug done")
    # USB port 1 of the 1+2 controller (ctl 2) is its xHCI port 3, at high speed (3) under qemu's usb-kbd, full speed (1) for a real keyboard.
    need(re.search(r"e\d+ 2\.3 in s[13] ", text) and re.search(r"e\d+ 2\.3 out s0 ", text),
         "plug/unplug events on the 1+2 controller's USB2 port")
    need(text.count(": reset done") == 3, "every reset")
    need("B-U1 RESULT: PASS controllers 3" in text, "B-U1 RESULT")
    need(re.search(r"^I18 RESULT: PASS$", s, re.M), "board check summary after the census")
    need(re.search(r"^C17 R-RESULT: PASS", s, re.M), "C1-C17 after the census")
    print("\n".join(l + " c " + c for l, c in lines))
    print("qemu_usbcensus %s cm %s: %s" % (case, cm or "default",
                                           "PASS" if not fails else "FAIL: " + "; ".join(fails)))
    return 0 if not fails else 1


if __name__ == "__main__":
    sys.exit(main())
