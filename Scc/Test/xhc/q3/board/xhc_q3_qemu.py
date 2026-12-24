# Boots a runtime image whose unit is an xHCI test unit (the board units here, built by build_units.sh) on
# q35 with intel-iommu (interrupt remapping on, snoop control on, caching mode as asked) and one
# qemu-xhci at 00:05.0 with MSI only and the given USB2/USB3 port counts, and checks the unit's
# lines: halt, two resets each after a wait of at least 5 timer-line runs ("hwait"), run, 20 No
# Op completions, two command ring wraps, one event ring wrap, done; exit status 0; at least 20
# interrupts taken on the function's MSI vector (in hex in the text); no DMA
# remapping fault. Enumeration: the devices of XHC_DEVICES (";"-separated -device values on bus xa.0) are attached,
# and XHC_PORTS names the xHCI ports ("n:found:after" PORTSC masks are not checked here; each named port
# must print a "port" line with PED set). Usage: KRAKEN_QEMU_DIR=<dir> xhc_q3_qemu.py RT IMAGE_DIR WORK CM SNOOP
# USB2_PORTS USB3_PORTS WAIT
# Board-kit knobs (the storage kit's copy, Scc/Test/xhc/q3/board): XHC_ADDR puts the xHC at another
# device and function (default 05.0; 14.0 = the board's FNPKG_FUNCTION, so the board image itself
# runs). XHC_NO_ESP=1 attaches no virtio ESP: the firmware boots BOOTX64.EFI from the usb-storage
# disk (give its -device a bootindex), as on the board. XHC_MSC_MODE: snap (default, as before),
# ro (readonly=on, no snapshot: the gadget's ro=1) or rw (written through to the file); with ro or rw
# the disk file's sha256 is taken before the run and after QEMU exits ("disk sha256 <before>
# <after>"), and a change fails the run. XHC_SCSI_TRACE=1 traces the usb-storage device: every SCSI
# command it parsed (scsi_req_parsed), sense it built, bulk OUT data it took (usb_msd_data_out), Get
# Max LUN requests and device resets (usb_msd_reset). The whole run (firmware and unit) must show no
# write-type opcode (WRITE(6/10/12/16), WRITE AND VERIFY, WRITE SAME, WRITE BUFFER, WRITE LONG,
# COMPARE AND WRITE, UNMAP, FORMAT UNIT, MODE SELECT, SYNCHRONIZE CACHE, ...), no command with a
# to-device data phase and no bulk OUT data. The unit's part is what follows the last device reset
# (the unit resets the port once before it addresses the device; the firmware's resets come first):
# its opcodes must be in XHC_SCSI_ALLOW (hex, default 00,03,12,25,28) and it sends no Get Max LUN.
# Printed: "scsi all <n> opcodes <hex,...> todev <n> dataout <n> sense <...>" and "scsi unit <n>
# opcodes <hex,...> maxlun <n> sense <key/asc/ascq,...>". XHC_SCSI_UNIT_NONE=1 (a unit with mscOn 0, which
# may only enumerate the storage device): the unit's part must hold no command at all.
import hashlib, importlib.util, os, shutil, subprocess, sys, time
rt = sys.argv.pop(1)
sys.path.insert(0, os.path.join(rt, "runtime/efi"))
spec = importlib.util.spec_from_file_location("kt", os.path.join(rt, "runtime/efi/kmsi_test.py"))
kt = importlib.util.module_from_spec(spec); spec.loader.exec_module(kt)
img, d, cm, snoop, p2, p3, wait = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], int(sys.argv[5]), int(sys.argv[6]), int(sys.argv[7])
qdir = os.environ["KRAKEN_QEMU_DIR"]; fw = os.path.join(qdir, "fw")
shutil.rmtree(d, ignore_errors=True); os.makedirs(d)
vars_copy = os.path.join(d, "vars.fd"); shutil.copy(os.path.join(fw, "edk2-i386-vars.fd"), vars_copy)
mon, serial = os.path.join(d, "mon.sock"), os.path.join(d, "serial.txt")
iommu = "intel-iommu,caching-mode=%s,intremap=on,eim=off" % cm + (",snoop-control=on" if snoop == "on" else "")
argv = [os.path.join(qdir, "qemu-system-x86_64"), "-M", "q35", "-cpu", "max", "-smp", "4",
        "-device", iommu, "-device", "VGA",
        "-drive", "if=pflash,format=raw,readonly=on,file=" + os.path.join(fw, "edk2-x86_64-code.fd"),
        "-drive", "if=pflash,format=raw,file=" + vars_copy,
        "-L", fw, "-nodefaults", "-nic", "none", "-accel", "tcg", "-display", "none",
        "-serial", "file:" + serial, "-m", "256M", "-no-user-config",
        "-monitor", "unix:%s,server,nowait" % mon,
        ] + ([] if os.environ.get("XHC_NO_ESP") == "1" else [
        "-drive", "if=none,id=esp,format=raw,snapshot=on,file=" + os.path.join(img, "esp.img"),
        "-device", "virtio-blk-pci,drive=esp"]) + [
        "-device", "qemu-xhci,id=xa,msi=on,msix=off,p2=%d,p3=%d,addr=%s" % (p2, p3, os.environ.get("XHC_ADDR", "05.0"))]
# XHC_MSC_IMG: a raw disk image attached as drive "st" (snapshot), for a usb-storage,drive=st
# device in XHC_DEVICES.
msc_mode = os.environ.get("XHC_MSC_MODE", "snap")
assert msc_mode in ("snap", "ro", "rw"), msc_mode
def disk_sha():
    return hashlib.sha256(open(os.environ["XHC_MSC_IMG"], "rb").read()).hexdigest()
sha_before = None
if os.environ.get("XHC_MSC_IMG"):
    opt = {"snap": "snapshot=on,", "ro": "readonly=on,", "rw": ""}[msc_mode]
    argv += ["-drive", "if=none,id=st,format=raw," + opt + "file=" + os.environ["XHC_MSC_IMG"]]
    if msc_mode != "snap":
        sha_before = disk_sha()
for dev in filter(None, os.environ.get("XHC_DEVICES", "").split(";")):
    argv += ["-device", dev]
if os.environ.get("XHC_TRACE"):
    argv += ["-trace", os.environ["XHC_TRACE"], "-D", os.path.join(d, "trace.log")]
elif os.environ.get("XHC_SCSI_TRACE") == "1":
    for ev in ("scsi_req_parsed", "scsi_req_build_sense", "usb_msd_reset", "usb_msd_maxlun", "usb_msd_data_out"):
        argv += ["-trace", ev]
    argv += ["-D", os.path.join(d, "trace.log")]
open(os.path.join(d, "argv.txt"), "w").write(" ".join(argv) + "\n")
log = open(os.path.join(d, "qemu.log"), "w")
p = subprocess.Popen(argv, stdout=log, stderr=subprocess.STDOUT)
t0 = time.time()
# HID input (XHC_HID = "port:protocol,..."; the unit built with hidReps > 0): after the unit's
# "hidgo <pp><protocol>" line, the monitor feeds that device one input at a time, the next one
# when the reports so far ("hrep <pp>......") have used up the ones before: a keyboard (protocol 1)
# "sendkey a" then "sendkey b" (a press and a release each: 2 reports), a mouse (protocol 2) a
# move, left button down, left button up, a move back (1 report each).
HID_IN = {1: [("sendkey a", 2), ("sendkey b", 2)],
          2: [("mouse_move 10 5", 1), ("mouse_button 1", 1), ("mouse_button 0", 1), ("mouse_move -3 -2", 1)]}
# XHC_HID_ROUNDS=n (board kit; default 1): the inputs above n times over (8 reports per device for
# n = 2, the board unit's hidReps), and the wanted reports below likewise.
HID_ROUNDS = int(os.environ.get("XHC_HID_ROUNDS", "1"))
HID_IN = {k: v * HID_ROUNDS for k, v in HID_IN.items()}
hid_sent = {}
def hmp(cmd):
    import socket
    s = socket.socket(socket.AF_UNIX); s.settimeout(5)
    try:
        s.connect(mon); s.recv(4096); s.sendall(cmd.encode() + b"\n"); time.sleep(0.3); s.recv(4096)
    except OSError:
        pass
    finally:
        s.close()
    open(os.path.join(d, "hmp.txt"), "a").write("%.1f %s\n" % (time.time() - t0, cmd))
def hid_step():
    if not os.environ.get("XHC_HID") or not os.path.exists(serial): return
    _, fr, _ = kt.SMOKE.parse_frames(open(serial, "rb").read())
    o = re.sub(r"^usb: ", "", b"".join(x for k, x in fr if k == "out").decode("ascii", "replace"), flags=re.M)
    for g in re.findall(r"^hidgo ([0-9a-f]{4})$", o, re.M):
        pn, pro = int(g[:2], 16), int(g[2:], 16)
        seq = HID_IN.get(pro, [])
        got = len(re.findall(r"^hrep %02x[0-9a-f]{6}$" % pn, o, re.M))
        i = hid_sent.get(pn, 0)
        if i < len(seq) and got >= sum(c for _, c in seq[:i]):
            hmp(seq[i][0]); hid_sent[pn] = i + 1
import re
while time.time() - t0 < wait and p.poll() is None:
    time.sleep(1)
    hid_step()
    if os.path.exists(serial) and any(s in open(serial, "rb").read() for s in kt.STOPS):
        time.sleep(3); break
if p.poll() is None:
    kt.quit_qemu(mon)
    for _ in range(20):
        if p.poll() is not None: break
        time.sleep(0.5)
if p.poll() is None: p.kill()
p.wait(); log.close()
data = open(serial, "rb").read() if os.path.exists(serial) else b""
text, frames, _ = kt.SMOKE.parse_frames(data)
text = text.replace("\r\n", "\n")
raw = b"".join(x for k, x in frames if k == "out").decode("ascii", "replace")
import re
bad = []
# The unit's own frame of its lines (board convention: lines a reader can find in a recording):
# first "usb: all numbers are hex", then every line "usb: <tag> ...", a mouse's "hidgo" line followed
# by the prompt "usb: mouse: click a button, then move", and last one summary line "KRAKEN USB
# SUMMARY: hid <hidReps> storage <mscOn><mscBig><fatOn> unit ok" (or "unit FAIL err <code>", the
# code of the err line before it). out.txt holds the lines without that frame (prefix, first line,
# prompts and summary taken off), as the checks below read them; raw_out.txt the lines as printed.
PROMPT = "mouse: click a button, then move"
rl = raw.strip("\n").split("\n") if raw.strip("\n") else []
if not rl or rl[0] != "usb: all numbers are hex": bad.append("first line %r (want 'usb: all numbers are hex')" % (rl[0] if rl else None))
ms = re.match(r"^KRAKEN USB SUMMARY: hid ([0-9a-f]{2}) storage ([01])([01])([01]) unit (ok|FAIL err ([0-9a-f]{2}))$", rl[-1]) if rl else None
if not ms: bad.append("last line %r (want 'KRAKEN USB SUMMARY: ...')" % (rl[-1] if rl else None))
body = rl[1:-1] if len(rl) >= 2 else []
nopfx = [l for l in body if not l.startswith("usb: ")]
if nopfx: bad.append("%d unit lines without 'usb: ' (first %r)" % (len(nopfx), nopfx[0]))
body = [l[5:] if l.startswith("usb: ") else l for l in body]
for i, l in enumerate(body):
    if re.match(r"^hidgo [0-9a-f]{2}02$", l) and (i + 1 >= len(body) or body[i + 1] != PROMPT): bad.append("no mouse prompt after %r" % l)
    if l == PROMPT and (i == 0 or not re.match(r"^hidgo [0-9a-f]{2}02$", body[i - 1])): bad.append("a mouse prompt not after a mouse's hidgo line")
body = [l for l in body if l != PROMPT]
if ms:
    last = body[-1] if body else ""
    if ms.group(5) == "ok" and last != "done 0": bad.append("summary says ok, last unit line %r" % last)
    if ms.group(6) and last != "err " + ms.group(6): bad.append("summary says err %s, last unit line %r" % (ms.group(6), last))
    hr = os.environ.get("XHC_HIDREPS_KNOB")
    if hr is not None and int(ms.group(1), 16) != int(hr): bad.append("summary hid %s (want %s)" % (ms.group(1), hr))
out = "".join(l + "\n" for l in body)
open(os.path.join(d, "text.txt"), "w").write(text); open(os.path.join(d, "out.txt"), "w").write(out); open(os.path.join(d, "raw_out.txt"), "w").write(raw)
m = re.search(r"scc_rt_exit_process: status ([0-9a-fx]+)", text)
# The exit status is printed in hex (with or without 0x), as the unit's err line.
if not m or int(m.group(1), 16) != 0: bad.append("exit status %s" % (m.group(1) if m else "none"))
want = ["halt 1", "reset 1", "run 1", "noop 0014", "cwrap 0002", "ewrap 0001", "done 0"]
for w in want:
    if w + "\n" not in out: bad.append("no '%s'" % w)
hw = [int(x, 16) for x in re.findall(r"^hwait ([0-9a-f]{4})$", out, re.M)]
if len(hw) != 2 or min(hw) < 5: bad.append("hwait runs %s (want two, each >= 5)" % hw)
if out.count("reset 1\n") != 2: bad.append("reset lines %d (want 2)" % out.count("reset 1\n"))
# The kernel counts interrupts per vector and prints the count in hex (irq_x64.h); the timer line
# has its own vector and line, so this is the xHC's MSI alone. One per No Op completion at least
# (IMOD 0, EHB cleared at every ERDP write).
mi = re.search(r"irq: fn MSI, vector [0-9a-f]+: interrupts taken ([0-9a-f]+),", text)
taken = int(mi.group(1), 16) if mi else 0
if taken < 20: bad.append("interrupts taken %d (want >= 20)" % taken)
# Every port in XHC_PORTS (xHCI numbers) prints "port <nn><PORTSC>" with PED (bit 1) set, and no
# other port prints one.
want_ports = sorted(int(x) for x in os.environ.get("XHC_PORTS", "").split(",") if x)
got = {int(x[:2], 16): int(x[2:], 16) for x in re.findall(r"^port ([0-9a-f]{10})$", out, re.M)}
if sorted(got) != want_ports: bad.append("port lines for %s (want %s)" % (sorted(got), want_ports))
for n, v in got.items():
    if not v & 2: bad.append("port %d not enabled (PORTSC %08x)" % (n, v))
# Each enabled port got a slot (Enable Slot + Address Device): "slot <pp><ss><speed>".
slots = {int(x[:2], 16): (int(x[2:4], 16), int(x[4:], 16)) for x in re.findall(r"^slot ([0-9a-f]{6})$", out, re.M)}
if sorted(slots) != want_ports: bad.append("slot lines for %s (want %s)" % (sorted(slots), want_ports))
if len({sl for sl, _ in slots.values()}) != len(slots): bad.append("slot ids repeat: %s" % slots)
# Each device on a port of XHC_DEVS (the ports that must configure) prints "dev <pp><ss><vid><pid><class>"
# after Configure Endpoint + SET_CONFIGURATION; XHC_HUBS ports print "refhub <pp>" instead; XHC_EVALCTX
# ("port:mps") ports print "evalctx <pp><mps>" (the full-speed EP0 fix-up).
want_devs = sorted(int(x) for x in os.environ.get("XHC_DEVS", "").split(",") if x)
devs = {int(x[:2], 16): x for x in re.findall(r"^dev ([0-9a-f]{14})$", out, re.M)}
if sorted(devs) != want_devs: bad.append("dev lines for %s (want %s)" % (sorted(devs), want_devs))
want_hubs = sorted(int(x) for x in os.environ.get("XHC_HUBS", "").split(",") if x)
hubs = sorted(int(x, 16) for x in re.findall(r"^refhub ([0-9a-f]{2})$", out, re.M))
if hubs != want_hubs: bad.append("refhub lines for %s (want %s)" % (hubs, want_hubs))
want_ev = sorted(tuple(int(y) for y in x.split(":")) for x in os.environ.get("XHC_EVALCTX", "").split(",") if x)
evs = sorted((int(x[:2], 16), int(x[2:], 16)) for x in re.findall(r"^evalctx ([0-9a-f]{6})$", out, re.M))
if evs != want_ev: bad.append("evalctx lines %s (want %s)" % (evs, want_ev))
# The summary, last (before "done" or the err line): a "sum" line for each port that printed "port"
# ("ok" for XHC_DEVS, "refhub" for XHC_HUBS; slot as on its "slot" line), then "irq <n> events <n>
# evskip <n>" (irq: the xHC line's runs, at least the No Op count), then "legnone 0": QEMU's xHC has
# no USB Legacy Support capability, so the hand-off finds none (and "legnone <xECP>" comes first).
if os.environ.get("XHC_SUMMARY", "1") == "1":
    sums = {int(x[0], 16): x for x in re.findall(r"^sum ([0-9a-f]{2}) sp ([0-9a-f]) slot ([0-9a-f]{2}) ([0-9a-f]{4}):([0-9a-f]{4}) mps0 ([0-9a-f]{3}) cls ([0-9a-f]{2}) (ok|skipE0|refhub|perr [0-9a-f]{2})$", out, re.M)}
    if sorted(sums) != want_ports: bad.append("sum lines for %s (want %s)" % (sorted(sums), want_ports))
    for pn, x in sums.items():
        want_end = "refhub" if pn in want_hubs else ("ok" if pn in want_devs else None)
        if want_end and x[7] != want_end: bad.append("sum %d ends %s (want %s)" % (pn, x[7], want_end))
        if pn in slots and int(x[2], 16) != slots[pn][0]: bad.append("sum %d slot %s (slot line %d)" % (pn, x[2], slots[pn][0]))
        if x[7] == "ok" and x[3] + x[4] == "00000000": bad.append("sum %d: VID:PID 0" % pn)
    mq = re.search(r"^irq ([0-9a-f]{8}) events ([0-9a-f]{4}) evskip ([0-9a-f]{4})$", out, re.M)
    if not mq: bad.append("no irq/events/evskip line")
    elif int(mq.group(1), 16) < 20: bad.append("irq %d (want >= 20)" % int(mq.group(1), 16))
    tail = out.strip().split("\n")
    if os.environ.get("XHC_LEG", "none") == "none":
        # QEMU: no capability; the walk's line and the summary's.
        if not re.search(r"^legnone [0-9a-f]{8}$", out, re.M): bad.append("no legnone line from the walk")
        if len(tail) < 2 or tail[-2] != "legnone 0": bad.append("summary not last (want 'legnone 0' before the last line)")
    else:
        # A hand-off ran (XHC_LEG=ctl): "legctl <v>" from it and again last in the summary.
        if len(tail) < 2 or not re.match(r"^legctl [0-9a-f]{8}$", tail[-2]): bad.append("summary not last (want 'legctl' before the last line)")
# HID reports: each port of XHC_HID printed "hidgo <pp><protocol>" and XHC_HIDREPS (default 4)
# reports in order, with the bytes the inputs above give: keyboard (boot report: modifiers, 0,
# keys) 04 (a) pressed, released, 05 (b) pressed, released; mouse (buttons, X, Y) 00 0a 05, 01 00
# 00, 00 00 00, 00 fd fe.
HID_WANT = {1: [bytes([0, 0, 4, 0, 0, 0, 0, 0]), bytes(8), bytes([0, 0, 5, 0, 0, 0, 0, 0]), bytes(8)],
            2: [bytes([0, 10, 5]), bytes([1, 0, 0]), bytes([0, 0, 0]), bytes([0, 0xfd, 0xfe])]}
HID_WANT = {k: v * HID_ROUNDS for k, v in HID_WANT.items()}
nrep = int(os.environ.get("XHC_HIDREPS", "4"))
for x in filter(None, os.environ.get("XHC_HID", "").split(",")):
    pn, pro = (int(y) for y in x.split(":"))
    if "hidgo %02x%02x\n" % (pn, pro) not in out: bad.append("no 'hidgo %02x%02x'" % (pn, pro))
    # "hrep <pp><interface index><number><length>": QEMU's devices have one interface each (index 00).
    reps = re.findall(r"^hrep %02x00([0-9a-f]{2})([0-9a-f]{2})\nhdat ([0-9a-f]{8})([0-9a-f]{8})$" % pn, out, re.M)
    if [int(r[0], 16) for r in reps] != list(range(nrep)): bad.append("port %d reports %s (want %d in order)" % (pn, [r[0] for r in reps], nrep))
    for j, r in enumerate(reps):
        data = (int(r[2], 16).to_bytes(4, "little") + int(r[3], 16).to_bytes(4, "little"))[:int(r[1], 16)]
        w = HID_WANT.get(pro, [])
        if j < len(w) and data[:len(w[j])] != w[j]: bad.append("port %d report %d is %s (want %s...)" % (pn, j, data.hex(), w[j].hex()))
# Mass storage (XHC_MSC = the port of the usb-storage device; the unit built with mscOn = 1):
# "mscgo <pp>..", INQUIRY of a direct-access device with vendor "QEMU", READ CAPACITY of the image,
# then READ(10) of block 0 (one TRB) and of blocks 2-7 (two chained TRBs and Event Data), each the
# whole length with ckSum equal to the image's bytes, and "mdone <pp>".
def cksum(b):
    s1 = s2 = 0
    for i in range(0, len(b), 4):
        s1 = (s1 + int.from_bytes(b[i:i + 4], "little")) & 0xffffffff
        s2 = (s2 + s1) & 0xffffffff
    return "%08x%08x" % (s1, s2)
if os.environ.get("XHC_MSC"):
    pn = int(os.environ["XHC_MSC"])
    disk = open(os.environ["XHC_MSC_IMG"], "rb").read()
    if not re.search(r"^mscgo %02x[0-9a-f]{4}$" % pn, out, re.M): bad.append("no 'mscgo %02x'" % pn)
    mi = re.search(r"^minq ([0-9a-f]{8})$", out, re.M)
    if not mi or int(mi.group(1), 16) & 31 != 0: bad.append("minq %s (want a direct-access device)" % (mi.group(1) if mi else None))
    mv = re.search(r"^mven ([0-9a-f]{8})([0-9a-f]{8})$", out, re.M)
    ven = (int(mv.group(1), 16).to_bytes(4, "little") + int(mv.group(2), 16).to_bytes(4, "little")) if mv else b""
    if not ven.startswith(b"QEMU"): bad.append("vendor %r (want QEMU)" % ven)
    if "mcap %08x00000200\n" % (len(disk) // 512 - 1) not in out: bad.append("no 'mcap' of %d blocks of 512" % (len(disk) // 512))
    for lba, cnt in ((0, 1), (2, 6)):
        if "mrd %02x%02x%06x\n" % (lba, cnt, cnt * 512) not in out: bad.append("no 'mrd' for %d blocks at %d" % (cnt, lba))
        want = "msum " + cksum(disk[lba * 512:(lba + cnt) * 512])
        if "mrd %02x%02x%06x\n%s\n" % (lba, cnt, cnt * 512, want) not in out: bad.append("read at %d: want '%s' after its mrd line" % (lba, want))
    if "mdone %02x\n" % pn not in out: bad.append("no 'mdone %02x'" % pn)
# The large step (XHC_MSC_BIG=1; the unit built with mscBig = 1): per read, "mlend" with a 4 KiB
# aligned bus address, "mtd", then "mbig <lba><blocks><length>" with the whole length, its "msum"
# equal to the image's bytes and "mpat 00000000"; "mbdone <pp>"; and at the unit's end one lendable
# buffer, not lent, free.
if os.environ.get("XHC_MSC_BIG"):
    lends = re.findall(r"^mlend ([0-9a-f]{8})$", out, re.M)
    if len(lends) != 2 or any(int(x, 16) & 4095 for x in lends): bad.append("mlend lines %s (want 2, 4 KiB aligned)" % lends)
    if len(re.findall(r"^mtd [0-9a-f]{2}$", out.split("mbdone")[0], re.M)) != 2: bad.append("want 2 'mtd' lines before 'mbdone'")
    for lba, cnt in ((16, 128), (160, 2049)):
        want = "mbig %04x%04x%06x\nmsum %s\nmpat 00000000\n" % (lba, cnt, cnt * 512, cksum(disk[lba * 512:(lba + cnt) * 512]))
        if want not in out: bad.append("large read at %d: want %r" % (lba, want))
    if "mbdone %02x\n" % pn not in out: bad.append("no 'mbdone %02x'" % pn)
    ml = re.search(r"devmem: lendable buffers at the unit's end: (\S+), lent (\S+) \(vouched (\S+)\), handed out (\S+), free (\S+)", text)
    if not ml or [int(x, 16) for x in ml.groups()] != [1, 0, 0, 0, 1]: bad.append("lendable buffers at the end: %s (want 1, lent 0, free 1)" % (ml.groups() if ml else None))
# The FAT step (XHC_FAT_WANT = the disk's .want file from mkfat_q6.py; the unit built with fatOn = 1):
# "fpt", "ftyp" with the disk's type and cluster count; FAT12 then no file lines; else "fdir" with
# KRAKEN's clusters, per file "ffil <index><size><runs>" and its "msum", and "fdone <pp>".
if os.environ.get("XHC_FAT_WANT"):
    W = {}
    files = []
    for l in open(os.environ["XHC_FAT_WANT"]):
        f = l.split()
        if f[0] == "file": files.append((int(f[1]), f[2], int(f[3]), f[4], int(f[5])))
        else: W[f[0]] = int(f[1])
    ty = W["type"]
    if ty == 12:
        if "ftyp 0c%06x\n" % W["clusters"] not in out: bad.append("no 'ftyp 0c%06x'" % W["clusters"])
        if re.search(r"^ffil ", out, re.M): bad.append("file lines on FAT12")
    else:
        fpt = ("fpt g %08x\n" % W["P"]) if W["P"] else "fpt n 0\n"
        if fpt not in out: bad.append("no %r" % fpt)
        if "ftyp %02x%06x\n" % (ty, W["clusters"]) not in out: bad.append("no 'ftyp %02x%06x'" % (ty, W["clusters"]))
        if "fdir %02x\n" % W["dirclus"] not in out: bad.append("no 'fdir %02x'" % W["dirclus"])
        for i, name, size, msum, runs in files:
            want = "ffil %02x%06x%02x\nmsum %s\n" % (i, size, runs, msum)
            if want not in out: bad.append("file %d %s: want %r" % (i, name, want))
        if "fdone %02x\n" % pn not in out: bad.append("no 'fdone %02x'" % pn)
    # XHC_FAT_SHA (the unit built with fatSha = 1): the disk's .sha256 file from mkfat_q6.py
    # (hashlib's sha256 of each file's bytes); each file's "msum" line is followed by "fsha <index>
    # <sha256>" equal to it. XHC_FAT_NOSHA=1 (fatSha = 0): no "fsha" line at all.
    if os.environ.get("XHC_FAT_SHA"):
        for l in open(os.environ["XHC_FAT_SHA"]):
            f = l.split()
            i, name, h = int(f[1]), f[2], f[3]
            sz = [x for x in files if x[0] == i]
            want = "msum %s\nfsha %02x %s\n" % (sz[0][3] if sz else "?", i, h)
            if want not in out: bad.append("file %d %s: want %r" % (i, name, want))
        print("fsha lines: %d" % len(re.findall(r"^fsha ", out, re.M)))
    if os.environ.get("XHC_FAT_NOSHA") == "1" and re.search(r"^fsha ", out, re.M):
        bad.append("an 'fsha' line from a unit built with fatSha = 0")
    # XHC_FAT_PUB=1 (the unit built with fatOne = 1; XHC_FAT_WANT and XHC_FAT_SHA from a disk made
    # with mkfat_q6.py --unit): after file 6's (UNIT.BIN's) "msum" and "fsha 06", the copy's "fpub
    # <size, 8 hex digits>" and "fpsh 06 <sha256>", the size and hash those files give for file 6.
    if os.environ.get("XHC_FAT_PUB") == "1":
        u6 = [x for x in files if x[0] == 6]
        h6 = [l.split()[3] for l in open(os.environ.get("XHC_FAT_SHA") or os.devnull) if l.split()[:2] == ["file", "6"]]
        if len(u6) != 1 or len(h6) != 1: bad.append("XHC_FAT_PUB: no file 6 in the .want or .sha256 file")
        else:
            want = "msum %s\nfsha 06 %s\nfpub %08x\nfpsh 06 %s\n" % (u6[0][3], h6[0], u6[0][2], h6[0])
            if want not in out: bad.append("file 6 UNIT.BIN copy: want %r" % want)
        print("fpub lines: %d" % len(re.findall(r"^fpub ", out, re.M)))
# The IOMMU negatives (XHC_IOMMU = the unit's q8(); MSC=1). trro (1) and stalectl (5): the "q8tr" or
# "q8st" bus address 4 KiB aligned, after it READ(10) of block 0 again with its msum equal to the
# image's (stalectl also "mpat 00000000"), one lendable buffer at the end, not lent, not handed out,
# free, and no DMA fault. trro_un (2), evro (3) and stale (4) are negatives that must fault: at least
# one fault line ("dmar: fault: source <b:d.f> reason <r> read|write <page, hex>"), a read (2) or a
# write (3, 4), at the page of the "q8tr", "q8ev" or "q8st" line (its low 32 bits), printed as "IOMMU:
# wanted fault ..."; and no msum after that line. Their run fails
# (the unit's error and the faults), which xhc_q3_qemu.sh checks.
q8 = int(os.environ.get("XHC_IOMMU", "0") or "0")
if q8:
    tag = {1: "q8tr", 2: "q8tr", 3: "q8ev", 4: "q8st", 5: "q8st"}[q8]
    mw = re.search(r"^%s ([0-9a-f]{8})$" % tag, out, re.M)
    if not mw: bad.append("no '%s' line" % tag)
    else:
        w = int(mw.group(1), 16)
        after = out[mw.end():]
        if w & 4095: bad.append("%s %08x not 4 KiB aligned" % (tag, w))
        if q8 in (1, 5):
            disk = open(os.environ["XHC_MSC_IMG"], "rb").read()
            want = "mrd 0001000200\nmsum %s\n" % cksum(disk[0:512]) + ("mpat 00000000\n" if q8 == 5 else "")
            if want not in after: bad.append("IOMMU-negative read after '%s': want %r" % (tag, want))
            ml = re.search(r"devmem: lendable buffers at the unit's end: (\S+), lent (\S+) \(vouched (\S+)\), handed out (\S+), free (\S+)", text)
            if not ml or [int(x, 16) for x in ml.groups()] != [1, 0, 0, 0, 1]: bad.append("lendable buffers at the end: %s (want 1, lent 0, free 1)" % (ml.groups() if ml else None))
        else:
            if re.search(r"^msum ", after, re.M): bad.append("a msum after the '%s' line" % tag)
            dirw = "read" if q8 == 2 else "write"
            hits = []
            for src, rsn, d, pg in re.findall(r"dmar: fault: source (\S+) reason (\S+) (read|write) (\S+)", text):
                v = int(pg, 16)
                if d == dirw and (v & 0xffffffff) == w: hits.append("%s reason %s %s %s" % (src, rsn, d, pg))
            if hits: print("IOMMU: wanted fault: %d at %08x, first %s" % (len(hits), w, hits[0]))
            else: bad.append("IOMMU: no %s fault at %08x" % (dirw, w))
if sha_before is not None:
    try:
        p.wait(timeout=30)
    except Exception:
        pass
    sha_after = disk_sha()
    print("disk sha256 %s %s (%s)" % (sha_before, sha_after, msc_mode))
    if sha_after != sha_before: bad.append("the disk file changed (%s)" % msc_mode)
if os.environ.get("XHC_SCSI_TRACE") == "1" and not os.environ.get("XHC_TRACE"):
    allow = {int(x, 16) for x in os.environ.get("XHC_SCSI_ALLOW", "00,03,12,25,28").split(",")}
    WRITES = {0x04: "FORMAT UNIT", 0x0a: "WRITE(6)", 0x15: "MODE SELECT(6)", 0x2a: "WRITE(10)", 0x2e: "WRITE AND VERIFY(10)",
              0x35: "SYNCHRONIZE CACHE(10)", 0x3b: "WRITE BUFFER", 0x3f: "WRITE LONG(10)", 0x41: "WRITE SAME(10)",
              0x42: "UNMAP", 0x55: "MODE SELECT(10)", 0x89: "COMPARE AND WRITE", 0x8a: "WRITE(16)", 0x8e: "WRITE AND VERIFY(16)",
              0x91: "SYNCHRONIZE CACHE(16)", 0x93: "WRITE SAME(16)", 0xaa: "WRITE(12)", 0xae: "WRITE AND VERIFY(12)"}
    ev = []
    for l in open(os.path.join(d, "trace.log"), errors="replace"):
        m = re.search(r"scsi_req_parsed target \d+ lun \d+ tag \d+ command (\d+) dir (\d+)", l)
        if m: ev.append(("cmd", int(m.group(1)), int(m.group(2)))); continue
        m = re.search(r"scsi_req_build_sense target \d+ lun \d+ tag \d+ key 0x([0-9a-f]+) asc 0x([0-9a-f]+) ascq 0x([0-9a-f]+)", l)
        if m: ev.append(("sense", "%s/%s/%s" % m.groups(), 0)); continue
        if "usb_msd_reset" in l: ev.append(("reset", 0, 0))
        elif "usb_msd_maxlun" in l: ev.append(("maxlun", 0, 0))
        elif "usb_msd_data_out" in l: ev.append(("dataout", 0, 0))
    last = max([i for i, e in enumerate(ev) if e[0] == "reset"], default=-1)
    def summ(es):
        cmds = [(c, dr) for k, c, dr in es if k == "cmd"]
        return (cmds, sorted({c for c, _ in cmds}), sum(1 for _, dr in cmds if dr == 2),
                [c for k, c, _ in es if k == "sense"], sum(1 for k, _, _ in es if k == "dataout"),
                sum(1 for k, _, _ in es if k == "maxlun"))
    cmds, ops, todev, sense, dout, _ = summ(ev)
    ucmds, uops, _, usense, _, umax = summ(ev[last + 1:])
    print("scsi all %d opcodes %s todev %d dataout %d sense %s" % (len(cmds), ",".join("%02x" % c for c in ops), todev, dout,
          ",".join(sense) or "-"))
    print("scsi unit %d opcodes %s maxlun %d sense %s" % (len(ucmds), ",".join("%02x" % c for c in uops), umax, ",".join(usense) or "-"))
    w = sorted(set(ops) & set(WRITES))
    if w: bad.append("scsi trace: write-type opcode(s) %s" % ", ".join("%02xh %s" % (c, WRITES[c]) for c in w))
    if todev: bad.append("scsi trace: %d command(s) with a to-device data phase" % todev)
    if dout: bad.append("scsi trace: %d bulk OUT data packet(s)" % dout)
    if os.environ.get("XHC_SCSI_UNIT_NONE") == "1":
        if last < 0: bad.append("scsi trace: no device reset (the unit's enumeration)")
        if ucmds or umax: bad.append("scsi trace: the unit sent %d SCSI command(s), %d Get Max LUN (want none)" % (len(ucmds), umax))
    elif last < 0 or not ucmds: bad.append("scsi trace: no device reset followed by the unit's commands")
    if set(uops) - allow: bad.append("scsi trace: the unit's opcodes %s outside %s" % (sorted(set(uops) - allow), sorted(allow)))
    if umax: bad.append("scsi trace: the unit sent %d Get Max LUN" % umax)
mf = re.search(r"dmar: faults at the unit's end: (\d+)", text)
if not mf or mf.group(1) != "0": bad.append("dmar faults")
print("case cm=%s snoop=%s p2=%d p3=%d: interrupts taken %d" % (cm, snoop, p2, p3, taken))
print(out.strip().replace("\n", " | "))
for b in bad: print("FAIL:", b)
print("PASS" if not bad else "FAIL (%d)" % len(bad))
sys.exit(1 if bad else 0)
