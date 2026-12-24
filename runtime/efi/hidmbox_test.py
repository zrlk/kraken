# Boots a BOARD_HID_MBOX=1 image whose unit is the xHCI test unit with live HID (hidLive > 0) on
# q35 with intel-iommu (interrupt remapping on) and one qemu-xhci at 00:14.0 (MSI only) with a
# usb-kbd (xHCI port 9) and a usb-mouse (port 10), feeds each device a script through the monitor
# after its "hidgo" line, and checks the mailbox's lines against the script.
# Usage: KRAKEN_QEMU_DIR=<dir> hidmbox_test.py RT IMAGE_DIR WORK ROW
# ROW: u1 (keys + motion + buttons), u3 (a burst of 64 moves; the sums must still be exact),
# u4 (the edge: 30 moves of +127 +127; under gfxdev the pointer must stop at the corner).
# The cursor's clamp acts on each frame's summed motion, so a host replay per report is not what
# the image computes at an edge: u1/u3 stay inside the mode (clamped 0, pointer = start + sums
# exactly), and u4 only wants the corner, some clamps, and the register equal to the pointer.
# HM_WANT_SELFTEST=PASS|FAIL|none (default none): the selftest line wanted.
# HM_NEG=sum|keys|pointer|wm: the row must FAIL on that check (a negative control's image; wm: check 8).
# Rows k1/k2 (the console window image, GB7_KEYS=1, under gfxdev): the keyboard is fed only after
# the console prints HM_KEYS_AFTER (default "gb7: typing (mailbox): start"); k1 types "Kraken 1 AB"
# and wants the console's row 2 to read '> Kraken 1 AB' with kdrop 0; k2 types 16 letters in one
# burst into an image built with HID_MBOX_KSTALL (reads only every N frames) and wants the
# console's keys + kdrop = 16, kdrop > 0, and the delivered letters in push order without repeats.
# Row w1 (the window manager image, GB7_WM_MBOX_TEST=1, under gfxdev; the unit serves the keyboard
# first and the mouse after it): once the image printed "gb7: wm live: start", the keyboard types
# "x" "y" (window 2 has the focus after the script: both dropped); on the mouse's hidgo the row reads
# the start line's pointer and two targets, moves (steps of at most 127) to window 2's target and
# wants the image's "wm live: at" line there to name window 2's client, clicks, moves to window 1's
# target (its title, the same check), presses, mouse_move 60 40 twice, releases. Before each button
# change and after it, the row waits until the image has taken the motion and the buttons (its "at"
# line), so a dropped or clamped step is a harness error, not a check failure; the mouse feed starts
# only after the image printed both keys as dropped. It wants "wm check 8
# PASS", the script's checks and probes passing, and the live end line (keys 0 typed, 2 dropped).
# HM_WANT_COALESCE=1 (an image with HID_MBOX_MSTALL > 1, under gfxdev): the cursor's handler must
# have taken fewer times than the mouse reported, so the end position shows motion surviving the
# coalescing; with HM_NEG=pointer the cursor alone must be short (the mailbox's own line is not
# looked at for the verdict's attribution).
# HM_GFXDEV=<gfxdev binary> (the combined image, BOARD_GFX_CURSOR_SRC=1): the machine runs under
# gfxdev with the display function at 00:02.0 (vfio-user, --handoff board2 --vblank-hz 60, plus
# HM_GFXDEV_ARGS), firmware from HM_FW; the row also wants no DMA remapping fault, the unit's
# "usb: done 0" (00:14.0 handed out beside the display), and the cursor's end line "gb3: C1p end
# pointer ..." with no clamp, the pointer at the mode's centre (1920x1080: 3a0, 1fc) plus the
# mailbox's sums, and the position register (y << 16 | x) equal to it.
import os, re, shutil, signal, socket, subprocess, sys, time
rt, img, d, row = sys.argv[1:5]
GFX = os.environ.get("HM_GFXDEV")
sys.path.insert(0, os.path.join(rt, "runtime/efi"))
import importlib.util
spec = importlib.util.spec_from_file_location("kt", os.path.join(rt, "runtime/efi/kmsi_test.py"))
kt = importlib.util.module_from_spec(spec); spec.loader.exec_module(kt)
qdir = os.environ["KRAKEN_QEMU_DIR"]; fw = os.environ.get("HM_FW") or os.path.join(qdir, "fw")
shutil.rmtree(d, ignore_errors=True); os.makedirs(d)
vars_copy = os.path.join(d, "vars.fd"); shutil.copy(os.path.join(fw, "edk2-i386-vars.fd"), vars_copy)
mon, serial = os.path.join(d, "mon.sock"), os.path.join(d, "serial.txt")
argv = [os.path.join(qdir, "qemu-system-x86_64"), "-L", os.path.join(qdir, "fw"), "-M", "q35", "-cpu", "max", "-smp", "4",
        "-device", "intel-iommu,caching-mode=on,intremap=on,eim=off,snoop-control=on", "-device", "VGA",
        "-drive", "if=pflash,format=raw,readonly=on,file=" + os.path.join(fw, "edk2-x86_64-code.fd"),
        "-drive", "if=pflash,format=raw,file=" + vars_copy,
        "-nodefaults", "-nic", "none", "-accel", "tcg", "-display", "none",
        "-serial", "file:" + serial, "-m", "256M", "-no-user-config",
        "-monitor", "unix:%s,server,nowait" % mon,
        "-drive", "if=none,id=esp,format=raw,snapshot=on,file=" + os.path.join(img, "esp.img"),
        "-device", "virtio-blk-pci,drive=esp",
        "-device", "qemu-xhci,id=xa,msi=on,msix=off,p2=12,p3=4,addr=14.0",
        "-device", "usb-kbd,usb_version=1,bus=xa.0,port=5", "-device", "usb-mouse,bus=xa.0,port=6"]
if GFX:
    gsock = os.path.join(d, "g.sock")
    argv[argv.index("256M")] = "2052M"
    mt = os.environ.get("HM_MSG_TIMEOUT_MS")  # GuC images: gfxdev's synchronous blits outlast QEMU's 5 s reply wait
    argv += ["-object", "memory-backend-memfd,id=m0,size=2052M,share=on", "-machine", "memory-backend=m0",
             "-machine", "kernel-irqchip=split",
             "-device", '{"driver":"vfio-user-pci",%s"addr":"02.0","socket":{"type":"unix","path":"%s"}}' % ('"x-msg-timeout":%d,' % int(mt) if mt else "", gsock)]
    # Fixed slots: the display function is 00:02.0, so nothing else may take it.
    argv[argv.index("VGA")] = "VGA,bus=pcie.0,addr=03.0"
    argv[argv.index("virtio-blk-pci,drive=esp")] = "virtio-blk-pci,drive=esp,addr=06.0"
    i = argv.index("intel-iommu,caching-mode=on,intremap=on,eim=off,snoop-control=on")
    argv[i] = "intel-iommu,caching-mode=on,intremap=on,eim=off,aw-bits=39"
    argv = [GFX, "--socket", gsock, "--handoff", "board2", "--vblank-hz", "60"] + \
        os.environ.get("HM_GFXDEV_ARGS", "").split() + ["--"] + argv
open(os.path.join(d, "argv.txt"), "w").write(" ".join(argv) + "\n")
log = open(os.path.join(d, "qemu.log"), "w")
p = subprocess.Popen(argv, stdout=log, stderr=subprocess.STDOUT)
t0 = time.time()
# The scripts: a keyboard (protocol 1) types "kraken !" (usages 0e 15 04 0e 08 11 2c, then 1e with
# left shift, 02); a mouse (protocol 2) moves and clicks.
KEYS = ["k", "r", "a", "k", "e", "n", "spc", "shift-1"]
WANT_KEYS = ["000e", "0015", "0004", "000e", "0008", "0011", "002c", "021e"]
BURST = list("abcdefghijklmnop")
CONSOLE = row in ("k1", "k2")
WM = row == "w1"
if row == "k1":
    KEYS = ["shift-k", "r", "a", "k", "e", "n", "spc", "1", "spc", "shift-a", "shift-b"]
    MOUSE = ["mouse_move 1 1"]
elif row == "k2":
    KEYS = BURST
    MOUSE = ["mouse_move 1 1"]
elif row == "w1":
    KEYS = ["x", "y"]
    MOUSE = []  # from the image's start line, as fed (w1_mouse)
elif row == "u1":
    MOUSE = ["mouse_move 5 3"] * 40 + ["mouse_move -100 -60", "mouse_button 1", "mouse_button 0"]
elif row == "u3":
    MOUSE = ["mouse_move 7 -4"] * 64
elif row == "u4":
    MOUSE = ["mouse_move 127 127"] * 30
else:
    sys.exit("row: u1, u3, u4, k1, k2 or w1")
def sums(cmds):
    x = y = 0
    for c in cmds:
        m = re.match(r"mouse_move (-?\d+) (-?\d+)$", c)
        if m: x += int(m.group(1)); y += int(m.group(2))
    return x & 0xFFFFFF, y & 0xFFFFFF
WX, WY = sums(MOUSE)
def hmp(cmds):
    s = socket.socket(socket.AF_UNIX); s.settimeout(5)
    try:
        s.connect(mon); s.recv(4096)
        for c in cmds:
            s.sendall(c.encode() + b"\n"); time.sleep(0.05 if row in ("u3", "k2") else 0.3)
            try: s.recv(65536)
            except OSError: pass
    except OSError as e:
        open(os.path.join(d, "hmp.txt"), "a").write("monitor error %r\n" % (e,))
    finally:
        s.close()
    open(os.path.join(d, "hmp.txt"), "a").write("%.1f %d commands, first %s\n" % (time.time() - t0, len(cmds), cmds[0]))
def outlines():
    if not os.path.exists(serial): return ""
    _, fr, _ = kt.SMOKE.parse_frames(open(serial, "rb").read())
    return b"".join(x for k, x in fr if k == "out").decode("ascii", "replace")
werr = []  # w1: the harness's own errors (the image never took a step)
def textnow():
    if not os.path.exists(serial): return ""
    t, _, _ = kt.SMOKE.parse_frames(open(serial, "rb").read())
    return t
def w1_mouse():
    st = re.findall(r"gb7: wm live: start, pointer ([0-9a-f]+),([0-9a-f]+), targets 2 at ([0-9a-f]+),([0-9a-f]+) "
                    r"1 at ([0-9a-f]+),([0-9a-f]+)", textnow())
    if len(st) != 1:
        werr.append("w1: start lines with targets %r (want one)" % (st,)); return
    px, py, x2, y2, x1, y1 = (int(v, 16) for v in st[0])
    # Both keys first (typed in the keyboard's live time, before the mouse's): a key taken late would
    # otherwise show up as check 8's failure, not as the harness's.
    t1 = time.time()
    while len(re.findall(r"gb7: wm live: key [0-9a-f]+ dropped", textnow())) < len(KEYS) and time.time() - t1 < 600 and p.poll() is None:
        time.sleep(1)
    kl = re.findall(r"gb7: wm live: key ([0-9a-f]+) (dropped|typed)", textnow())
    if kl != [("1b", "dropped"), ("1c", "dropped")]:
        werr.append("w1: key lines %r before the mouse feed, want 1b and 1c dropped" % (kl,)); return
    s = socket.socket(socket.AF_UNIX); s.settimeout(5)
    sent_cmds = []
    def cmd(c):
        s.sendall(c.encode() + b"\n"); sent_cmds.append(c); time.sleep(0.3)
        if c.startswith("mouse_move "): MOUSE.append(c)
        try: s.recv(65536)
        except OSError: pass
    def at(x, y, b, what, win=None, part=None):
        # The image's last "at" line must come to (x, y) with buttons b (and name win and part there).
        t1, a = time.time(), []
        while time.time() - t1 < 600 and p.poll() is None:
            a = re.findall(r"gb7: wm live: at ([0-9a-f]+),([0-9a-f]+) buttons ([0-9a-f]+) win ([0-9a-f]+) part ([0-9a-f]+)", textnow())
            v = tuple(int(q, 16) for q in a[-1]) if a else ()
            if v[:3] == (x, y, b):
                if win is not None and v[3:] != (win, part):
                    werr.append("w1: %s: at %x,%x the image hit win %x part %x, want %x %x" % (what, x, y, v[3], v[4], win, part))
                    return False
                return True
            time.sleep(1)
        werr.append("w1: %s: the image never took %x,%x buttons %x (last %r)" % (what, x, y, b, a[-1] if a else None))
        return False
    def move(tx, ty, what, win, part):
        dx, dy = tx - px, ty - py
        while dx or dy:
            sx, sy = max(-127, min(127, dx)), max(-127, min(127, dy))
            cmd("mouse_move %d %d" % (sx, sy)); dx -= sx; dy -= sy
        return at(tx, ty, 0, what, win, part)
    try:
        s.connect(mon); s.recv(4096)
        ok = move(x2, y2, "to window 2's client", 2, 2)
        px, py = x2, y2
        if ok: cmd("mouse_button 1"); ok = at(px, py, 1, "press on window 2")
        if ok: cmd("mouse_button 0"); ok = at(px, py, 0, "release on window 2")
        if ok: ok = move(x1, y1, "to window 1's title", 1, 1); px, py = x1, y1
        if ok: cmd("mouse_button 1"); ok = at(px, py, 1, "press on window 1's title")
        if ok:
            cmd("mouse_move 60 40"); cmd("mouse_move 60 40"); px, py = x1 + 120, y1 + 80
            ok = at(px, py, 1, "the drag")
        if ok: cmd("mouse_button 0"); ok = at(px, py, 0, "release after the drag")
    except OSError as e:
        werr.append("w1: monitor error %r" % (e,))
    finally:
        s.close()
    open(os.path.join(d, "hmp.txt"), "a").write("%.1f w1 %d commands: %s\n" % (time.time() - t0, len(sent_cmds), "; ".join(sent_cmds)))
sent = set()
wait = int(os.environ.get("HM_WAIT", "300"))
while time.time() - t0 < wait and p.poll() is None:
    time.sleep(1)
    o = outlines()
    for g in re.findall(r"^usb: hidgo ([0-9a-f]{4})$", o, re.M):
        pn, pro = int(g[:2], 16), int(g[2:], 16)
        if pn in sent: continue
        if (CONSOLE and pro == 1 or WM) and not re.search(re.escape(os.environ.get("HM_KEYS_AFTER", "gb7: wm live: start" if WM else "gb7: typing (mailbox): start")), outlines() + (open(serial, "rb").read().decode("latin1") if os.path.exists(serial) else "")):
            continue
        sent.add(pn)
        time.sleep(1)
        if WM and pro == 2: w1_mouse()
        else: hmp(["sendkey " + k for k in KEYS] if pro == 1 else MOUSE)
    if os.path.exists(serial) and any(s in open(serial, "rb").read() for s in kt.STOPS):
        time.sleep(3); break
if p.poll() is None:
    kt.quit_qemu(mon)
    for _ in range(20):
        if p.poll() is not None: break
        time.sleep(0.5)
def kids(pid):
    out = []
    for e in os.listdir("/proc"):
        if e.isdigit():
            try:
                st = open("/proc/%s/stat" % e).read()
                if int(st[st.rindex(")") + 2:].split()[1]) == pid: out.append(int(e))
            except (OSError, ValueError):
                pass
    return out
if p.poll() is None:
    for k in kids(p.pid):
        try: os.kill(k, signal.SIGTERM)
        except OSError: pass
    time.sleep(1)
if p.poll() is None: p.kill()
p.wait(); log.close()
data = open(serial, "rb").read() if os.path.exists(serial) else b""
text, frames, _ = kt.SMOKE.parse_frames(data)
text = text.replace("\r\n", "\n")
raw = b"".join(x for k, x in frames if k == "out").decode("ascii", "replace")
open(os.path.join(d, "text.txt"), "w").write(text)
open(os.path.join(d, "out.txt"), "w").write(raw)
allt = text + "\n" + raw
bad, negbad = [], []
def need(ok, msg, neg=()):
    # neg: the negative controls (HM_NEG) under which this check is wanted to fail.
    if not ok: (negbad if os.environ.get("HM_NEG") in ((neg,) if isinstance(neg, str) else neg) else bad).append(msg)
ws = os.environ.get("HM_WANT_SELFTEST", "none")
st = re.findall(r"hidmbox: selftest cases ([0-9a-f]+) fail ([0-9a-f]+) (PASS|FAIL)", allt)
if ws == "none": need(not st, "a selftest line in an image without HID_MBOX_SELFTEST")
else: need(len(st) == 1 and st[0][2] == ws, "selftest %r, want %s" % (st, ws))
need(re.search(r"^KRAKEN USB SUMMARY: hid 01 storage 000 unit ok$", raw, re.M), "no 'KRAKEN USB SUMMARY ... unit ok'")
he = re.findall(r"^usb: hidend ([0-9a-f]{2})([0-9a-f]{2})([0-9a-f]{2})$", raw, re.M)
need(sorted(int(x[0], 16) for x in he) == [9, 10], "hidend lines %r (want ports 09 and 0a)" % (he,))
need(not re.search(r"^usb: err ", raw, re.M), "an err line")
if CONSOLE:
    ty = re.findall(r"gb7: typing \(mailbox\): keys ([0-9a-f]+), kdrop ([0-9a-f]+), ended (idle|bound)", allt)
    need(len(ty) == 1, "typing end lines %r (want one)" % (ty,), "keys")
    rows = re.findall(r"gb7: console row (\d+) '([^']*)'", allt)
    if row == "k1":
        need(("2", "> Kraken 1 AB") in rows, "console rows %r, want row 2 '> Kraken 1 AB'" % (rows,), "keys")
        need(len(ty) == 1 and ty[0][1] == "0" and int(ty[0][0], 16) == len(KEYS), "typing %r, want keys %x kdrop 0" % (ty, len(KEYS)), "keys")
    else:
        # The console prints its rows at the start ('> ') and again after the typing; the typed
        # text is the last row 2 after its '> ' prompt.
        r2 = [t for n, t in rows if n == "2"]
        need(len(r2) >= 1 and r2[-1].startswith("> "), "console rows %r, want a last row 2 starting '> '" % (rows,), "keys")
        typed = r2[-1][2:] if r2 else ""
        need(len(ty) == 1 and int(ty[0][0], 16) + int(ty[0][1], 16) == len(BURST) and int(ty[0][1], 16) > 0,
             "typing %r, want keys + kdrop = %x with kdrop > 0" % (ty, len(BURST)), "keys")
        it = iter(BURST)
        need(typed != "" and all(ch in it for ch in typed) and len(set(typed)) == len(typed),
             "console text %r not an in-order, repeat-free subsequence of the burst" % typed, "keys")
elif WM:
    for e in werr: need(False, e)
    lv = re.findall(r"gb7: wm live: reports ([0-9a-f]+), presses ([0-9a-f]+), move captures ([0-9a-f]+), drag captures ([0-9a-f]+), "
                    r"keys typed ([0-9a-f]+), keys dropped ([0-9a-f]+), kdrop ([0-9a-f]+), frames ([0-9a-f]+), polls ([0-9a-f]+), "
                    r"ended (idle|bound|error|no target)", allt)
    need(len(lv) == 1, "wm live end lines %r (want one)" % (lv,))
    need(len(lv) == 1 and lv[0][4] == "0" and lv[0][5] == "2" and lv[0][6] == "0", "wm live %r, want keys typed 0, dropped 2, kdrop 0" % (lv,))
    c8 = re.findall(r"gb7: wm check 8 (PASS|FAIL)", allt)
    need(c8 == ["PASS"], "wm check 8 %r (want one PASS)" % (c8,), "wm")
    sc = re.findall(r"gb7: wm check ([0-9a-f]+) (PASS|FAIL)", allt)
    need(len([c for c in sc if c[0] != "8"]) >= 6 and all(c[1] == "PASS" for c in sc if c[0] != "8"), "the script's checks %r (want 6 or more, all PASS)" % (sc,))
    need(re.search(r" probes PASS", allt) and not re.search(r" probes FAIL", allt), "the script's probes (want all PASS)")
else:
    ring = re.findall(r"hidmbox: ring((?: [0-9a-f]{4})*)", allt)
    need(len(ring) == 1 and ring[0].split() == WANT_KEYS, "ring %r, want %s" % (ring, " ".join(WANT_KEYS)), "keys")
# The stub prints its numbers in hex (DisplayUint64).
X = r"([0-9a-f]+)"
if WM: WX, WY = sums(MOUSE)  # as fed
m = re.findall(r"hidmbox: mouse %s sum ([0-9a-f]{6}) ([0-9a-f]{6}) kbd %s keys %s delivered %s kdrop %s "
               r"rollover %s rej %s unknown %s writer2 %s" % ((X,) * 9), allt)
need(len(m) == 1, "hidmbox end line %r" % (m,))
if len(m) == 1:
    f = m[0]
    need((int(f[1], 16), int(f[2], 16)) == (WX, WY), "sums %s %s, want %06x %06x" % (f[1], f[2], WX, WY), ("sum", "keys", "pointer"))
    need(int(f[4], 16) == len(KEYS if CONSOLE or WM else WANT_KEYS), "keys %s, want %d" % (f[4], len(KEYS if CONSOLE or WM else WANT_KEYS)), "keys")
    if WM: need(int(f[5], 16) == len(KEYS), "delivered %s, want %d (the window manager read both keys)" % (f[5], len(KEYS)))
    need((row == "k2" or f[6] == "0") and f[8] == "0" and f[9] == "0" and f[10] == "0", "kdrop/rej/unknown/writer2 not 0: %r" % (f,))
    need(int(f[0], 16) >= 1, "no mouse report", "keys")
hrm = len(re.findall(r"^usb: hrep 0a", raw, re.M))
if GFX:
    fl = re.findall(r"^dmar: faults [^:\n]*: (\d+)$", allt, re.M)
    need(len(fl) >= 3 and all(v == "0" for v in fl), "DMA remapping fault counts %r (want all 0)" % (fl,))
    need(not re.search(r"^dmar: fault in |DMA remapping fault", allt, re.M), "a DMA remapping fault line")
    need(re.search(r"^usb: done 0$", raw, re.M), "no 'usb: done 0' (the 00:14.0 handout beside the display)")
    if WM:
        need(re.search(r"^gb7: wm live: start", allt, re.M), "the window manager did not run beside the unit")
    elif CONSOLE:
        need(re.search(r"^gb7: console row ", allt, re.M), "the console window did not run beside the unit")
    else:
        need(re.search(r"^gb3: ", allt, re.M) and re.search(r"cursor follows the pointer mailbox", allt), "the cursor image did not run beside the unit")
        need(not re.search(r"gb3: the display was not set up", allt), "gb3: the display was not set up")
        c = re.findall(r"gb3: C1p end pointer x ([0-9a-f]+) y ([0-9a-f]+) buttons ([0-9a-f]+) reports ([0-9a-f]+) "
                       r"clamped ([0-9a-f]+), position register ([0-9a-f]+)", allt)
        need(len(c) == 1, "cursor end lines %r (want one)" % (c,))
        if len(c) == 1 and len(m) == 1:
            def s24(v): return v - (1 << 24) if v & (1 << 23) else v
            # The target comes from the script, not from the mailbox's line, so that a cursor-side
            # failure is attributed to the cursor.
            wx, wy = 0x3a0 + s24(WX), 0x1fc + s24(WY)
            cx, cy, cl, pr = int(c[0][0], 16), int(c[0][1], 16), int(c[0][4], 16), int(c[0][5], 16)
            if row == "u4":
                wx, wy = 0x740, 0x3f8  # 1920x1080 less the 64x64 cursor
                need(cl != 0, "clamped 0 at the edge")
            else:
                need(cl == 0, "clamped %x (the scripts stay inside the mode)" % cl)
            need((cx, cy) == (wx, wy), "pointer %x %x, want %x %x" % (cx, cy, wx, wy), ("keys", "pointer"))
            if os.environ.get("HM_WANT_COALESCE") == "1":
                takes = int(c[0][3], 16)
                need(takes < hrm, "handler takes %x not fewer than mouse reports %x (no coalescing shown)" % (takes, hrm))
            need(pr == (cy << 16 | cx), "position register %x, pointer %x %x" % (pr, cx, cy))
            need(int(c[0][3], 16) >= 1, "no pointer report reached the handler")
hreps = len(re.findall(r"^usb: hrep 0a", raw, re.M))
ce = re.findall(r"gb3: C1p end pointer x \S+ y \S+ buttons \S+ reports ([0-9a-f]+) clamped ([0-9a-f]+)", allt)
print("row %s: selftest %s, mouse reports %d (inputs %d), handler takes %s, hmp %s" % (row, " ".join(st[0]) if st else "-", hreps, len(MOUSE), ce[0][0] if ce else "-", open(os.path.join(d, "hmp.txt")).read().strip().replace("\n", "; ") if os.path.exists(os.path.join(d, "hmp.txt")) else "-"))
for b in bad: print("FAIL: " + b)
for b in negbad: print("NEG-FAIL (wanted): " + b)
neg = os.environ.get("HM_NEG")
if neg:
    # The check the control is named for must be among the failures: "pointer" needs the cursor's
    # own end position to be wrong, not only the mailbox's line. "keys" on a console row (k1, k2)
    # names the console's typing line, since those rows read no ring line.
    key = {"sum": "sums ", "keys": "typing " if CONSOLE else "ring ", "pointer": "pointer ", "wm": "wm check 8 "}[neg]
    named = any(b.startswith(key) for b in negbad)
    ok = not bad and named
    print("PASS (negative control failed as wanted, on '%s')" % key.strip() if ok else "UNEXPECTED: negative control %s" % (
        "did not fail" if not negbad else "failed elsewhere" if bad else "did not fail on '%s'" % key.strip()))
else:
    ok = not bad
    print("PASS" if ok else "UNEXPECTED")
sys.exit(0 if ok else 1)
