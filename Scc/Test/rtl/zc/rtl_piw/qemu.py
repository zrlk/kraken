#!/usr/bin/env python3
"""rtl_piw (rtl_pi on the window start) under QEMU: the image built with the unit as
RAW_UNIT, RAW_UNIT_START=fnpkg and RAW_UNIT_LINES=1, tools/rtldev as the NIC behind
vfio-user-pci on QEMU's hub, and the peer of Scc/Test/rtl/run_qemu.py's replying units
(decoy, ARP reply, an ARP request for 10.0.2.15, an echo request to another address and PINGS
echo requests to 10.0.2.15).

Usage: qemu.py RUN_QEMU_PY RTLDEV QDIR EFI_DIR WORK SMOKE_PY WAIT CASE...
RUN_QEMU_PY is Scc/Test/rtl/run_qemu.py (its peer, capture check and frame reader are used).
The unit is compiled with maxReplies() = 1 + PINGS, so it ends with "tx done" once the ARP reply
and the echo replies are sent and every TX descriptor is back.

Cases: msi (rtldev --strict --verbose), edge (as msi with --irq-unmask-edge on); the image's
interrupt kind (MSI or MSI-X) is the build's (RTL_IRQ).

A case passes when: the stub printed the version 5 start block with 0x3c words (57 + 1 + 2: one
line); the unit exited with status 0 after "tx done"; the capture holds exactly the ARP request,
the ARP reply and PINGS echo replies (run_qemu.py's capture_check for rtl_echo2); rtldev sent at
least one interrupt and refused nothing; and the stub's count of interrupts taken on the line is
rtldev's sent, allowing one pending or held at the unit's end (the count line counts the
device's messages; rebind's self-IPI on the line is not in it: the fixed-start rtl_pi gives the same
counts, qemu.sh CONTROL=1).  Exit status 0 when every case passes.
"""
import importlib.util, os, re, shutil, subprocess, sys, threading, time

rq_path, rtldev, qdir, efi, work, smoke_py, wait = sys.argv[1:8]
cases = sys.argv[8:] or ["msi", "edge"]
spec = importlib.util.spec_from_file_location("run_qemu", rq_path)
RQ = importlib.util.module_from_spec(spec)
sys.argv = [rq_path]
spec.loader.exec_module(RQ)
OPTS = {"msi": [], "edge": ["--irq-unmask-edge", "on"]}
# The start block the stub must print: version 5 with 0x3c words (57 + 1 + 2), or, for the control
# run of the fixed-start rtl_pi (START_BLOCK="4 15"), version 4 with 0x15 words.
SV, SW = os.environ.get("START_BLOCK", "5 3c").split()
START5 = re.compile(r"^start block at [0-9a-f]+: version %s, %s words$" % (SV, SW), re.M)
COUNT = re.compile(r"^irq: rtl8168 (MSI-X|MSI)[^\n]*: interrupts taken ([0-9a-f]+), pending at exit ([01])$", re.M)
HELD = re.compile(r"^quiesce: messages held for [^:]+:[^:]+: ([0-9a-f]+) of [0-9a-f]+ pending", re.M)


def boot(case):
    """Runs one case as run_qemu.py's run() does (hub, peer, monitor); returns its directory."""
    d = os.path.join(work, case)
    shutil.rmtree(d, ignore_errors=True)
    os.makedirs(d)
    vars_copy = os.path.join(d, "vars.fd")
    shutil.copy(os.path.join(efi, "fw", "edk2-i386-vars.fd"), vars_copy)
    sock, mon, serial = (os.path.join(d, n) for n in ("s.sock", "mon.sock", "serial.txt"))
    net, pcap, psock = (os.path.join(d, n) for n in ("net.sock", "tx.pcap", "peer.sock"))
    dev = '{"driver":"vfio-user-pci","bus":"rp1","socket":{"type":"unix","path":"%s"}}' % sock
    opts = ["--mac", RQ.MAC, "--verbose"] + OPTS[case] + ["--net", net]
    qnet = ["-netdev", "stream,id=rtl0,server=on,addr.type=unix,addr.path=" + net,
            "-netdev", "hubport,id=p0,hubid=0,netdev=rtl0",
            "-object", "filter-dump,id=d0,netdev=rtl0,file=" + pcap,
            "-netdev", "stream,id=peer,server=on,addr.type=unix,addr.path=" + psock,
            "-netdev", "hubport,id=p1,hubid=0,netdev=peer"]
    argv = (["unshare", "-rn", rtldev, "--strict", "--socket", sock] + opts + ["--",
            os.path.join(qdir, "qemu-system-x86_64"), "-M", "q35,memory-backend=m0",
            "-cpu", "max", "-smp", "4",
            "-object", "memory-backend-memfd,id=m0,size=256M,share=on",
            "-device", "intel-iommu,intremap=on,caching-mode=on", "-device", "VGA",
            "-drive", "if=pflash,format=raw,readonly=on,file=" + os.path.join(efi, "fw", "edk2-x86_64-code.fd"),
            "-drive", "if=pflash,format=raw,file=" + vars_copy,
            "-L", os.path.join(qdir, "fw"), "-nodefaults", "-nic", "none", "-accel", "tcg",
            "-display", "none", "-serial", "file:" + serial, "-m", "256M",
            "-no-user-config", "-monitor", "unix:%s,server,nowait" % mon,
            "-drive", "if=none,id=esp,format=raw,snapshot=on,file=" + os.path.join(efi, "x64", "esp.img"),
            "-device", "virtio-blk-pci,drive=esp"] + qnet +
            ["-device", "pcie-root-port,id=rp1,chassis=1,slot=1", "-device", dev])
    with open(os.path.join(d, "rtldev.log"), "w") as log:
        p = subprocess.Popen(argv, stdout=log, stderr=subprocess.STDOUT)
        plog, stop = [], threading.Event()
        pt = threading.Thread(target=RQ.peer, args=(psock, plog, stop, "rtl_echo2"), daemon=True)
        pt.start()
        t0 = time.time()
        while time.time() - t0 < float(wait) and p.poll() is None:
            time.sleep(1)
            raw = open(serial, "rb").read() if os.path.exists(serial) else b""
            if b"scc_rt_exit_process: status" in raw or RQ.PANIC.encode() in raw:
                time.sleep(2)
                break
        timed_out = time.time() - t0 >= float(wait)
        if p.poll() is None:
            quit_qemu_and_wait(mon, p)
        status = p.wait()
        stop.set()
        pt.join(5)
    open(os.path.join(d, "status"), "w").write("%d\n" % status)
    return d, status, plog, timed_out


def quit_qemu_and_wait(mon, p):
    """Asks QEMU's monitor to quit, then kills the process if it is still running after 10 s."""
    RQ.quit_qemu(mon)
    for _ in range(20):
        if p.poll() is not None:
            return
        time.sleep(0.5)
    p.kill()


def check(case):
    """Boots one case and prints its evidence; True when it passes."""
    d, status, plog, timed_out = boot(case)
    data = open(os.path.join(d, "serial.txt"), "rb").read() if os.path.exists(os.path.join(d, "serial.txt")) else b""
    rlog = open(os.path.join(d, "rtldev.log"), errors="replace").read()
    smoke = RQ.load_smoke(smoke_py)
    framed, text, out, ustatus, ferr = RQ.unit_output(data, smoke)
    ktext = data.decode("latin-1").replace("\r", "")   # the kernel's lines, outside the unit's frames
    bad = []
    if START5.search(ktext) is None:
        bad.append("no version %s start block with 0x%s words" % (SV, SW))
    if ustatus != 0 or not re.search(r"^tx done\b", out, re.M):
        bad.append("the unit did not end with tx done and status 0 (status %s)" % ustatus)
    if timed_out:
        bad.append("ended by the wait bound")
    if ferr:
        bad.append("frame errors: " + "; ".join(ferr))
    cok, cap = RQ.capture_check(os.path.join(d, "tx.pcap"), RQ.MAC, "rtl_echo2")
    if not cok:
        bad.append("capture")
    sent = len(re.findall(r"^rtldev\[[0-9.]+\]: interrupt$", rlog, re.M))
    lost = len(re.findall(r"interrupt not sent", rlog))
    c, h = COUNT.search(ktext), HELD.search(ktext)
    taken = int(c.group(2), 16) if c else None
    slack = (int(c.group(3)) if c else 0) + (int(h.group(1), 16) if h else 0)
    if sent == 0 or lost:
        bad.append("rtldev sent no interrupt, or could not send one (sent %d, not sent %d)" % (sent, lost))
    if taken is None or not taken <= sent <= taken + slack:
        bad.append("interrupts taken %s, expected rtldev's sent %d (pending/held %d)" % (taken, sent, slack))
    if status == 3 or "REFUSED" in rlog or "strict violation" in rlog:
        bad.append("rtldev refused an access (exit status %d)" % status)
    print("=== rtl_piw %s" % case)
    for l in ktext.splitlines():
        if l.startswith(("start block", "line:", "irq:", "quiesce:", "rtl8168:", "fnpkg", "pci: bus mastering")):
            print("  kernel: " + l.strip())
    print("  unit output (%s):" % ("frames" if framed else "text"))
    print("\n".join("    " + l for l in out.splitlines()))
    print("  unit exit status: %s; rtldev interrupts sent %d; rtldev exit %d" % (ustatus, sent, status))
    for l in cap + plog:
        print("  " + l)
    if os.environ.get("EXPECT", "pass") == "stall":
        # The negative control: the handler wakes nobody, so the driver's first park after the
        # bind (the link wait) is never woken: no "tx done", no exit, ended by the wait bound,
        # and no echo reply in the capture.  It passes when it stalls, and only then.
        stalled = (timed_out and ustatus is None and not re.search(r"^tx done\b", out, re.M)
                   and not any(l.startswith("capture: 98 bytes") for l in cap))
        print("rtl_piw %s (no wake, expected to stall): %s" % (case, "PASS (stalled)" if stalled else
                                                                "FAIL (did not stall: " + "; ".join(bad or ["finished"]) + ")"))
        return stalled
    if os.environ.get("EXPECT", "pass") == "fail":
        # The carve negative: the run depends on the carved offsets, so with two registers swapped
        # it must not pass; the reasons are printed (rtldev's refusal, the unit's error status).
        print("rtl_piw %s (negative %s, expected to fail): %s" % (case, os.environ.get("NEG", "?"), "PASS (failed: " + "; ".join(bad) + ")"
                                                                 if bad else "FAIL (the run passed)"))
        return bool(bad)
    print("rtl_piw %s: %s" % (case, "PASS" if not bad else "FAIL (" + "; ".join(bad) + ")"))
    return not bad


sys.exit(0 if all([check(c) for c in cases]) else 1)
