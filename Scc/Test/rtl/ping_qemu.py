#!/usr/bin/env python3
"""ping_qemu.py: stage R-pg (rtl_pg.u) under QEMU with the rtldev model behind vfio-user-pci on
QEMU's hub, in the way the rtl_p unit is run under QEMU, plus a peer that
answers the unit's echo requests.
Usage: ping_qemu.py RTLDEV QEMU_DIR EFI_DIR(fw/) ESP_IMG SMOKE_PY WORK CASE
CASE: answer  - the peer answers the ARP request and every echo request (PASS: 8 tx ping, 8 rx pong,
                "ping: sent 0008 replies 0008", status 0)
      silent  - the peer answers the ARP request, never an echo request (PASS: 8 tx ping, 0 rx pong,
                "ping: sent 0008 replies 0000", status 0, ended by pingWait, not by the wait bound)
      nopeer  - nothing answers (PASS: 0 tx ping, "serve 00000000", "ping: sent 0000 replies 0000", status 0)
      dup     - as answer, every reply sent twice and one bad-checksum reply (PASS: replies 0008, no
                duplicate counted; "rx pong" lines may repeat for a duplicate, the count must not)
"""
import importlib.util, os, re, shutil, socket, struct, subprocess, sys, threading, time
rtldev, qdir, efi, esp, smoke_py, work, case = sys.argv[1:8]
MAC = "02:00:00:81:68:00"
PEER_MAC = bytes.fromhex("525400123456")
MY_IP, PEER_IP = bytes([10, 0, 2, 15]), bytes([10, 0, 2, 2])
spec = importlib.util.spec_from_file_location("qs", smoke_py); smoke = importlib.util.module_from_spec(spec)
sys.argv = [smoke_py]; spec.loader.exec_module(smoke)
BANNER = b"kraken efi stub: exiting boot services"
def csum16(b):
    if len(b) % 2: b += b"\0"
    s = sum(struct.unpack("!%dH" % (len(b) // 2), b))
    while s >> 16: s = (s & 0xFFFF) + (s >> 16)
    return s
def echo_reply(req, bad=False):
    """The peer's reply to the unit's echo request req (Ethernet frame)."""
    ip = bytearray(req[14:34]); icmp = bytearray(req[34:14 + int.from_bytes(req[16:18], "big")])
    ip[12:16], ip[16:20] = req[30:34], req[26:30]; ip[8] = 64; ip[10:12] = b"\0\0"
    ip[10:12] = (0xFFFF - csum16(bytes(ip))).to_bytes(2, "big")
    icmp[0] = 0; icmp[2:4] = b"\0\0"; icmp[2:4] = (0xFFFF - csum16(bytes(icmp))).to_bytes(2, "big")
    if bad: icmp[8] ^= 0x5A
    return req[6:12] + PEER_MAC + b"\x08\x00" + bytes(ip) + bytes(icmp)
def peer(path, log, stop):
    s = socket.socket(socket.AF_UNIX)
    for _ in range(600):
        if stop.is_set(): return
        try: s.connect(path); break
        except OSError: time.sleep(0.1)
    else:
        log.append("peer: no connection"); return
    s.settimeout(0.1); buf = b""; nreq = nrep = 0; bad_sent = False
    def send(g): s.sendall(len(g).to_bytes(4, "big") + g)
    while not stop.is_set():
        try: x = s.recv(65536)
        except socket.timeout: continue
        except OSError: break
        if not x: break
        buf += x
        while len(buf) >= 4 and len(buf) >= 4 + int.from_bytes(buf[:4], "big"):
            n = int.from_bytes(buf[:4], "big"); f, buf = buf[4:4 + n], buf[4 + n:]
            if case == "nopeer": continue
            if (len(f) >= 42 and f[12:14] == b"\x08\x06" and f[20:22] == b"\x00\x01"
                    and f[28:32] == MY_IP and f[38:42] == PEER_IP):
                src = f[6:12]
                send(src + PEER_MAC + b"\x08\x06" + bytes.fromhex("0001080006040002") + PEER_MAC + PEER_IP + src + MY_IP)
                log.append("peer: answered the ARP request from %s" % src.hex())
            elif (len(f) >= 42 and f[12:14] == b"\x08\x00" and f[23] == 1 and f[34] == 8 and f[30:34] == PEER_IP):
                nreq += 1
                ok = (f[0:6] == PEER_MAC and f[26:30] == MY_IP and csum16(f[14:34]) == 0xFFFF
                      and csum16(f[34:14 + int.from_bytes(f[16:18], "big")]) == 0xFFFF and f[22] == 64)
                log.append("peer: echo request id %04x seq %04x len %d %s" % (int.from_bytes(f[38:40], "big"),
                           int.from_bytes(f[40:42], "big"), len(f), "ok" if ok else "MALFORMED"))
                if case in ("answer", "dup") and ok:
                    if case == "dup" and not bad_sent:
                        send(echo_reply(f, bad=True)); bad_sent = True
                    send(echo_reply(f)); nrep += 1
                    if case == "dup": send(echo_reply(f))
    log.append("peer: %d echo request(s) seen, %d answered" % (nreq, nrep)); s.close()
d = os.path.join(work, case)
if os.path.exists(d): sys.exit("exists " + d)
os.makedirs(d)
vars_copy = os.path.join(d, "vars.fd"); shutil.copy(os.path.join(efi, "fw", "edk2-i386-vars.fd"), vars_copy)
sock, mon, serial, net, pcap, psock = (os.path.join(d, n) for n in ("s.sock", "mon.sock", "serial.txt", "net.sock", "tx.pcap", "peer.sock"))
dev = '{"driver":"vfio-user-pci","bus":"rp1","socket":{"type":"unix","path":"%s"}}' % sock
argv = (["unshare", "-rn", rtldev, "--strict", "--socket", sock, "--mac", MAC, "--net", net, "--",
         os.path.join(qdir, "qemu-system-x86_64"), "-M", "q35,memory-backend=m0", "-cpu", "max", "-smp", "4",
         "-object", "memory-backend-memfd,id=m0,size=256M,share=on",
         "-device", "intel-iommu,caching-mode=on", "-device", "VGA",
         "-drive", "if=pflash,format=raw,readonly=on,file=" + os.path.join(efi, "fw", "edk2-x86_64-code.fd"),
         "-drive", "if=pflash,format=raw,file=" + vars_copy,
         "-L", os.path.join(qdir, "fw"), "-nodefaults", "-nic", "none", "-accel", "tcg",
         "-display", "none", "-serial", "file:" + serial, "-m", "256M",
         "-no-user-config", "-monitor", "unix:%s,server,nowait" % mon,
         "-drive", "if=none,id=esp,format=raw,snapshot=on,file=" + esp, "-device", "virtio-blk-pci,drive=esp",
         "-netdev", "stream,id=rtl0,server=on,addr.type=unix,addr.path=" + net,
         "-netdev", "hubport,id=p0,hubid=0,netdev=rtl0",
         "-object", "filter-dump,id=d0,netdev=rtl0,file=" + pcap,
         "-netdev", "stream,id=peer,server=on,addr.type=unix,addr.path=" + psock,
         "-netdev", "hubport,id=p1,hubid=0,netdev=peer",
         "-device", "pcie-root-port,id=rp1,chassis=1,slot=1", "-device", dev])
log = open(os.path.join(d, "rtldev.log"), "w")
p = subprocess.Popen(argv, stdout=log, stderr=subprocess.STDOUT)
plog, stop = [], threading.Event()
pt = threading.Thread(target=peer, args=(psock, plog, stop), daemon=True); pt.start()
t0 = time.time(); WAIT = 900; tend = None
while time.time() - t0 < WAIT and p.poll() is None:
    time.sleep(1)
    if os.path.exists(serial):
        raw = open(serial, "rb").read()
        if b"scc_rt_exit_process: status" in raw or b"*** PANIC ***" in raw:
            tend = time.time() - t0; time.sleep(2); break
if p.poll() is None:
    try:
        m = socket.socket(socket.AF_UNIX); m.settimeout(5); m.connect(mon); m.sendall(b"quit\n"); m.recv(4096); m.close()
    except OSError: pass
    for _ in range(20):
        if p.poll() is not None: break
        time.sleep(0.5)
if p.poll() is None: p.kill()
st = p.wait(); stop.set(); pt.join(5); log.close()
data = open(serial, "rb").read() if os.path.exists(serial) else b""
i = data.find(BANNER); post = data[i:] if i >= 0 else b""
text, frames, errors = smoke.parse_frames(post)
out = b"".join(pl for k, pl in frames if k == "out").decode("ascii", "replace")
ends = [(k, pl) for k, pl in frames if k in smoke.TERMINAL]
ustatus = smoke.frame_value(ends[0][1]) if len(ends) == 1 and ends[0][0] == "exit" else None
open(os.path.join(d, "unit_out.txt"), "w").write(out)
txp = re.findall(r"^tx ping ([0-9a-f]{4})$", out, re.M); rxp = re.findall(r"^rx pong ([0-9a-f]{4})$", out, re.M)
summ = re.findall(r"^ping: sent ([0-9a-f]{4}) replies ([0-9a-f]{4})$", out, re.M)
want = {"answer": ("0008", "0008"), "dup": ("0008", "0008"), "silent": ("0008", "0000"), "nopeer": ("0000", "0000")}[case]
bad = []
if ustatus != 0: bad.append("exit status %r" % ustatus)
if summ != [want]: bad.append("summary %r, want %r" % (summ, [want]))
if case != "nopeer" and txp != ["%04x" % q for q in range(8)]: bad.append("tx ping %r" % txp)
if case == "nopeer" and (txp or "serve 00000000" not in out): bad.append("nopeer: pings sent or no serve end")
if case == "silent" and rxp: bad.append("rx pong in silent")
if case in ("answer", "dup") and sorted(set(rxp)) != ["%04x" % q for q in range(8)]: bad.append("rx pong %r" % rxp)
if case == "dup" and "rx skip" not in out: bad.append("dup: the bad-checksum reply was not skipped")
if case == "silent" and "serve 00000000" in out: bad.append("silent ended by the serve bound, not pingWait")
if errors: bad.append("frame errors %r" % errors[:3])
if b"*** PANIC ***" in data: bad.append("PANIC")
if st == 3: bad.append("rtldev refused an access")
print("=== rtl_pg %s (end at %s s, rtldev status %d)" % (case, None if tend is None else int(tend), st))
print("\n".join("    " + l for l in out.splitlines() if re.match(r"(ip |link|tx |rx |ping|serve|count|err|timeout)", l)))
print("  unit exit status: %r" % ustatus)
for l in plog: print("  " + l)
print("rtl_pg %s: %s" % (case, "PASS" if not bad else "FAIL (" + "; ".join(bad) + ")"))
sys.exit(0 if not bad else 1)
