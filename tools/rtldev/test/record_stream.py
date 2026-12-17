#!/usr/bin/env python3
"""Records the bytes QEMU sends on a -netdev stream socket and writes them as
test/stream_rec.h for the unit test of rtldev's framing.

    KRAKEN_QEMU_DIR=DIR tools/rtldev/test/record_stream.py [OUT.h]

QEMU runs with two stream server ports on hub 0 (the shape qemu_hub.py gives
its injection port: -netdev stream,server=on + -netdev hubport). Three
frames sent into port A, framed as the harness frames them (4-byte
big-endian length, then the frame), come out of port B as QEMU frames them
(net/stream_data.c:34-41); those bytes are recorded.
"""
import os
import socket
import subprocess
import sys
import tempfile
import time

K = os.environ.get("KRAKEN_QEMU_DIR")
if not K:
    print("usage: KRAKEN_QEMU_DIR=DIR tools/rtldev/test/record_stream.py [OUT.h]"
          " (set KRAKEN_QEMU_DIR to the directory holding qemu-system-x86_64)", file=sys.stderr)
    sys.exit(2)
OUT = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(__file__), "stream_rec.h")
tmp = tempfile.mkdtemp()
A, B = os.path.join(tmp, "a.sock"), os.path.join(tmp, "b.sock")
q = subprocess.Popen(
    [os.path.join(K, "qemu-system-x86_64"), "-L", os.path.join(K, "fw"), "-M", "q35", "-m", "64M",
     "-display", "none", "-serial", "null", "-monitor", "none",
     "-netdev", "stream,id=sa,server=on,addr.type=unix,addr.path=" + A,
     "-netdev", "hubport,id=pa,hubid=0,netdev=sa",
     "-netdev", "stream,id=sb,server=on,addr.type=unix,addr.path=" + B,
     "-netdev", "hubport,id=pb,hubid=0,netdev=sb"],
    stderr=subprocess.DEVNULL)
try:
    for _ in range(100):
        if os.path.exists(A) and os.path.exists(B):
            break
        time.sleep(0.1)
    time.sleep(0.3)
    a = socket.socket(socket.AF_UNIX)
    a.connect(A)
    b = socket.socket(socket.AF_UNIX)
    b.connect(B)
    b.settimeout(1.0)
    time.sleep(0.5)
    arp = bytes.fromhex("ffffffffffff525400123456" "0806" "0001080006040001" "525400123456"
                        "0a000001" "000000000000" "0a000002")
    big = bytes.fromhex("020000816800525400123456" "0800") + bytes((i * 7) & 255 for i in range(1500))
    mdns = bytes.fromhex("3333000000fb525400123456" "86dd") + bytes(range(76))
    for f in (arp, big, mdns):
        a.sendall(len(f).to_bytes(4, "big") + f)
    data = b""
    t = time.time()
    while time.time() - t < 3:
        try:
            x = b.recv(65536)
        except socket.timeout:
            break
        if not x:
            break
        data += x
finally:
    q.kill()
    q.wait()

frames, i = [], 0
while i + 4 <= len(data):
    n = int.from_bytes(data[i:i + 4], "big")
    frames.append((n, data[i + 4:i + 18]))
    i += 4 + n
if i != len(data) or len(frames) != 3:
    sys.exit("record_stream: got %d bytes, %d frames" % (len(data), len(frames)))
out = ["/*",
       " * Bytes QEMU 11.0.5 sent on a -netdev stream client socket (the shape the",
       " * hub harness uses: stream server + hubport on hub 0), recorded by",
       " * test/record_stream.py: three frames injected through a second stream",
       " * port of the same hub came out of this one as QEMU frames them",
       " * (net/stream_data.c:34-41). Generated; do not edit.",
       " */",
       "static const uint8_t REC[%d] = {" % len(data)]
for j in range(0, len(data), 16):
    out.append("    " + " ".join("0x%02x," % c for c in data[j:j + 16]))
out.append("};")
out.append("#define REC_FRAMES %d" % len(frames))
out.append("static const uint32_t REC_LEN[REC_FRAMES] = { %s };" % ", ".join(str(n) for n, _ in frames))
out.append("static const uint8_t REC_HEAD[REC_FRAMES][14] = {")
for n, h in frames:
    out.append("    { " + ", ".join("0x%02x" % c for c in h) + " },")
out.append("};")
open(OUT, "w").write("\n".join(out) + "\n")
print("record_stream: %d bytes, frames of %s bytes -> %s" % (len(data), [n for n, _ in frames], OUT))
