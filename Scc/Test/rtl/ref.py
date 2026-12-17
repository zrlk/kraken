#!/usr/bin/env python3
"""Independent reference for t_dec.u: writes the expected output (t_dec.out).

Usage: ref.py > t_dec.out
"""


def xid(v):
    return (v >> 20) & 0xFCF


def mac(w0, w4):
    b = w0.to_bytes(4, "little") + (w4 & 0xFFFF).to_bytes(2, "little")
    return int.from_bytes(b, "big")


def mac_ok(m):
    return int(m not in (0, (1 << 48) - 1) and not (m >> 40) & 1)


def phy_ok(i1, i2):
    return int(i1 == 0x001C and (i2 & 0xFFF0) == 0xC800)


def speed(s):
    return {0: 10, 1: 100, 2: 1000, 3: 0}[(s >> 4) & 3]


def text(s):
    return int.from_bytes(s.encode(), "little")


def line(v, n):
    print("%0*x" % (2 * n, v & ((1 << (8 * n)) - 1)))


line(xid(0x54100800), 2)
line(xid(0x57100800), 2)
line(xid(0xFFFFFFFF), 2)
line(xid(0x50000000), 2)
line(mac(0x81000002, 0x68), 6)
line(mac(0x81000002, 0xABCD0068), 6)
line(mac(1732584193, 43981), 6)
for m in (0, (1 << 48) - 1, 0x010000000000, 0x020000816800, 0x020000000000):
    line(mac_ok(m), 1)
for i1, i2 in ((0x1C, 0xC800), (0x1C, 0xC80F), (0x1C, 0xC810), (0x1D, 0xC800)):
    line(phy_ok(i1, i2), 1)
for s in (0x082C, 0x081C, 0x0804, 0x0834):
    line(speed(s), 2)
for sp in (1000, 100, 10):
    line(text({1000: "1000", 100: "100", 10: "10"}[sp]), 4)
for s in (0x082C, 0x0804):
    line(text(" full" if s & 8 else " half"), 5)
