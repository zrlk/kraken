#!/usr/bin/env python3
"""Independent reference for the ping frame tests (untrusted test code).

Written from the RFCs alone (RFC 894 Ethernet framing, RFC 826 ARP, RFC 791 IPv4,
RFC 792 ICMP echo, RFC 1071 checksum), not from Frame.u and not from any other
implementation.  A frame is L bytes, of which the first room = min(L, 8 * words) exist;
an access to any other byte is out of bounds.  The helpers return an ok flag; inside the
builders and parsers an out-of-bounds access raises Malformed, which the function
reports as verdict 50 (the other verdict codes are Frame.u's).  The ring tests' model
is a split virtqueue written from virtio 1.x's ring layout, not from Ring.u (its status
codes are Ring.u's).  Each test replays its .u program's steps to produce the expected
standard output.

Usage: ref.py           write t_*.out next to this file
       ref.py --check   only check RFC 1071's numeric example
"""
import os
import sys

M48 = 1 << 48
M32 = 1 << 32
BCAST = M48 - 1
ET_IP, ET_ARP = 0x0800, 0x0806
MALFORMED = 50


class Malformed(Exception):
    pass


def be(v, n):
    return (v % (1 << (8 * n))).to_bytes(n, "big")


class Frame:
    def __init__(self, length, words=None):
        if words is None:
            words = (length + 7) // 8
        self.length = length
        self.b = bytearray(min(length, 8 * words))

    # ---- the helpers: (ok, value), nothing changed on failure ----
    def ok_range(self, k, e):
        return k <= e <= len(self.b)

    def rd8(self, k):
        return (1, self.b[k]) if k < len(self.b) else (0, 0)

    def wr8(self, k, v):
        if k < len(self.b):
            self.b[k] = v & 255
            return 1
        return 0

    def rdBE(self, off, n):
        if not self.ok_range(off, off + n):
            return 0, 0
        return 1, int.from_bytes(self.b[off:off + n], "big")

    def wrBE(self, off, n, v):
        if not self.ok_range(off, off + n):
            return 0
        self.b[off:off + n] = be(v, n)
        return 1

    def csumR(self, k, e):
        if not self.ok_range(k, e):
            return 0, 0
        return 1, checksum(self.b[k:e])

    def fill(self, k, v, e):
        if not self.ok_range(k, e):
            return 0
        for i in range(k, e):
            self.b[i] = (v + i - k) & 255
        return 1

    # ---- inside builders and parsers: out of bounds raises ----
    def rd(self, off, n):
        ok, v = self.rdBE(off, n)
        if not ok:
            raise Malformed
        return v

    def wr(self, off, n, v):
        if not self.wrBE(off, n, v):
            raise Malformed
        return self

    def cs(self, k, e):
        ok, c = self.csumR(k, e)
        if not ok:
            raise Malformed
        return c

    def hex(self):
        return self.b.hex()


def checksum(data):
    """RFC 1071: one's complement of the one's-complement sum of 16-bit words."""
    if len(data) % 2:
        data = bytes(data) + b"\0"
    s = 0
    for i in range(0, len(data), 2):
        s += (data[i] << 8) | data[i + 1]
    while s >> 16:
        s = (s & 0xFFFF) + (s >> 16)
    return ~s & 0xFFFF


def verdict(fn):
    """Report an out-of-bounds access inside fn as MALFORMED (in each component that is a
    verdict: the first)."""
    def g(*a):
        try:
            return fn(*a)
        except Malformed:
            return (MALFORMED, 0) if fn.__name__ in TWO else MALFORMED
    g.__name__ = fn.__name__
    return g


TWO = {"arp_sender", "icmp_end"}


# ---- builders and parsers, from the RFCs, with Frame.u's verdict codes ----

@verdict
def eth_write(f, dst, src, ty):
    if f.length < 14:
        return 42
    if dst >= M48 or src >= M48:
        return 40
    if ty >= 1 << 16:
        return 43
    f.wr(0, 6, dst).wr(6, 6, src).wr(12, 2, ty)
    return 0


def arp_body(f, op, sha, spa, tha, tpa):
    # RFC 826: ar$hrd=1 (Ethernet), ar$pro=0x0800, ar$hln=6, ar$pln=4, ar$op, sha, spa, tha, tpa
    f.wr(14, 28, int.from_bytes(be(1, 2) + be(ET_IP, 2) + bytes([6, 4]) + be(op, 2) + be(sha, 6)
                                + be(spa, 4) + be(tha, 6) + be(tpa, 4), "big"))


@verdict
def arp_request(f, mac, ip, tip):
    if f.length < 42:
        return 42
    if ip >= M32 or tip >= M32:
        return 41
    e = eth_write(f, BCAST, mac, ET_ARP)
    if e:
        return e
    arp_body(f, 1, mac, ip, 0, tip)
    return 0


@verdict
def arp_check(f, ip):
    if f.length < 42:
        return 10
    if f.rd(12, 2) != ET_ARP:
        return 11
    if f.rd(14, 2) != 1 or f.rd(16, 2) != ET_IP or f.rd(18, 1) != 6 or f.rd(19, 1) != 4:
        return 12
    if f.rd(38, 4) != ip:
        return 13
    return {1: 1, 2: 2}.get(f.rd(20, 2), 14)


@verdict
def arp_reply(f, mac, ip):
    if mac >= M48:
        return 40
    if ip >= M32:
        return 41
    v = arp_check(f, ip)
    if v != 1:
        return v
    sha, spa = f.rd(22, 6), f.rd(28, 4)
    e = eth_write(f, sha, mac, ET_ARP)
    if e:
        raise Malformed
    arp_body(f, 2, mac, ip, sha, spa)
    return 0


@verdict
def arp_sender(f, ip):
    v = arp_check(f, ip)
    return (0, f.rd(22, 6)) if v == 2 else (v, 0)


@verdict
def ip_write(f, tot, ident, ttl, proto, src, dst):
    if f.length < tot + 14:
        return 42
    if not 20 <= tot < 1 << 16:
        return 44
    if ident >= 1 << 16:
        return 45
    if ttl >= 256 or proto >= 256:
        return 46
    if src >= M32 or dst >= M32:
        return 41
    # RFC 791: version 4, IHL 5, TOS 0, total length, identification, flags+offset 0,
    # TTL, protocol, header checksum (0 while it is computed), source, destination
    f.wr(14, 1, 0x45).wr(15, 1, 0).wr(16, 2, tot).wr(18, 2, ident).wr(20, 2, 0)
    f.wr(22, 1, ttl).wr(23, 1, proto).wr(24, 2, 0).wr(26, 4, src).wr(30, 4, dst)
    f.wr(24, 2, f.cs(14, 34))
    return 0


@verdict
def ip_check(f, proto):
    if f.length < 34:
        return 20
    if f.rd(12, 2) != ET_IP:
        return 21
    vi = f.rd(14, 1)
    if vi >> 4 != 4:
        return 22
    if vi & 15 != 5:
        return 23
    tot = f.rd(16, 2)
    if tot < 20 or f.length < tot + 14:
        return 24
    if f.cs(14, 34) != 0:
        return 25
    if f.rd(20, 2) & 0x3FFF:
        return 26
    if f.rd(23, 1) != proto:
        return 27
    return 0


@verdict
def icmp_echo(f, smac, dmac, sip, dip, ident, seq, plen):
    if f.length < plen + 42:
        return 42
    if ident >= 1 << 16 or seq >= 1 << 16:
        return 45
    e = eth_write(f, dmac, smac, ET_IP)
    if e:
        return e
    e = ip_write(f, plen + 28, seq, 64, 1, sip, dip)
    if e:
        return e
    # RFC 792 echo: type 8, code 0, checksum, identifier, sequence number, data
    f.wr(34, 1, 8).wr(35, 1, 0).wr(36, 2, 0).wr(38, 2, ident).wr(40, 2, seq)
    if not f.fill(42, 0, 42 + plen):
        raise Malformed
    f.wr(36, 2, f.cs(34, 42 + plen))
    return 0


@verdict
def icmp_end(f):
    tot = f.rd(16, 2)
    if tot < 28:
        return 30, 0
    if f.cs(34, tot + 14) != 0:
        return 32, 0
    return 0, tot + 14


@verdict
def icmp_reply(f):
    v = ip_check(f, 1)
    if v:
        return v
    v, end = icmp_end(f)
    if v:
        return v
    if f.rd(34, 2) != 0x0800:
        return 31
    dm, sm, si, di = f.rd(0, 6), f.rd(6, 6), f.rd(26, 4), f.rd(30, 4)
    f.wr(0, 6, sm).wr(6, 6, dm).wr(26, 4, di).wr(30, 4, si).wr(22, 1, 64)
    f.wr(24, 2, 0).wr(24, 2, f.cs(14, 34))
    f.wr(34, 1, 0).wr(36, 2, 0).wr(36, 2, f.cs(34, end))
    return 0


@verdict
def icmp_is_reply(f, ident, seq):
    v = ip_check(f, 1)
    if v:
        return v
    v, _ = icmp_end(f)
    if v:
        return v
    if f.rd(34, 2) != 0:
        return 33
    return 0 if f.rd(38, 4) == (ident << 16) | seq else 34


# ---- the tests, step by step as the .u programs ----

class Out:
    def __init__(self):
        self.lines = []

    def val(self, v, n):
        self.lines.append(be(v, n).hex())

    def res(self, ok, v, n):
        self.lines.append(be(ok, 1).hex() + be(v, n).hex())

    def frm(self, f):
        self.lines.append(f.hex())
        return f

    def poke(self, f, k, v):
        if not f.wr8(k, v):
            self.lines.append("!")
        return f

    def poke_be(self, f, off, n, v):
        if not f.wrBE(off, n, v):
            self.lines.append("!")
        return f

    def text(self):
        return "".join(l + "\n" for l in self.lines)


MAC_A, MAC_B = 0x525400123456, 0x525400123457
IP_A, IP_B = 0x0A00020F, 0x0A000202  # 10.0.2.15, 10.0.2.2
RFC1071 = 0x0001F203F4F5F6F7


def t_csum():
    o = Out()
    f = o.frm(o.poke_be(Frame(8), 0, 8, RFC1071))
    o.res(*f.csumR(0, 8), 2)
    o.res(*f.csumR(0, 7), 2)
    o.res(*f.csumR(3, 3), 2)
    g = o.poke_be(Frame(10), 0, 8, RFC1071)
    o.poke_be(g, 8, 2, g.csumR(0, 8)[1])
    o.res(*g.csumR(0, 10), 2)
    o.res(*o.poke_be(Frame(8), 0, 8, 0xFFFFFFFF00010001).csumR(0, 8), 2)
    o.res(*f.rdBE(4, 4), 4)
    o.res(*f.rdBE(8, 0), 1)
    o.res(f.wrBE(8, 0, 255), 0, 0)
    o.res(*f.rd8(8), 1)
    o.res(f.wr8(8, 255), 0, 0)
    o.res(f.wr8(100, 255), 0, 0)
    o.res(*f.rdBE(6, 4), 4)
    o.res(f.wrBE(6, 4, 0xAABBCCDD), 0, 0)
    o.res(*f.csumR(4, 10), 2)
    o.res(*f.csumR(5, 3), 2)
    o.res(f.fill(6, 1, 10), 0, 0)
    o.frm(f)
    b = Frame(20, words=1)
    o.res(*b.rd8(7), 1)
    o.res(*b.rd8(8), 1)
    o.res(b.wr8(8, 1), 0, 0)
    o.res(b.wrBE(6, 4, 0xAABBCCDD), 0, 0)
    o.res(*b.rdBE(6, 4), 4)
    o.res(*b.csumR(0, 10), 2)
    o.res(b.fill(4, 1, 12), 0, 0)
    o.res(*b.rdBE(0, 8), 8)
    k = Frame(3)
    o.res(k.wr8(5, 7), 0, 0)
    o.res(*k.rd8(5), 1)
    o.frm(k)
    return o


def t_arp():
    o = Out()
    f = Frame(42)
    o.val(arp_request(f, MAC_A, IP_A, IP_B), 1)
    o.frm(f)
    o.val(arp_check(f, IP_B), 1)
    o.val(arp_check(f, IP_A), 1)
    o.val(arp_reply(f, MAC_B, IP_B), 1)
    o.frm(f)
    o.val(arp_check(f, IP_A), 1)
    v, m = arp_sender(f, IP_A)
    o.val(v, 1)
    o.val(m, 6)
    o.val(arp_reply(f, MAC_B, IP_B), 1)
    o.val(arp_sender(f, IP_B)[0], 1)
    o.frm(f)
    g = Frame(60)
    o.val(arp_request(g, MAC_B, IP_B, IP_A), 1)
    o.frm(g)
    o.val(arp_check(g, IP_A), 1)
    o.val(arp_request(Frame(41), MAC_A, IP_A, IP_B), 1)
    o.val(arp_request(Frame(42), M48, IP_A, IP_B), 1)
    o.val(arp_request(Frame(42), MAC_A, IP_A, M32), 1)
    o.val(arp_reply(Frame(42), M48, IP_A), 1)
    o.val(arp_check(Frame(41), IP_B), 1)
    k = Frame(42)
    arp_request(k, MAC_A, IP_A, IP_B)
    o.val(arp_check(o.poke(k, 13, 7), IP_B), 1)
    o.val(arp_check(o.poke(o.poke(k, 13, 6), 15, 6), IP_B), 1)
    o.val(arp_check(o.poke(o.poke(k, 15, 1), 19, 16), IP_B), 1)
    o.val(arp_check(o.poke(o.poke(k, 19, 4), 21, 3), IP_B), 1)
    o.val(arp_reply(k, MAC_B, IP_B), 1)
    o.val(eth_write(Frame(13), MAC_A, MAC_B, ET_IP), 1)
    o.val(eth_write(Frame(14), MAC_A, MAC_B, 1 << 16), 1)
    o.val(eth_write(Frame(14), MAC_A, M48, ET_IP), 1)
    q = Frame(14)
    o.val(eth_write(q, MAC_A, MAC_B, 0x86DD), 1)
    o.frm(q)
    o.val(arp_request(Frame(42, 1), MAC_A, IP_A, IP_B), 1)
    o.val(arp_check(Frame(42, 1), IP_B), 1)
    o.val(arp_reply(Frame(42, 1), MAC_B, IP_B), 1)
    o.val(arp_sender(Frame(42, 1), IP_A)[0], 1)
    o.val(eth_write(Frame(14, 1), MAC_A, MAC_B, ET_IP), 1)
    o.val(arp_check(o.poke_be(Frame(42, 4), 12, 8, 0x0806000108000604), IP_B), 1)
    return o


def ip_fix(o, f):
    o.poke_be(f, 24, 2, 0)
    ok, c = f.csumR(14, 34)
    if not ok:
        o.lines.append("!")
        return f
    return o.poke_be(f, 24, 2, c)


def mk(n, tot, proto):
    f = Frame(n)
    eth_write(f, MAC_A, MAC_B, ET_IP)
    return f, ip_write(f, tot, 0x1234, 64, proto, IP_B, IP_A)


def t_ip():
    o = Out()
    f, e = mk(34, 20, 17)
    o.val(e, 1)
    o.frm(f)
    o.val(ip_check(f, 17), 1)
    o.val(ip_check(f, 1), 1)
    o.val(ip_check(o.poke(f, 25, 0), 17), 1)
    o.val(ip_check(ip_fix(o, o.poke(f, 14, 0x65)), 17), 1)
    o.val(ip_check(ip_fix(o, o.poke(f, 14, 0x46)), 17), 1)
    o.val(ip_check(ip_fix(o, o.poke_be(o.poke(f, 14, 0x45), 16, 2, 19)), 17), 1)
    o.val(ip_check(ip_fix(o, o.poke_be(f, 16, 2, 21)), 17), 1)
    o.val(ip_check(ip_fix(o, o.poke_be(o.poke_be(f, 16, 2, 20), 20, 2, 0x2000)), 17), 1)
    o.val(ip_check(ip_fix(o, o.poke_be(f, 20, 2, 1)), 17), 1)
    o.val(ip_check(ip_fix(o, o.poke_be(f, 20, 2, 0x4000)), 17), 1)
    o.frm(f)
    o.val(ip_check(o.poke(f, 13, 6), 17), 1)
    o.val(ip_check(Frame(33), 17), 1)
    h, e = mk(60, 20, 6)
    o.val(e, 1)
    o.val(ip_check(h, 6), 1)
    o.val(mk(33, 20, 17)[1], 1)
    o.val(mk(34, 19, 17)[1], 1)
    o.val(ip_write(Frame(65550), 65536, 1, 64, 17, 1, 2), 1)
    o.val(ip_write(Frame(34), 20, 65536, 64, 17, 1, 2), 1)
    o.val(ip_write(Frame(34), 20, 1, 256, 17, 1, 2), 1)
    o.val(ip_write(Frame(34), 20, 1, 64, 17, M32, 2), 1)
    o.val(ip_write(Frame(34, 1), 20, 1, 64, 17, 1, 2), 1)
    o.val(ip_write(Frame(34, 4), 20, 1, 64, 17, 1, 2), 1)
    o.val(ip_check(Frame(60, 1), 17), 1)
    m = Frame(60, 4)
    o.poke_be(o.poke_be(o.poke_be(m, 12, 6, 0x080045000014), 20, 4, 0x00004011), 26, 4, IP_B)
    o.val(ip_check(m, 17), 1)
    return o


def t_icmp():
    o = Out()
    f = Frame(51)
    o.val(icmp_echo(f, MAC_A, MAC_B, IP_A, IP_B, 4919, 1, 9), 1)
    o.frm(f)
    o.val(ip_check(f, 1), 1)
    o.val(icmp_is_reply(f, 4919, 1), 1)
    o.val(icmp_reply(f), 1)
    o.frm(f)
    o.val(icmp_is_reply(f, 4919, 1), 1)
    o.val(icmp_is_reply(f, 4919, 2), 1)
    o.val(icmp_is_reply(f, 4918, 1), 1)
    o.val(icmp_reply(f), 1)
    o.val(icmp_is_reply(o.poke(f, 50, 0), 4919, 1), 1)
    o.val(icmp_reply(f), 1)
    g = Frame(98)
    o.val(icmp_echo(g, MAC_A, MAC_B, IP_A, IP_B, 4919, 2, 56), 1)
    o.val(icmp_reply(g), 1)
    o.frm(g)
    h = Frame(60)
    o.val(icmp_echo(h, MAC_A, MAC_B, IP_A, IP_B, 65535, 65535, 0), 1)
    o.frm(h)
    o.val(icmp_reply(h), 1)
    o.frm(h)
    o.val(icmp_is_reply(h, 65535, 65535), 1)
    k = Frame(42)
    eth_write(k, MAC_A, MAC_B, ET_IP)
    ip_write(k, 27, 1, 64, 1, IP_A, IP_B)
    o.val(icmp_reply(k), 1)
    o.val(icmp_reply(o.poke(k, 23, 17)), 1)
    o.val(icmp_echo(Frame(50), MAC_A, MAC_B, IP_A, IP_B, 4919, 1, 9), 1)
    o.val(icmp_echo(Frame(51), MAC_A, MAC_B, IP_A, IP_B, 65536, 1, 9), 1)
    o.val(icmp_echo(Frame(51), MAC_A, M48, IP_A, IP_B, 4919, 1, 9), 1)
    o.val(icmp_echo(Frame(51), MAC_A, MAC_B, IP_A, M32, 4919, 1, 9), 1)
    o.val(icmp_echo(Frame(60, 1), MAC_A, MAC_B, IP_A, IP_B, 4919, 1, 9), 1)
    o.val(icmp_echo(Frame(60, 5), MAC_A, MAC_B, IP_A, IP_B, 4919, 1, 9), 1)
    o.val(icmp_reply(Frame(60, 1)), 1)
    o.val(icmp_is_reply(Frame(60, 1), 4919, 1), 1)
    n = Frame(60, 5)
    eth_write(n, MAC_A, MAC_B, ET_IP)
    o.val(ip_write(n, 28, 1, 64, 1, IP_A, IP_B), 1)
    o.val(icmp_reply(n), 1)
    o.val(icmp_is_reply(n, 4919, 1), 1)
    return o


# ---- the virtqueue (Ring.u's tests) ----
#
# A split virtqueue as virtio 1.x describes it: descriptors {addr, len, flags, next}, the
# avail ring {flags, idx, ring[s]} and the used ring {flags, idx, ring[s] of {id, len}}, with
# free-running 16-bit indices and slot = index mod s.  The driver checks what the device
# wrote; the status codes are Ring.u's (its header).  The device side (devAvail, devElem,
# devIdx) is RingDev.u's.

class Ring:
    def __init__(self, s, i0, base, blen, fl):
        self.ok = int(1 <= s <= 32768 and 0 <= i0 < 1 << 16 and 0 <= base < M48
                      and 0 <= blen < M32 and 0 <= fl < 1 << 16)
        if not self.ok:
            s, i0, base, blen, fl = 1, 0, 0, 0, 0
        self.s = s
        self.desc = [[base + k * blen, blen, fl, 0] for k in range(s)]
        self.avail_idx, self.avail_ring = i0, [0] * s
        self.used_idx, self.used_ring = i0, [(0, 0)] * s
        self.next_avail, self.last_used = i0, i0
        self.posted = {}  # descriptor id -> length, while in flight

    def state(self):
        return self.next_avail, self.last_used, len(self.posted)

    def post(self, ident, length):
        if not 0 <= length < M32:
            return 3
        if not 0 <= ident < self.s:
            return 1
        if ident in self.posted:
            return 2
        self.desc[ident][1] = length
        self.posted[ident] = length
        self.avail_ring[self.next_avail % self.s] = ident
        self.next_avail = (self.next_avail + 1) % (1 << 16)
        self.avail_idx = self.next_avail
        return 0

    def reap(self):
        if self.used_idx == self.last_used:
            return 1, 0, 0
        moved = (self.used_idx - self.last_used) % (1 << 16)
        if moved > len(self.posted):
            return 2, moved, 0
        ident, length = self.used_ring[self.last_used % self.s]
        if ident >= self.s:
            return 3, ident, length
        if ident not in self.posted:
            return 4, ident, length
        if length > self.posted[ident]:
            return 5, ident, length
        del self.posted[ident]
        self.last_used = (self.last_used + 1) % (1 << 16)
        return 0, ident, length

    def poll(self, bound):
        for _ in range(bound + 1):
            r = self.reap()
            if r[0] != 1:
                return r
        return 6, 0, 0

    # the device
    def dev_avail(self, dl):
        if self.avail_idx == dl:
            return 1, 0
        return 0, self.avail_ring[dl % self.s]

    def dev_desc(self, ident):
        if not 0 <= ident < self.s:
            return 0, 0, 0, 0
        return (1, *self.desc[ident][:3])

    def dev_elem(self, ul, ident, length):
        self.used_ring[ul % self.s] = (ident, length)

    def dev_idx(self, v):
        self.used_idx = v

    def dev_used(self, ul, ident, length):
        self.dev_elem(ul, ident, length)
        self.dev_idx((ul + 1) % (1 << 16))


class RingOut(Out):
    def svw(self, st, v, w):
        self.lines.append(be(st, 1).hex() + be(v, 4).hex() + be(w, 4).hex())

    def state(self, r):
        self.lines.append("".join(be(x, 2).hex() for x in r.state()))

    def desc(self, r, ident):
        ok, ad, ln, fl = r.dev_desc(ident)
        self.lines.append(be(ok, 1).hex() + be(ad, 8).hex() + be(ln, 4).hex() + be(fl, 2).hex())

    def new(self, *args):
        r = Ring(*args)
        self.res(r.ok, r.s, 2)
        return r

    def trip(self, r, ident, length, dl, ul, dlen):
        self.res(r.post(ident, length), 0, 0)
        st, got = r.dev_avail(dl)
        self.res(st, got, 4)
        r.dev_used(ul, got, dlen)
        self.svw(*r.reap())
        self.state(r)


def t_ring():
    o = RingOut()
    r = o.new(4, 0, 4096, 2048, 2)
    for k in (0, 3, 4):
        o.desc(r, k)
    o.state(r)
    o.res(r.post(0, 2048), 0, 0)
    o.res(r.post(1, 100), 0, 0)
    o.state(r)
    for dl in (0, 1, 2):
        o.res(*r.dev_avail(dl), 4)
    o.desc(r, 1)
    r.dev_used(0, 1, 60)
    r.dev_used(1, 0, 2048)
    for _ in range(3):
        o.svw(*r.reap())
    o.state(r)
    for ident, length in ((4, 10), (M32, 10), (0, 10), (0, 10), (2, M32)):
        o.res(r.post(ident, length), 0, 0)
    o.state(r)
    r.dev_elem(2, 4, 0)
    r.dev_idx(3)
    o.svw(*r.reap())
    for ident, length in ((65536, 0), (2, 0), (0, 11)):
        r.dev_elem(2, ident, length)
        o.svw(*r.reap())
    r.dev_idx(5)
    o.svw(*r.reap())
    r.dev_idx(2)
    o.svw(*r.poll(5))
    o.state(r)
    r.dev_elem(2, 0, 10)
    r.dev_idx(3)
    o.svw(*r.poll(5))
    o.svw(*r.poll(5))
    o.state(r)
    q = o.new(1, 0, 65536, 1514, 0)
    o.desc(q, 0)
    o.desc(q, 1)
    o.trip(q, 0, 98, 0, 0, 0)
    for ident in (0, 0, 1):
        o.res(q.post(ident, 60), 0, 0)
    st, got = q.dev_avail(1)
    o.res(st, got, 4)
    q.dev_used(1, got, 0)
    o.svw(*q.reap())
    o.trip(q, 0, 1514, 2, 2, 0)
    w = o.new(3, 0, 8192, 512, 2)
    o.desc(w, 2)
    for ident in range(4):
        o.res(w.post(ident, 512), 0, 0)
    for dl in range(3):
        o.res(*w.dev_avail(dl), 4)
    for ul, ident, length in ((0, 2, 512), (1, 0, 1), (2, 1, 0)):
        w.dev_used(ul, ident, length)
    for _ in range(3):
        o.svw(*w.reap())
    o.state(w)
    o.trip(w, 1, 64, 3, 3, 64)
    for args in ((0, 0, 0, 0, 0), (32769, 0, 0, 0, 0), (4, 65536, 0, 0, 0), (4, 0, 0, 0, 65536)):
        o.new(*args)
    x = o.new(32768, 0, 1048576, 4096, 2)
    o.desc(x, 32767)
    return o


def t_ringwrap():
    o = RingOut()
    r = o.new(4, 65533, 4096, 2048, 2)
    o.state(r)
    for p, q, dl, length in ((0, 1, 65533, 100), (2, 3, 65535, 200), (1, 0, 1, 300), (3, 2, 3, 400)):
        o.res(r.post(p, length), 0, 0)
        o.res(r.post(q, length + 1), 0, 0)
        o.state(r)
        dl1 = (dl + 1) % (1 << 16)
        s0, g0 = r.dev_avail(dl)
        o.res(s0, g0, 4)
        s1, g1 = r.dev_avail(dl1)
        o.res(s1, g1, 4)
        r.dev_used(dl, g1, length + 1)
        r.dev_used(dl1, g0, length)
        o.svw(*r.reap())
        o.svw(*r.reap())
        o.state(r)
    w = o.new(3, 0, 8192, 1000, 2)
    err, total, dl = 0, 0, 0
    for i in range(70000):
        ident, length = i % 3, i % 512
        bad = w.post(ident, 1000) != 0
        st, got = w.dev_avail(dl)
        w.dev_used(dl, got, length)
        res = w.reap()
        bad = bad or st != 0 or got != ident or res != (0, ident, length)
        err |= int(bad)
        total += res[2]
        dl = (dl + 1) % (1 << 16)
    o.state(w)
    o.val(err, 8)
    o.val(total, 8)
    return o


TESTS = {"t_csum": t_csum, "t_arp": t_arp, "t_ip": t_ip, "t_icmp": t_icmp,
         "t_ring": t_ring, "t_ringwrap": t_ringwrap}


def main():
    # RFC 1071 section 3: the sum of 0001 f203 f4f5 f6f7 is ddf2, so the checksum is 220d.
    assert checksum(bytes.fromhex("0001f203f4f5f6f7")) == 0x220D
    if "--check" in sys.argv:
        return
    here = os.path.dirname(os.path.abspath(__file__))
    for name, fn in TESTS.items():
        with open(os.path.join(here, name + ".out"), "w") as fh:
            fh.write(fn().text())


if __name__ == "__main__":
    main()
