#!/usr/bin/env python3
"""run_qemu.py of the RTL8168 units with one change for the board images: RTL_BUS2=1 adds a
PCIe root port before the NIC's, so the NIC is at 02:00.0, the board's RTL_FUNCTION.

Runs the EFI stub image with an RTL8168 raw unit (rtl_a.u .. rtl_d.u, rtl_rx.u,
rtl_echo.u, rtl_echo2.u, rtl_p.u) under
QEMU, with tools/rtldev as the NIC behind vfio-user-pci, and checks it.

Usage: run_qemu.py RTLDEV QDIR EFI_DIR WORK [--unit rtl_a|rtl_b] [--smoke PY]
                   [--wait S] [--nopartner-wait S] [--my-ip A.B.C.D] [--peer-ip A.B.C.D]
                   CASE...

RTLDEV is tools/rtldev/build/rtldev; QDIR holds qemu-system-x86_64 (and fw/);
EFI_DIR is the runtime tree's .lake/efi (x64/esp.img built with RAW_UNIT and
RAW_UNIT_START=rtl8168, fw/edk2-*.fd); WORK receives one directory per case
with serial.txt, rtldev.log, status (and tx.pcap for rtl_b). --smoke names the
runtime tree's qemu_smoke.py, whose frame reader (parse_frames) is used when
the runtime sends the unit's output in serial frames (stub/debug.h, "Serial
frames"); without frames the unit's lines are read from the text.

Cases (default: all for the unit):
  edge-off   rtldev --strict --irq-unmask-edge off
  edge-on    rtldev --strict --irq-unmask-edge on
  busy3      rtldev --strict --flag-busy-reads 3 (the unit's flag polls must poll)
  txsync     (rtl_b, rtl_c, rtl_d*) rtldev --strict --tx-sync (TX inside the TxPoll write)
  nopartner  rtldev --strict --no-partner: the unit must print "timeout link"
             and exit with 16 (status 10 in hex)
  negative   rtldev --strict --mac 02:00:00:81:68:01, checked against the
             expected 02:00:00:81:68:00: must FAIL, and with the right shape (the
             unit ran to its exit status and printed mac/eri 020000816801)

rtl_b's and rtl_c's cases (but nopartner) connect rtldev to QEMU's hub (rtldev
--net: a `-netdev stream` server peered with a hubport), and QEMU's
filter-dump records that netdev's traffic in tx.pcap; a second stream port on
the hub is drained by a thread (with one port the hub accepts nothing and QEMU
reads only rtldev's first frame). The capture must hold
exactly the unit's frames: the ARP request (broadcast, from the MAC and
10.0.2.15 for 10.0.2.2), 60 bytes (padded by the chip for rtl_b, by the unit
for rtl_c), once for rtl_b and ten times for rtl_c; for the rtl_d images (rtl_dw,
rtl_d0, rtl_ds, rtl_dws) twenty, frame i for 10.0.2.(100 + i) with padding byte 42 = i.

rtl_b compares the whole returned opts1 with what it wrote but the length; as
the board's chip, rtldev clears the length in the write-back, so rtl_b fails
with "err 30000000" and status 42 (0x2a), as on the board. rtl_c accepts the
write-back (OWN clear, FS and LS set, status bits 25:21 clear) and passes.

The machine: q35, intel-iommu with caching-mode=on (QEMU cannot map DMA for
a VFIO device with caching-mode=off, tools/rtldev/README.md), VGA, rtldev
behind a pcie-root-port, the ESP on virtio-blk; TCG; rtldev and QEMU inside
`unshare -rn` (no host network).

The receiving units (rtl_rx, rtl_echo, rtl_echo2) send one ARP request; a peer on the hub
answers it after a decoy, and for rtl_echo and rtl_echo2 then sends an ARP request for
10.0.2.15, an echo request to another address and PINGS echo requests, which they must
answer (the capture holds the request and the replies). Their cases add rewrite (rtldev
rewrites a received byte after the write-back: the unit's single copy must not see it) and,
for the replying units, dropbusy (TxPolls lost while busy: the unit must kick again on TxOK).

In the rtl_d images two values are not compared exactly. The poll count of the "wait" line
(rtl_dw, rtl_dws) depends on timing; for rtl_dws, whose PHY reset precedes the wait, the first
BMSR read is not compared either. With the old link wait (rtl_d0, rtl_ds), "intr" may show
LinkChg pending (0024 instead of 0004): rtldev renegotiates after the BMCR write or the PHY
reset, and its LinkChg can come after that wait has ended. On the board, rtl_ds and rtl_dw show
LinkChg clear.

Stage R-p's images (rtl_p.u: rtl_p with R-d's link wait for auto-negotiation, rtl_ps with the
old one; both with R-d's PHY reset at the start) are replying units with R-d's start lines.
Their peer adds two negative frames to the burst, after the echo request to another address:
an echo request to the unit's address with a corrupted ICMP checksum (the unit prints "rx skip
20" and does not answer) and one to the unit's address but a foreign destination MAC (rtldev's
filter drops it: no line, no reply).  They serve until their round count runs out ("serve
00000000"), so the hub may hold no further frame from them; the capture must hold exactly the
ARP request, the ARP reply and the PINGS echo replies.  --my-ip and --peer-ip give the
addresses the unit was built with (the Makefile's MY_IP and PEER_IP; default 10.0.2.15 and
10.0.2.2): the peer, the expected lines and the capture check use them.

A case passes when the unit's output is its lines in order and it ends with
its exit status (from the frames: the joined out payloads exactly, one exit
frame, the last; without frames: the text after the stub's "BSP entry point"),
the capture is right (rtl_b), and rtldev refused no access (exit status not 3,
no "REFUSED" in its log). Exit status 0 when every case (but negative) passes
and negative fails.
"""
import importlib.util
import os
import re
import shutil
import socket
import struct
import subprocess
import sys
import threading
import time

MAC = "02:00:00:81:68:00"
BAD_MAC = "02:00:00:81:68:01"
CASES = {
    "edge-off": ["--irq-unmask-edge", "off"],
    "edge-on": ["--irq-unmask-edge", "on"],
    "busy3": ["--flag-busy-reads", "3"],
    # rtl_pi: the peer sends its burst with PEER_GAP seconds between frames (the board's spaced
    # pings: every frame finds the driver parked); rtldev runs as in edge-off.
    "spaced": ["--irq-unmask-edge", "off"],
    "txsync": ["--tx-sync"],
    "nopartner": ["--no-partner"],
    "negative": ["--mac", BAD_MAC],
    # rtl_rx, rtl_echo, rtl_echo2: the single-fetch test.  rtldev rewrites byte 41 of every received frame (the
    # last byte of the ARP target address) with 0x63 after the frame's write-back, as soon
    # as the unit has armed the descriptor again (RX_REWRITE=arm, the default; or a number of
    # microseconds after OWN clears): the device breaks the RX write window on purpose while
    # the unit still holds the frame.  The verdicts come from the unit's one copy, so the
    # lines are those of a run without the rewrite.  rtldev logs each rewrite with opts1 as
    # it then reads (OWN set: the descriptor was armed again, the copy complete).
    "rewrite": ["--rx-rewrite", "41:0x63:" + os.environ.get("RX_REWRITE", "arm")],
    # rtl_d: every TX pass that sends keeps rtldev's TX engine busy for 20 ms and a TxPoll
    # meanwhile is lost; the peer's requests come in a burst, so a reply's TxPoll is lost and
    # the unit must kick again on TxOK.  The case also needs "TxPoll dropped" in the log.
    "dropbusy": ["--txpoll-drop-busy", "20000"],
}
UNIT_CASES = {
    "rtl_a": ["edge-off", "edge-on", "busy3", "nopartner", "negative"],
    "rtl_b": ["edge-off", "edge-on", "busy3", "txsync", "nopartner", "negative"],
    "rtl_c": ["edge-off", "edge-on", "busy3", "txsync", "nopartner", "negative"],
}
# R-d's images (rtl_d.u with its constants startReset/endReset/linkWaitAn, as the Makefile
# sets them): rtl_dw 0/0/1, rtl_d0 0/0/0, rtl_ds 1/0/0, rtl_dws 1/0/1.
RTLD = ("rtl_dw", "rtl_d0", "rtl_ds", "rtl_dws")
# The images with the PHY reset at the start, and those with the link wait for
# auto-negotiation.
RTLD_START_RESET = ("rtl_ds", "rtl_dws")
RTLD_WAIT_AN = ("rtl_dw", "rtl_dws")
for _u in RTLD:
    UNIT_CASES[_u] = UNIT_CASES["rtl_c"]
# Units that send (connected to the hub, their frames checked in the capture) and the number
# of ARP requests each sends.
TX_UNITS = {"rtl_b": 1, "rtl_c": 10, "rtl_dw": 20, "rtl_d0": 20, "rtl_ds": 20, "rtl_dws": 20}
# The receiving units (rtl_rx.u: frames received until the ARP reply; rtl_echo.u: then ARP
# and ICMP echo replies, copied from the ordinary frame; rtl_echo2.u: the replies written in
# place in the TX buffer). Each sends one ARP request first and has a peer on the hub; the
# replying units answer it.
UNIT_CASES["rtl_rx"] = ["edge-off", "edge-on", "busy3", "txsync", "rewrite", "nopartner",
                        "negative"]
UNIT_CASES["rtl_echo"] = ["edge-off", "edge-on", "busy3", "txsync", "rewrite", "dropbusy",
                          "nopartner", "negative"]
UNIT_CASES["rtl_echo2"] = UNIT_CASES["rtl_echo"]
# Stage R-p's images (rtl_p.u with its constants startReset/linkWaitAn, as the Makefile sets
# them): rtl_p 1/1, rtl_ps 1/0.  R-d's start lines, then the replying units' serve.
RTLP = ("rtl_p", "rtl_ps", "rtl_pi", "rtl_pzi")
# rtl_pi: rtl_p driven by interrupts (park + a handler bound with rebind; MSI-X line), built with
# MAX_REPLIES = 1 + PINGS, so serve ends at "tx done"; the kernel's interrupt count must equal
# rtldev's interrupts sent + 1 (rebind's self-IPI on the line).
RTLPI = ("rtl_pi", "rtl_pzi")
# The zero-copy units' test cases and the lost-wake/lost-interrupt cases (zc_cases.py); rtl_pz
# (polled zero-copy) is added here, rtl_pzi is above.
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import zc_cases  # noqa: E402
RTLP += tuple(u for u in zc_cases.ZC_UNITS if u not in RTLP)
for _c, _v in zc_cases.ZC_CASES.items():
    CASES[_c] = _v["opts"]
# rtl_pzi: the zero-copy core RtlZcCore.u with the park RtlWait.u and rtl_pi's binding main;
# its serve ends at "tx done" (no round count).
for _u in RTLP:
    UNIT_CASES[_u] = UNIT_CASES["rtl_echo"]
UNIT_CASES["rtl_pi"] = UNIT_CASES["rtl_echo"] + ["spaced"]
UNIT_CASES["rtl_pzi"] = UNIT_CASES["rtl_pi"]
for _u, _cs in zc_cases.ZC_UNIT_CASES.items():
    UNIT_CASES[_u] = UNIT_CASES.get(_u, []) + [c for c in _cs if c not in UNIT_CASES.get(_u, [])]
RTLD_START_RESET += RTLP
RTLD_WAIT_AN += ("rtl_p", "rtl_pi", "rtl_pzi")
# The units with R-d's start lines.
STARTERS = RTLD + RTLP
PEER_UNITS = ("rtl_rx", "rtl_echo", "rtl_echo2") + RTLP
REPLY_UNITS = ("rtl_echo", "rtl_echo2") + RTLP
# The receiving units' peer on the hub (a second stream port): it answers the unit's ARP request, after
# a decoy (a broadcast ARP request for another address, which the unit must skip).
PEER_MAC = bytes.fromhex("525400123456")
# R-p's negative frame (b): a unicast destination MAC that is neither MAC nor BAD_MAC.
FOREIGN_MAC = bytes.fromhex("02000081687f")
PEER_IP, OTHER_IP = bytes([10, 0, 2, 2]), bytes([10, 0, 2, 99])
BANNER = b"kraken efi stub: exiting boot services"
# The runtime prints the exit status in hex.
END = re.compile(r"scc_rt_exit_process: status [0-9a-f]+\s*$", re.M)
PANIC = "*** PANIC ***"
# The unit refused its start block: scc's start check (magic, version, word count) failed
# and the unit aborted before setup ran.
REFUSED = re.compile(r"^start block at [0-9a-f]+: version (\d+), ([0-9a-f]+) words\s*$(?:.|\n)*"
                     r"BSP entry point\s+(?:.|\n)*PANIC [^\n]*SccRtAbort", re.M)
ARP_SPA, ARP_TPA = bytes([10, 0, 2, 15]), bytes([10, 0, 2, 2])


def set_ips(my, peer):
    """The unit's address and its peer's (dotted quads), for rtl_p: ARP_SPA and PEER_IP =
    ARP_TPA; OTHER_IP, the other address on the unit's network, is the unit's with its last
    byte 99 (98 when that is the unit's)."""
    global ARP_SPA, ARP_TPA, PEER_IP, OTHER_IP

    def quad(v):
        f = v.split(".")
        if len(f) != 4 or not all(x.isdigit() and int(x) <= 255 for x in f):
            sys.exit("run_qemu: not a dotted quad: %s" % v)
        return bytes(int(x) for x in f)
    ARP_SPA, ARP_TPA = quad(my), quad(peer)
    PEER_IP = ARP_TPA
    OTHER_IP = ARP_SPA[:3] + bytes([98 if ARP_SPA[3] == 99 else 99])
    if OTHER_IP == PEER_IP:
        OTHER_IP = ARP_SPA[:3] + bytes([97])


# rtldev's TxConfig after R-c's write of 0x03000700 (XID 0x541 in bits 30:20 as read, bit
# 11 set at reset), and IntrStatus after its ten sends (TxOK).
RTLC_TXCFG = "57100f00"
RTLC_INTR = "0004"
# R-d's start state, BMSR and ANLPAR with the link up, and the PHY soft reset's BMCR, as
# rtldev gives them.
RTLD_START = ["start0 1140 796d 01e1 45e1", "start1 0300 7c00 0000", "start2 00 13"]
RTLD_PHYRST = "1140"
# MAC OCP 0xe8de as rtldev holds it (0 at reset): read, after bit 14 cleared, after bit 15 set.
RTLD_OCP0 = "0000"
RTLD_OCP1 = "0000 8000"
RTLD_LINK = "796d 45e1"


def expected(unit, case, mac=MAC):
    """The unit's lines and its exit status."""
    f = os.path.join(os.path.dirname(os.path.abspath(__file__)), unit + ".expect")
    if unit in zc_cases.ZC_UNITS and os.path.exists(f):
        # The zero-copy units' own line order, when one is written next to this file: one line per
        # line, "re:" lines regular expressions (zc_cases.py).
        return [l for l in open(f).read().split("\n") if l], 0
    if unit == "rtl_pz":
        # rtl_pz (polled) prints rtl_p's lines: serve ends by its budget
        # ("serve 00000000"), not at "tx done".
        return expected("rtl_p", case, mac)
    m = mac.replace(":", "")
    lines = ["xid 541", "mac " + m, "eri " + m, "phy 001c c800"]
    if unit == "rtl_c" or unit in STARTERS:
        # R-c's registers before the link wait (rtldev's values after the reset; RxConfig
        # bit 17 as on the board).
        lines[1:1] = ["misc 00000000", "cpcmd 0000", "rxcfg 0002cf00", "txcfg " + RTLC_TXCFG]
    if unit in RTLP:
        # R-p's accept bits (AcceptMyPhys | AcceptBroadcast) after TxConfig.
        k = lines.index("txcfg " + RTLC_TXCFG)
        lines.insert(k + 1, "rxcfg1 0002cf0a")
    if unit in STARTERS:
        # The start state (rtldev's after its power-on reset), and the PHY soft reset.
        lines[0:0] = RTLD_START
        if unit in RTLD_START_RESET:
            # The take-back (MCU unreachable, MAC OCP 0xe8de) before the chip reset, the
            # RXDV gate opened after MISC is printed, and the PHY soft reset.
            lines[3:3] = ["mcu unreachable", "ocp0 " + RTLD_OCP0, "ocp1 " + RTLD_OCP1]
            # MISC keeps the take-back's RXDV gate through the chip reset in rtldev.
            k = lines.index("misc 00000000")
            lines[k:k + 1] = ["misc 00080000", "misc1 00000000"]
            lines.append("phyrst " + RTLD_PHYRST)
    if case == "nopartner":
        if unit in STARTERS:
            # rtldev with no partner: BMSR without link/AN-complete, ANLPAR, GBSR and PHYstatus 0.
            lines[0:3] = ["start0 1140 7949 01e1 0000", "start1 0300 0000 0000", "start2 00 00"]
        # rtl_c and rtl_d* report setup's status from main ("err 10").
        tail = ["err 10"] if unit == "rtl_c" or unit in STARTERS else []
        return lines + ["timeout link"] + tail, 16
    if unit in RTLD_WAIT_AN:
        # The link wait for auto-negotiation: BMSR read twice, the first read one poll
        # interval (255 polls) after BMCR; the poll count is not compared, nor the first read
        # after the PHY reset (the module docstring). "re:" lines are regular expressions.
        first = "[0-9a-f]{4}" if unit in RTLD_START_RESET else "796d"
        lines.append("re:wait %s796d [0-9a-f]{8}" % first)
    if unit in PEER_UNITS and unit not in RTLP:
        # R-d's link wait for auto-negotiation (the poll count is not compared).
        lines.append("re:wait 796d796d [0-9a-f]{8}")
    lines.append("link up 1000 full")
    if unit in RTLP:
        # The addresses, the link and the dumps before serve (no frame yet), the ARP request
        # polled back (rtldev clears the length), then the peer's burst: the decoy (verdict
        # 0d), the ARP reply, the ARP request for the unit, the echo request to another
        # address (23), the corrupted checksum (20), the foreign MAC (filtered: no line),
        # PINGS echo requests; serve ends by its round count.  count: frames taken, ARP
        # replies, echo replies, frames skipped.
        n = 5 + PINGS
        lines += ["ip %s %s" % (ARP_SPA.hex(), PEER_IP.hex()), "link0 " + RTLD_LINK,
                  "tally0 00000000 00000000 0000 0000", "rxtl0 00000000 00000000 0000",
                  "link1 " + RTLD_LINK, "tx 00 30000000",
                  "rx skip 0d", "rx peer " + PEER_MAC.hex(), "tx arp " + PEER_MAC.hex(),
                  "rx skip 23", "rx skip 20"]
        lines += ["tx echo %04x" % q for q in range(1, PINGS + 1)]
        lines += ["tx done" if unit == "rtl_pzi" else "re:tx done [0-9a-f]{8}" if unit in RTLPI else "serve 00000000", "count %04x 0001 %04x 0003" % (n, PINGS),
                  "tally1 %08x 00000000 0000 0000" % (2 + PINGS),
                  "rxtl1 %08x 00000000 0000" % n]
        return lines, 0
    if unit == "rtl_b":
        # The returned opts1 without its length (rtldev, as the board's chip, clears it).
        return lines + ["err 30000000", "err 2a"], 42
    if unit == "rtl_c":
        lines.append("tally0 00000000 00000000 0000 0000")
        lines += ["tx %d %s" % (i, "70000000" if i % 4 == 3 else "30000000") for i in range(10)]
        lines += ["intr " + RTLC_INTR, "txcfg " + RTLC_TXCFG, "cmd 04", "tx ok 3c",
                  "tally1 0000000a 00000000 0000 0000"]
        return lines, 0
    if unit in RTLD:
        lines += ["link0 " + RTLD_LINK, "tally0 00000000 00000000 0000 0000",
                  "polls 00186a00 00020788", "link1 " + RTLD_LINK]
        lines += ["tx %02x %s" % (i, "70000000" if i % 4 == 3 else "30000000")
                  for i in range(20)]
        # With the old link wait, LinkChg may be pending (the module docstring).
        intr = "intr " + RTLC_INTR if unit in RTLD_WAIT_AN else "re:intr 00[02]4"
        lines += [intr, "txcfg " + RTLC_TXCFG, "cmd 04", "tx ok 3c",
                  "tally1 00000014 00000000 0000 0000"]
        return lines, 0
    if unit in PEER_UNITS:
        lines.append("tx ok 2a")
        lines += ["rx skip 0d", "rx arp " + PEER_MAC.hex()]
    if unit in REPLY_UNITS:
        # The peer's ARP request, its echo request to another address (verdict 35), then
        # its PINGS echo requests.
        lines += ["tx arp " + PEER_MAC.hex(), "rx skip 23"]
        lines += ["tx echo %04x" % q for q in range(1, PINGS + 1)]
        lines.append("tx done")
    return lines, 0


def lines_match(out, lines):
    """Whether the unit's output is exactly the expected lines, a "re:" line being a regular
    expression that must match its whole line."""
    got = out.split("\n")
    if got[-1] != "":
        return False
    got = got[:-1]
    if len(got) != len(lines):
        return False
    for g, w in zip(got, lines):
        if w.startswith("re:"):
            if re.fullmatch(w[3:], g) is None:
                return False
        elif g != w:
            return False
    return True


def load_smoke(path):
    if not path or not os.path.exists(path):
        return None
    spec = importlib.util.spec_from_file_location("qemu_smoke_rt", path)
    mod = importlib.util.module_from_spec(spec)
    try:
        spec.loader.exec_module(mod)
    except Exception as e:  # an older runtime tree: no frame reader
        print("run_qemu: %s not loaded (%s)" % (path, e))
        return None
    return mod if hasattr(mod, "parse_frames") else None


def unit_output(data, smoke):
    """(framed, kernel text, unit text, exit status or None, frame errors)."""
    i = data.find(BANNER)
    pre, post = (data, b"") if i < 0 else (data[:i], data[i:])
    if smoke is not None and b"\xf5" in post:
        text, frames, errors = smoke.parse_frames(post)
        out = b"".join(p for k, p in frames if k == "out").decode("ascii", "replace")
        ends = [(k, p) for k, p in frames if k in smoke.TERMINAL]
        status = None
        if len(ends) == 1 and frames[-1] == ends[0] and ends[0][0] == "exit":
            status = smoke.frame_value(ends[0][1])
        elif ends:
            errors = errors + ["terminal frames: %s" % ", ".join(k for k, _ in ends)]
        return True, pre.decode("ascii", "replace") + text, out, status, errors
    text = data.decode("ascii", "replace")
    k = text.find("BSP entry point")
    tail = text[k + len("BSP entry point"):] if k >= 0 else ""
    m = END.search(tail)
    status = int(m.group(0).split()[-1], 16) if m else None
    body = tail[:m.start()] if m else tail
    out = "".join(l.strip() + "\n" for l in body.splitlines() if l.strip())
    return False, text, out, status, []


def pcap_frames(path):
    """The frames of a pcap file (QEMU filter-dump: Ethernet, no FCS)."""
    if not os.path.exists(path):
        return None
    data = open(path, "rb").read()
    if len(data) < 24:
        return []
    magic = struct.unpack("<I", data[:4])[0]
    en = "<" if magic in (0xA1B2C3D4, 0xA1B23C4D) else ">"
    at, frames = 24, []
    while at + 16 <= len(data):
        _, _, incl, _ = struct.unpack(en + "IIII", data[at:at + 16])
        frames.append(data[at + 16:at + 16 + incl])
        at += 16 + incl
    return frames


def arp_request_ok(f, mac, tpa=None, pad=b"\0" * 18):
    mb = bytes.fromhex(mac.replace(":", ""))
    tpa = ARP_TPA if tpa is None else tpa
    return (len(f) == 60 and f[0:6] == b"\xff" * 6 and f[6:12] == mb and f[12:14] == b"\x08\x06"
            and f[14:22] == bytes.fromhex("0001080006040001") and f[22:28] == mb
            and f[28:32] == ARP_SPA and f[32:38] == b"\0" * 6 and f[38:42] == tpa
            and f[42:60] == pad)


def numbered_ok(f, mac, i):
    """R-d's frame i: the ARP request for 10.0.2.(100 + i), padding byte 42 = i."""
    return arp_request_ok(f, mac, bytes([10, 0, 2, 100 + i]), bytes([i]) + b"\0" * 17)


def csum16(b):
    """The RFC 1071 sum of b, folded, not complemented (0xffff for a correct header)."""
    if len(b) % 2:
        b += b"\0"
    s = sum(struct.unpack("!%dH" % (len(b) // 2), b))
    while s >> 16:
        s = (s & 0xFFFF) + (s >> 16)
    return s


def arp_reply_ok(f, mac):
    """The unit's ARP reply to the peer's request for 10.0.2.15 (padded by the chip)."""
    mb = bytes.fromhex(mac.replace(":", ""))
    return (len(f) >= 60 and f[0:6] == PEER_MAC and f[6:12] == mb and f[12:14] == b"\x08\x06"
            and f[14:22] == bytes.fromhex("0001080006040002") and f[22:28] == mb
            and f[28:32] == ARP_SPA and f[32:38] == PEER_MAC and f[38:42] == PEER_IP)


def echo_reply_ok(f, mac, req):
    """The unit's echo reply to the peer's echo request req: addresses swapped, TTL 64,
    type 0, both checksums right, the ICMP id, sequence and data equal."""
    mb = bytes.fromhex(mac.replace(":", ""))
    n = len(req)
    return (len(f) >= n and f[0:6] == PEER_MAC and f[6:12] == mb and f[12:14] == b"\x08\x00"
            and f[14:22] == req[14:22] and f[22] == 64 and f[23] == 1
            and f[26:30] == ARP_SPA and f[30:34] == PEER_IP and csum16(f[14:34]) == 0xFFFF
            and f[34] == 0 and f[35] == 0 and csum16(f[34:n]) == 0xFFFF
            and f[38:n] == req[38:n])


def capture_check(path, mac, unit="rtl_b"):
    """(ok, lines): the unit's frames in the capture: exactly the ARP request; for rtl_d,
    then the ARP reply and the echo replies, in order."""
    frames = pcap_frames(path)
    if frames is None:
        return False, ["capture: no file %s" % path]
    mb = bytes.fromhex(mac.replace(":", ""))
    mine = [f for f in frames if f[6:12] == mb]
    lines = ["capture: %d frames, %d from %s" % (len(frames), len(mine), mac)]
    for f in mine:
        lines.append("capture: %d bytes %s" % (len(f), f[:42].hex()))
    if unit not in REPLY_UNITS:
        n = TX_UNITS.get(unit, 1)
        if unit in RTLD:
            ok = len(mine) == n and all(numbered_ok(f, mac, i) for i, f in enumerate(mine))
        else:
            ok = len(mine) == n and all(arp_request_ok(f, mac) for f in mine)
        if not ok:
            lines.append("capture: expected exactly %d frame(s) from the unit, the 60-byte ARP "
                         "request" % n)
        return ok, lines
    reqs = [echo_request(q, ARP_SPA, mb) for q in range(1, PINGS + 1)]
    ok = (len(mine) == 2 + PINGS and arp_request_ok(mine[0], mac)
          and arp_reply_ok(mine[1], mac)
          and all(echo_reply_ok(f, mac, r) for f, r in zip(mine[2:], reqs)))
    if not ok:
        lines.append("capture: expected the ARP request, the ARP reply and %d echo replies "
                     "(checksums, addresses, TTL 64, data)" % PINGS)
    return ok, lines


# rtl_d's peer sends this many echo requests (sequence numbers 1 ..).
PINGS = 3


def ip_frame(dst_mac, dst_ip, body, ident):
    """An Ethernet II IPv4 ICMP frame from the peer (TTL 64, header checksum)."""
    tot = 20 + len(body)
    h = struct.pack("!BBHHHBBH4s4s", 0x45, 0, tot, ident, 0, 64, 1, 0, PEER_IP, dst_ip)
    h = h[:10] + struct.pack("!H", 0xFFFF ^ csum16(h)) + h[12:]
    return dst_mac + PEER_MAC + b"\x08\x00" + h + body


def echo_request(seq, dst_ip, dst_mac):
    """The peer's echo request seq (id 0x4b52, 56 bytes of data)."""
    data = bytes((seq * 7 + i) & 0xFF for i in range(56))
    b = struct.pack("!BBHHH", 8, 0, 0, 0x4B52, seq) + data
    b = b[:2] + struct.pack("!H", 0xFFFF ^ csum16(b)) + b[4:]
    return ip_frame(dst_mac, dst_ip, b, 0x100 + seq)


def no_tx_load(paths):
    """(ok, lines): the source-level check that rtl_echo2 never loads from its TX buffers.  The
    TX buffer area is bound as `b` (the device byte array of type Bufs in rtl_echo2.u, the
    parameter b of DevFrame.u's builders), and a cell of it is named in a block by `let P =
    b[...]`.  In each block (a `def` to the next), every later use of such a P must be
    `let _ = store P (...)`, until P is bound again; no `load` may take such a P or b; and
    DevFrame.u has no `load` at all."""
    lines, ok = [], True
    for path in paths:
        src = open(path).read().splitlines()
        name = os.path.basename(path)
        starts = [i for i, l in enumerate(src) if l.startswith("def ")] + [len(src)]
        nloads = nstores = 0
        for a, z in zip(starts, starts[1:]):
            live = set()
            for i in range(a, z):
                l = src[i]
                if l.lstrip().startswith("--"):
                    continue
                m = re.match(r"\s*let (\w+) = b\[", l)
                if m:
                    live.add(m.group(1))
                    continue
                for p in sorted(live):
                    if re.search(r"\b%s\b" % p, l):
                        if re.fullmatch(r"\s*let _ = store %s \(.*\)" % p, l):
                            nstores += 1
                        elif re.match(r"\s*let .*\b%s\b.* =" % p, l):
                            live.discard(p)
                        else:
                            ok = False
                            lines.append("no-tx-load: %s:%d: TX buffer cell %s used other "
                                         "than by a store: %s" % (name, i + 1, p, l.strip()))
                if re.search(r"\bload\b", l):
                    nloads += 1
                    m = re.search(r"\bload(?: acq)? (\w+)", l)
                    arg = m.group(1) if m else None
                    if name == "DevFrame.u" or arg is None or arg == "b" or arg in live:
                        ok = False
                        lines.append("no-tx-load: %s:%d: a load: %s" % (name, i + 1, l.strip()))
        lines.append("no-tx-load: %s: %d loads (none of the TX buffers), %d stores to TX "
                     "buffer cells: %s" % (name, nloads, nstores, "ok" if ok else "FAIL"))
    return ok, lines


PEER_GAP = 0.0
# zc-pingloop: after its burst the peer keeps sending one echo request every
# PING_LOOP seconds (new sequence numbers from 0x100) until the unit ends, so a unit built with
# the board's constants (n counts wakes) reaches the end of its budget in QEMU. PEER_STATS
# gets the sent and answered sequence numbers for the verdict.
PING_LOOP = 0.0
PEER_STATS = {}
# build.sh puts a LEND_MODE=vouched image into .lake/efi/x64-vouched/.
EFI_SUB = "x64-vouched" if "LEND_MODE=vouched" in os.environ.get("BUILD_EXTRA", "").split() else "x64"


def peer(path, log, stop, unit="rtl_rx", retry=0.0):
    """The receiving units' peer: connects to its stream port, reads the hub's frames (4-byte big-endian
    length, then the frame) and, on an ARP request from 10.0.2.15 for 10.0.2.2, sends the
    decoy and then the reply (each once).  For rtl_d it then sends, in one burst, an ARP
    request for 10.0.2.15, an echo request to 10.0.2.99 (sent to the unit's MAC) and PINGS
    echo requests to 10.0.2.15."""
    s = socket.socket(socket.AF_UNIX)
    for _ in range(600):
        if stop.is_set():
            return
        try:
            s.connect(path)
            break
        except OSError:
            time.sleep(0.1)
    else:
        log.append("peer: no connection to %s" % path)
        return
    s.settimeout(0.5)
    buf, answered = b"", False
    pending_pings, last_retry, retries = {}, 0.0, 0
    loop_src, loop_next, loop_seq = None, 0.0, 0x100
    PEER_STATS.clear()
    PEER_STATS.update(sent=[], answered=[])
    while not stop.is_set():
        if PING_LOOP and loop_src is not None and time.time() >= loop_next:
            g = echo_request(loop_seq, ARP_SPA, loop_src)
            try:
                s.sendall(len(g).to_bytes(4, "big") + g)
            except OSError:
                break
            PEER_STATS["sent"].append(loop_seq)
            loop_seq = loop_seq + 1 if loop_seq < 0xfff0 else 0x100
            loop_next = time.time() + PING_LOOP
        if retry and pending_pings and time.time() - last_retry >= retry and retries < 20:
            # zc-rdu: resend the echo requests not answered yet, as ping does.
            for g in pending_pings.values():
                s.sendall(len(g).to_bytes(4, "big") + g)
            retries += 1
            last_retry = time.time()
            log.append("peer: resent %d echo request(s)" % len(pending_pings))
        try:
            x = s.recv(65536)
        except socket.timeout:
            continue
        except OSError:
            break
        if not x:
            break
        buf += x
        while len(buf) >= 4 and len(buf) >= 4 + int.from_bytes(buf[:4], "big"):
            n = int.from_bytes(buf[:4], "big")
            f, buf = buf[4:4 + n], buf[4 + n:]
            if (PING_LOOP and len(f) > 41 and f[12:14] == b"\x08\x00" and f[23] == 1
                    and f[34] == 0 and int.from_bytes(f[40:42], "big") >= 0x100):
                PEER_STATS["answered"].append(int.from_bytes(f[40:42], "big"))
            if (pending_pings and len(f) > 41 and f[12:14] == b"\x08\x00" and f[23] == 1
                    and f[34] == 0):
                pending_pings.pop(int.from_bytes(f[40:42], "big"), None)
            if (unit in PEER_UNITS and not answered and len(f) >= 42 and f[12:14] == b"\x08\x06"
                    and f[20:22] == b"\x00\x01" and f[28:32] == ARP_SPA and f[38:42] == ARP_TPA):
                src = f[6:12]
                decoy = (b"\xff" * 6 + PEER_MAC + b"\x08\x06" + bytes.fromhex("0001080006040001")
                         + PEER_MAC + PEER_IP + b"\0" * 6 + OTHER_IP)
                reply = (src + PEER_MAC + b"\x08\x06" + bytes.fromhex("0001080006040002")
                         + PEER_MAC + PEER_IP + src + ARP_SPA)
                burst = [decoy, reply]
                if unit in REPLY_UNITS:
                    burst.append(b"\xff" * 6 + PEER_MAC + b"\x08\x06"
                                 + bytes.fromhex("0001080006040001") + PEER_MAC + PEER_IP
                                 + b"\0" * 6 + ARP_SPA)
                    burst.append(echo_request(0, OTHER_IP, src))
                    if unit in RTLP:
                        # (a) a corrupted ICMP checksum (sequence 0x10), (b) a foreign
                        # destination MAC (sequence 0x11).
                        bad = bytearray(echo_request(0x10, ARP_SPA, src))
                        bad[36] ^= 0x5A
                        burst.append(bytes(bad))
                        burst.append(echo_request(0x11, ARP_SPA, FOREIGN_MAC))
                    burst += [echo_request(q, ARP_SPA, src) for q in range(1, PINGS + 1)]
                pings = [g for g in burst if len(g) > 41 and g[23] == 1 and g[34] == 8
                         and g[30:34] == ARP_SPA and g[0:6] == src]
                pending_pings = {int.from_bytes(g[40:42], "big"): g for g in pings}
                last_retry = time.time()
                for g in burst:
                    s.sendall(len(g).to_bytes(4, "big") + g)
                    if PEER_GAP:
                        time.sleep(PEER_GAP)
                answered = True
                log.append("peer: answered the ARP request from %s" % src.hex())
                if PING_LOOP:
                    loop_src, loop_next = src, time.time() + max(PING_LOOP, 1.0)
    s.close()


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


def run(rtldev, qdir, efi, work, unit, smoke, case, wait):
    global PEER_GAP, PING_LOOP
    PING_LOOP = zc_cases.ZC_CASES.get(case, {}).get("ping_loop", 0.0)
    if PING_LOOP:
        PING_LOOP = float(os.environ.get("PING_LOOP", PING_LOOP))
    PEER_GAP = 0.3 if case == "spaced" else zc_cases.ZC_CASES.get(case, {}).get("peer_gap", 0.0)
    if PEER_GAP < 0:
        PEER_GAP = 0.0          # zc-burst, zc-rdu: unpaced on purpose
    elif not PEER_GAP and unit in zc_cases.ZC_UNITS:
        # The zero-copy ring has 4 buffers: a 9-frame back-to-back burst overflows it (correct
        # NIC behaviour); the peer paces its burst (PZ_GAP s, default 0.05).
        PEER_GAP = float(os.environ.get("PZ_GAP", "0.05"))
    d = os.path.join(work, case)
    shutil.rmtree(d, ignore_errors=True)
    os.makedirs(d)
    vars_copy = os.path.join(d, "vars.fd")
    shutil.copy(os.path.join(efi, "fw", "edk2-i386-vars.fd"), vars_copy)
    sock, mon, serial = (os.path.join(d, n) for n in ("s.sock", "mon.sock", "serial.txt"))
    net, pcap = os.path.join(d, "net.sock"), os.path.join(d, "tx.pcap")
    hub = (unit in TX_UNITS or unit in PEER_UNITS) and case != "nopartner"
    psock = os.path.join(d, "peer.sock")
    # AF_UNIX paths hold at most 107 bytes (sun_path is 108 with its NUL): a longer one cannot be
    # bound or connected, and the peer would wait silently while the unit waits for its frames.
    long_socks = [x for x in (sock, mon, net, psock) if len(x.encode()) > 107]
    if long_socks:
        sys.exit("run_qemu_kit: socket path over 107 bytes (use a shorter WORK): %s" % long_socks[0])
    dev = ('{"driver":"vfio-user-pci","bus":"rp1","socket":{"type":"unix","path":"%s"}}'
           % sock)
    opts = ["--mac", MAC] + CASES[case] if case != "negative" else CASES[case]
    if hub:
        opts = opts + ["--net", net]
    qnet = (["-netdev", "stream,id=rtl0,server=on,addr.type=unix,addr.path=" + net,
             "-netdev", "hubport,id=p0,hubid=0,netdev=rtl0",
             "-object", "filter-dump,id=d0,netdev=rtl0,file=" + pcap] if hub else [])
    if hub:
        # A second port on the hub, always: with one port the hub can receive nothing, and
        # QEMU stops reading rtldev's stream after its first frame.  The peer thread drains
        # it (and answers only for PEER_UNITS).
        qnet += ["-netdev", "stream,id=peer,server=on,addr.type=unix,addr.path=" + psock,
                 "-netdev", "hubport,id=p1,hubid=0,netdev=peer"]
    strict = ["--strict"] if zc_cases.ZC_CASES.get(case, {}).get("strict", True) else []
    argv = (["unshare", "-rn", rtldev] + strict + ["--socket", sock] + opts + ["--",
            os.path.join(qdir, "qemu-system-x86_64"), "-M", "q35,memory-backend=m0",
            "-cpu", "max", "-smp", "4",
            "-object", "memory-backend-memfd,id=m0,size=256M,share=on",
            "-device", "intel-iommu,caching-mode=on", "-device", "VGA",
            "-drive", "if=pflash,format=raw,readonly=on,file=" +
            os.path.join(efi, "fw", "edk2-x86_64-code.fd"),
            "-drive", "if=pflash,format=raw,file=" + vars_copy,
            "-L", os.path.join(qdir, "fw"), "-nodefaults", "-nic", "none", "-accel", "tcg",
            "-display", "none", "-serial", "file:" + serial, "-m", "256M",
            "-no-user-config", "-monitor", "unix:%s,server,nowait" % mon,
            "-drive", "if=none,id=esp,format=raw,snapshot=on,file=" +
            os.path.join(efi, EFI_SUB, "esp.img"),
            "-device", "virtio-blk-pci,drive=esp"] + qnet +
            (["-device", "pcie-root-port,id=rp0,chassis=2,slot=2"] if os.environ.get("RTL_BUS2") else []) + ["-device", "pcie-root-port,id=rp1,chassis=1,slot=1", "-device", dev])
    log = open(os.path.join(d, "rtldev.log"), "w")
    p = subprocess.Popen(argv, stdout=log, stderr=subprocess.STDOUT)
    plog, stop = [], threading.Event()
    pt = None
    if hub:
        pt = threading.Thread(target=peer, args=(psock, plog, stop, unit,
                                                 zc_cases.ZC_CASES.get(case, {}).get("peer_retry", 0.0)),
                              daemon=True)
        pt.start()
    t0 = time.time()
    while time.time() - t0 < wait and p.poll() is None:
        time.sleep(1)
        if os.path.exists(serial):
            raw = open(serial, "rb").read()
            if b"scc_rt_exit_process: status" in raw or PANIC.encode() in raw:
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
    stop.set()
    if pt is not None:
        pt.join(5)
    log.close()
    open(os.path.join(d, "status"), "w").write("%d\n" % status)
    data = open(serial, "rb").read() if os.path.exists(serial) else b""
    rlog = open(os.path.join(d, "rtldev.log"), errors="replace").read()
    framed, text, out, ustatus, ferr = unit_output(data, smoke)
    lines, want_status = expected(unit, case)
    bad = []
    if hub and any(l.startswith("peer: no connection") for l in plog):
        # Without the peer no frame reaches the unit: whatever else failed, say this first.
        bad.append("the peer could not connect to its stream port")
    zkind = zc_cases.ZC_CASES[case]["kind"] if case in zc_cases.ZC_CASES else None
    if zkind is not None and os.environ.get("ZC_EXPECT") == "nosucc":
        zkind = "nosucc"
    zinfo = []
    if zkind is not None:
        bad, zinfo = zc_cases.zc_verdict(case, out, ustatus, text, rlog,
                                         lines_match(out, lines) and ustatus == want_status,
                                         unit in RTLPI)
        if PING_LOOP and zkind != "nosucc":
            pb, pi = zc_cases.pingloop_verdict(out, PEER_STATS)
            bad += pb
            zinfo += pi
    elif not lines_match(out, lines) or ustatus != want_status:
        r = REFUSED.search(text)
        if r is not None:
            bad.append("the unit refused its start block (runtime: version %s, 0x%s words) "
                       "before setup ran" % (r.group(1), r.group(2)))
        else:
            bad.append("the unit's output or exit status is not the expected one")
    if ferr:
        bad.append("frame errors: " + "; ".join(ferr))
    if framed and zkind in (None, "pass") and re.search(r"scc_rt_exit_process: status %x\b" % want_status, text) is None:
        bad.append("no kernel exit line for status %x" % want_status)
    cap = []
    if hub and case != "negative" and zkind in (None, "pass"):
        cok, cap = capture_check(pcap, MAC, unit)
        if not cok:
            bad.append("capture")
    if unit == "rtl_pz":
        # rtl_pz's sources: zc/rtl_pz/ next to this file, or ZC_SRC=path[:path...] (other sources,
        # e.g. a mutant's).
        here = os.path.dirname(os.path.abspath(__file__))
        srcs = [x for x in os.environ.get("ZC_SRC", "").split(":") if x] or [
            os.path.join(here, "zc", "rtl_pz", "RtlZcCore.u"), os.path.join(here, "DevFrame.u")]
        lok, lls = no_tx_load(srcs)
        cap = cap + lls
        if not lok:
            bad.append("a load from the TX buffers in the source")
    elif unit == "rtl_echo2" or unit in RTLP:
        here = os.path.dirname(os.path.abspath(__file__))
        # rtl_pi's and rtl_pzi's sources are in zc/<unit>/ (zc/README.md).
        src = (os.path.join("zc", unit, "RtlZcCore.u" if unit == "rtl_pzi" else unit + ".u")
               if unit in RTLPI else "rtl_p.u" if unit in RTLP else "rtl_echo2.u")
        lok, lls = no_tx_load([os.path.join(here, src),
                               os.path.join(here, "DevFrame.u")])
        cap = cap + lls
        if not lok:
            bad.append("a load from the TX buffers in the source")
    if (unit in RTLPI or unit in zc_cases.ZC_UNITS) and "devmem:" in text:
        want = "vouched" if EFI_SUB == "x64-vouched" else "enforced"
        modes = set(re.findall(r"lend mode (\w+)", text))
        cap = cap + ["lend mode: %s (want %s)" % (",".join(sorted(modes)) or "none", want)]
        if modes != {want}:
            bad.append("lend mode %s, want %s" % (modes, want))
    if unit in RTLPI and zkind != "nosucc":
        sm = re.search(r"summary irqs=(\d+)", rlog)
        km = re.findall(r"^irq: rtl8168 MSI-X, vector [0-9a-f]+: interrupts taken ([0-9a-f]+)(?:, pending at exit [0-9a-f]+)?\s*$", text, re.M)
        sent = int(sm.group(1)) if sm else None
        taken = int(km[-1], 16) if km else None
        # zc cases inject or hold interrupts, so two messages may meet in one pending vector (the
        # APIC's IRR bit): a bound, not equality (the counters assert bounds).
        zb = zkind is not None
        cap = cap + ["interrupts: rtldev sent %s, kernel taken %s (want %s)"
                     % (sent, taken, "1 <= taken <= sent + 1" if zb else "sent + 1")]
        if sent is None or taken is None or (taken != sent + 1 if not zb else not 1 <= taken <= sent + 1):
            bad.append("interrupt count: kernel taken %s, rtldev sent %s" % (taken, sent))
        if sent is not None and sent < 1:
            bad.append("rtldev sent no interrupt")
        if case == "spaced" and (sent is None or sent < PINGS + 1):
            bad.append("spaced: rtldev sent %s interrupts, want >= %d (one per spaced frame)" % (sent, PINGS + 1))
        # park's counter (kernel, hex): returns to the unit; must not exceed the interrupts taken
        # (a park that returned without a wake would push it toward serve's round count).  The
        # "spurious wakes" count is the timer's HLT exits while parked: not checked.
        pm = re.findall(r"^park: calls ([0-9a-f]+), spurious wakes ([0-9a-f]+)\s*$", text, re.M)
        calls = int(pm[-1][0], 16) if pm else None
        cap = cap + ["park: calls %s (want 1 <= calls <= taken %s)" % (calls, taken)]
        if calls is None or taken is None or not 1 <= calls <= taken:
            bad.append("park calls %s not in [1, taken %s]" % (calls, taken))
    if case == "dropbusy" and "TxPoll dropped" not in rlog:
        bad.append("rtldev dropped no TxPoll (the case did not test the kick on TxOK)")
    if status == 3 or "REFUSED" in rlog or "strict violation" in rlog:
        bad.append("rtldev refused an access (exit status %d)" % status)
    print("=== %s %s: rtldev %s" % (unit, case, " ".join(strict + opts)))
    for l in text.splitlines():
        if l.startswith(("start block at", "rtl8168:", "pci: bus mastering", "devmem:")):
            print("  kernel: " + l.strip())
    print("  unit output (%s):" % ("frames" if framed else "text"))
    print("\n".join("    " + l for l in out.splitlines()))
    print("  unit exit status: %s" % ("none" if ustatus is None else "%d" % ustatus))
    for l in zinfo + cap + plog:
        print("  " + l)
    for l in rlog.splitlines():
        if re.search(r"listening on|REFUSED|refuse|link up|link down|violation|summary|net|rx-rewrite|TxPoll dropped|txpoll-drop-busy|tx-race|tx-hold|tx-noirq|irq-at|rx-race|coalesce|rx-slot-check:", l):
            print("  rtldev: " + l)
    print("  rtldev exit status: %d" % status)
    print("%s %s: %s%s" % (unit, case, "PASS" if not bad else "FAIL",
                           "" if not bad else " (" + "; ".join(bad) + ")"))
    if case == "negative":
        # A sound control fails because of the MAC lines alone: the unit ran to its exit
        # status and printed the MAC it read, which is not the expected one.
        m = BAD_MAC.replace(":", "")
        shaped = (ustatus is not None and
                  re.search(r"^mac %s\neri %s$" % (m, m), out, re.M) is not None)
        return "fail" if shaped else "broken"
    return "pass" if not bad else "fail"


def main():
    args = sys.argv[1:]
    if len(args) < 4:
        sys.exit(__doc__)
    rtldev, qdir, efi, work = args[:4]
    args = args[4:]
    opt = {"--wait": "120", "--nopartner-wait": "3600", "--unit": "rtl_a", "--smoke": "",
           "--my-ip": "10.0.2.15", "--peer-ip": "10.0.2.2"}
    for k in list(opt):
        if k in args:
            i = args.index(k)
            opt[k] = args[i + 1]
            del args[i:i + 2]
    unit = opt["--unit"]
    if unit not in UNIT_CASES:
        sys.exit("run_qemu: unknown unit %s" % unit)
    if (opt["--my-ip"], opt["--peer-ip"]) != ("10.0.2.15", "10.0.2.2") and unit not in RTLP:
        sys.exit("run_qemu: --my-ip and --peer-ip are for rtl_p and rtl_ps")
    set_ips(opt["--my-ip"], opt["--peer-ip"])
    smoke = load_smoke(opt["--smoke"])
    cases = args or UNIT_CASES[unit]
    for c in cases:
        if c not in UNIT_CASES[unit]:
            sys.exit("run_qemu: unknown case %s for %s" % (c, unit))
    ok = True
    for c in cases:
        w = float(opt["--nopartner-wait"] if c == "nopartner" else opt["--wait"])
        r = run(rtldev, qdir, efi, work, unit, smoke, c, w)
        if c == "negative":
            print("negative control: %s" % (
                "FAILED as it must (the unit printed mac/eri %s)" % BAD_MAC if r == "fail"
                else "BROKEN: the run did not fail on the MAC lines alone"))
            ok = ok and r == "fail"
        else:
            ok = ok and r == "pass"
    print("%s: %s" % (unit, "PASS" if ok else "FAIL"))
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
