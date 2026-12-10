"""Test cases for the zero-copy units rtl_pz (polled wait) and rtl_pzi (park + handler).

Imported by run_qemu_kit.py; rtl_pi (copying, park + handler) runs most of them too. Each case
is rtldev options plus a verdict kind:
  pass     the unit's exact expected lines (rtl_pi's, or <unit>.expect next to this file when it
           exists: one line per line, "re:" lines are regular expressions), exit status 0.
  relaxed  frames may be dropped by the case (ring full): exit status 0 and a "count " line; the
           exact lines are not compared.
  nosucc   the unit must NOT report success: no exit 0 with a "count " line and a kernel exit 0.
           rtl_pzi parks for good (no exit by the harness timeout); rtl_pz's polled wait may run
           out of its read budget instead ("timeout tx own", status 52). A timeout alone also
           matches a broken build, so every such case names a trigger counter in rtldev's summary
           that shows the trigger happened, and the unit must have reached link up.
Every case also names the rtldev summary counters it asserts ("checks": regex, predicate, text).

These units use the fixed RTL8168 start package (a bring-up exception, zc/README.md).
"""
import re

ZC_UNITS = ("rtl_pz", "rtl_pzi")

EDGE_OFF = ["--irq-unmask-edge", "off"]


def _n(rx, k=1):
    return rx, k


# (regex over rtldev.log, group -> int predicate, description)
def _ge(rx, lo, what):
    return (rx, lambda g: int(g[0]) >= lo, what)


def _eq(rx, v, what):
    return (rx, lambda g: int(g[0]) == v, what)


ZC_CASES = {
    # Base, both interrupt edge modes.
    "zc-edge-off": dict(opts=EDGE_OFF, kind="pass"),
    "zc-edge-on": dict(opts=["--irq-unmask-edge", "on"], kind="pass"),
    # Spaced pings (the board's 1 ping/s pattern, shortened): the peer sleeps between echo
    # requests, so every ping is its own wake.
    "zc-spaced": dict(opts=EDGE_OFF, kind="pass", peer_gap=0.3),
    # Every TX pass held and run inside the unit's next IntrStatus write, after the w1c:
    # TxOK pending right after the acknowledge. Must pass.
    "zc-txrace": dict(opts=EDGE_OFF + ["--tx-race", "1"], kind="pass",
                      checks=[_ge(r"tx-race every 1: \d+ TX pass\(es\), (\d+) inside", 1,
                                  "TX passes run inside an IntrStatus write")]),
    # The held TX pass runs inside the IntrStatus write BEFORE the w1c: an ack of the
    # whole mask clears TxOK, so the scan must find the completion by the descriptor. A unit
    # that acks after its scan (a mutant) must hang here.
    "zc-txrace-pre": dict(opts=EDGE_OFF + ["--tx-race", "1:1000000:pre"], kind="pass", peer_gap=0.3,
                          checks=[_ge(r"tx-race every 1: \d+ TX pass\(es\), (\d+) inside", 1,
                                      "TX passes run inside an IntrStatus write (before the w1c)")]),
    # A frame written inside the IntrStatus write BEFORE the w1c, edge off. Ack-all
    # (0x3f) passes; an ack of "value read & mask" leaves RxOK pending, no new message: hang.
    # Spaced, a held frame is released only by an acknowledge without RxOK, i.e. a TX wake: hold
    # frame 8 (ping 2; the burst is decoy, ARP reply, ARP request, echo to another address, bad
    # checksum, foreign MAC, pings 1-3) and delay every TX pass 450 ms (> the 0.3 s gap), so
    # ping 1's TxOK wake comes while ping 2 is held (with "every 2" the first held frame, the ARP reply, follows
    # no send: nothing woke the unit, the frames went late).
    "zc-rxrace-pre": dict(opts=EDGE_OFF + ["--rx-race", "8:2000000:pre", "--tx-hold", "450000"],
                          kind="pass", peer_gap=0.3,
                          checks=[_ge(r"rx-race every 8: (\d+) inside", 1,
                                      "frames written inside an IntrStatus write (before the w1c)")]),
    # The two cases above space the peer's frames 0.3 s apart (as zc-spaced): every later frame then
    # needs its own message, so a stale pending bit (value-ack) leaves the unit asleep. With a burst
    # the frames are already in the ring and the mutant finishes anyway.
    # Synthetic: TxErr set between the unit's 2nd wake read (a read returning a masked bit)
    # and its ack (never the bit the read returned). Edge off only.
    "zc-ackhaz": dict(opts=EDGE_OFF + ["--irq-at", "p0x3e:2:0x08"], kind="pass", peer_gap=0.3,
                      checks=[_eq(r"irq-at p0x3e:2:0x0008: \d+ matching access\(es\), fired (\d+)", 1,
                                  "TxErr fired between the wake read and the ack")]),
    # RxOK twin after the w1c, and coalescing.
    "zc-rxrace": dict(opts=EDGE_OFF + ["--rx-race", "1"], kind="pass",
                      checks=[_ge(r"rx-race every 1: (\d+) inside", 1, "frames inside the IntrStatus write")]),
    "zc-coalesce": dict(opts=EDGE_OFF + ["--coalesce", "2:2000"], kind="pass",
                        checks=[_ge(r"coalesce 2:2000: (\d+) held message", 1, "held messages sent")]),
    # Receive during a pending send: every TX pass waits 200 ms, the peer's burst lands in the
    # ring meanwhile; at most one send pending, all answered after.
    "zc-txhold": dict(opts=EDGE_OFF + ["--tx-hold", "200000"], kind="pass",
                      checks=[_ge(r"tx-hold us: (\d+) TX pass\(es\) held", 3, "TX passes held")]),
    # Send-complete interrupt suppressed: no success.
    # TxOK suppressed AND the completion delayed 200 ms, so the unit's scans cannot see it done
    # before they run out of other work (with an immediate completion every scan finds it by the
    # descriptor and no TxOK is ever needed: such a run passed with 5 TxOKs suppressed).
    "zc-txnoirq": dict(opts=EDGE_OFF + ["--tx-noirq", "--tx-hold", "200000"], kind="nosucc",
                       checks=[_ge(r"tx-noirq: (\d+) TxOK\(s\) suppressed", 1, "TxOKs suppressed")]),
    "zc-txnever": dict(opts=EDGE_OFF + ["--tx-hold", "never"], kind="nosucc",
                       checks=[_ge(r"tx-hold never: (\d+) TX pass\(es\) held", 1, "TX passes held for ever"),
                               (r"(held TX pass dropped by the reset)", lambda g: True,
                                "the held pass was still held when QEMU ended (dropped by the reset)")]),
    # Error-bit wakes. (a) synthetic RxErr on the 3rd wake read and RxDescUnavail at the 4th
    # IntrStatus write: extra wakes with no progress, the ping still answered.
    "zc-errwake": dict(opts=EDGE_OFF + ["--irq-at", "p0x3e:3:0x02", "--irq-at", "w0x3e:4:0x10"],
                       kind="pass",
                       checks=[_eq(r"irq-at p0x3e:3:0x0002: \d+ matching access\(es\), fired (\d+)", 1,
                                   "RxErr fired"),
                               _eq(r"irq-at w0x3e:4:0x0010: \d+ matching access\(es\), fired (\d+)", 1,
                                   "RxDescUnavail fired")]),
    # (b) real RxDescUnavail: TX held 300 ms while the peer's burst (8 frames) overfills the
    # K-buffer ring; rtldev drops, counts and raises RxOverflow (0x10). The unit must wake and
    # finish; fewer replies, so exact lines are not compared.
    # Unpaced (the 9-frame burst overflows K=4); the peer resends unanswered echo requests every
    # 1 s (as ping does): pass = every echo answered after the overflow.
    "zc-rdu": dict(opts=EDGE_OFF + ["--tx-hold", "300000"], kind="relaxed", peer_retry=1.0,
                   peer_gap=-1,
                   checks=[_ge(r"tx-hold us: (\d+) TX pass\(es\) held", 1, "TX passes held")]),
    # Overflow recovery without a held send: the unpaced 9-frame burst overflows the 4-buffer
    # ring (RxOverflow), the peer's retries come 1 s later and must all be answered.
    # zc-pingloop, the board-constant twin: the unit built with the board's constants (IPs, its
    # wake budget SERVE_POLLS, MAX_REPLIES 1000); the peer pings every PING_LOOP s (default 0.7)
    # until the unit ends. Pass: exit 0 with the kernel's exit line, a "serve 00000000" line
    # (the budget ran out, not MAX_REPLIES), every loop echo answered except at most one in
    # flight at the end, and a "drain" line if one was. Run with MY_IP/PEER_IP = the board's.
    "zc-pingloop": dict(opts=EDGE_OFF, kind="pingloop", ping_loop=0.7),
    # The same with rtldev's --rdu-relatch: RxOverflow (0x10) is latched again after every
    # acknowledge while RE is on and the receive descriptor is the driver's, as on the board. A
    # unit that turns RE on before it arms its ring and has 0x10 in IntrMask takes one interrupt
    # per acknowledge until the ring is armed (the board's storm); with 0x10 out of IntrMask the
    # re-latches raise no message. rtldev's count of re-latches that found 0x10 in IntrMask is
    # the verdict (not the interrupt total, which depends on how long the link wait lasts).
    # A unit that turns RE on before its ring is armed: re-latches >= 1, none with 0x10
    # unmasked. The unit's "wait" line gives the link wait's wakes (about the unmasked
    # re-latches + 4). No unit on the line does this any more (rtl_pzi arms its ring before RE
    # since the RE-order fix), so no unit's list runs it; it is kept for a unit that does.
    "zc-pingloop-rdu": dict(opts=EDGE_OFF + ["--rdu-relatch"], kind="pingloop", ping_loop=0.7,
                            out_info=[r"^wait [0-9a-f]+ [0-9a-f]+$"],
                            checks=[_ge(r"rdu-relatch: (\d+) re-latch", 1,
                                        "RxOverflow latched again (RE on with an unarmed ring)"),
                                    _eq(r"rdu-relatch: \d+ re-latch\(es\), (\d+) with", 0,
                                        "no re-latch with RxOverflow in IntrMask (no storm)")]),
    # Units that arm their ring before RE (rtl_pi, rtl_pzi): no re-latch at all.
    "zc-pingloop-rdu-ctl": dict(opts=EDGE_OFF + ["--rdu-relatch"], kind="pingloop", ping_loop=0.7,
                                checks=[_eq(r"rdu-relatch: (\d+) re-latch", 0,
                                            "no re-latch (the ring is armed before RE)")]),
    "zc-burst": dict(opts=EDGE_OFF, kind="relaxed", peer_retry=1.0, peer_gap=-1),
    # Leak at runtime. Run the control text and the leak mutant (one extra buffer lent at fill,
    # its token dropped: accepted by the affine checker) with the same case; the kernel's
    # "devmem: lendable buffers at the unit's end: N, lent L (vouched V), ..." line (hex)
    # must show L = ZC_LENT (env, decimal; the control's count, or one more for the leak).
    "zc-lent": dict(opts=EDGE_OFF, kind="pass", lent_env="ZC_LENT"),
    # Zero-copy evidence: rtldev looks every TX frame's buffer up among the RX
    # slots' last delivered buffers. Pass: the ARP reply and the 3 echo replies come from RX
    # slots (>= 4), the unit's ARP request from a non-RX buffer (>= 1), none sent from a slot
    # that is armed again. ro: the device's write access to each TX buffer is probed and
    # reported (enforced mode: devMapO's mapping should be read-only; ZC_RO=1 asserts it).
    "zc-zerocopy": dict(opts=EDGE_OFF + ["--zc-check=ro"], kind="pass", ro_env="ZC_RO",
                        checks=[_eq(r"zc-check: (\d+) TX frame\(s\) from an rx slot", 4,
                                    "every reply (ARP reply + 3 echo replies) sent from an RX slot"),
                                _eq(r"zc-check: \d+ TX frame\(s\) from an rx slot, (\d+) from non-rx", 1,
                                    "only the ARP request from a non-RX buffer"),
                                _eq(r"zc-check: .*, (\d+) while armed", 0, "sends from an armed slot")]),
    # The same probe on rtl_pi (copying): a control that must show NO send from an RX slot.
    "zc-copyctl": dict(opts=EDGE_OFF + ["--zc-check"], kind="pass",
                       checks=[_eq(r"zc-check: (\d+) TX frame\(s\) from an rx slot", 0,
                                   "no send from an RX slot (a copying unit)"),
                               _ge(r"zc-check: \d+ TX frame\(s\) from an rx slot, (\d+) from non-rx", 5,
                                   "all sends from non-RX buffers")]),
    # A status bit latched before the IntrMask unmask (the PHY reset's LinkChg), edge off: no
    # message for it, so the unit must ack-all before its first park. Teeth: an rtl_pzi
    # with no ack before the first wait must hang (ZC_EXPECT=nosucc).
    "zc-prelatched": dict(opts=EDGE_OFF, kind="pass",
                          checks=[_ge(r"unmask-latched: (\d+) unmask", 1,
                                      "an unmask with a status bit already pending (edge off)")]),
    # Serve budget running out with a send pending: build the unit with a small
    # budget (SERVE_POLLS=9) and hold every TX pass 300 ms so a send is pending when n runs out;
    # spaced peer. Pass: exit 0, the unit's "drain" line printed, no "timeout" line; not every echo
    # is answered (the budget ends serve).
    "zc-budget": dict(opts=EDGE_OFF + ["--tx-hold", "300000"], kind="relaxed", peer_gap=0.3,
                      all_echoes=False,
                      out_checks=[(r"^drain\b", True, "the drain path ran (send pending at n = 0)"),
                                  (r"^timeout", False, "no timeout line")],
                      checks=[_ge(r"tx-hold us: (\d+) TX pass\(es\) held", 1, "TX passes held")]),
    # The drain's other exit: budget text (SERVE_POLLS=9), no TX pass ever
    # completes. Polled rtl_pz: "drain", then "timeout tx own", status 52; the pending buffer is
    # NOT lent back (rtldev --zc-check: 0 sends from an armed slot); devmem at exit:
    # lent 3, handed out 1 (run with ZC_LENT=3 ZC_HANDED=1).
    # Parked rtl_pzi cannot reach 52 here: with no event its drain parks for good (no timer).
    "zc-drain-never": dict(opts=EDGE_OFF + ["--tx-hold", "never", "--zc-check"], kind="status",
                           want_status=52, lent_env="ZC_LENT",
                           out_checks=[(r"^drain\b", True, "the drain path ran"),
                                       (r"^timeout tx own", True, "timeout tx own printed")],
                           checks=[_eq(r"zc-check: .*, (\d+) while armed", 0,
                                       "no send from a re-armed slot")]),
    # rtldev's M6 check only (buffers go back into their own slot, so M1 is by design): lax rtldev.
    "zc-slotcheck": dict(opts=EDGE_OFF + ["--rx-slot-check"], kind="pass", strict=False,
                         checks=[_eq(r"rx-slot-check: \d+ descriptor\(s\) checked, M1 \d+, M6 (\d+)", 0,
                                     "M6 findings")]),
}

# The cases per unit (rtl_pzi in both lend modes). rtl_pi (copying, interrupt-driven) gets the
# lost-wake cases too.
# The harness's own edge-off/edge-on/spaced cases stay; these are added to each unit's list.
ZC_UNIT_CASES = {
    "rtl_pzi": ["zc-txrace", "zc-txrace-pre", "zc-rxrace-pre", "zc-ackhaz", "zc-txnoirq",
                "zc-txnever", "zc-rxrace", "zc-coalesce", "zc-txhold", "zc-errwake", "zc-rdu",
                "zc-burst", "zc-slotcheck", "zc-lent", "zc-zerocopy", "zc-prelatched", "zc-budget", "zc-pingloop",
                "zc-pingloop-rdu-ctl"],
    "rtl_pi": ["zc-txrace", "zc-txrace-pre", "zc-rxrace-pre", "zc-ackhaz", "zc-txnoirq",
               "zc-txnever", "zc-errwake", "zc-copyctl", "zc-prelatched", "zc-budget", "zc-pingloop",
               "zc-pingloop-rdu-ctl"],
    "rtl_pz": ["edge-off", "edge-on", "spaced", "zc-txnoirq", "zc-txnever", "zc-txrace",
               "zc-txrace-pre", "zc-rxrace-pre", "zc-txhold", "zc-rdu", "zc-burst", "zc-slotcheck",
               "zc-lent", "zc-zerocopy", "zc-budget", "zc-drain-never"],
}


def zc_checks(case, rlog):
    """The case's rtldev counter assertions: (bad list, info lines)."""
    bad, info = [], []
    for rx, pred, what in ZC_CASES[case].get("checks", []):
        m = re.search(rx, rlog)
        ok = m is not None and pred(m.groups())
        info.append("check %s: %s (%s)" % (what, m.group(0) if m else "no summary line", "ok" if ok else "FAIL"))
        if not ok:
            bad.append("counter check failed: " + what)
    return bad, info


def zc_success(out, ustatus, text):
    return (ustatus == 0 and re.search(r"^count ", out, re.M) is not None
            and re.search(r"scc_rt_exit_process: status 0\b", text) is not None)


def pingloop_verdict(out, stats):
    """zc-pingloop: (bad, info) from the unit's output and the peer's sent/answered lists."""
    bad, info = [], []
    sent, ans = stats.get("sent", []), set(stats.get("answered", []))
    miss = [q for q in sent if q not in ans]
    # The unit's own "tx echo SEQ" lines: each must be one the loop sent (or the burst's 1..3).
    tx = [int(x, 16) for x in re.findall(r"^tx echo ([0-9a-f]{4})$", out, re.M)]
    stray = [q for q in tx if q >= 0x100 and q not in sent]
    # "serve N" is printed only when the wake budget runs out ("tx done" ends at MAX_REPLIES).
    sm = re.search(r"^serve ([0-9a-f]+)$", out, re.M)
    serve = sm is not None
    drain = re.search(r"^drain\b", out, re.M) is not None
    info.append("ping-loop: sent %d, answered %d, unanswered %s; unit tx echo lines %d; "
                "serve line %s; drain line %s" % (len(sent), len(ans), [hex(q) for q in miss[:8]],
                                                       len(tx), sm.group(0) if serve else "none",
                                                       "yes" if drain else "no"))
    if len(sent) < 2:
        bad.append("ping-loop: the peer sent %d loop echo(es) (the loop did not run)" % len(sent))
    if not serve:
        bad.append("ping-loop: no \"serve\" line (the wake budget did not run out)")
    # The loop peer keeps sending until it sees the unit's exit; echoes it sends after the unit's
    # serve has ended are not answered.  So the unanswered echoes must be a tail of what was sent
    # (no gap before an answered one), and short (the peer's period against the end's printing).
    if miss and (miss != sent[len(sent) - len(miss):] or len(miss) > 4):
        bad.append("ping-loop: unanswered echoes are not a short tail of the loop: %s"
                   % [hex(q) for q in miss])
    if stray:
        bad.append("ping-loop: tx echo for sequence numbers never sent: %s" % stray)
    loop_tx = [q for q in tx if q >= 0x100]
    info.append("ping-loop: unit tx echo lines for loop echoes %d, peer answered %d"
                % (len(loop_tx), len(ans)))
    if len(set(loop_tx)) != len(loop_tx) or set(loop_tx) != ans:
        bad.append("ping-loop: the unit's loop tx echo lines (%d, %d distinct) are not exactly the "
                   "echoes the peer got answered (%d)" % (len(loop_tx), len(set(loop_tx)), len(ans)))
    return bad, info


def zc_verdict(case, out, ustatus, text, rlog, lines_ok, parks=False):
    """Replaces the exact-lines verdict for zero-copy cases: (bad list, info lines)."""
    import os
    kind = ZC_CASES[case]["kind"]
    if os.environ.get("ZC_EXPECT") == "nosucc":
        # A mutant text (e.g. the ack-value mutant for zc-rxrace-pre): the case must NOT end in success,
        # and its trigger counter must still show the trigger happened.
        kind = "nosucc"
    bad, info = zc_checks(case, rlog)
    if kind == "pass" and not lines_ok:
        bad.append("the unit's output or exit status is not the expected one")
    elif kind == "status":
        want = ZC_CASES[case]["want_status"]
        if ustatus != want:
            bad.append("unit exit status %s, want %d" % (ustatus, want))
    elif kind == "relaxed":
        m = re.search(r"summary irqs=\d+ refusals=\d+ link=\d tx=\d+ rx=(\d+)/(\d+)", rlog)
        info.append("frames: %s" % (m.group(0) if m else "no summary"))
        if not zc_success(out, ustatus, text):
            bad.append("no success (exit 0 + count line + kernel exit 0)")
        # Every echo request answered in the end (after the overflow and the peer's retries).
        missing = [q for q in range(1, 4) if re.search(r"^tx echo %04x$" % q, out, re.M) is None]
        if not ZC_CASES[case].get("all_echoes", True):
            missing = []
        if missing:
            bad.append("echo requests never answered: %s" % missing)
        if ZC_CASES[case].get("peer_gap") == -1:
            nov = len(re.findall(r"RxOverflow", rlog))
            info.append("rtldev RxOverflow drops: %d (want >= 1: the burst overflowed the ring)" % nov)
            if nov < 1:
                bad.append("no RxOverflow: the case did not overflow the ring")
    elif kind == "pingloop":
        if ustatus != 0 or re.search(r"scc_rt_exit_process: status 0\b", text) is None:
            bad.append("unit exit status %s (want 0 with the kernel's exit line)" % ustatus)
    elif kind == "nosucc":
        if zc_success(out, ustatus, text):
            bad.append("the unit reported success (it must not: the send never completes)")
        if re.search(r"^link up ", out, re.M) is None:
            bad.append("the unit did not reach link up (the trigger was not exercised)")
        info.append("no-success verdict: %s" % ("parked to the timeout (no exit status)" if ustatus is None
                                                 else "ended with status %d" % ustatus))
    if ZC_CASES[case].get("ro_env"):
        # The ro probe is refused inside rtldev (libvfio-user's check of the DMA region's prot,
        # which QEMU registered from the vIOMMU entry); no DMA reaches QEMU, so no DMAR fault:
        # the kernel's "dmar: faults at the unit's end: 0" must still hold.
        fm = re.search(r"dmar: faults at the unit's end: ([0-9a-f]+)", text)
        info.append("dmar faults at end: %s" % (fm.group(1) if fm else "no line"))
        if fm is None or int(fm.group(1), 16) != 0:
            bad.append("dmar faults at the unit's end not 0")
    re_ = ZC_CASES[case].get("ro_env")
    if re_:
        import os
        m = re.search(r"zc-check ro: (\d+) read-only, (\d+) writable", rlog)
        info.append("tx buffer device access: %s" % (m.group(0) if m else "no ro line"))
        # Per frame: every buffer sent from an RX slot (lent, enforced) must be read-only for the
        # device; the unit's own TX buffer (the ARP request, not lent) may be writable.
        ev = re.findall(r"zc: tx desc (\d+) (from rx slot \d+|from non-rx buffer)[^\n]*\n"
                        r"[^\n]*zc: tx desc \1 buffer 0x[0-9a-f]+ is (read-only|writable)", rlog)
        rx_ro = sum(1 for _, k, a in ev if k.startswith("from rx") and a == "read-only")
        rx_w = sum(1 for _, k, a in ev if k.startswith("from rx") and a == "writable")
        info.append("rx-slot sends read-only %d, writable %d (the non-rx ARP request not asserted)"
                    % (rx_ro, rx_w))
        if os.environ.get(re_) == "1" and (m is None or rx_w != 0 or rx_ro < 4):
            bad.append("sends from RX slots not all read-only for the device (%s=1)" % re_)
    for rx in ZC_CASES[case].get("out_info", []):
        m = re.search(rx, out, re.M)
        info.append("unit output: %s" % (m.group(0) if m else "no line for " + rx))
    for rx, want, what in ZC_CASES[case].get("out_checks", []):
        hit = re.search(rx, out, re.M) is not None
        info.append("unit output %s: %s" % (what, "ok" if hit == want else "FAIL"))
        if hit != want:
            bad.append("unit output: " + what)
    le = ZC_CASES[case].get("lent_env")
    if le:
        import os
        want = os.environ.get(le)
        if want is None:
            info.append("lent at exit: not asserted (%s not set)" % le)
        m = re.search(r"devmem: lendable buffers at the unit's end: ([0-9a-f]+), lent ([0-9a-f]+) "
                      r"\(vouched ([0-9a-f]+)\)", text)
        got = int(m.group(2), 16) if m else None
        ok = want is None or got == int(want)
        info.append("lent at exit: %s (want %s; line: %s) %s" % (got, want, m.group(0) if m else "none",
                                                                 "ok" if ok else "FAIL"))
        if not ok:
            bad.append("lent at exit %s, want %s" % (got, want))
        wh = os.environ.get("ZC_HANDED")
        hm = re.search(r"handed out ([0-9a-f]+)", text)
        if wh is not None:
            gh = int(hm.group(1), 16) if hm else None
            info.append("handed out at exit: %s (want %s)" % (gh, wh))
            if gh != int(wh):
                bad.append("handed out at exit %s, want %s" % (gh, wh))
    if parks and kind in ("pass", "relaxed"):
        # The kernel's park counter (hex) is bounded by the interrupts taken (hex);
        # a park that returned without blocking would push it toward the round count. The
        # spurious count (timer HLT exits) is not a verdict.
        pm = re.search(r"^park: calls ([0-9a-f]+), spurious wakes [0-9a-f]+", text, re.M)
        km = re.findall(r"interrupts taken ([0-9a-f]+)", text)
        pc = int(pm.group(1), 16) if pm else None
        tk = int(km[-1], 16) if km else None
        ok = pc is not None and tk is not None and 1 <= pc <= tk
        info.append("parks: %s calls, %s interrupts taken (want 1 <= calls <= taken; hex in the "
                    "kernel line) %s" % (pc, tk, "ok" if ok else "FAIL"))
        if not ok:
            bad.append("park bound: calls %s, taken %s" % (pc, tk))
    return bad, [l for l in info if l]
