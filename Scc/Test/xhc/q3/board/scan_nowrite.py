#!/usr/bin/env python3
"""Checks that the storage unit has no write path: every bulk-only command it can send is a read.

Usage: scan_nowrite.py UNIT.u [TEXT.s]

UNIT.u is the unit's source (xhc_q3.u, or the board copy xhc_q3_bu6.u with its knobs on); TEXT.s,
if given, is scc's text for it (build_units.sh's SCC cross-check ties bu6_x64.s to that source).
The unit sends a command only by writing a CBW (signature 43425355h) and putting it on the bulk OUT
ring. The checks:
  C1 the signature is stored in exactly two functions, mscCmd and q8Cbw, as dword 128 of the device
     block (the CBW), and appears nowhere else in the code (no other spelling, no hex form);
  C2 the CBW's dwords 128-135 are stored only by those two functions;
  C3 the direction: mscCmd sets bmCBWFlags to 80h (IN) when the data length is above 0, else 0 (no
     data stage); q8Cbw always 80h;
  C4 the opcode (byte 15 of the CBW, the low byte of c0): every call of mscCmd passes a literal of
     the allowed set, or fCmd's c0 = fCdb0(lba), whose low byte is the literal 28h (the other terms
     are shifted left by 16 and 24); q8Cbw's c0 is the literal 28h;
  C5 the bulk OUT ring (ring offset 0) only ever gets the 31-byte CBW: every putB onto it is the
     CBW's (buffer da + 512, length 31); data stages go on the IN ring (offset 64) only;
  C6 TEXT.s: the signature's immediate occurs exactly twice (one per CBW builder), each as a mov.
Allowed opcodes: 00h TEST UNIT READY, 03h REQUEST SENSE, 12h INQUIRY, 25h READ CAPACITY(10),
28h READ(10). Prints one line per check and the command table; exit 0 if every check holds, 1 if not.
"""
import re
import sys

ALLOWED = {0: "TEST UNIT READY", 3: "REQUEST SENSE", 18: "INQUIRY", 37: "READ CAPACITY(10)", 40: "READ(10)"}
SIG = 1128420181


def main():
    if len(sys.argv) not in (2, 3):
        print("usage: scan_nowrite.py UNIT.u [TEXT.s]", file=sys.stderr)
        return 2
    lines = open(sys.argv[1]).read().split("\n")
    code = []  # (line number, function, text without a trailing comment)
    fn = None
    for i, l in enumerate(lines, 1):
        m = re.match(r"^def ([A-Za-z0-9_]+)", l)
        if m:
            fn = m.group(1)
        if l.lstrip().startswith("--"):
            continue
        code.append((i, fn, l.split(" -- ")[0]))
    bad = []

    # C1
    sig_fns = sorted({f for _, f, t in code if re.search(r"st32\{g\}\(dm, nb, 128, %d\)" % SIG, t)})
    stray = [(i, f) for i, f, t in code if (str(SIG) in t and not re.search(r"st32\{g\}\(dm, nb, 128, %d\)" % SIG, t))
             or re.search(r"(?i)43425355|0x4342|1396855363", t)]
    ok1 = sig_fns == ["mscCmd", "q8Cbw"] and not stray
    print("C1 signature stored in %s; stray %s: %s" % (sig_fns, stray, "ok" if ok1 else "FAIL"))
    ok1 or bad.append("C1")

    # C2
    cbw_fns = sorted({f for _, f, t in code if re.search(r"st32r?\{g\}\(dm, nb, 1(2[89]|3[0-5]),", t)})
    ok2 = cbw_fns == ["mscCmd", "q8Cbw"]
    print("C2 CBW dwords 128-135 stored in %s: %s" % (cbw_fns, "ok" if ok2 else "FAIL"))
    ok2 or bad.append("C2")

    # C3
    body = {}
    for i, f, t in code:
        body.setdefault(f, []).append(t.strip())
    mc, q8 = body.get("mscCmd", []), body.get("q8Cbw", [])
    ok3 = ("let din = below(0, dl)" in mc and "let fl = pick(din, 128, 0)" in mc
           and "let _ = st32{g}(dm, nb, 131, bits or (bits or fl (bits shl cbl 16)) (bits shl (bits and c0 255) 24))" in mc
           and "let _ = st32{g}(dm, nb, 131, bits or (bits or 128 (bits shl 10 16)) (bits shl (bits and c0 255) 24))" in q8
           and "let dl = bits shl cnt 9" in q8)
    print("C3 direction: mscCmd IN (80h) iff dl > 0, else no data; q8Cbw IN: %s" % ("ok" if ok3 else "FAIL"))
    ok3 or bad.append("C3")

    # C4
    rows = []
    ok4 = "let c0 = 40" in q8
    rows.append(("q8Cbw", "-", 40))
    cdb0 = body.get("fCdb0", [])
    cdb0_ok = any(re.fullmatch(r"ret \(bits or 40 \(bits or \(bits shl \(.*\) 16\) \(bits shl \(.*\) 24\)\)\)", t) for t in cdb0)
    for i, f, t in code:
        m = re.search(r"mscCmd\{d, n, g\}\((.*)\)\s*$", t)
        if not m or t.strip().startswith("def "):
            continue
        args, depth, cur = [], 0, ""
        for ch in m.group(1):
            if ch == "," and depth == 0:
                args.append(cur.strip()); cur = ""; continue
            depth += ch == "("
            depth -= ch == ")"
            cur += ch
        args.append(cur.strip())
        if len(args) != 22:
            bad.append("C4 call at %d: %d arguments" % (i, len(args))); ok4 = False; continue
        c0 = args[18]
        if re.fullmatch(r"\d+", c0):
            v = int(c0) & 255
            good = v in ALLOWED
        elif c0 == "c0" and f == "fCmd" and "let c0 = fCdb0(lba)" in body.get(f, []) and cdb0_ok:
            v, good = 40, True
        else:
            v, good = None, False
        rows.append(("%s:%d" % (f, i), args[15], v))
        ok4 = ok4 and good
    for where, dl, v in rows:
        print("   cmd %-12s dl %-22s opcode %s %s" % (where, dl, "%02xh" % v if v is not None else "??",
                                                    ALLOWED.get(v, "NOT ALLOWED")))
    print("C4 opcodes (%d CBW sources) all in {00,03,12,25,28}h: %s" % (len(rows), "ok" if ok4 else "FAIL"))
    ok4 or bad.append("C4")

    # C5
    outs = [(i, t.strip()) for i, f, t in code if re.search(r"putB\{g\}\(dm, nb, 0,", t)]
    ok5 = len(outs) == 2 and all(t.endswith("putB{g}(dm, nb, 0, da, ko, da + 512, 31, 1060)") for _, t in outs)
    others = sorted({re.search(r"putB\{g\}\(dm, nb, ([^,]+),", t).group(1) for _, _, t in code
                     if re.search(r"putB\{g\}\(dm, nb, ", t) and "def putB" not in t})
    ok5 = ok5 and others == ["0", "64"]
    print("C5 OUT ring gets only the 31-byte CBW (%d puts at lines %s); rings used %s: %s"
          % (len(outs), [i for i, _ in outs], others, "ok" if ok5 else "FAIL"))
    ok5 or bad.append("C5")

    # C6
    if len(sys.argv) == 3:
        s = open(sys.argv[2]).read().split("\n")
        hits = [l.strip() for l in s if re.search(r"\$(%d|0x43425355)\b" % SIG, l, re.I)]
        ok6 = len(hits) == 2 and all(re.match(r"mov[lq]?\s", h) for h in hits)
        print("C6 text: %d signature immediate(s) %s: %s" % (len(hits), sorted(set(hits))[:3], "ok" if ok6 else "FAIL"))
        ok6 or bad.append("C6")
    print("NOWRITE " + ("PASS" if not bad else "FAIL %s" % bad))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
