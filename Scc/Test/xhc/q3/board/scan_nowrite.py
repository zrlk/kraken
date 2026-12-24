#!/usr/bin/env python3
"""Textual NOWRITE lint (not a proof) for the storage unit: every bulk-only command it can send is a read.

What it guarantees: C0, that the unit (and its text) is byte for byte the reviewed version. C1-C11
document, on that reviewed text, why it has no write path; they match spellings, not data flow, and
are not meant to catch every edited unit (C0 does that by construction). The safety argument for
the storage runs is elsewhere: the device traces of the QEMU rows (the unit's opcodes within
00/12/25/28h, no to-device data), the read-only drive and the runsheet's STOP lines.

Usage: scan_nowrite.py [--variant bu7|bu6n|bu7b] UNIT.u [TEXT.s]   (TEXT.s defaults to the bu6_x64.s next
to this script; with --variant bu7, to bu7_x64.s; with --variant bu7b, to bu7b_x64.s)

Variants (VARIANTS; each a reviewed version with its own C0 hashes and the pins of the functions it
changed, every other pin and check as above): bu7, the B-U7 desk unit (xhc_q3.u at the B-U7 compiler
commit with mscOn, mscBig, fatOn and fatSha on), and bu6n, the same source with fatSha off (bu6's
knobs). Its SHA-256 code adds no store primitive call, no CBW write and no call of the command path;
fEmit, fRun and fFile (pinned) gain calls of it and are re-pinned. Both variants' source also carries
the compiler commit before it (the live HID step, hidLive, of the GB-3m kit), which changed the pinned
hidGo and hidLoop; they are re-pinned with it. bu7b, B-U7b (xhc_q3.u at the B-U7b compiler commit with
mscOn, mscBig, fatOn, fatSha and fatOne on): UNIT.BIN read whole at each run's offset (state words 57
and 58), copied into a pub LanesU8 array and hashed; the copy and its hash add no store primitive
call, no CBW write and no call of the command path; fEmit, fRun, fFile and fFiles change and are
re-pinned, and fOne (new: the refusals from UNIT.BIN's directory entry, then fRun) is pinned, as it
calls the command path through fRun (C10).

UNIT.u is the unit's source (xhc_q3.u, or the board copy xhc_q3_bu6.u with its knobs on); TEXT.s,
if given, is scc's text for it (build_units.sh's SCC cross-check ties bu6_x64.s to that source).
The unit sends a command only by writing a CBW (signature 43425355h) and putting it on the bulk OUT
ring. The checks:
  C0 sha256 of UNIT.u (the whole file) = UNIT_SHA256, and of TEXT.s, if given, = TEXT_SHA256: the
     reviewed version (xhc_q3.u at the USB line with the three storage knobs on, and scc's text for it).
  C1 the signature is stored in exactly two functions, mscCmd and q8Cbw, as dword 128 of the device
     block (the CBW), and appears nowhere else in the code (no other spelling, no hex form);
  C2 the CBW's dwords 128-135 of the device block (dm, nb) are stored at a literal index only by
     those two functions (other arrays, e.g. the event ring segment table at (m, sz), are not the CBW);
  C3 the direction: mscCmd sets bmCBWFlags to 80h (IN) when the data length is above 0, else 0 (no
     data stage); q8Cbw always 80h;
  C4 the opcode (byte 15 of the CBW, the low byte of c0): every call of mscCmd passes a literal of
     the allowed set, or fCmd's c0 = fCdb0(lba), whose low byte is the literal 28h (the other terms
     are shifted left by 16 and 24); q8Cbw's c0 is the literal 28h;
  C5 the bulk OUT ring (ring offset 0) only ever gets the 31-byte CBW: every putB onto it is the
     CBW's (buffer da + 512, length 31); data stages go on the IN ring (offset 64) only;
  C6 TEXT.s: the signature's immediate occurs exactly twice (one per CBW builder), each as a mov.
  C7 the command path and every function that stores at a computed index are pinned: the body of
     each function in PINS (code lines, comments and blank lines dropped) has the recorded sha256.
     So nothing can be added to the CBW builders (a second store, a re-bound fl/c0/dl), to the
     opcode helper fCdb0/fCmd, to the ring writer putB or to the wait between the doorbell and the
     Transfer Event (xEv) without the scan failing; a deliberate change must be reviewed and re-pinned.
  C8 a store (st32/st32r, any array) at an index that is not a plain decimal literal appears only in
     pinned functions (so no new code can reach the CBW's dwords through an expression such as
     130 + 1), and literal stores to dwords 128-135 only in the CBW builders (C2).
  C9 every occurrence of the names mscCmd, q8Cbw and putB is its definition or a call that C4/C5
     parsed (no call with other type arguments or another spelling slips past them).
  C10 the call graph: every function that calls mscCmd or q8Cbw, directly or through others (up to
     main), and every function that calls a store or register-write primitive (st32, st32r, wr32,
     wr64) is pinned (C7). So no unpinned code can write the device block, a ring or a doorbell, nor
     change what the command path passes down (a b2-style CBW laid out elsewhere and the buffer
     argument moved to it changes a pinned caller).
  C11 every call of mscCmd and q8Cbw passes exactly `dm, nb, da` as its device block, its size and
     its block's bus address (arguments 9-11), so the CBW the OUT TRB points at (da + 512) is the
     one the builder wrote.
Scope: the scan reads the source text; it does not model aliasing of the device block under another
name inside a pinned function (those bodies are pinned instead) or the endpoint configuration that
decides which ring is the bulk OUT ring. The device trace of the QEMU rows (no to-device data, no
write opcode) covers the running unit.
Allowed opcodes: 00h TEST UNIT READY, 03h REQUEST SENSE, 12h INQUIRY, 25h READ CAPACITY(10),
28h READ(10). Prints one line per check and the command table; exit 0 if every check holds, 1 if not.
"""
import hashlib
import os
import re
import sys

ALLOWED = {0: "TEST UNIT READY", 3: "REQUEST SENSE", 18: "INQUIRY", 37: "READ CAPACITY(10)", 40: "READ(10)"}
SIG = 1128420181
UNIT_SHA256 = "849c93350897a4957de3d0f110b833f5fee43885e30a5598f5df2c0315a8356e"
TEXT_SHA256 = "572ef2f27d1e878b972d2fed11e270f4c323f9bc9dcb91356b9d374511be5ace"
# sha256 (first 32 hex digits) of each pinned function's normalized body (scan_nowrite.py --pins prints them).
PINS = {
    "bigData": "9416164296f8c7badfda1daa24a96ee5",
    "bigGo": "f12d9026b22ca03f5d0870d930dc34c8",
    "bigRd": "9929a7525541eefdf33b6b33e66496b9",
    "bring": "e985b2cb6ebf96e64ea8ddeeec36f149",
    "cfgWalk": "328666b0d44dfe6dd8478f880dfa1efc",
    "cmdRun": "18511250de0bf76cbd1bff4875666995",
    "dbBlk": "2ae0347a45d91fc89a3e1f0e1741fe5f",
    "dbGo": "088d981d2746408652bb7513e6ad9a1c",
    "devCfg": "865298bff053b5987afb92cb63055fe9",
    "devDesc": "5b2eb8b4fec18a5edf536a3a6a1948b8",
    "devDesc2": "a8727ab7805395bd3a485daa1995ecdc",
    "devFix": "518ac94b391bfed69e1f8586066107b7",
    "devGo": "99aca6cde2937c42d7e48e03f145fd35",
    "enumAll": "62abcc898270f96db56edaa5014a2312",
    "enumOne": "1cb81b491d4b4449fcefed405adbed85",
    "evNote": "629bbd868985d76d1e471745581fd59c",
    "fCdb0": "0b3714cb9291f0adcb1f215ed8ca3350",
    "fCdb1": "2bab91506a00255f442a964491929d90",
    "fChain": "8da41e5900a4624d977b7dd0f1b3b7b5",
    "fCmd": "86b0f882100e94b5728128bbcdd51736",
    "fEmit": "878f79678a98874d752c17023d8e39ce",
    "fFile": "c06c2ef0e60f00fab68a01bcd3d7dd73",
    "fFiles": "ec589c751c63d687a7927e0e99a8b296",
    "fGeo": "faaf25fc2cb9c7e0edadf440a89cb6fb",
    "fNext": "175554909b33bd82da0084e5c1aa8402",
    "fNextF": "cc8337845f58374066f1a695e1c61595",
    "fPart": "3f2d18cb9da66139d3833305c684ed0b",
    "fRoot": "de5599c43d541f1926e4979f49b8d460",
    "fRun": "d1032e76858f4c2c72345a08064ce41f",
    "fSec": "91c8c364343818758aaf30438f7fd7ed",
    "fSecs": "ed6dceeebdb1f9a59dcff5224ed758a7",
    "fSet": "4305b5b9c6adc86e6f26e04e198f98d3",
    "fatGo": "f6d9b8276de80be6bd6c41a0adf4d11e",
    "handoff2": "d3d9cc34466a4382d3031622e19b00e7",
    "handoff3": "a7b40653394b30b844e04204e3ad62d9",
    "hidArm": "35a730a7536b7de7d41c09323cd3e8aa",
    "hidGo": "5704496dd084a1693b403b76cea577a1",
    "hidLoop": "097c17dd10fc1bd527cfd3ea1b8513d7",
    "irBlk": "48718ad4796513652a883c96fb8337e6",
    "legGo": "bd7742386f8aaf8f746ebed48d8d2761",
    "main": "9c227d064641fcd74cdb317971a63078",
    "mscCap": "86b5ff57af26411d636ced78ea9a018b",
    "mscCmd": "bc3d68ea4204d53f628891d6c5f71a8a",
    "mscCsw": "81b8f6f5058f54c10b92fcada674b8ea",
    "mscData": "c181ffbd6ad09d3e32ef87f9bcf4aea3",
    "mscData1": "bb2b1c71f12d4f59a6cf9c21e4a992ad",
    "mscGo": "3e1f389d6ea686c9c6bc338fa9fff185",
    "mscMem": "a129a1098c22b8c3a565e56c8d35ae26",
    "mscRd": "9b25c8bd7a338c5550ee920b5f458948",
    "mscRun": "a4b82307d7605f03841a3d79ab133f53",
    "mscTur": "2290eaa1984347e77701f39e52f2451c",
    "noopLoop": "d78e951cecd2fc6d253afe91436b45c0",
    "opBlk": "3ddb5315c7ecf59b00a81336036e5807",
    "portDone": "455cf14e37728655936c22f1ae4103c1",
    "portGo": "9f3633097273455962dc1e0db25fd040",
    "portLoop": "83ba332ecd2d6f79671184dd3ce0fef6",
    "portScan": "7899f65d970b56e4c2b72a5cf5016b92",
    "putB": "eb440da287adacebc822b9e455c41da6",
    "putCmd": "95f80b9e47d5afbec405c5197d0ef96c",
    "putData": "31a9b18b964e434b16a2f032b826b2e7",
    "putInt": "1bf1e1c4739ce2e36b1ec2744ee65a7a",
    "putNoop": "2fd90f7f0ba8bd0a90e27e313dde264c",
    "q8Cbw": "a5798b0fae3477253a9c681f0fe45a64",
    "q8Dat": "ec0a8d607e99293c362da2ead1c9f417",
    "q8Ev": "c910dde16d904114500504534e8b514e",
    "q8Go": "89cb6b3bf4ae8aadbb84f1d8525ebadf",
    "q8Rd": "ba8abc1d73642dc8ab838ff5f8a2a918",
    "q8St": "f6348bb9845a56977b31bf01bf850140",
    "q8Tr": "9c8e02bc4b0ab5dc615f1c04fbb205e0",
    "run": "481f47d9039f2abc260d81263c5b994c",
    "setRings": "5c56400c95aae662ce2abab191f97387",
    "slotGo": "3fcbd8013eca7057200b3600472f1a30",
    "spad": "b2fdb8451f54f829ae22122318b5f45c",
    "sumPut": "13e50844a6d65b8cc736dca176ae0c86",
    "xEv": "4fa6389ae7dc037589d92d2af405f53a",
    "xferRun": "2ca2f1a722c7871918b5df5ded8be380",
    "zeroR": "08cbc8e1e0501ad5ab42c4c70d78f2fd",
}
VARIANTS = {
    "bu7": {"unit": "6d06f812a13f815846ebdd31debe9a7966a30ac56ddf670b19d34eca98931ec2", "text": "cb5d22262a7d1b45ff728fae5dfddea209973831e183ded32697c069c595248d", "textfile": "bu7_x64.s",
            "pins": {"fEmit": "f929d8d8ed5cde62c873788e8e69a9c1", "fFile": "77f36202437066d68142d3c6a83f83de", "fRun": "1cc462f88b4c43c0f0c0959d6928c17c",
                     "hidGo": "e06b54536ae0ee21f3e61c11f8aacfda", "hidLoop": "73443517f58c6d43ab87a1a7bf36e5be"}},
    "bu6n": {"unit": "65bcfedbf7483ed48948902b6817244fd3edd3110fc106f87185bc13ef9ff34f", "text": "d79f03cd781cebccd9fd0b0d55b3201a519906479ac3df3d4ee416d97a2b565f", "textfile": None,
             "pins": {"fEmit": "f929d8d8ed5cde62c873788e8e69a9c1", "fFile": "77f36202437066d68142d3c6a83f83de", "fRun": "1cc462f88b4c43c0f0c0959d6928c17c",
                     "hidGo": "e06b54536ae0ee21f3e61c11f8aacfda", "hidLoop": "73443517f58c6d43ab87a1a7bf36e5be"}},
    "bu7b": {"unit": "33cd9cc24389ecf3de2cb8a266391cd827b8f3ed0e32acb9387711811afd06d0", "text": "1edffc257258a2730e11fa4811c10d72fa1bff808dc8bed64e6e159660b4ada8", "textfile": "bu7b_x64.s",
             "pins": {"fEmit": "2c163971e014270a62ad0ea61565c34d", "fFile": "2f4c3de2dc9261d7e0ccd70f7935291c", "fFiles": "57e41b79c29ae138604e49d14b839e0a",
                      "fOne": "3ed9d27399a693b0a117680522bdd61d", "fRun": "eaf0c6806ebc27524839607bb8099050",
                      "hidGo": "e06b54536ae0ee21f3e61c11f8aacfda", "hidLoop": "73443517f58c6d43ab87a1a7bf36e5be"}},
}
GENERIC = {"st32", "st32r"}  # the store primitives themselves
PRIM = {"st32", "st32r", "wr32", "wr64"}  # store and register-write primitives (C10)


def main():
    global UNIT_SHA256, TEXT_SHA256
    textfile = "bu6_x64.s"
    if len(sys.argv) >= 3 and sys.argv[1] == "--variant":
        v = VARIANTS.get(sys.argv[2])
        if v is None:
            print("unknown variant %r (known: %s)" % (sys.argv[2], ", ".join(sorted(VARIANTS))), file=sys.stderr)
            return 2
        UNIT_SHA256, TEXT_SHA256 = v["unit"], v["text"]
        PINS.update(v["pins"])
        textfile = v["textfile"]
        print("variant %s" % sys.argv[2])
        sys.argv = [sys.argv[0]] + sys.argv[3:]
        if len(sys.argv) == 2 and textfile is None:
            print("variant without a kit text: give TEXT.s", file=sys.stderr)
            return 2
    pins_only = len(sys.argv) == 3 and sys.argv[1] == "--pins"
    if pins_only:
        sys.argv = [sys.argv[0], sys.argv[2]]
    if len(sys.argv) not in (2, 3):
        print("usage: scan_nowrite.py UNIT.u [TEXT.s] | scan_nowrite.py --pins UNIT.u", file=sys.stderr)
        return 2
    lines = open(sys.argv[1]).read().split("\n")
    bad = []
    uh = hashlib.sha256(open(sys.argv[1], "rb").read()).hexdigest()
    if len(sys.argv) == 2 and not pins_only:
        # The text the board image is assembled from is always checked: by default the kit's own.
        sys.argv.append(os.path.join(os.path.dirname(os.path.abspath(__file__)), textfile))
    th = hashlib.sha256(open(sys.argv[2], "rb").read()).hexdigest() if len(sys.argv) == 3 else None
    ok0 = uh == UNIT_SHA256 and (pins_only or th == TEXT_SHA256)
    if not pins_only:
        print("C0 unit sha256 %s%s: %s" % (uh[:16], "" if th is None else ", text %s" % th[:16],
                                          "ok (the reviewed version)" if ok0 else "FAIL (not the reviewed version)"))
        ok0 or bad.append("C0")
    code = []  # (line number, function, text without a trailing comment)
    fn = None
    for i, l in enumerate(lines, 1):
        m = re.match(r"^def ([A-Za-z0-9_]+)", l)
        if m:
            fn = m.group(1)
        if l.lstrip().startswith("--"):
            continue
        code.append((i, fn, l.split(" -- ")[0]))

    # C1
    sig_fns = sorted({f for _, f, t in code if re.search(r"st32\{\w+\}\(dm, nb, 128, %d\)" % SIG, t)})
    stray = [(i, f) for i, f, t in code if (str(SIG) in t and not re.search(r"st32\{\w+\}\(dm, nb, 128, %d\)" % SIG, t))
             or re.search(r"(?i)43425355|0x4342|1396855363", t)]
    ok1 = sig_fns == ["mscCmd", "q8Cbw"] and not stray
    print("C1 signature stored in %s; stray %s: %s" % (sig_fns, stray, "ok" if ok1 else "FAIL"))
    ok1 or bad.append("C1")

    # C2
    cbw_fns = sorted({f for _, f, t in code if re.search(r"\bst32r?\{\w+\}\(\s*dm\s*,\s*nb\s*,\s*0*1(2[89]|3[0-5])\s*,", t)})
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
        m = re.search(r"\bmscCmd\{[^}]*\}\((.*)\)\s*$", t)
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

    # C7
    body = {}
    for i, f, t in code:
        if f is not None and t.strip():
            body.setdefault(f, []).append(t.rstrip())
    got = {f: hashlib.sha256("\n".join(body.get(f, [])).encode()).hexdigest()[:32] for f in PINS}
    if pins_only:
        for f in sorted(got):
            print('    "%s": "%s",' % (f, got[f]))
        return 0
    changed = sorted(f for f in PINS if got[f] != PINS[f])
    print("C7 %d pinned bodies; changed %s: %s" % (len(PINS), changed, "ok" if not changed else "FAIL (review and re-pin)"))
    changed and bad.append("C7")

    # C8
    comp = sorted({(f, m.group(3).strip()) for _, f, t in code
                   for m in re.finditer(r"\bst32r?\{\w+\}\(\s*(\w+)\s*,\s*(\w+)\s*,\s*([^,]+),", t)
                   if not re.fullmatch(r"\d+", m.group(3).strip()) and f not in GENERIC})
    outside = sorted({f for f, _ in comp if f not in PINS})
    print("C8 computed-index stores in %d functions, outside the pins %s: %s" % (len({f for f, _ in comp}), outside, "ok" if not outside else "FAIL"))
    outside and bad.append("C8")

    # C9
    occ = {}
    for i, f, t in code:
        for name in ("mscCmd", "q8Cbw", "putB"):
            for m in re.finditer(r"\b%s\b" % name, t):
                occ.setdefault(name, []).append((i, t.strip()))
    odd = []
    for name, lst in occ.items():
        for i, t in lst:
            if t.startswith("def %s{" % name):
                continue
            if name == "mscCmd" and re.search(r"\bmscCmd\{d, n, g\}\(", t) and t.count("mscCmd") == 1:
                continue
            if name == "putB" and re.search(r"\bputB\{g\}\(dm, nb, (0|64), ", t) and t.count("putB") == 1:
                continue
            if name == "q8Cbw" and re.search(r"\bq8Cbw\{d, n, g\}\(", t) and t.count("q8Cbw") == 1:
                continue
            odd.append((name, i))
    print("C9 occurrences of mscCmd/q8Cbw/putB outside parsed calls %s: %s" % (odd, "ok" if not odd else "FAIL"))
    odd and bad.append("C9")

    # C10
    names = set(body)
    callg = {f: {c for c in re.findall(r"\b([A-Za-z_][A-Za-z0-9_]*)\s*[\{\(]", " ".join(b)) if c in names and c != f}
             for f, b in body.items()}
    need, front = set(), {"mscCmd", "q8Cbw"}
    while front:
        new = {f for f, cs in callg.items() if cs & front and f not in need}
        need |= new
        front = new
    need |= {f for f, cs in callg.items() if cs & PRIM and f not in PRIM}
    need |= {"mscCmd", "q8Cbw"}
    unp = sorted(need - set(PINS))
    print("C10 %d functions on the command path or calling %s; not pinned %s: %s"
          % (len(need), sorted(PRIM), unp, "ok" if not unp else "FAIL"))
    unp and bad.append("C10")

    # C11
    badargs = []
    for i, f, t in code:
        for name in ("mscCmd", "q8Cbw"):
            m = re.search(r"\b%s\{[^}]*\}\((.*)\)\s*$" % name, t)
            if not m or t.strip().startswith("def "):
                continue
            a, depth, cur = [], 0, ""
            for ch in m.group(1):
                if ch == "," and depth == 0:
                    a.append(cur.strip()); cur = ""; continue
                depth += ch == "("
                depth -= ch == ")"
                cur += ch
            a.append(cur.strip())
            if a[8:11] != ["dm", "nb", "da"]:
                badargs.append((name, i, a[8:11]))
    print("C11 mscCmd/q8Cbw calls pass dm, nb, da; others %s: %s" % (badargs, "ok" if not badargs else "FAIL"))
    badargs and bad.append("C11")

    # C6
    if len(sys.argv) == 3:
        s = open(sys.argv[2]).read().split("\n")
        hits = [l.strip() for l in s if re.search(r"\$(%d|0x43425355)\b" % SIG, l, re.I)]
        ok6 = len(hits) == 2 and all(re.match(r"mov[lq]?\s", h) for h in hits)
        print("C6 text: %d signature immediate(s) %s: %s" % (len(hits), sorted(set(hits))[:3], "ok" if ok6 else "FAIL"))
        ok6 or bad.append("C6")
    print("NOWRITE lint (textual, not a proof) " + ("PASS" if not bad else "FAIL %s" % bad))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
