#!/usr/bin/env python3
"""IMG-B's QEMU rows (runtime/efi/stub/imgb_x64.h; build.sh IMGB=1).

Usage: runtime/efi/imgb_test.py [--wait SECONDS] [--list] [CASE...]

Each case builds its image with build.sh x64 (IMGB=1 and the case's knobs,
IMGB_ESP_ARGS for its extra ESP files), boots it under QEMU as qemu_smoke.py
does (its machine and firmware; KRAKEN_QEMU_DIR), and checks the serial
console: every line the case expects must appear and no line it forbids may.
A write case must end with a page-fault trap frame (vector 14) whose CR2 is
the address the self-test printed. KRAKEN_QEMU_WRAP, if set, is a command put
before QEMU's (a slot gate). One line per case, then "imgb_test: PASS" or
"imgb_test: FAIL"; the exit status is 0 only on PASS.
"""
import importlib.util
import os
import re
import shlex
import signal
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.realpath(os.path.join(HERE, "..", ".."))

T1 = "eaa481c0"  # tools/imgb/test/IMGBT1.TXT's sha8
T2 = "75ffe5c6"
POS = [r"^imgb: sha256 self-test: ok$",
       r"^imgb: captured IMGBT1\.TXT, 1770 bytes, sha256 %s$" % T1,
       r"^imgb: captured IMGBT2\.TXT, 3a bytes, sha256 %s$" % T2]
SERVED = [r"^imgb selftest: T1 match: served$", r"^imgb selftest: T1 rehash: equal$",
          r"^imgb selftest: T1 page: read-only$",
          r"^imgb selftest: T1 page: (execute-disable|no NX on this CPU)$", r"^imgb selftest: T2 match: served$",
          r"^imgb selftest: N1 hash one bit off: refused$",
          r"^imgb: IMGBT1\.TXT refused: hash, want eaa481c1 got %s$" % T1,
          r"^imgb selftest: N2 size \+ 1: refused$", r"^imgb selftest: N2 size - 1: refused$",
          r"^imgb: IMGBT1\.TXT refused: size, want %s got %s$" % (T1, T1),
          r"^imgb selftest: N3 missing: refused$", r"^imgb: NOSUCH\.BIN refused: missing, want %s got none$" % T1,
          # The AP prints while the boot CPU does, so its lines may start mid-line.
          r"imgb: AP seal check: ok, APs 3$", r"imgb selftest: AP T1 match: served$",
          r"^imgb selftest: every AP checked$", r"^imgb selftest: done$"]
UNSEALED = [r"^imgb selftest: T1 match: refused$", r"^imgb: IMGBT1\.TXT refused: unsealed, ",
            ]  # the AP row runs only when every AP passed
MISSING = [r"^imgb selftest: T1 match: refused$", r"^imgb: IMGBT1\.TXT refused: missing, want %s got none$" % T1,
           r"^imgb: sealed: pages 0, failing 0, "]

# The stub prints numbers in hex (DisplayUint64): 1770 = 6000 bytes, 3a = 58.
# name: (row, build env, extra ESP args, expected, forbidden)
CASES = {
    "pos": ("positive; N1-N3, N13", {}, [],
            POS + [r"^imgb: capture: files 2, bytes 17aa, refused 0, ",
                   r"^imgb: post-seal re-hash: files 2, bytes 17aa, differing 0, tsc ticks [0-9a-f]+$",
                   r"^imgb: sealed: pages 4, failing 0, "] + SERVED,
            [r"refused: unsealed", r"seal refused", r"FAILED"]),
    # The re-hash's time at about the GuC blob's size (335360 bytes = 51e00).
    "pos330": ("positive with a 330 KB file (re-hash time)", {}, [("BIG330.BIN", 335360)],
               POS + [r"^imgb: captured BIG330\.BIN, 51e00 bytes, ",
                      r"^imgb: capture: files 3, bytes 535aa, refused 0, ",
                      r"^imgb: post-seal re-hash: files 3, bytes 535aa, differing 0, tsc ticks [0-9a-f]+$",
                      r"^imgb: sealed: pages 56, failing 0, "] + SERVED,
               [r"refused: unsealed", r"seal refused", r"FAILED"]),
    "n18": ("N18 post-seal re-hash (a byte changed before the seal)", {"IMGB_NEG": "postseal"}, [],
            POS + [r"^imgb: IMGB_NEG=postseal: one byte of the first file changed before the seal$",
                   r"^imgb: seal refused: IMGBT1\.TXT changed since capture, sha256 now [0-9a-f]{8}$",
                   r"^imgb: post-seal re-hash: files 2, bytes 17aa, differing 1, tsc ticks [0-9a-f]+$",
                   r"^imgb: seal refused: every blob refused; pages 4, failing 1, "] + UNSEALED,
            [r"^imgb: sealed", r"IMGBT2\.TXT changed"]),
    "n4": ("N4 C1 bytes", {"IMGB_MAX_BYTES": "8192"}, [("BIG.BIN", 5000), ("AFTER.BIN", 10)],
           POS + [r"^imgb: capture BIG\.BIN refused: over IMGB_MAX_BYTES; the rest refused$",
                  r"^imgb: capture: files 2, bytes 17aa, refused 1, "] + SERVED,
           [r"AFTER\.BIN", r"^imgb: captured BIG"]),
    "n5": ("N5 C1 count", {"IMGB_MAX_FILES": "3"}, [("C3.BIN", 100), ("C4.BIN", 100), ("C5.BIN", 100)],
           POS + [r"^imgb: captured C3\.BIN, 64 bytes, ", r"^imgb: capture C4\.BIN refused: over IMGB_MAX_FILES; the rest refused$",
                  r"^imgb: capture: files 3, bytes 180e, refused 1, "] + SERVED,
           [r"C5\.BIN", r"^imgb: captured C4"]),
    "n6": ("N6 C2", {}, [("lfn:longname.bin", 300), ("dir:SUB", 0), ("OK6.BIN", 300)],
           POS + [r"^imgb: capture longname\.bin refused: not a plain 8\.3 name$",
                  r"^imgb: capture SUB refused: a subdirectory$", r"^imgb: captured OK6\.BIN, 12c bytes, ",
                  r"^imgb: capture: files 3, bytes 18d6, refused 2, "] + SERVED,
           [r"^imgb: captured (longname|LFN|SUB)"]),
    "n7": ("N7 C3", {"IMGB_NEG": "short"}, [],
           [r"^imgb: capture IMGBT1\.TXT refused: a short read$", r"^imgb: capture IMGBT2\.TXT refused: a short read$",
            r"^imgb: capture: files 0, bytes 0, refused 2, "],
           [r"^imgb: captured "]),
    "n8": ("N8 empty", {}, [("EMPTY.BIN", 0)],
           POS + [r"^imgb: capture EMPTY\.BIN refused: empty$", r"^imgb: capture: files 2, bytes 17aa, refused 1, "] + SERVED,
           [r"^imgb: captured EMPTY"]),
    "n9": ("N9 self-test", {"IMGB_NEG": "selftest"}, [],
           [r"^imgb: sha256 self-test: FAILED$", r"^imgb: capture refused: the sha256 self-test failed; no files$"] + MISSING,
           [r"^imgb: captured "]),
    "n10": ("N10 memory (mutant: boot-services pages)", {"IMGB_NEG": "memtype"}, [],
            [r"^imgb: seal refused: [0-9a-f]+ type$", r"^imgb: seal refused: every blob refused; pages 4, failing 3, "] + UNSEALED,
            [r"^imgb: sealed"]),
    "n14m": ("N14 mutant (no read-only)", {"IMGB_NEG": "nordonly"}, [],
             [r"^imgb: seal refused: [0-9a-f]+ (writable|missing)$", r"^imgb: seal refused: every blob refused; pages 4, failing 4, "] + UNSEALED,
             [r"^imgb: sealed"]),
    "n16": ("N16 seal omitted", {"IMGB_NEG": "noseal"}, [],
            POS + [r"^imgb: seal skipped \(IMGB_NEG=noseal\)$"] + UNSEALED, [r"^imgb: sealed"]),
    "n17": ("N17 capture fails", {"IMGB_NEG": "nofs"}, [],
            [r"^imgb: capture: no file system on the boot device; no files$"] + MISSING, [r"^imgb: captured "]),
}
# The DMA rows boot with qemu_smoke's virtio-net function (its domain covers
# the pool only) and QEMU's edu device (a DMA engine; a domain of its own).
CASES["n15"] = ("N15 DMA (mapping refused; edu's write blocked by the IOMMU)", {}, [],
                POS + SERVED + [r"^imgb selftest: N15 DmarMapIdentity on a captured page: refused$",
                                r"^imgb selftest: N15 edu DMA to its own page: written$",
                                r"^imgb selftest: N15 edu DMA to a captured page: blocked, faults [0-9a-f]+, "
                                r"bytes unchanged, rehash equal, page [0-9a-f]+$"],
                [r"MAPPED", r"^imgb selftest: N15: ", r"N15 edu: ", r"NOT written", r"NOT BLOCKED"])
CASES["n13a"] = ("N13 mutant (the last AP sees another root)", {"IMGB_NEG": "apcheck"}, [],
                 POS + [r"imgb: seal refused on an AP: another page-table root$",
                        r"^imgb selftest: every AP checked$"] + UNSEALED[:2],
                 [r"AP seal check: ok", r"^imgb selftest: T1 match: served$"])
NIC_CASES = {"n15"}
for k in range(1, 5):
    CASES["n14w%d" % k] = ("N14 store %d (%s, %s)" % (k, "file" if k <= 2 else "index", "identity" if k % 2 else "colour 1"),
                           {"IMGB_NEG": "write%d" % k}, [], POS + SERVED + [r"^imgb selftest: store to [0-9a-f]+$"],
                           [r"store NOT refused"])


def load_qemu_smoke():
    saved = sys.argv
    sys.argv = [saved[0]]
    spec = importlib.util.spec_from_file_location("qemu_smoke", os.path.join(HERE, "qemu_smoke.py"))
    qs = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(qs)
    sys.argv = saved
    return qs


def build(env_extra, extra, work):
    # A test image that collects nothing (build.sh's NOCOLLECT_TEST recipe), so its unit is the print-only one.
    env = dict(os.environ, IMGB="1", IMGB_SELFTEST="1", NOCOLLECT_TEST="1",
               RAW_UNIT=os.path.join(ROOT, "runtime", "efi", "units", "lvb", "hellomin", "raw"), **env_extra)
    if extra:
        lines = []
        for name, n in extra:
            if name.startswith("dir:"):
                lines += ["--add-dir", name[4:]]
                continue
            src = os.path.join(work, name.replace(":", "_"))
            with open(src, "wb") as f:
                f.write(bytes((i * 7 + len(name)) & 0xFF for i in range(n)))
            lines += (["--add-lfn", name[4:]] if name.startswith("lfn:") else ["--add", name]) + [src]
        args = os.path.join(work, "esp_args")
        open(args, "w").write("\n".join(lines) + "\n")
        env["IMGB_ESP_ARGS"] = args
    out = subprocess.run(["bash", os.path.join(ROOT, "runtime", "efi", "build.sh"), "x64"], env=env,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    m = re.search(r"^built (\S+)/stub\.efi ", out.stdout, re.M)
    if out.returncode != 0 or not m:
        return None, out.stdout
    return m.group(1), out.stdout


def boot(qs, image, wait, nic=None, extra=()):
    qs.image_dir = lambda isa, nic: image
    tmp = tempfile.mkdtemp(prefix="kraken-imgb-")
    mon = os.path.join(tmp, "mon.sock")
    wrap = shlex.split(os.environ.get("KRAKEN_QEMU_WRAP", ""))
    argv = wrap + ["unshare", "-rn"] + qs.cmdline("x64", tmp, mon, nic) + list(extra)
    # Its own session, so that the whole group (a slot gate, unshare, QEMU)
    # is killed at the end, not only the first process.
    p = subprocess.Popen(argv, stdout=subprocess.DEVNULL, stderr=subprocess.STDOUT, start_new_session=True)
    serial = os.path.join(tmp, "serial.txt")
    # The wait starts when the guest has printed (a slot gate may hold the
    # launch first), with a cap of 30 minutes for the gate.
    t0 = time.time()
    started = None
    try:
        while p.poll() is None and time.time() - t0 < wait + 1800:
            if started is None and os.path.exists(serial) and os.path.getsize(serial) > 0:
                started = time.time()
            if started is not None and time.time() - started >= wait:
                break
            time.sleep(1)
    finally:
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        p.wait()
    raw = open(serial, "rb").read() if os.path.exists(serial) else b""
    bi = raw.find(qs.BANNER.encode())
    head, tail = (raw, b"") if bi < 0 else (raw[:bi], raw[bi:])
    text, frames, _ = qs.parse_frames(tail)
    return re.sub(r"\r\n?", "\n", head.decode(errors="replace") + text), frames, raw


def main(argv):
    wait = 60.0
    if "--wait" in argv:
        k = argv.index("--wait")
        wait = float(argv[k + 1])
        del argv[k:k + 2]
    if "--list" in argv:
        for k, c in CASES.items():
            print(k, c[0])
        return 0
    names = argv or list(CASES)
    qs = load_qemu_smoke()
    work = tempfile.mkdtemp(prefix="kraken-imgb-work-")
    copy = os.environ.get("KRAKEN_SERIAL_DIR")
    ok_all = True
    for name in names:
        row, env, extra, want, forbid = CASES[name]
        image, log = build(env, extra, work)
        if image is None:
            print("%s (%s): FAIL (build)\n%s" % (name, row, log[-2000:]))
            ok_all = False
            continue
        serial, frames, raw = boot(qs, image, wait, "plain" if name in NIC_CASES else None,
                                   ["-device", "edu,dma_mask=0xffffffffffffffff"] if name in NIC_CASES else [])
        if copy:
            open(os.path.join(copy, "serial_%s.txt" % name), "wb").write(raw)
        miss = [w for w in want if not re.search(w, serial, re.M)]
        bad = [f for f in forbid if re.search(f, serial, re.M)]
        traps = [(qs.frame_value(p, 0), qs.frame_value(p, 3)) for k, p in frames if k == "trap"]
        trap_ok = True
        note = ""
        if name.startswith("n14w"):
            m = re.search(r"^imgb selftest: store to ([0-9a-f]+)$", serial, re.M)
            a = int(m.group(1), 16) if m else None
            trap_ok = a not in (None, 0) and (0xE, a) in traps
            note = "; store to %s, traps %s" % (m.group(1) if m else "?",
                                                ",".join("v%d cr2 %x" % (v or 0, c or 0) for v, c in traps) or "none")
        else:
            trap_ok = not traps
            if traps:
                note = "; unexpected trap frames %s" % traps
        if name == "n15":
            # The IOMMU's fault names the captured page as the write's address.
            m = re.search(r"N15 edu DMA to a captured page: .*, page ([0-9a-f]+)$", serial, re.M)
            page = int(m.group(1), 16) if m else None
            hits = [int(a, 16) for a in re.findall(r"^dmar: fault: .* write ([0-9a-f]+)$", serial, re.M)]
            trap_ok = trap_ok and page is not None and page in hits
            note += "; captured page %s, write faults at %s" % ("%x" % page if page else "?", ",".join("%x" % a for a in hits) or "none")
        ok = not miss and not bad and trap_ok
        ok_all = ok_all and ok
        print("%s (%s): %s (expected %d/%d, forbidden hits %d%s)" %
              (name, row, "PASS" if ok else "FAIL", len(want) - len(miss), len(want), len(bad), note))
        for w in miss:
            print("  missing: " + w)
        for f in bad:
            print("  forbidden: " + f)
    print("imgb_test: " + ("PASS" if ok_all else "FAIL"))
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
