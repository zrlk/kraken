#!/usr/bin/env python3
"""QEMU smoke test of the bare-metal kit's image (mechanics only).

Usage: qemu_bm.py [--image build/esp.img] [--out DIR] [--timeout S] [--keys N]

Boots the image under OVMF (q35, 4 CPUs, TCG, a VGA device for the screen
digest) inside `unshare -rn` (no network), answers the image's key prompts
through the QEMU monitor, takes a screenshot of the digest, then reads the
results directory back out of the FAT image and checks it.

QEMU cannot check memory types (TCG ignores PAT and MTRRs) or devices; it
checks that the image boots, starts the CPUs, switches page tables and PAT
and back, writes its files and draws the digest.

Needs $KRAKEN_QEMU_DIR with qemu-system-x86_64 and fw/edk2-x86_64-code.fd,
fw/edk2-i386-vars.fd (as runtime/efi/qemu_smoke.py).
"""
import argparse
import os
import pathlib
import re
import shutil
import socket
import struct
import subprocess
import sys
import tempfile
import time
import zlib

HERE = pathlib.Path(__file__).resolve().parent


def fat16_tree(img):
    """-> {path: bytes} for every file of a FAT16 image (long names supported)."""
    bps, spc, res, nf, rootn, tot16, _med, fsz = struct.unpack_from("<HBHBHHBH", img, 11)
    fat = img[res * bps:(res + fsz) * bps]
    rootoff = (res + nf * fsz) * bps
    dataoff = rootoff + rootn * 32
    cl = bps * spc

    def chain(c):
        out = b""
        seen = 0
        while 2 <= c < 0xFFF8 and seen < 1 << 16:
            out += img[dataoff + (c - 2) * cl:dataoff + (c - 1) * cl]
            c = struct.unpack_from("<H", fat, c * 2)[0]
            seen += 1
        return out

    def entries(raw):
        lfn = {}
        for i in range(0, len(raw) - 31, 32):
            e = raw[i:i + 32]
            if e[0] == 0:
                break
            if e[0] == 0xE5:
                lfn = {}
                continue
            if e[11] == 0x0F:
                seq = e[0] & 0x1F
                part = e[1:11] + e[14:26] + e[28:32]
                lfn[seq] = part.decode("utf-16-le", "replace")
                continue
            base, ext = e[0:8].decode("latin1").rstrip(), e[8:11].decode("latin1").rstrip()
            if e[12] & 0x08:
                base = base.lower()
            if e[12] & 0x10:
                ext = ext.lower()
            short = base + ("." + ext if ext else "")
            name = "".join(lfn[k] for k in sorted(lfn)).split("\x00")[0] if lfn else short
            lfn = {}
            if name in (".", ".."):
                continue
            yield name, e[11], struct.unpack_from("<H", e, 26)[0], struct.unpack_from("<I", e, 28)[0]

    out = {}

    def walk(raw, prefix):
        for name, attr, c, size in entries(raw):
            if attr & 0x08:
                continue
            p = prefix + name
            if attr & 0x10:
                walk(chain(c), p + "/")
            else:
                out[p] = chain(c)[:size]

    walk(img[rootoff:dataoff], "")
    return out


def monitor(path, cmd):
    s = socket.socket(socket.AF_UNIX)
    try:
        s.connect(path)
    except OSError as e:
        print("  monitor: %s (QEMU gone?)" % e)
        return
    s.settimeout(2)
    try:
        s.recv(4096)
    except OSError:
        pass
    s.sendall((cmd + "\n").encode())
    time.sleep(0.3)
    s.close()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", default="quick", choices=["facts", "quick", "full", "all15", "smoke", "dev", "gpu", "awalk"],
                    help="facts: build/esp_facts.img; quick/full/all15: build/esp.img, menu key 1, 2, 3 or S")
    ap.add_argument("--image", default=None)
    ap.add_argument("--out", default=str(HERE / "build/qemu-out"))
    ap.add_argument("--timeout", type=int, default=600)
    ap.add_argument("--neg", type=int, default=0, choices=[0, 1, 2, 3, 4, 5],
                    help="awalk: the image was built with make AWALK_NEG=N; check that control's outcome")
    a = ap.parse_args()
    if a.image is None:
        a.image = str(HERE / ("build/esp_facts.img" if a.mode == "facts" else "build/esp.img"))
    if a.mode == "facts":
        a.prompts, a.keys = "Press any key to start|PRESS A KEY TO POWER OFF", "ret"
    else:
        a.prompts = "Press 1, 2, 3, 4, 5, S, D, G, W or F.|PRESS A KEY TO POWER OFF"
        a.keys = {"quick": "1", "full": "2", "all15": "3", "smoke": "s", "dev": "d", "gpu": "g", "awalk": "w"}[a.mode] + ",ret"
        if a.mode == "dev":
            a.prompts = "Press 1, 2, 3, 4, 5, S, D, G, W or F.|Press D again to run them|PRESS A KEY TO POWER OFF"
            a.keys = "d,d,ret"
        if a.mode == "gpu":
            a.prompts = "Press 1, 2, 3, 4, 5, S, D, G, W or F.|cannot run (nothing was written). Press any key.|PRESS A KEY TO POWER OFF"
            a.keys = "g,ret,ret"
        if a.mode == "awalk":
            a.prompts = "Press 1, 2, 3, 4, 5, S, D, G, W or F.|(any other key: skip).|PRESS A KEY TO POWER OFF"
            a.keys = "w,s,ret"
    qdir = os.environ.get("KRAKEN_QEMU_DIR")
    if not qdir:
        sys.exit("set KRAKEN_QEMU_DIR (qemu-system-x86_64 and fw/edk2-*.fd)")
    fw = pathlib.Path(qdir) / "fw"
    out = pathlib.Path(a.out)
    shutil.rmtree(out, ignore_errors=True)
    out.mkdir(parents=True)
    with tempfile.TemporaryDirectory() as tmp:
        img = os.path.join(tmp, "esp.img")
        shutil.copy(a.image, img)
        shutil.copy(fw / "edk2-i386-vars.fd", os.path.join(tmp, "vars.fd"))
        serial = os.path.join(tmp, "serial.txt")
        mon = os.path.join(tmp, "mon.sock")
        argv = ["unshare", "-rn", os.path.join(qdir, "qemu-system-x86_64"), "-L", str(fw), "-M", "q35",
                "-cpu", "max", "-smp", "4", "-m", "1G", "-accel", "tcg,thread=multi", "-nodefaults",
                "-nic", "none", "-display", "none", "-device", "VGA", "-no-user-config",
                "-serial", "file:" + serial, "-monitor", "unix:%s,server,nowait" % mon,
                "-drive", "if=pflash,format=raw,readonly=on,file=" + str(fw / "edk2-x86_64-code.fd"),
                "-drive", "if=pflash,format=raw,file=" + os.path.join(tmp, "vars.fd"),
                "-drive", "if=none,id=esp,format=raw,file=" + img, "-device", "virtio-blk-pci,drive=esp"]
        t0 = time.time()
        p = subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        prompts = [x for x in a.prompts.split("|") if x]
        keys = a.keys.split(",")
        done = 0
        pos = 0
        while p.poll() is None and time.time() - t0 < a.timeout:
            time.sleep(0.5)
            try:
                txt = open(serial, "rb").read().decode("latin1").replace("\r", "")
            except OSError:
                continue
            while done < len(prompts):
                k = txt.find(prompts[done], pos)
                if k < 0:
                    break
                pos = k + len(prompts[done])
                if done == len(prompts) - 1:
                    time.sleep(2)
                    monitor(mon, "screendump " + str(out / "screen.ppm"))
                    time.sleep(1)
                monitor(mon, "sendkey " + (keys[done] if done < len(keys) else keys[-1]))
                done += 1
        if p.poll() is None:
            p.kill()
            print("FAIL: timeout after %d s" % a.timeout)
        p.wait()
        secs = time.time() - t0
        shutil.copy(serial, out / "serial.txt")
        files = fat16_tree(open(img, "rb").read())
    for path, data in files.items():
        if path.lower().startswith("kraken/"):
            dst = out / path
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_bytes(data)
    print("qemu: %.0f s, prompts answered %d of %d" % (secs, done, len(prompts)))
    for path in sorted(files):
        if path.lower().startswith("kraken/"):
            print("  %s (%d bytes)" % (path, len(files[path])))
    if a.mode == "dev":
        return check(files, out, a.mode) | check_dev(out)
    if a.mode == "gpu":
        return check(files, out, a.mode) | check_gpu(out)
    if a.mode == "awalk":
        return check(files, out, a.mode) | check_awalk(out, a.neg)
    return check(files, out, a.mode) | (check_bm(out) if a.mode != "facts" else 0)


def check_dev(out):
    """The device tests: their log, the restores, and no finding (QEMU's devices
    are synchronous). The HPET is skipped under OVMF (left disabled)."""
    dirs = sorted((out / "kraken").glob("bm-*"))
    log = dirs[-1] / "logs" / "bm-dev.log" if dirs else None
    if not log or not log.exists():
        print("FAIL: no logs/bm-dev.log")
        return 1
    text = log.read_text()
    fails = []
    for k in ("ioapic.regsel_restored", "pci.interrupt_line_restored"):
        line = next((l for l in text.splitlines() if l.startswith(k)), "")
        print("  " + (line or k + ": missing"))
        if not line.endswith(" ok"):
            fails.append(k)
    for l in text.splitlines():
        if l.startswith(("DEVSUM", "DEVSKIP", "D2x", "D17", "D16", "HPET", "LFENCE")):
            print("  " + l[:150])
    r = subprocess.run([sys.executable, str(HERE / "home" / "bm_compare.py"), str(dirs[-1])], capture_output=True, text=True)
    (out / "bm_compare.txt").write_text(r.stdout + r.stderr)
    if r.returncode != 0:
        fails.append("bm_compare reports a device finding")
    if "DEVSUM D2x" not in text or "DEVSUM D17" not in text:
        fails.append("D2x or D17 did not run")
    for x in fails:
        print("FAIL: " + x)
    print("PASS (devices)" if not fails else "FAIL (devices)")
    return 1 if fails else 0


def check_gpu(out):
    """The GPU path under QEMU: there is no Intel GPU at 00:02.0, so it must stop
    before any write and say why."""
    dirs = sorted((out / "kraken").glob("bm-*"))
    log = dirs[-1] / "logs" / "bm-gpu.log" if dirs else None
    if not log or not log.exists():
        print("FAIL: no logs/bm-gpu.log")
        return 1
    text = log.read_text()
    for l in text.splitlines():
        print("  " + l[:150])
    fails = []
    if "DEVSKIP GPU: 00:02.0 is not an Intel display controller" not in text:
        fails.append("the GPU path did not stop at the device check")
    if "gpu.writes: none" not in text or "gpu.forcewake_on" in text or "DEVSUM" in text:
        fails.append("the GPU path went past its preconditions")
    for x in fails:
        print("FAIL: " + x)
    print("PASS (gpu skipped cleanly)" if not fails else "FAIL (gpu)")
    return 1 if fails else 0


def check_awalk(out, neg):
    """The page-walk test (W, smoke length). Under TCG a guest page walk reads the
    guest's tables through the host's coherent memory, so no fault and no wrong
    token is expected; the NEG builds must show their control's outcome."""
    dirs = sorted((out / "kraken").glob("bm-*"))
    log = dirs[-1] / "logs" / "bm-awalk.log" if dirs else None
    if not log or not log.exists():
        print("FAIL: no logs/bm-awalk.log")
        return 1
    text = log.read_text()
    nrec = 0
    for l in text.splitlines():
        nrec += l.startswith("AWREC ")
        if not l.startswith("AWREC ") or nrec <= 6:
            print("  " + l[:160])
    tot = {}
    for l in text.splitlines():
        m = re.match(r"AWTOTAL (\S+) (\S+) (.*)", l)
        if m:
            tot[m.group(1) + " " + m.group(2)] = dict(x.split("=", 1) for x in m.group(3).split())
    fails = []
    want = ["%s %s" % (v, k) for v in ("V1cold", "V1warm", "V2", "V3") for k in ("ld", "st")]
    m = re.search(r"^AWHUNG(.*)$", text, re.M)
    hung = bool(m)
    un = re.search(r"unexpected_pf slot=(\d+) cr2=0x([0-9a-f]+)", m.group(1)) if m else None
    if neg in (2, 3, 4):
        # 2: the BSP's reader faults outside the labels (it leaves the run); 3: a reader's access
        # goes to another page of its own slot (RIP at the label, CR2 off the iteration's page);
        # 4: an AP's reader faults outside the labels (the BSP's deadline reports it).
        if not un:
            fails.append("NEG %d: no AWHUNG unexpected_pf" % neg)
        elif neg == 2 and (un.group(1) != "0" or "the run stopped" not in m.group(1)):
            fails.append("NEG 2: not the BSP leaving the run: " + m.group(1))
        elif neg == 3 and int(un.group(2), 16) % (1 << 39) != 256 << 30:
            fails.append("NEG 3: CR2 is not the wrong address (slot base + 256 GiB)")
        elif neg == 4 and (un.group(1) == "0" or "did not come back by the deadline" not in m.group(1)):
            fails.append("NEG 4: not an AP caught by the deadline: " + m.group(1))
        if "awalk.reading: INCOMPLETE" not in text:
            fails.append("NEG %d: the reading is not INCOMPLETE" % neg)
    else:
        if hung:
            fails.append("the run stopped (AWHUNG)")
        miss = [w for w in want if w not in tot]
        if miss:
            fails.append("no AWTOTAL for " + ", ".join(miss))
        for w, kv in tot.items():
            pf, it, wr, be = (int(kv.get(x, "0")) for x in ("pf", "iters", "wrong_token", "bad_err"))
            if it == 0:
                fails.append("%s: no iterations" % w)
            if neg == 0 and (pf or wr or be):
                fails.append("%s: pf=%d wrong_token=%d bad_err=%d under TCG" % (w, pf, wr, be))
            if neg == 1 and (pf < it // 2 or be or wr):
                fails.append("NEG 1 %s: pf=%d for %d iterations, bad_err=%d, wrong_token=%d" % (w, pf, it, be, wr))
            if neg == 5 and (wr != it or pf or be):
                fails.append("NEG 5 %s: wrong_token=%d for %d iterations, pf=%d, bad_err=%d" % (w, wr, it, pf, be))
        if neg == 1:
            for v, walk in (("V1cold", "PTE not present"), ("V2", "PDE not present"), ("V3", "PDPTE not present")):
                if not re.search(r"AWREC %s \S+ .* walk=%s" % (v, walk), text):
                    fails.append("NEG 1: no %s record with walk=%s" % (v, walk))
        if neg == 5 and not re.search(r"^AWWRONG .* value=0x0000000000000000$", text, re.M):
            fails.append("NEG 5: no AWWRONG record with value 0")
    r = subprocess.run([sys.executable, str(HERE / "home" / "bm_compare.py"), str(dirs[-1])],
                       capture_output=True, text=True)
    (out / "bm_compare.txt").write_text(r.stdout + r.stderr)
    if (r.returncode != 0) != (neg != 0):
        fails.append("bm_compare rc %d" % r.returncode)
    for x in fails:
        print("FAIL: " + x)
    print(("PASS (awalk%s)" % (" NEG %d" % neg if neg else "")) if not fails else "FAIL (awalk)")
    return 1 if fails else 0


def check_bm(out):
    """The litmus run: logs, MANIFEST, the comparison and its self-test."""
    dirs = sorted((out / "kraken").glob("bm-*"))
    if not dirs or not (dirs[-1] / "MANIFEST.json").exists():
        print("FAIL: no MANIFEST.json")
        return 1
    d = dirs[-1]
    cmp = [sys.executable, str(HERE / "home" / "bm_compare.py")]
    r = subprocess.run(cmp + [str(d)], capture_output=True, text=True)
    (out / "bm_compare.txt").write_text(r.stdout + r.stderr)
    fails = []
    # TCG runs guest accesses on the host: a host that tears split accesses (the
    # Linux extra kit found this on AMD Zen 3) tears them here too. Findings in
    # split/ tests are reported; any other WB finding fails the smoke test.
    other = [l for l in r.stdout.splitlines() if l.strip().startswith("FINDING ") and " split/" not in l]
    split = [l for l in r.stdout.splitlines() if l.strip().startswith("FINDING ") and " split/" in l]
    if split:
        print("  split-access findings (the host's tearing, through TCG): %d" % len(split))
    if other:
        fails.append("bm_compare reports WB findings outside split/ (QEMU cannot be weaker than its host's TSO)")
    wb = (d / "logs" / "bm-wb.log").read_text()
    m = re.search(r"Observation SB Sometimes (\d+)", wb)
    print("  SB relaxed outcomes (WB): %s" % (m.group(1) if m else "none"))
    if not m:
        fails.append("SB's relaxed outcome never seen on WB (harness sensitivity)")
    st = subprocess.run(cmp + [str(d), "--selftest"], capture_output=True, text=True)
    print("  " + st.stdout.strip())
    if st.returncode != 0:
        fails.append("injected-forbidden self-test")
    for x in fails:
        print("FAIL: " + x)
    print("PASS (litmus)" if not fails else "FAIL (litmus)")
    return 1 if fails else 0


def check(files, out, mode):
    fails = []
    facts = [p for p in files if p.lower().startswith("kraken/bm-") and p.endswith("/facts.txt")]
    if not facts:
        print("FAIL: no kraken/bm-*/facts.txt")
        return 1
    f = files[sorted(facts)[-1]].decode("latin1")
    dg = files.get(sorted(facts)[-1].rsplit("/", 1)[0] + "/DIGEST.TXT", b"").decode("latin1")
    kv = {}
    for line in f.splitlines():
        if ": " in line:
            k, v = line.split(": ", 1)
            kv[k] = v
    want = {"mp.present": "1", "mp.nonblocking": "1", "mp.slots": "4", "window.ok": "1", "cpus.same_pat": "1"}
    for k, v in want.items():
        if kv.get(k) != v:
            fails.append("%s = %r, expected %s" % (k, kv.get(k), v))
    crc = "%08X" % (zlib.crc32(files[sorted(facts)[-1]]) & 0xFFFFFFFF)
    if mode == "facts":
        if "WRITE OK READBACK OK" not in dg:
            fails.append("digest does not say WRITE OK READBACK OK")
        if ("CRC " + crc) not in dg:
            fails.append("digest CRC differs from the file's CRC32 %s" % crc)
    else:
        if "FILES WRITTEN OK" not in dg:
            fails.append("digest does not say FILES WRITTEN OK")
        if ("FACTS " + crc) not in dg:
            fails.append("digest FACTS CRC differs from the file's CRC32 %s" % crc)
    if not (out / "screen.ppm").exists():
        fails.append("no screenshot")
    for k in ("types.wb", "types.uc", "types.wc", "tsc.offset[1]"):
        if k in kv:
            print("  %s: %s" % (k, kv[k]))
    for x in fails:
        print("FAIL: " + x)
    print("PASS" if not fails else "FAIL")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
