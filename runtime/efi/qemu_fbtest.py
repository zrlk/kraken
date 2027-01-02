#!/usr/bin/env python3
"""Framebuffer self-test under QEMU: screenshot, pixel compare, mapping check.

Usage: runtime/efi/qemu_fbtest.py [x64|a64|all] [--wait SECONDS]
                                  [--cohcheck PLUGIN.so [--pat VALUE]]

Boots .lake/efi/<isa>-fbtest/esp.img (NOCOLLECT_TEST=1 FB_SELFTEST=1
RAW_UNIT=runtime/efi/units/lvb/hellomin/raw runtime/efi/build.sh: a test
image that collects nothing, with the print-only unit),
on the machine and under the policy of qemu_smoke.py, whose command line it
reuses: TCG only, inside `unshare -rn`, `-nodefaults -nic none`. The image
draws the self-test pattern (DrawSelfTestRows, stub/debug.cc) through its
write-combining (x64) or Normal Non-cacheable (a64) framebuffer mapping.
x64 then prints "fbtest done WxH stride S rgb|bgr base B size N pat P" on
the serial port, P being the IA32_PAT the stub reads back with RDMSR. The
a64 image has no serial output after ExitBootServices: it prints "fbtest
a64 base B size N ttbr0 T tcr C mair M" before, and is done when the CPU
sits at the `wfi` of its halt loop. Then:

1. Pixels. The HMP command `screendump FILE` writes the display as a binary
   PPM (P6); every one of the W x H pixels must have the colour
   expected_color gives (the same function as SelfTestColor). The display is
   std VGA on x64 and ramfb on a64.
2. PAT (x64). Entry 5 of P (byte 5, SDM 14.12.2) must be 01, write-combining
   (SDM Table 14-10), since the mapping check below takes entry 5 to mean WC.
3. Mapping. The guest's page tables, read with `xp`, must map every page of
   [B, B + N) once, at its own address, with the expected type, by 4 KB
   entries or larger ones that lie inside the framebuffer, and nothing else
   may map those pages (no alias of another type). x64: from
   CR3, PAT entry 5 (PAT=1, PCD=0, PWT=1: write-combining under the PAT the
   stub loads); the 7 colourings va | c << 44 of the stub's lower-half
   mirror (MirrorLowerHalf) go through the same tables and are required all
   or none; QEMU's `info tlb` does not show the PAT bit of 4 KB
   entries, hence the walk. a64: from TTBR0_EL1 (4 KB granule), AttrIndx
   naming the MAIR_EL1 attribute 0x44 (Normal Non-cacheable).
4. Coherence (x64, --cohcheck). QEMU runs with the cohcheck plugin
   (tools/cohcheck, -plugin ...,chan=,pat=); this script plays the device
   side of its channel (cohchan.h) and asks, after "fbtest done", how many
   lines of [B, B + N) were written through a write-back mapping and not
   flushed. The plugin takes its PAT at launch, before the guest runs: by
   default the stub's kKrakenPat, and then P must equal it and the answer
   must be 0 (CLEAN). --pat VALUE overrides the plugin's PAT for a negative
   control: P is not required to equal it, and the run must report DIRTY
   if entry 5 of VALUE is WB (06), CLEAN otherwise. --pat 0x0007060600070406
   (entry 5 = WB) makes the same stores count as write-back; the run passes
   when it reports DIRTY.

Not part of the Lean build, the merge gates or Scc/Test: a manual check.
QEMU binaries and firmware: as qemu_smoke.py ($KRAKEN_QEMU_DIR).
"""
import mmap
import os
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import time

import qemu_smoke

KRAKEN_PAT = 0x0007010600070406  # kKrakenPat, stub/x64.h
A64_INFO = re.compile(r"fbtest a64 base ([0-9a-f]+) size ([0-9a-f]+) ttbr0 ([0-9a-f]+) "
                      r"tcr ([0-9a-f]+) mair ([0-9a-f]+)")
DONE = re.compile(r"fbtest done ([0-9a-f]+)x([0-9a-f]+) stride ([0-9a-f]+) (rgb|bgr) "
                  r"base ([0-9a-f]+) size ([0-9a-f]+) pat ([0-9a-f]+)")
# cohchan.h (tools/cohcheck): magic, version, req, ack, n, reserved (u32),
# dirty, first (u64), tag[64], then COHCHAN_MAX ranges of (gpa, len).
COHCHAN_MAGIC, COHCHAN_VERSION, COHCHAN_MAX = 0x31484F43, 1, 4096
COHCHAN_SIZE = 6 * 4 + 2 * 8 + 64 + COHCHAN_MAX * 16


def expected_color(x, y, w, h):
    """SelfTestColor (stub/debug.cc) as (r, g, b)."""
    if x == 0 or y == 0 or x + 1 == w or y + 1 == h:
        return (255, 255, 255)
    return (x & 0xFF, y & 0xFF, ((x >> 8) | ((y >> 8) << 4)) & 0xFF ^ 0x5A)


def read_ppm(path):
    data = open(path, "rb").read()
    fields, pos = [], 0
    while len(fields) < 4:  # magic, width, height, maxval; '#' comments
        while data[pos:pos + 1].isspace():
            pos += 1
        if data[pos:pos + 1] == b"#":
            pos = data.index(b"\n", pos)
            continue
        end = pos
        while not data[end:end + 1].isspace():
            end += 1
        fields.append(data[pos:end])
        pos = end
    if fields[0] != b"P6" or fields[3] != b"255":
        raise ValueError("not an 8-bit P6 PPM: %r" % fields)
    w, h = int(fields[1]), int(fields[2])
    return w, h, data[pos + 1:pos + 1 + 3 * w * h]


def compare(path, w, h):
    pw, ph, px = read_ppm(path)
    if (pw, ph) != (w, h):
        return "screendump is %dx%d, the stub drew %dx%d" % (pw, ph, w, h)
    bad, first = 0, None
    for y in range(h):
        row = px[3 * w * y:3 * w * (y + 1)]
        exp = bytes(c for x in range(w) for c in expected_color(x, y, w, h))
        if row != exp:
            for x in range(w):
                if row[3 * x:3 * x + 3] != exp[3 * x:3 * x + 3]:
                    bad += 1
                    if first is None:
                        first = (x, y, tuple(row[3 * x:3 * x + 3]), tuple(exp[3 * x:3 * x + 3]))
    if bad:
        return "%d of %d pixels differ; first at (%d, %d): %r, expected %r" % ((bad, w * h) + first)
    return None


class Monitor:
    """One HMP connection, kept open (the walk needs many commands)."""

    def __init__(self, path):
        import socket
        self.s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        self.s.connect(path)
        self.s.settimeout(30)
        self.buf = b""
        self._prompt()

    def _prompt(self):
        while b"(qemu) " not in self.buf:
            self.buf += self.s.recv(1 << 20)
        out, self.buf = self.buf.split(b"(qemu) ", 1)
        return re.sub(r"\x1b\[[0-9;]*[A-Za-z]", "", out.decode(errors="replace"))

    def cmd(self, c):
        self.s.sendall(c.encode() + b"\n")
        out = self._prompt()
        return out.split("\n", 1)[1] if "\n" in out else ""

    def qwords(self, addr, n):
        out = self.cmd("xp /%dgx 0x%x" % (n, addr))
        return [int(v, 16) for line in out.splitlines() if ":" in line
                for v in re.findall(r"0x([0-9a-f]+)", line.split(":", 1)[1])]


ADDR = 0x000FFFFFFFFFF000
# The lower-half mirror (stub/x64_mmu.cc): colour c in bits 46:44.
COLOUR_SHIFT, COLOURS = 44, 8
COLOUR_MASK = (1 << COLOUR_SHIFT) - 1


def walk_x64(mon, lo, hi):
    """Leaves (va, pa, size, pat_index) of the 4-level tables that map any of
    [lo, hi); and the number of tables read."""
    cr3 = int(re.search(r"CR3=([0-9a-f]+)", mon.cmd("info registers")).group(1), 16)
    leaves, tables = [], 0

    def table(addr, level, va_base):
        nonlocal tables
        tables += 1
        for i, e in enumerate(mon.qwords(addr & ADDR, 512)):
            if not e & 1:
                continue
            va = va_base | (i << (12 + 9 * level))
            size = 1 << (12 + 9 * level)
            large = level in (1, 2) and e & 0x80
            if level == 0 or large:
                pa = e & ADDR & ~(size - 1)
                pat = (e >> 12 if large else e >> 7) & 1
                idx = 4 * pat + 2 * (e >> 4 & 1) + (e >> 3 & 1)
                if pa < hi and lo < pa + size:
                    leaves.append((va, pa, size, idx))
            else:
                table(e, level - 1, va)

    table(cr3, 3, 0)
    return leaves, tables


def walk_a64(mon, lo, hi, ttbr0, tcr):
    """Leaves (va, pa, size, attr_index) of the TTBR0_EL1 tables (4 KB
    granule) that map any of [lo, hi); and the number of tables read."""
    t0sz = tcr & 63
    start = 0 if t0sz <= 24 else 1 if t0sz <= 33 else 2
    oa = 0x0000FFFFFFFFF000
    leaves, tables = [], 0

    def table(addr, level, va_base, entries=512):
        nonlocal tables
        tables += 1
        for i, d in enumerate(mon.qwords(addr & oa, entries)):
            if not d & 1:
                continue
            va = va_base | (i << (12 + 9 * (3 - level)))
            size = 1 << (12 + 9 * (3 - level))
            if level < 3 and d & 2:
                table(d, level + 1, va)
            elif level in (1, 2, 3):  # block (bit 1 clear) or page
                if level == 3 and not d & 2:
                    continue  # reserved encoding: invalid
                pa = d & oa & ~(size - 1)
                if pa < hi and lo < pa + size:
                    leaves.append((va, pa, size, d >> 2 & 7))

    # The start-level table covers 64 - T0SZ address bits, so it may have
    # fewer than 512 entries (e.g. 2 for T0SZ 24 at level 0).
    table(ttbr0, start, 0, min(512, 1 << (64 - t0sz - (12 + 9 * (3 - start)))))
    return leaves, tables


def check_mapping(leaves, tables, base, size, want, what, mirror=False):
    """Every page of the framebuffer mapped once, 4 KB, identity, with type
    index `want`; no other mapping of its pages but, with `mirror` (x64),
    all 7 colourings of the lower-half mirror or none."""
    lo, hi = base & ~0xFFF, (base + size + 0xFFF) & ~0xFFF
    pages = {}
    problems = []
    sizes = {}
    colour_aliases = 0
    for va, pa, sz, idx in leaves:
        # x64 mirrors the lower half with period 2^44 (MirrorLowerHalf,
        # x64_mmu.cc): va | c << 44 for c = 1..7 goes through the same tables
        # as va, so those colourings of the identity mapping are not aliases.
        colour = va >> COLOUR_SHIFT
        if (mirror and idx == want and 0 < colour < COLOURS and va & COLOUR_MASK == pa
                and lo <= pa and pa + sz <= hi):
            colour_aliases += sz // 4096
        # A larger page is fine when it lies inside the framebuffer.
        elif va != pa or idx != want or pa < lo or pa + sz > hi:
            problems.append("va %#x -> pa %#x, %d KiB, type index %d" % (va, pa, sz >> 10, idx))
        else:
            sizes[sz >> 10] = sizes.get(sz >> 10, 0) + 1
            for a in range(pa, pa + sz, 4096):
                pages[a] = pages.get(a, 0) + 1
    if any(n > 1 for n in pages.values()):
        problems.append("framebuffer pages mapped more than once")
    if colour_aliases not in (0, (COLOURS - 1) * len(pages)):
        problems.append("%d colourings of the framebuffer's %d pages, not 0 or %d" % (
            colour_aliases, len(pages), (COLOURS - 1) * len(pages)))
    missing = (hi - lo) // 4096 - len(pages)
    if missing:
        problems.append("%d framebuffer pages not mapped %s at their own address" % (missing, what))
    summary = "%d tables, %d framebuffer pages (entries by KiB: %s), all identity %s, no alias" % (
        tables, len(pages), ", ".join("%d x %d" % (n, k) for k, n in sorted(sizes.items())), what)
    if colour_aliases:
        summary += " but the %d page colourings of the mirrored lower half" % colour_aliases
    return problems, summary


def at_wfi(mon, samples=4):
    """The a64 CPU is at its halt loop's `wfi` (as qemu_smoke.py checks)."""
    pcs = []
    for _ in range(samples):
        m = re.search(r"PC=([0-9a-f]+)", mon.cmd("info registers"))
        pcs.append(int(m.group(1), 16) if m else None)
        time.sleep(0.3)
    if None in pcs or max(pcs) != min(pcs):
        return False
    bs = [int(b, 16) for b in re.findall(r"0x([0-9a-f]{2})\b", mon.cmd("x /8xb 0x%x" % (pcs[0] - 4)).split(":", 1)[-1])]
    wfi = [0x7F, 0x20, 0x03, 0xD5]
    return bs[0:4] == wfi or bs[4:8] == wfi


def chan_create(path):
    with open(path, "wb") as f:
        f.write(struct.pack("<IIIIII", COHCHAN_MAGIC, COHCHAN_VERSION, 0, 0, 0, 0))
        f.write(b"\0" * (COHCHAN_SIZE - 24))
    f = open(path, "r+b")
    return f, mmap.mmap(f.fileno(), COHCHAN_SIZE)


def chan_ask(m, gpa, length, tag, timeout=60):
    """One request (cohchan.h): the ranges and tag, req + 1, wait for ack."""
    req = struct.unpack_from("<I", m, 8)[0] + 1
    struct.pack_into("<I", m, 16, 1)
    struct.pack_into("<QQ", m, 104, gpa, length)
    struct.pack_into("64s", m, 40, tag.encode()[:63])
    struct.pack_into("<I", m, 8, req)
    end = time.time() + timeout
    while struct.unpack_from("<I", m, 12)[0] != req:
        if time.time() > end:
            return None
        time.sleep(0.01)
    return struct.unpack_from("<QQ", m, 24)


def run(isa, wait, plugin, pat, pat_override):
    tmp = tempfile.mkdtemp(prefix="kraken-fbtest-")
    mon_path = os.path.join(tmp, "mon.sock")
    argv = qemu_smoke.cmdline(isa, tmp, mon_path)
    img = os.path.join(qemu_smoke.EFI, isa, "esp.img")
    argv = [a.replace("file=" + img, "file=" + os.path.join(qemu_smoke.EFI, isa + "-fbtest", "esp.img"))
            for a in argv]
    chan = None
    if plugin:
        chan_path = os.path.join(tmp, "coh.chan")
        chan = chan_create(chan_path)
        argv += ["-plugin", "%s,chan=%s,pat=0x%x" % (os.path.abspath(plugin), chan_path, pat),
                 "-d", "plugin", "-D", os.path.join(tmp, "plugin.log")]
    p = subprocess.Popen(["unshare", "-rn"] + argv, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    serial_path = os.path.join(tmp, "serial.txt")
    result, notes = [], []
    try:
        end, m, mon = time.time() + wait, None, None
        for _ in range(100):
            if os.path.exists(mon_path) or p.poll() is not None:
                break
            time.sleep(0.1)
        while time.time() < end and p.poll() is None:
            serial = open(serial_path, errors="replace").read() if os.path.exists(serial_path) else ""
            if isa == "x64":
                m = DONE.search(serial)
            elif A64_INFO.search(serial) and qemu_smoke.BANNER in serial:
                mon = mon or Monitor(mon_path)
                m = A64_INFO.search(serial) if at_wfi(mon) else None
            if m:
                break
            time.sleep(0.5)
        if not m:
            result.append("not done within %gs (QEMU %s)" % (
                wait, "running" if p.poll() is None else "exited %d" % p.returncode))
        else:
            if isa == "x64":
                w, h, stride = (int(m.group(i), 16) for i in (1, 2, 3))
                base, size = int(m.group(5), 16), int(m.group(6), 16)
                guest_pat = int(m.group(7), 16)
                notes.append("%dx%d stride %d %s base %#x size %#x pat %#x" % (
                    w, h, stride, m.group(4), base, size, guest_pat))
                if (guest_pat >> 40) & 0xFF != 0x01:
                    result.append("pat: guest IA32_PAT %#x has entry 5 = %02x, not 01 (WC)" % (
                        guest_pat, (guest_pat >> 40) & 0xFF))
                if plugin and guest_pat != pat:
                    if pat_override:
                        notes.append("plugin pat %#x overrides the guest's (negative control)" % pat)
                    else:
                        result.append("pat: guest IA32_PAT %#x differs from the plugin's %#x" % (
                            guest_pat, pat))
            else:
                base, size, ttbr0, tcr, mair = (int(m.group(i), 16) for i in range(1, 6))
                notes.append("base %#x size %#x ttbr0 %#x tcr %#x mair %#x" % (base, size, ttbr0, tcr, mair))
            cpus = re.search(r"fbtest drawn by ([0-9a-f]+) CPUs", open(serial_path, errors="replace").read())
            if cpus:
                notes.append("drawn by %d CPUs" % int(cpus.group(1), 16))
            if chan:
                ans = chan_ask(chan[1], base, size, "fbtest framebuffer")
                if ans is None:
                    result.append("cohcheck: no answer on the channel")
                else:
                    dirty, first = ans
                    notes.append("cohcheck pat=%#x: %s" % (
                        pat, "DIRTY %d lines, first %#x" % (dirty, first) if dirty else "CLEAN"))
                    want_dirty = (pat >> 40) & 0xFF == 6
                    if bool(dirty) != want_dirty:
                        result.append("cohcheck: %s, expected %s" % (
                            "DIRTY" if dirty else "CLEAN", "DIRTY" if want_dirty else "CLEAN"))
            mon = mon or Monitor(mon_path)
            shot = os.path.join(tmp, "screen.ppm")
            mon.cmd("screendump " + shot)
            if isa == "a64":  # the size the stub drew is the display's
                w, h = read_ppm(shot)[:2]
                notes.append("%dx%d" % (w, h))
            err = compare(shot, w, h)
            if err:
                result.append("pixels: " + err)
                shutil.copy(shot, os.path.join(qemu_smoke.EFI, isa + "-fbtest", "screen-fail.ppm"))
            else:
                notes.append("all %d pixels match" % (w * h))
            lo, hi = base & ~0xFFF, (base + size + 0xFFF) & ~0xFFF
            if isa == "x64":
                problems, summary = check_mapping(*walk_x64(mon, lo, hi), base, size, 5, "PAT 5 (WC)",
                                                  mirror=True)
            else:
                nc = [i for i in range(8) if mair >> (8 * i) & 0xFF == 0x44]
                problems, summary = check_mapping(*walk_a64(mon, lo, hi, ttbr0, tcr), base, size,
                                                  nc[0] if nc else -1, "Normal-NC (MAIR 0x44)")
            result += ["mapping: " + x for x in problems[:10]]
            if not problems:
                notes.append(summary)
            # quit, not kill: the plugin prints its summary at exit.
            mon.s.sendall(b"quit\n")
            mon.s.close()
    finally:
        try:
            p.wait(timeout=20)
        except subprocess.TimeoutExpired:
            p.kill()
            p.wait()
    log = os.path.join(tmp, "plugin.log")
    if plugin and os.path.exists(log):
        notes += [l for l in open(log, errors="replace").read().splitlines()
                  if l.startswith("cohcheck: summary") or "SCANOUT" in l][:3]
    ok = not result
    print("%s: %s (%s)" % (isa, "PASS" if ok else "FAIL", "; ".join(notes)))
    for r in result:
        print("  " + r)
    if not ok:
        print("--- serial (tail) ---\n" + open(serial_path, errors="replace").read()[-1500:])
    shutil.rmtree(tmp, ignore_errors=True)
    return ok


def main():
    if not qemu_smoke.QDIR:
        sys.exit("qemu_fbtest: set KRAKEN_QEMU_DIR (see qemu_smoke.py)")
    args = sys.argv[1:]
    pat_override = "--pat" in args
    opts = {"--wait": "60", "--cohcheck": None, "--pat": hex(KRAKEN_PAT)}
    for k in list(opts):
        if k in args:
            i = args.index(k)
            opts[k] = args[i + 1]
            del args[i:i + 2]
    which = args[0] if args else "all"
    isas = ["x64", "a64"] if which == "all" else [which]
    if opts["--cohcheck"] and isas != ["x64"]:
        sys.exit("qemu_fbtest: --cohcheck is x64 only (the plugin models x86-64)")
    ok = all([run(i, float(opts["--wait"]), opts["--cohcheck"], int(opts["--pat"], 0), pat_override)
              for i in isas])
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
