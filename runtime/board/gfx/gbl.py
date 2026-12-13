#!/usr/bin/env python3
"""GB-L: Linux read-out of the display watermarks, stolen memory and GuC blob.

Usage: sudo python3 gbl.py TAG
  TAG desk: run in a terminal of the live desktop, mouse cursor visible
  TAG vt:   run on a text console (Ctrl+Alt+F3), no mouse cursor

Prints "GB-L <name> = <value> chk NN" lines in two photo pages, saves them
and the raw debugfs/dmesg text to gbl-TAG-<UTC stamp>.txt, and prints that
file's sha256 last. Values are Linux-derived: i915 re-plans DBUF and the
watermarks for its own configuration. It only reads: files under /proc, /sys
and debugfs are opened read-only, BAR 0 is mapped PROT_READ and read with
aligned 32-bit loads, and the only file written is the output file.
"""
import ctypes, glob, hashlib, mmap, os, re, struct, subprocess, sys, time

# GBL_GPU / GBL_DEBUGFS / GBL_FW exist only for the host test (test_gbl.sh).
GPU = os.environ.get("GBL_GPU", "/sys/bus/pci/devices/0000:00:02.0")
DEBUGFS = os.environ.get("GBL_DEBUGFS", "/sys/kernel/debug")
FW = os.environ.get("GBL_FW", "/lib/firmware")
PAGE1 = 22  # lines on the first photo page
PIPE_STRIDE = 0x1000  # pipe B = pipe A + 0x1000 for 0x6xxxx/0x7xxxx (L)

# Pipe-A offsets (Linux 7.4, drivers/gpu/drm/i915/display/):
#   skl_universal_plane_regs.h:31 PLANE_CTL_1_A, :431 PLANE_WM_1_A_0,
#   :444/:452 PLANE_WM_SAGV(_TRANS), :460 PLANE_WM_TRANS, :485 PLANE_BUF_CFG
#   intel_cursor_regs.h:11 CURACNTR, :78 CUR_WM_A_0, :86/:90 CUR_WM_SAGV(_TRANS),
#   :94 CUR_WM_TRANS, :98 CUR_BUF_CFG
#   intel_display_regs.h:485 TRANS_HTOTAL_A, :533 PIPEASRC, :3114 WM_LINETIME_A
#   (B = A + 4, :3115), :1714 DISP_ARB_CTL2, :3086 DC_STATE_EN
#   skl_watermark_regs.h:35 MBUS_CTL, :56-57 DBUF_CTL_S0/S1
# GEN6_STOLEN_RESERVED 0x1082C0: i915_reg.h:125; no forcewake needed for
# 0x40000-0x1bffff (intel_uncore.c:1440).
PIPE_REGS = [
    ("plane_ctl", [0x70180]),
    ("pwm", [0x70240 + 4 * i for i in range(6)]),
    ("pwm_sagv_sagvtr_tr", [0x70258, 0x7025C, 0x70268]),
    ("pbuf", [0x7027C]),
    ("cwm", [0x70140 + 4 * i for i in range(6)]),
    ("cwm_sagv_sagvtr_tr", [0x70158, 0x7015C, 0x70168]),
    ("cbuf_curcntr", [0x7017C, 0x70080]),
    ("pipesrc_htotal", [0x6001C, 0x60000]),
]
GLOBAL_REGS = [
    ("dbuf_s0_s1", [0x45008, 0x44FE8]),
    ("mbus_dcstate_arb2", [0x4438C, 0x45504, 0x45004]),
    ("stolen_rsvd", [0x1082C0]),
]

lines, raw = [], []


def emit(name, value):
    body = "%s = %s" % (name, value)
    chk = sum(body.encode()) % 97
    lines.append("GB-L %s chk %02d" % (body, chk))


def read(path, limit=1 << 20):
    try:
        with open(path, "rb") as f:
            return f.read(limit).decode("utf-8", "replace")
    except OSError as e:
        return None if e.errno == 2 else "n/a (%s)" % e.strerror


def keep_raw(title, text):
    raw.append("== %s\n%s" % (title, text if text is not None else "(missing)"))


def dri_dir():
    for d in sorted(glob.glob(DEBUGFS + "/dri/*")):
        name = read(d + "/name") or ""
        if "0000:00:02.0" in name:
            return d
    return None


class Bar0:
    """BAR 0 of 00:02.0, mapped read-only; 32-bit aligned loads only."""

    def __init__(self):
        self.base = None
        try:
            start, end, _ = read(GPU + "/resource").split("\n")[0].split()
            self.size = int(end, 16) - int(start, 16) + 1
            fd = os.open(GPU + "/resource0", os.O_RDONLY)
            libc = ctypes.CDLL(None, use_errno=True)
            libc.mmap.restype = ctypes.c_void_p
            libc.mmap.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_int,
                                  ctypes.c_int, ctypes.c_int, ctypes.c_long]
            addr = libc.mmap(None, self.size, mmap.PROT_READ, mmap.MAP_SHARED, fd, 0)
            os.close(fd)
            if addr not in (None, ctypes.c_void_p(-1).value):
                self.base = addr
            else:
                self.err = os.strerror(ctypes.get_errno())
        except Exception as e:  # missing device, no root, lockdown
            self.err = "no BAR 0: %s" % type(e).__name__

    def r32(self, off):
        if self.base is None or off % 4 or off + 4 > self.size:
            return None
        return ctypes.c_uint32.from_address(self.base + off).value


def hexes(bar, offs):
    vals = [bar.r32(o) for o in offs]
    if None in vals:
        return "n/a (%s)" % getattr(bar, "err", "bar0")
    return " ".join("%08x" % v for v in vals)


def wm_latencies(dri):
    # "WM%d %u (%u.%u usec)" per level (intel_wm.c:180-203)
    for kind in ("pri", "spr", "cur"):
        t = read("%s/i915_%s_wm_latency" % (dri, kind)) if dri else None
        keep_raw("i915_%s_wm_latency" % kind, t)
        vals = [l.split()[1] for l in (t or "").splitlines() if len(l.split()) > 1]
        emit("lat_" + kind, " ".join(vals) if vals else (t or "missing").strip())
    t = read(dri + "/i915_sagv_status") if dri else None
    keep_raw("i915_sagv_status", t)
    emit("sagv", "; ".join(l.strip() for l in (t or "missing").splitlines()[:3]))


def active_pipe(dri):
    t = read(dri + "/i915_display_info") if dri else None
    keep_raw("i915_display_info", t)
    # "[CRTC:%d:%s]:\n\tuapi: enable=%s, active=%s, mode=..." (intel_display_debugfs.c:554-557)
    m = re.search(r"\[CRTC:\d+:pipe ([A-D])\]:\n\tuapi: enable=yes, active=yes, mode=([^\n]*)",
                  t or "")
    emit("pipe", "%s mode %s" % (m.group(1), m.group(2)[:60]) if m else "A? (no active CRTC line)")
    return "ABCD".index(m.group(1)) if m else 0


def registers(bar, pipe):
    for name, offs in PIPE_REGS:
        emit(name, hexes(bar, [o + pipe * PIPE_STRIDE for o in offs]))
    emit("linetime", hexes(bar, [0x45270 + 4 * pipe]))
    for name, offs in GLOBAL_REGS:
        emit(name, hexes(bar, offs))


def config_space():
    try:
        with open(GPU + "/config", "rb") as f:
            c = f.read(256)
        ggc, = struct.unpack_from("<H", c, 0x50)  # SNB_GMCH_CTRL, i915_drm.h:47
        bsm5c, = struct.unpack_from("<I", c, 0x5C)  # INTEL_BSM, i915_drm.h:97 (pre-gen11)
        # gen11+: INTEL_GEN11_BSM_DW0/DW1 0xc0/0xc4 (i915_drm.h:98-100;
        # early-quirks.c:344-352). 0x70 is the PCI Express capability on
        # the board, not a GSM base, so it is not read.
        dw0, dw1 = struct.unpack_from("<II", c, 0xC0)
        emit("ggc_bsm5c_bsm", "%04x %08x %016x" % (ggc, bsm5c, (dw0 & 0xFFF00000) | dw1 << 32))
    except (OSError, struct.error) as e:
        emit("ggc_bsm5c_bsm", "n/a (%s)" % e)


def debugfs_rest(dri):
    for f in ("i915_ddb_info", "i915_dmc_info", "i915_power_domain_info",
              "i915_frequency_info", "gt0/uc/guc_info", "gt/uc/guc_info"):
        keep_raw(f, read("%s/%s" % (dri, f)) if dri else None)
    dmc = read(dri + "/i915_dmc_info") if dri else None
    m = re.search(r"fw loaded: (\S+)", dmc or "")
    v = re.search(r"version: (\S+)", dmc or "")
    emit("dmc", "%s %s" % (m.group(1) if m else "?", v.group(1) if v else "?"))
    gi = (read(dri + "/gt0/uc/guc_info") or read(dri + "/gt/uc/guc_info")) if dri else None
    found = re.search(r"found ([0-9.]+)", gi or "")
    status = re.search(r"status: (\S+)", gi or "")
    emit("guc_loaded", "%s %s" % (found.group(1) if found else "?",
                                  status.group(1) if status else "?"))


def guc_blob():
    for path in sorted(glob.glob(FW + "/i915/tgl_guc_70.bin*")):
        with open(path, "rb") as f:
            data = f.read()
        tool = {".zst": ["zstd", "-dc"], ".xz": ["xz", "-dc"]}.get(os.path.splitext(path)[1])
        if tool:
            emit("guc_file", "%s %d sha256 %s" % (os.path.basename(path), len(data),
                                                   hashlib.sha256(data).hexdigest()))
            try:
                data = subprocess.run(tool + [path], capture_output=True, check=True,
                                      timeout=30).stdout
            except (OSError, subprocess.SubprocessError) as e:
                emit("guc_blob", "n/a (%s)" % e)
                continue
        emit("guc_blob", "%d sha256 %s" % (len(data), hashlib.sha256(data).hexdigest()))
        return
    emit("guc_blob", "missing /lib/firmware/i915/tgl_guc_70.bin*")


def dmesg_lines():
    try:
        out = subprocess.run(["dmesg"], capture_output=True, text=True, timeout=10).stdout
    except (OSError, subprocess.SubprocessError) as e:
        out = "n/a (%s)" % e
    sel = [l for l in out.splitlines() if re.search(r"i915|GuC|DMC|VT-d", l)]
    keep_raw("dmesg (i915/GuC/DMC/VT-d)", "\n".join(sel))
    emit("vtd_active", "yes" if any("VT-d active" in l for l in sel) else "no line")


def out_dir(stamp, tag):
    name = "gbl-%s-%s.txt" % (tag, stamp)
    for d in (os.getcwd(), os.path.expanduser("~" + os.environ.get("SUDO_USER", "")), "/root"):
        try:
            p = os.path.join(d, name)
            open(p, "x").close()
            return p
        except OSError:
            continue
    return None


def main():
    if len(sys.argv) != 2 or sys.argv[1] not in ("desk", "vt"):
        print(__doc__.split("\n\n")[1])
        return 1
    tag, stamp = sys.argv[1], time.strftime("%Y%m%d-%H%M%S", time.gmtime())
    emit("run", "%s %sZ kernel %s" % (tag, stamp, os.uname().release))
    emit("enable_guc", (read("/sys/module/i915/parameters/enable_guc") or "?").strip())
    dri = dri_dir()
    emit("dri", dri or "not found (root? i915 loaded?)")
    wm_latencies(dri)
    pipe = active_pipe(dri)
    registers(Bar0(), pipe)
    config_space()
    debugfs_rest(dri)
    guc_blob()
    dmesg_lines()
    emit("digest", hashlib.sha256("\n".join(lines).encode()).hexdigest()[:16])
    path = out_dir(stamp, tag)
    if path:
        with open(path, "w") as f:
            f.write("\n".join(lines) + "\n\n" + "\n".join(raw) + "\n")
        with open(path, "rb") as f:
            fsha = hashlib.sha256(f.read()).hexdigest()
    for i, l in enumerate(lines):
        if i == PAGE1:
            print("-- photo page 1, then press Enter --", flush=True)
            input()
        print(l)
    print("GB-L file %s sha256 %s" % (path, fsha) if path else "GB-L file NOT WRITTEN")
    print("-- photo page 2 --")
    return 0


if __name__ == "__main__":
    sys.exit(main())
