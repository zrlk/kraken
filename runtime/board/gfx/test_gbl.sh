#!/bin/sh
# Host test of gbl.py: a fake 00:02.0 (resource0, config), a fake i915 debugfs
# and a fake firmware tree; checks every printed value, every chk, the
# digest and the file sha256. Needs python3; zstd optional.
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
exec python3 - "$HERE/gbl.py" "$T" <<'PY'
import hashlib, os, re, shutil, struct, subprocess, sys
gbl, t = sys.argv[1], sys.argv[2]
gpu, dfs, fw = t + "/gpu", t + "/dfs", t + "/fw"
for d in (gpu, dfs + "/dri/0/gt0/uc", fw + "/i915"):
    os.makedirs(d)
SIZE = 16 << 20
open(gpu + "/resource", "w").write("0x00000000a0000000 0x00000000a0ffffff 0x140204\n")
val = lambda off: (off * 2654435761) & 0xFFFFFFFF
pipe_b = [0x71180] + [0x71240 + 4 * i for i in range(6)] + [0x71258, 0x7125C, 0x71268, 0x7127C] \
    + [0x71140 + 4 * i for i in range(6)] + [0x71158, 0x7115C, 0x71168, 0x7117C, 0x71080, 0x6101C, 0x61000]
glob_r = [0x45274, 0x45008, 0x44FE8, 0x4438C, 0x45504, 0x45004, 0x1082C0]
with open(gpu + "/resource0", "wb") as f:
    f.truncate(SIZE)
    for off in pipe_b + glob_r:
        f.seek(off); f.write(struct.pack("<I", val(off)))
cfg = bytearray(256)
struct.pack_into("<H", cfg, 0x50, 0xFEC1); struct.pack_into("<I", cfg, 0x70, 0x0092AC10)
struct.pack_into("<II", cfg, 0xC0, 0x7C800001, 0)
open(gpu + "/config", "wb").write(cfg)
d = dfs + "/dri/0/"
open(d + "name", "w").write("i915 dev=0000:00:02.0 unique=0000:00:02.0\n")
for k, v in (("pri", [2, 13, 13, 13, 21, 31]), ("spr", [2, 13, 13, 13, 21, 31]), ("cur", [2, 13, 13, 13, 21, 32])):
    open(d + "i915_%s_wm_latency" % k, "w").write("".join("WM%d %d (%d.0 usec)\n" % (i, x, x) for i, x in enumerate(v)))
open(d + "i915_sagv_status", "w").write("SAGV available: yes\nSAGV modparam: enabled\nSAGV status: enabled\n")
open(d + "i915_display_info", "w").write(
    "CRTC info\n---------\n[CRTC:80:pipe A]:\n\tuapi: enable=no, active=no, mode=\"\": 0 0 0 0 0 0 0 0 0 0 0x0 0x0\n"
    "[CRTC:131:pipe B]:\n\tuapi: enable=yes, active=yes, mode=\"1920x1080\": 60 148500 1920 2008 2052 2200 1080 1084 1089 1125 0x40 0x5\n")
open(d + "i915_dmc_info", "w").write("DMC initialized: yes\nfw loaded: yes\npath: i915/adls_dmc_ver2_01.bin\nversion: 2.1\n")
open(d + "gt0/uc/guc_info", "w").write("GuC firmware: i915/tgl_guc_70.bin\n\tstatus: RUNNING\n\tversion: wanted 70.0.0, found 70.49.4\n")
blob = os.urandom(335360)
open(fw + "/i915/tgl_guc_70.bin", "wb").write(blob)
if shutil.which("zstd"):
    subprocess.run(["zstd", "-q", "--rm", fw + "/i915/tgl_guc_70.bin"], check=True)
env = dict(os.environ, GBL_GPU=gpu, GBL_DEBUGFS=dfs, GBL_FW=fw)
r = subprocess.run([sys.executable, gbl, "desk"], input="\n", capture_output=True, text=True, cwd=t, env=env)
out = r.stdout
print(out)
got = {}
fails = []
for l in out.splitlines():
    m = re.match(r"GB-L (\S+) = (.*) chk (\d\d)$", l)
    if m:
        got[m.group(1)] = m.group(2)
        body = "%s = %s" % (m.group(1), m.group(2))
        if sum(body.encode()) % 97 != int(m.group(3)):
            fails.append("chk " + m.group(1))
hx = lambda offs: " ".join("%08x" % val(o) for o in offs)
want = {
    "lat_pri": "2 13 13 13 21 31", "lat_cur": "2 13 13 13 21 32",
    "sagv": "SAGV available: yes; SAGV modparam: enabled; SAGV status: enabled",
    "plane_ctl": hx([0x71180]), "pwm": hx([0x71240 + 4 * i for i in range(6)]),
    "pwm_sagv_sagvtr_tr": hx([0x71258, 0x7125C, 0x71268]), "pbuf": hx([0x7127C]),
    "cwm": hx([0x71140 + 4 * i for i in range(6)]), "cwm_sagv_sagvtr_tr": hx([0x71158, 0x7115C, 0x71168]),
    "cbuf_curcntr": hx([0x7117C, 0x71080]), "pipesrc_htotal": hx([0x6101C, 0x61000]),
    "linetime": hx([0x45274]), "dbuf_s0_s1": hx([0x45008, 0x44FE8]),
    "mbus_dcstate_arb2": hx([0x4438C, 0x45504, 0x45004]), "stolen_rsvd": hx([0x1082C0]),
    "ggc_bsm5c_bsm": "fec1 00000000 000000007c800000", "dmc": "yes 2.1", "guc_loaded": "70.49.4 RUNNING",
    "guc_blob": "335360 sha256 " + hashlib.sha256(blob).hexdigest(), "vtd_active": "no line",
}
for k, v in want.items():
    if got.get(k) != v:
        fails.append("%s: got %r want %r" % (k, got.get(k), v))
if not got.get("pipe", "").startswith('B mode "1920x1080"'):
    fails.append("pipe: %r" % got.get("pipe"))
screen = [l for l in out.splitlines() if l.startswith("GB-L ") and not l.startswith("GB-L file")]
dig = hashlib.sha256("\n".join(screen[:-1]).encode()).hexdigest()[:16]
if got.get("digest") != dig:
    fails.append("digest")
m = re.search(r"GB-L file (\S+) sha256 ([0-9a-f]{64})", out)
if not m or hashlib.sha256(open(m.group(1), "rb").read()).hexdigest() != m.group(2):
    fails.append("file sha256")
print("test_gbl: %d values checked, %s" % (len(want) + 3, "PASS" if not fails else "FAIL"))
for f in fails:
    print("  FAIL " + f)
sys.exit(1 if fails else 0)
PY
