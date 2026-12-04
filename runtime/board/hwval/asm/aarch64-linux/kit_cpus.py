"""CPU parts of this machine, for one pinned run per part (python >= 3.6).

A "part" is a distinct core design the kit must run on:
  AArch64: a distinct MIDR_EL1 implementer and part number (from
           /sys/devices/system/cpu/cpu<N>/regs/identification/midr_el1, else
           the per-processor "CPU implementer"/"CPU part" of /proc/cpuinfo),
           so a big.LITTLE SoC gives one part per core type;
  x86-64:  the core type of a hybrid CPU (/sys/devices/cpu_core/cpus and
           /sys/devices/cpu_atom/cpus, the kernel's hybrid PMU lists), else one
           part per distinct "model name" (normally a single part).
The representative CPU of a part is its first allowed CPU that is the first
SMT sibling of its core. KIT_CPU=N runs on CPU N only; KIT_PARTS=first runs
only the first part (the earlier single-CPU behaviour); KIT_PART_CPUS=0,1
(testing) makes each listed CPU a part of its own. python3 kit_cpus.py lists
the parts; --selftest checks the grouping on a fake Arm SoC and x86 hybrid.
"""
import os

SYS = "/sys/devices/system/cpu"


def _read(path):
    try:
        with open(path) as f:
            return f.read().strip()
    except (OSError, IOError):
        return None


def cpulist(text):
    """'0-3,8,10-11' -> [0, 1, 2, 3, 8, 10, 11]"""
    out = []
    for part in (text or "").replace("\n", ",").split(","):
        part = part.strip()
        if not part:
            continue
        if "-" in part:
            a, b = part.split("-", 1)
            if a.isdigit() and b.isdigit():
                out.extend(range(int(a), int(b) + 1))
        elif part.isdigit():
            out.append(int(part))
    return out


def allowed_cpus():
    try:
        return sorted(os.sched_getaffinity(0))
    except (AttributeError, OSError):
        return []


def cpuinfo_blocks():
    """processor number -> {key: value} from /proc/cpuinfo."""
    blocks, cur = {}, None
    try:
        with open("/proc/cpuinfo") as f:
            for line in f:
                k, sep, v = line.partition(":")
                if not sep:
                    continue
                k, v = k.strip(), v.strip()
                if k == "processor" and v.isdigit():
                    cur = int(v)
                    blocks[cur] = {}
                elif cur is not None:
                    blocks[cur][k] = v
    except (OSError, IOError):
        pass
    return blocks


def midr(cpu, blocks):
    """(MIDR value or None, 'implementer:part' key or None) for an AArch64 CPU."""
    v = _read("%s/cpu%d/regs/identification/midr_el1" % (SYS, cpu))
    if v:
        try:
            m = int(v, 16)
            return m, "0x%02x:0x%03x" % ((m >> 24) & 0xFF, (m >> 4) & 0xFFF)
        except ValueError:
            pass
    b = blocks.get(cpu, {})
    if "CPU part" in b:
        try:
            impl, part = int(b.get("CPU implementer", "0"), 16), int(b["CPU part"], 16)
            var, rev = int(b.get("CPU variant", "0"), 16), int(b.get("CPU revision", "0"))
            arch = 0xF
            return (impl << 24 | var << 20 | arch << 16 | part << 4 | rev), "0x%02x:0x%03x" % (impl, part)
        except ValueError:
            pass
    return None, None


def first_sibling(cpu):
    sib = _read("%s/cpu%d/topology/thread_siblings_list" % (SYS, cpu))
    lst = cpulist(sib)
    return not lst or lst[0] == cpu


def parts():
    """[{cpu, key, label, members, midr}] in order of the first member."""
    cpus = allowed_cpus()
    if not cpus:
        return [{"cpu": None, "key": "unknown", "label": "sched_getaffinity unavailable", "members": [], "midr": None}]
    if os.environ.get("KIT_CPU"):
        c = int(os.environ["KIT_CPU"])
        return [{"cpu": c, "key": "KIT_CPU", "label": "KIT_CPU=%d" % c, "members": [c], "midr": None}]
    if os.environ.get("KIT_PART_CPUS"):  # testing: each listed CPU is its own part
        return [{"cpu": c, "key": "cpu%d" % c, "label": "KIT_PART_CPUS cpu %d" % c, "members": [c], "midr": None}
                for c in cpulist(os.environ["KIT_PART_CPUS"]) if c in cpus]
    return group(cpus, cpuinfo_blocks())


def group(cpus, blocks, read=None):
    """Groups cpus into parts; read(path) defaults to reading sysfs (a test passes a fake)."""
    global _read
    saved = _read
    if read is not None:
        _read = read
    try:
        return _group(cpus, blocks)
    finally:
        _read = saved


def _group(cpus, blocks):
    hybrid = {}
    for t in ("cpu_core", "cpu_atom"):
        for c in cpulist(_read("/sys/devices/%s/cpus" % t)):
            hybrid[c] = t
    groups, order, midrs = {}, [], {}
    for c in cpus:
        m, key = midr(c, blocks)
        if key:
            label = "MIDR part %s" % key
            midrs[c] = m
        elif hybrid:
            key = hybrid.get(c, "unlisted")
            label = "core type %s" % key
        else:
            key = blocks.get(c, {}).get("model name", "all")
            label = "model %s" % key
        if key not in groups:
            groups[key] = {"key": key, "label": label, "members": []}
            order.append(key)
        groups[key]["members"].append(c)
    out = []
    for key in order:
        g = groups[key]
        rep = next((c for c in g["members"] if first_sibling(c)), g["members"][0])
        g["cpu"] = rep
        g["midr"] = "%#x" % midrs[rep] if rep in midrs else None
        out.append(g)
    if os.environ.get("KIT_PARTS") == "first":
        out = out[:1]
    return out


def selftest():
    """Groups a fake big.LITTLE SoC (A520 x2, A720 x5, X4 x1, as the frame) and a fake
    x86 hybrid (4 P-cores with SMT, 4 E-cores); returns a list of errors."""
    errs = []
    frame = dict(("/sys/devices/system/cpu/cpu%d/regs/identification/midr_el1" % c,
                  "0x00000000%08x" % (0x410FD800 if c < 2 else 0x410FD811 if c < 7 else 0x410FD821))
                 for c in range(8))
    ps = group(list(range(8)), {}, lambda p: frame.get(p))
    got = [(p["cpu"], p["key"], len(p["members"]), p["midr"]) for p in ps]
    want = [(0, "0x41:0xd80", 2, "0x410fd800"), (2, "0x41:0xd81", 5, "0x410fd811"), (7, "0x41:0xd82", 1, "0x410fd821")]
    if got != want:
        errs.append("frame grouping %s, want %s" % (got, want))
    hy = {"/sys/devices/cpu_core/cpus": "0-7", "/sys/devices/cpu_atom/cpus": "8-11"}
    for c in range(12):
        hy["/sys/devices/system/cpu/cpu%d/topology/thread_siblings_list" % c] = \
            "%d,%d" % (c & ~1, (c & ~1) + 1) if c < 8 else str(c)
    ps = group(list(range(1, 12)), {}, lambda p: hy.get(p))
    got = [(p["cpu"], p["key"], len(p["members"])) for p in ps]
    want = [(2, "cpu_core", 7), (8, "cpu_atom", 4)]
    if got != want:
        errs.append("hybrid grouping %s, want %s" % (got, want))
    ps = group([0, 1], {0: {"CPU implementer": "0x41", "CPU part": "0xd81", "CPU variant": "0x0", "CPU revision": "1"},
                        1: {"CPU implementer": "0x41", "CPU part": "0xd82", "CPU variant": "0x0", "CPU revision": "1"}},
               lambda p: None)
    if [p["key"] for p in ps] != ["0x41:0xd81", "0x41:0xd82"]:
        errs.append("cpuinfo fallback grouping %s" % [p["key"] for p in ps])
    return errs


def pin(cpu):
    """Pins this process (and its children) to cpu; returns an error string or None."""
    if cpu is None:
        return "no CPU to pin to"
    try:
        os.sched_setaffinity(0, {cpu})
        return None
    except OSError as e:
        return "pinning failed: %s" % e


if __name__ == "__main__":
    import sys
    if sys.argv[1:] == ["--selftest"]:
        e = selftest()
        print("kit_cpus selftest: " + ("PASS" if not e else "FAIL: " + "; ".join(e)))
        sys.exit(1 if e else 0)
    for p in parts():
        print("cpu %s  %s  members %s  midr %s" % (p["cpu"], p["label"], p["members"], p["midr"]))
