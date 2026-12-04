#!/usr/bin/env python3
"""Records native results of the Kraken instruction tests on this machine.

Runs on the target with python3 (>= 3.6), as and ld only. For every entry of
kit.json it generates build/<dump>/<source>.s: the test (x86-64: after its
movabsq input prelude) wrapped by get_boilerplate from harness/boilerplate.py,
a verbatim extract of the gate harness. The md5 of every generated source is
checked against the one gen_kit.py recorded from the gate harness itself, so a
mismatch stops the run. It then assembles, links and runs it natively with the
recorded initial registers (AArch64: on stdin, as the gate does) and writes the
raw final-state dump to results/results.json. Nothing is compared here; the home
side (compare.py) runs Kraken on the same tests and inputs.

A test that needs a CPU feature this machine lacks (from /proc/cpuinfo
flags/Features; per test in kit.json "needs") is skipped and recorded as
skipped, except tzcnt/lzcnt (bmi1/abm), which run anyway: without the feature
the CPU executes them as bsf/bsr, and that result is wanted. On an x86-64 CPU
without AVX the gate boilerplate's ymm dump cannot run, so the gen_sse/ copy
(xmm dump at the same offsets) is used and recorded as "dump": "sse".

The tests are single-threaded. The process pins itself (sched_setaffinity, no
root) to the first logical CPU of the first physical core it may run on, or to
KIT_CPU if set, and records the CPU and the topology.

With --all-parts (run_all.sh uses it) it runs once per CPU part (kit_cpus.py:
each distinct MIDR part on AArch64, each core type of an x86-64 hybrid),
pinned to that part's first CPU: results/results.json (--out) is the first
part, results/cpu<N>/results.json (next to --out) the others; each records
its "part".

Usage: python3 record.py [--all-parts] [--only SUBSTRING] [--runner 'qemu-aarch64 -cpu max']
Environment: AS, LD override the assembler and linker commands; KIT_CPU pins
to that CPU; KIT_FORCE_SSE=1 uses the no-AVX dump even if AVX is present;
KIT_FEATURES="a b" replaces the detected CPU features (for testing).
"""
import argparse
import sys as _sys
_sys.dont_write_bytecode = True
import binascii
import hashlib
import importlib.util
import re
import resource
import json
import os
import shlex
import shutil
import signal
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
TIMEOUT_SECONDS = 50


def tool(env_name, default):
    v = os.environ.get(env_name)
    return shlex.split(v) if v else default


def sse_boilerplate(text):
    """Same as gen_kit.py's: the ymm dump becomes an xmm dump (no AVX)."""
    return re.sub(r"vmovups %ymm(\d+), ", r"movups %xmm\1, ", text)


def load_boilerplate():
    spec = importlib.util.spec_from_file_location("boilerplate", os.path.join(HERE, "harness", "boilerplate.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def no_core():
    """No core dumps, for this process and the tests it starts (the extras
    that must trap would leave one per run). The limit is 1 byte, not 0: with
    a piped core_pattern (systemd-coredump) the kernel ignores a limit of 0 and
    still hands every trap to the handler (about 0.25 s each), while a limit of
    1 skips pipes and is below the smallest core file."""
    for lim in ((1, 1), (0, 0)):
        try:
            resource.setrlimit(resource.RLIMIT_CORE, lim)
            return
        except (ValueError, OSError):
            pass


def cpu_features():
    if os.environ.get("KIT_FEATURES") is not None:
        return set(os.environ["KIT_FEATURES"].split()), "KIT_FEATURES"
    try:
        with open("/proc/cpuinfo") as f:
            for line in f:
                k = line.split(":", 1)[0].strip()
                if k in ("flags", "Features"):
                    return set(line.split(":", 1)[1].split()), "/proc/cpuinfo " + k
    except OSError:
        pass
    return set(), "none found"


def cpu_model():
    keys = ("model name", "Model name", "Hardware", "CPU part")
    found = {}
    try:
        with open("/proc/cpuinfo") as f:
            for line in f:
                k, _, v = line.partition(":")
                k = k.strip()
                if k in keys and k not in found:
                    found[k] = v.strip()
    except OSError:
        pass
    for k in keys:
        if found.get(k):
            return found[k] if k != "CPU part" else "CPU part " + found[k]
    try:
        out = subprocess.run(["lscpu"], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL).stdout.decode()
        for line in out.splitlines():
            if line.startswith("Model name:"):
                return line.split(":", 1)[1].strip()
    except OSError:
        pass
    return "unknown"


def topology():
    """cpu -> (package, core id, siblings) from sysfs; {} if unavailable."""
    topo = {}
    base = "/sys/devices/system/cpu"
    try:
        names = sorted((n for n in os.listdir(base) if n[3:].isdigit() and n.startswith("cpu")),
                       key=lambda n: int(n[3:]))
    except OSError:
        return topo
    for n in names:
        d = os.path.join(base, n, "topology")
        def rd(x):
            try:
                with open(os.path.join(d, x)) as f:
                    return f.read().strip()
            except OSError:
                return "?"
        topo[int(n[3:])] = {"package": rd("physical_package_id"), "core": rd("core_id"),
                            "siblings": rd("thread_siblings_list")}
    return topo


def pin(topo):
    try:
        allowed = sorted(os.sched_getaffinity(0))
    except (AttributeError, OSError):
        return None, "sched_getaffinity unavailable"
    if os.environ.get("KIT_CPU"):
        cpu = int(os.environ["KIT_CPU"])
        why = "KIT_CPU"
    else:
        cpu = None
        for c in allowed:  # the first logical CPU of a physical core
            sib = topo.get(c, {}).get("siblings", "")
            first = sib.replace("-", ",").split(",")[0]
            if not first.isdigit() or int(first) == c:
                cpu = c
                break
        cpu = allowed[0] if cpu is None else cpu
        why = "first logical CPU of the first allowed physical core"
    try:
        os.sched_setaffinity(0, {cpu})
        return cpu, why
    except OSError as e:
        return None, "pinning failed: %s" % e


def run_all_parts(args):
    """Runs this script once per CPU part, pinned to the part's representative
    CPU (KIT_CPU); returns the worst exit status."""
    spec = importlib.util.spec_from_file_location("kit_cpus", os.path.join(HERE, "kit_cpus.py"))
    kc = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(kc)
    plist = kc.parts()
    print("CPU parts: " + "; ".join("cpu %s (%s, %d CPUs)" % (p["cpu"], p["label"], len(p["members"]))
                                    for p in plist))
    worst = 0
    for i, p in enumerate(plist):
        out = args.out if i == 0 else os.path.join(os.path.dirname(os.path.abspath(args.out)),
                                                   "cpu%s" % p["cpu"], "results.json")
        cmd = [sys.executable, os.path.abspath(__file__), "--out", out]
        if args.only:
            cmd += ["--only", args.only]
        if args.runner:
            cmd += ["--runner", args.runner]
        env = dict(os.environ)
        if p["cpu"] is not None:
            env["KIT_CPU"] = str(p["cpu"])
        env["KIT_PART_JSON"] = json.dumps(p, sort_keys=True)
        print("== part %d of %d: CPU %s (%s) -> %s" % (i + 1, len(plist), p["cpu"], p["label"],
                                                       os.path.relpath(out, HERE)))
        sys.stdout.flush()
        worst = max(worst, subprocess.call(cmd, env=env))
    return worst


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--only", default=None, help="run only entries whose id contains this")
    ap.add_argument("--runner", default="", help="prefix command (for example qemu-aarch64 -cpu max)")
    ap.add_argument("--out", default=os.path.join(HERE, "results", "results.json"))
    ap.add_argument("--all-parts", action="store_true",
                    help="one pinned run per CPU part (kit_cpus.py): the first part writes --out, "
                         "the others results/cpu<N>/results.json")
    args = ap.parse_args()
    if args.all_parts:
        sys.exit(run_all_parts(args))

    with open(os.path.join(HERE, "kit.json")) as f:
        kit = json.load(f)
    isa = kit["isa"]
    as_cmd = tool("AS", kit["as_default"]) + kit.get("as_flags", [])
    ld_cmd = tool("LD", kit["ld_default"])
    runner = shlex.split(args.runner)
    no_core()
    feats, feat_src = cpu_features()
    if runner and os.environ.get("KIT_FEATURES") is None:
        # an emulator (qemu-aarch64 -cpu max): this host's /proc/cpuinfo says nothing about it
        feats = set(f for e in kit["entries"] for f in e.get("needs", [])) | {"avx"}
        feat_src = "assumed: every feature (--runner given)"
    run_anyway = set(kit.get("run_anyway", []))
    gen_dir = "gen"
    if isa == "x64" and ("avx" not in feats or os.environ.get("KIT_FORCE_SSE") == "1"):
        gen_dir = "gen_sse"
        print("NOTE: no AVX (or KIT_FORCE_SSE=1): using the xmm-only dump (gen_sse/); AVX tests are skipped")
    topo = topology()
    cpu, pin_why = pin(topo)
    print("pinned to CPU %s (%s)" % (cpu, pin_why))
    build = os.path.join(HERE, "build", gen_dir)
    os.makedirs(build, exist_ok=True)
    os.makedirs(os.path.dirname(args.out), exist_ok=True)

    built = {}  # source -> (binary path or None, error)
    bp = load_boilerplate()

    def build_one(e):
        src = e["source"]
        if src in built:
            return built[src]
        with open(os.path.join(HERE, "tests", e["test"])) as f:
            text = bp.get_boilerplate(e.get("prelude", "") + f.read())
        want = e["md5"]
        if gen_dir == "gen_sse":
            text, want = sse_boilerplate(text), e["md5_sse"]
        if hashlib.md5(text.encode()).hexdigest() != want:
            sys.exit("generated source for %s differs from the kit's (md5): the kit is damaged" % e["id"])
        s = os.path.join(build, src + ".s")
        with open(s, "w") as f:
            f.write(text)
        o = os.path.join(build, src + ".o")
        b = os.path.join(build, src + ".bin")
        try:
            subprocess.run(as_cmd + ["-o", o, s], check=True,
                           stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            subprocess.run(ld_cmd + ["-o", b, o], check=True,
                           stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            built[src] = (b, None)
        except subprocess.CalledProcessError as e:
            err = (e.stderr or b"").decode(errors="replace").strip()
            built[src] = (None, "build failed (%s): %s" % (e.cmd[0], err))
        return built[src]

    results = {}
    t0 = time.time()
    entries = [e for e in kit["entries"] if not args.only or args.only in e["id"]]
    for i, e in enumerate(entries):
        r = {"source": e["source"]}
        missing = [f for f in e.get("needs", []) if f not in feats]
        if gen_dir == "gen_sse" and "avx" not in missing and "avx" in e.get("needs", []):
            missing.append("avx")
        if missing:
            r["cpu_lacks"] = missing
        skip = [f for f in missing if f not in run_anyway]
        if skip:
            r["skipped"] = "CPU lacks " + ",".join(skip)
            results[e["id"]] = r
            sys.stdout.write("[%4d/%d] %-60s SKIPPED (%s)\n" % (i + 1, len(entries), e["id"], r["skipped"]))
            continue
        b, err = build_one(e)
        if err:
            r["error"] = err
        else:
            stdin = binascii.unhexlify(e["stdin_hex"]) if e.get("stdin_hex") else b""
            try:
                p = subprocess.run(runner + [b], input=stdin, stdout=subprocess.PIPE,
                                   stderr=subprocess.PIPE, timeout=TIMEOUT_SECONDS,
                                   cwd=build)
                r["returncode"] = p.returncode
                if p.returncode < 0:
                    try:
                        r["signal"] = signal.Signals(-p.returncode).name
                    except ValueError:
                        r["signal"] = str(-p.returncode)
                r["raw_hex"] = binascii.hexlify(p.stdout).decode()
                if p.stderr:
                    r["stderr"] = p.stderr.decode(errors="replace")[-2000:]
                if p.returncode != 0 or len(p.stdout) != kit["dump_bytes"]:
                    r["error"] = "returncode %d, %d of %d dump bytes" % (
                        p.returncode, len(p.stdout), kit["dump_bytes"])
            except subprocess.TimeoutExpired:
                r["error"] = "timeout after %ds" % TIMEOUT_SECONDS
        results[e["id"]] = r
        status = "ERR " + r["error"].splitlines()[0][:60] if "error" in r else "ok"
        if missing:
            status += " (CPU lacks %s: run anyway, e.g. tzcnt executes as bsf)" % ",".join(missing)
        sys.stdout.write("[%4d/%d] %-60s %s\n" % (i + 1, len(entries), e["id"], status))
        sys.stdout.flush()

    out = {
        "kit": kit["kit"], "isa": isa, "kit_version": kit["kit_version"],
        "generated_from": kit["generated_from"],
        "runner": runner, "as": as_cmd, "ld": ld_cmd,
        "uname": " ".join(os.uname()),
        "model": cpu_model(),
        "started": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(t0)),
        "seconds": round(time.time() - t0, 1),
        "partial": bool(args.only),
        "dump": "sse" if gen_dir == "gen_sse" else "full",
        "cpu_features": sorted(feats), "cpu_features_source": feat_src,
        "pinned_cpu": cpu, "pinning": pin_why, "topology": {str(k): v for k, v in topo.items()},
        "part": json.loads(os.environ.get("KIT_PART_JSON", "null")),
        "results": results,
    }
    with open(args.out, "w") as f:
        json.dump(out, f, indent=1, sort_keys=True)
    n_err = sum(1 for r in results.values() if "error" in r)
    n_skip = sum(1 for r in results.values() if "skipped" in r)
    print("wrote %s: %d entries, %d with errors (errors are data, not failures), %d skipped, %.0fs"
          % (args.out, len(results), n_err, n_skip, time.time() - t0))


if __name__ == "__main__":
    if sys.argv[1:] == ["--model-tag"]:
        import re
        print(re.sub(r"[^A-Za-z0-9]+", "-", cpu_model()).strip("-")[:40] or "unknown")
    else:
        main()
