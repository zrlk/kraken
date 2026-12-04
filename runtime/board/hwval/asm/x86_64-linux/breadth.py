#!/usr/bin/env python3
"""Breadth runs: many register inputs per instruction form, on every CPU part.

Runs on the target with python3 (>= 3.6), as and ld only. breadth.json lists
the forms (the instruction forms the compiler emits: x86-64 xchg, lock xadd,
the 8- and 16-bit locked forms, div/idiv including divide errors, cqo, tzcnt,
popcnt, %fs: moves with base 0 and with a non-zero base, fences; AArch64
acquire/release loads and stores of every width, SWP/LDADD in every ordering,
DMB/DSB, TPIDR_EL0, narrow stores and atomics). Each form runs with "count"
(default 1000) inputs that breadth_inputs.py generates from fixed seeds; the
home side (compare_breadth.py) generates the same list, so inputs are never
stored, only their md5.

AArch64: one binary per form (the gate boilerplate, md5-checked as in
record.py); each input is the 248 bytes of x0..x30 on stdin, as the gate does.
x86-64: Kraken's runner takes no initial registers, so an input is a movabsq
prelude in the test text. Instead of assembling 1000 sources per form, the
form is assembled once with placeholder immediates (breadth_inputs.x64_sentinels)
and each placeholder's 8 bytes are found (exactly once) in the linked binary
and replaced per input. The first inputs of every form are also assembled in
full and must give byte-identical binaries; otherwise the form falls back to
one assembly per input (recorded as "build": "per-input").

One pinned run per CPU part (kit_cpus.py); results go to
results/breadth/cpu<N>.json with each input's raw final-state dump (trailing
zero bytes trimmed) or its error/signal, and the seconds per form.

Usage: python3 breadth.py [--n COUNT] [--only SUBSTRING] [--runner 'qemu-aarch64 -cpu max']
Environment: KIT_BREADTH_N sets the count (for a quick run); KIT_CPU,
KIT_PARTS=first as in record.py; AS, LD as in record.py.
"""
import argparse
import sys as _sys
_sys.dont_write_bytecode = True
import binascii
import hashlib
import importlib.util
import json
import os
import shlex
import signal
import struct
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
TIMEOUT_SECONDS = 20
CHECK_FULL = 3  # inputs per x86-64 form also assembled in full (patch check)


def load(name):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, name + ".py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def find_once(blob, needle):
    i = blob.find(needle)
    if i < 0 or blob.find(needle, i + 1) >= 0:
        return None
    return i


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, default=int(os.environ.get("KIT_BREADTH_N", "0") or 0))
    ap.add_argument("--only", default=None)
    ap.add_argument("--runner", default="")
    ap.add_argument("--outdir", default=os.path.join(HERE, "results", "breadth"))
    args = ap.parse_args()

    rec = load("record")
    bi = load("breadth_inputs")
    kc = load("kit_cpus")
    bp = rec.load_boilerplate()
    with open(os.path.join(HERE, "kit.json")) as f:
        kit = json.load(f)
    with open(os.path.join(HERE, "breadth.json")) as f:
        br = json.load(f)
    isa = kit["isa"]
    as_cmd = rec.tool("AS", kit["as_default"]) + kit.get("as_flags", [])
    ld_cmd = rec.tool("LD", kit["ld_default"])
    runner = shlex.split(args.runner)
    rec.no_core()
    feats, feat_src = rec.cpu_features()
    if runner and os.environ.get("KIT_FEATURES") is None:
        feats = set(f for fm in br["forms"] for f in fm.get("needs", [])) | {"avx"}
        feat_src = "assumed: every feature (--runner given)"
    sse = isa == "x64" and ("avx" not in feats or os.environ.get("KIT_FORCE_SSE") == "1")
    run_anyway = set(kit.get("run_anyway", []))
    count = args.n or br["count"]
    regs = bi.X64_REGS if isa == "x64" else bi.A64_REGS
    build = os.path.join(HERE, "build", "breadth")
    os.makedirs(build, exist_ok=True)
    os.makedirs(args.outdir, exist_ok=True)
    forms = [fm for fm in br["forms"] if not args.only or args.only in fm["name"]]
    t_all = time.time()

    def assemble(text, stem, sub):
        # the same file name in every subdirectory: as records it in the symbol table
        os.makedirs(os.path.join(build, sub), exist_ok=True)
        s, o, b = (os.path.join(build, sub, stem + x) for x in (".s", ".o", ".bin"))
        with open(s, "w") as f:
            f.write(text)
        try:
            subprocess.run(as_cmd + ["-o", o, s], check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            subprocess.run(ld_cmd + ["-o", b, o], check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        except subprocess.CalledProcessError as e:
            return None, "build failed (%s): %s" % (e.cmd[0], (e.stderr or b"").decode(errors="replace").strip()[:500])
        return b, None

    def gen_text(test_text, prelude):
        text = bp.get_boilerplate(prelude + test_text)
        return rec.sse_boilerplate(text) if sse else text

    # Build every form once (shared by all parts).
    built = {}
    for fm in forms:
        name = fm["name"]
        info = {"needs_missing": [f for f in fm.get("needs", []) if f not in feats]}
        if sse and "avx" in fm.get("needs", []) and "avx" not in info["needs_missing"]:
            info["needs_missing"].append("avx")
        skip = [f for f in info["needs_missing"] if f not in run_anyway]
        if skip:
            info["skipped"] = "CPU lacks " + ",".join(skip)
            built[name] = info
            print("%-28s SKIPPED (%s)" % (name, info["skipped"]))
            continue
        with open(os.path.join(HERE, "tests", fm["test"])) as f:
            test_text = f.read()
        lst = bi.inputs(name, count, regs)
        info["inputs"] = lst
        info["inputs_md5"] = bi.inputs_md5(lst, regs)
        t0 = time.time()
        if isa == "a64":
            text = gen_text(test_text, "")
            if hashlib.md5(text.encode()).hexdigest() != fm["md5"]:
                sys.exit("generated source for %s differs from the kit's (md5): the kit is damaged" % name)
            info["bin"], info["error"] = assemble(text, name, "bin")
            info["build"] = "one binary, inputs on stdin"
        else:
            sent = bi.x64_sentinels()
            text = gen_text(test_text, bi.x64_prelude(sent))
            want = fm["md5_template_sse"] if sse else fm["md5_template"]
            if hashlib.md5(text.encode()).hexdigest() != want:
                sys.exit("generated template for %s differs from the kit's (md5): the kit is damaged" % name)
            b, err = assemble(text, name, "template")
            info["error"] = err
            info["test_text"] = test_text
            if b:
                with open(b, "rb") as f:
                    blob = f.read()
                offs = {}
                for r in regs:
                    o = find_once(blob, struct.pack("<Q", sent[r]))
                    if o is None:
                        break
                    offs[r] = o
                ok = len(offs) == len(regs)
                for k in range(min(CHECK_FULL, count)) if ok else []:
                    fb, ferr = assemble(gen_text(test_text, bi.x64_prelude(lst[k])), name, "check")
                    if ferr:
                        ok = False
                        break
                    with open(fb, "rb") as f:
                        full = f.read()
                    patched = bytearray(blob)
                    for r in regs:
                        patched[offs[r]:offs[r] + 8] = struct.pack("<Q", lst[k][r])
                    if bytes(patched) != full:
                        ok = False
                        break
                if ok:
                    info.update(blob=blob, offs=offs, build="template patched per input (%d full checks equal)"
                                % min(CHECK_FULL, count))
                else:
                    info["build"] = "per-input"
        info["build_seconds"] = round(time.time() - t0, 2)
        built[name] = info
        print("%-28s built: %s%s" % (name, info.get("build"), " ERROR " + info["error"] if info.get("error") else ""))
        sys.stdout.flush()

    def run_bin(path, stdin):
        try:
            p = subprocess.run(runner + [path], input=stdin, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                               timeout=TIMEOUT_SECONDS, cwd=build)
        except subprocess.TimeoutExpired:
            return {"error": "timeout after %ds" % TIMEOUT_SECONDS}
        if p.returncode != 0 or len(p.stdout) != kit["dump_bytes"]:
            r = {"error": "returncode %d, %d of %d dump bytes" % (p.returncode, len(p.stdout), kit["dump_bytes"])}
            if p.returncode < 0:
                try:
                    r["signal"] = signal.Signals(-p.returncode).name
                except ValueError:
                    r["signal"] = str(-p.returncode)
            return r
        raw = p.stdout
        while raw.endswith(b"\0"):
            raw = raw[:-1]
        return binascii.hexlify(raw).decode()

    plist = kc.parts()
    print("CPU parts: " + "; ".join("cpu %s (%s)" % (p["cpu"], p["label"]) for p in plist))
    for p in plist:
        pin_err = kc.pin(p["cpu"])
        tp = time.time()
        out = {"kit": kit["kit"], "isa": isa, "generated_from": kit["generated_from"],
               "breadth_generated_from": br["generated_from"], "part": p, "pin_error": pin_err,
               "uname": " ".join(os.uname()), "model": rec.cpu_model(), "runner": runner,
               "started": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(tp)),
               "dump": "sse" if sse else "full", "dump_bytes": kit["dump_bytes"], "count": count,
               "cpu_features_source": feat_src, "partial": bool(args.only or args.n), "forms": {}}
        print("== CPU %s (%s)%s" % (p["cpu"], p["label"], " " + pin_err if pin_err else ""))
        for fm in forms:
            name = fm["name"]
            info = built[name]
            fr = {"test": fm["test"], "needs_missing": info["needs_missing"]}
            out["forms"][name] = fr
            if "skipped" in info:
                fr["skipped"] = info["skipped"]
                continue
            fr.update(inputs_md5=info["inputs_md5"], build=info.get("build"), build_seconds=info["build_seconds"])
            if info.get("error"):
                fr["error"] = info["error"]
                continue
            t0 = time.time()
            res = []
            lst = info["inputs"]
            if isa == "a64":
                for d in lst:
                    res.append(run_bin(info["bin"], struct.pack("<31Q", *[d[r] for r in regs])))
            elif "blob" in info:
                runf = os.path.join(build, "template", name + ".run.bin")
                for d in lst:
                    patched = bytearray(info["blob"])
                    for r in regs:
                        patched[info["offs"][r]:info["offs"][r] + 8] = struct.pack("<Q", d[r])
                    with open(runf, "wb") as f:
                        f.write(patched)
                    os.chmod(runf, 0o755)
                    res.append(run_bin(runf, b""))
            else:
                for k, d in enumerate(lst):
                    b, err = assemble(gen_text(info["test_text"], bi.x64_prelude(d)), name, "per-input")
                    res.append({"error": err} if err else run_bin(b, b""))
            fr["results"] = res
            fr["seconds"] = round(time.time() - t0, 2)
            n_err = sum(1 for r in res if isinstance(r, dict))
            print("  %-26s %d inputs, %d errors/traps (data), %.1fs" % (name, len(res), n_err, fr["seconds"]))
            sys.stdout.flush()
        out["seconds"] = round(time.time() - tp, 1)
        path = os.path.join(args.outdir, "cpu%s.json" % p["cpu"])
        with open(path, "w") as f:
            json.dump(out, f, sort_keys=True, separators=(",", ":"))
        print("wrote %s (%.0fs)" % (os.path.relpath(path, HERE), out["seconds"]))
    print("breadth: %d forms x %d inputs on %d CPU part(s), %.0fs in total"
          % (len(forms), count, len(plist), time.time() - t_all))


if __name__ == "__main__":
    main()
