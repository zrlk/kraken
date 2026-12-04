#!/usr/bin/env python3
"""Compares the breadth runs (breadth.py) with Kraken, per form and CPU part.

  python3 compare_breadth.py RESULTS --kraken-bin DIR [--kit DIR] [-j N]
                             [--only S] [--inject] [--json OUT]

RESULTS is the results tarball brought back from the target (or a directory
holding results/breadth/cpu<N>.json). For every form the inputs are generated
again with the kit's breadth_inputs.py and checked against the recorded md5.
Kraken runs each (form, input) once (the inputs are the same on every part):
x86-64 the test text after the movabsq prelude with krakenrunner_x64, AArch64
the test with the initial registers with krakenrunner_aarch64, through the
gate harness copy in <kit>/harness/asm_tests.py, so the flag masks
('# Undefined flags:') are the harness's.

A form marked native_only (the non-zero %fs base) cannot run in Kraken's
sequential runner (no system calls, no initial fsBase). Kraken runs its twin:
'syscall' -> 'xorl %eax, %eax' (arch_prctl returns 0), '%fs:D(,X,S)' ->
'D(%r12,X,S)', '%fs:D' -> 'D(%r12)', where r12 holds the base in the test.
That checks the hardware against the model's rule (a %fs: operand addresses
fsBase plus the operand's address); Kraken's own fsBase arithmetic is covered
by the Semantics.lean unit examples, not by this run.

Classes per input (per part):
  agree          same registers and flags
  FINDING        the hardware completed with a value Kraken forbids (a
                 register or an unmasked flag differs), or completed where
                 Kraken failed
  undef_flags    differs only in flags the test masks (information)
  both_trap      both trapped; the kinds are checked: SIGFPE <-> '#DE',
                 otherwise 'trap kinds differ' (information)
  kraken_only    the hardware trapped, Kraken completed (information)
  skipped/error  the CPU lacks a feature, or the form did not build
Exit status 1 if there is a FINDING. --inject flips one bit of one recorded
dump (self-test: it must be reported as a FINDING).
"""
import argparse
import sys as _sys
_sys.dont_write_bytecode = True
import binascii
import concurrent.futures
import importlib.util
import io
import json
import os
import re
import sys
import tarfile
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def load_breadth(path):
    """[(member name, results dict)] for every results/breadth/cpu*.json."""
    out = []
    p = str(path)
    if p.endswith((".tar.gz", ".tgz")):
        with tarfile.open(p) as t:
            for m in t.getmembers():
                if re.search(r"(^|/)results/breadth/cpu[^/]*\.json$", m.name):
                    out.append((m.name, json.load(io.TextIOWrapper(t.extractfile(m)))))
    else:
        d = Path(p)
        for f in sorted(list(d.glob("results/breadth/cpu*.json")) + list(d.glob("breadth/cpu*.json"))
                        + list(d.glob("cpu*.json"))):
            out.append((str(f), json.loads(f.read_text())))
    return sorted(out, key=lambda x: x[0])


def fsbase_twin(text):
    """The Kraken twin of the non-zero %fs base test (comment lines unchanged)."""
    out = []
    for line in text.splitlines():
        if not line.lstrip().startswith("#"):
            line = re.sub(r"^\s*syscall\s*$", "xorl %eax, %eax", line)
            line = re.sub(r"%fs:(-?\w*)\(,", lambda m: "%s(%%r12," % (m.group(1) or "0"), line)
            line = re.sub(r"%fs:(-?\w+)(?![\w(])", lambda m: "%s(%%r12)" % m.group(1), line)
            if "%fs:" in line or "syscall" in line:
                sys.exit("fsbase twin: a form the rewrite does not cover is left: " + line)
        out.append(line)
    return "\n".join(out) + "\n"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("results")
    ap.add_argument("--kit", default=None)
    ap.add_argument("--kraken-bin", default=os.environ.get("KRAKEN_BIN"))
    ap.add_argument("-j", type=int, default=min(32, os.cpu_count() or 1))
    ap.add_argument("--only", default=None)
    ap.add_argument("--inject", action="store_true")
    ap.add_argument("--json", default=None)
    ap.add_argument("--show", type=int, default=5, help="findings listed per form and part")
    args = ap.parse_args()
    if not args.kraken_bin:
        sys.exit("give --kraken-bin DIR (a Kraken .lake/build/bin) or set KRAKEN_BIN")
    parts = load_breadth(args.results)
    if not parts:
        sys.exit("no results/breadth/cpu*.json in " + args.results)
    first = parts[0][1]
    isa = first["isa"]
    kitdir = Path(args.kit) if args.kit else HERE / first["kit"]
    kit = json.loads((kitdir / "kit.json").read_text())
    br = json.loads((kitdir / "breadth.json").read_text())
    for name, res in parts:
        if res["generated_from"] != kit["generated_from"] or res["breadth_generated_from"] != br["generated_from"]:
            sys.exit("%s was recorded with a different kit build" % name)
    bi = load(kitdir / "breadth_inputs.py", "breadth_inputs")
    h = load(kitdir / "harness" / "asm_tests.py", "harness_" + isa)
    bindir = Path(args.kraken_bin).resolve()
    if isa == "x64":
        h.KRAKEN_RUNNER = bindir / "krakenrunner_x64"
        runner = h.KRAKEN_RUNNER
    else:
        h.KRAKEN_RUNNER_AARCH64 = bindir / "krakenrunner_aarch64"
        runner = h.KRAKEN_RUNNER_AARCH64
    if not Path(runner).exists():
        sys.exit("missing " + str(runner))
    regs = bi.X64_REGS if isa == "x64" else bi.A64_REGS
    forms = {fm["name"]: fm for fm in br["forms"] if not args.only or args.only in fm["name"]}

    if args.inject:
        done = False
        for name, res in parts:
            for fn in forms:
                fr = res["forms"].get(fn, {})
                for k, r in enumerate(fr.get("results", [])):
                    if isinstance(r, str) and len(r) >= 18:
                        raw = bytearray(binascii.unhexlify(r))
                        raw[8] ^= 1
                        fr["results"][k] = binascii.hexlify(bytes(raw)).decode()
                        print("INJECTED: flipped bit 0 of %s in %s input %d of %s"
                              % ("rbx" if isa == "x64" else "x1", fn, k, name))
                        done = True
                        break
                if done:
                    break
            if done:
                break

    # Kraken once per (form, input index) that some part ran.
    todo = {}
    inputs = {}
    for fn, fm in forms.items():
        counts = [len(res["forms"].get(fn, {}).get("results", [])) for _, res in parts]
        n = max(counts) if counts else 0
        if n == 0:
            continue
        inputs[fn] = bi.inputs(fn, n, regs)
        md5 = bi.inputs_md5(inputs[fn], regs)
        for name, res in parts:
            fr = res["forms"].get(fn, {})
            if "results" in fr and fr["inputs_md5"] != bi.inputs_md5(inputs[fn][:len(fr["results"])], regs):
                sys.exit("%s: inputs of %s differ from this kit's generator" % (name, fn))
        text = (kitdir / "tests" / fm["test"]).read_text()
        if fm.get("native_only") == "fsbase":
            text = fsbase_twin(text)
        for k in range(n):
            todo[(fn, k)] = text
        del md5

    def kraken(key):
        fn, k = key
        d = inputs[fn][k]
        with tempfile.TemporaryDirectory() as td:
            td = Path(td)
            if isa == "x64":
                src = td / "t.S"
                src.write_text(bi.x64_prelude(d) + todo[key])
                return key, h.run_kraken(src)
            init = dict(d)
            init["sp"] = 0
            return key, h.run_kraken_aarch64(kitdir / "tests" / forms[fn]["test"], init, td)

    print("Kraken: %d runs (%d forms) with %s, -j %d" % (len(todo), len(inputs), runner, args.j))
    kr = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.j) as ex:
        for key, val in ex.map(kraken, sorted(todo)):
            kr[key] = val

    total = {}
    report = {"parts": []}
    for name, res in parts:
        p = res.get("part") or {}
        print("\n== %s: CPU %s (%s; MIDR %s) %s; %s inputs per form, %ss"
              % (name, p.get("cpu"), p.get("label"), p.get("midr"), res.get("model"), res.get("count"),
                 res.get("seconds")))
        prep = {"member": name, "part": p, "forms": {}}
        for fn, fm in forms.items():
            fr = res["forms"].get(fn)
            if fr is None:
                continue
            if "skipped" in fr or "error" in fr:
                cls = "skipped" if "skipped" in fr else "error"
                print("  %-26s %s: %s" % (fn, cls, fr.get("skipped") or fr.get("error")))
                prep["forms"][fn] = {cls: fr.get("skipped") or fr.get("error")}
                total[cls] = total.get(cls, 0) + 1
                continue
            undef = h.get_undefined_flags(kitdir / "tests" / fm["test"])
            counts, shown = {}, []
            for k, r in enumerate(fr["results"]):
                kst, kerr = kr[(fn, k)]
                if isinstance(r, dict):
                    if kerr:
                        sig = r.get("signal", "")
                        same = (sig == "SIGFPE") == ("#DE" in kerr)
                        cls = "both_trap" if same else "both_trap_kinds_differ"
                    else:
                        cls = "kraken_only"
                    detail = "hw %s %s | kraken %s" % (r.get("error"), r.get("signal", ""),
                                                       (kerr or "completed").strip().splitlines()[-1][:120])
                elif kerr:
                    cls, detail = "finding", "hardware completed, Kraken failed: " + kerr.strip()[:200]
                else:
                    raw = binascii.unhexlify(r)
                    raw = raw + b"\0" * (res["dump_bytes"] - len(raw))
                    real = h.parse_raw_state(raw)
                    if res.get("dump") == "sse":
                        m = (1 << 128) - 1
                        kst.zmms = {a: v for a, v in ((a, "%x" % (int(v, 16) & m)) for a, v in kst.zmms.items())
                                    if v != "0"}
                        real.zmms = {a: v for a, v in real.zmms.items() if v != "0"}
                    masked = h.compare_states(real, kst, undef)
                    alld = h.compare_states(real, kst, [])
                    if masked:
                        cls, detail = "finding", "; ".join(masked)
                    elif alld:
                        cls, detail = "undef_flags", "; ".join(alld)
                    else:
                        cls, detail = "agree", ""
                counts[cls] = counts.get(cls, 0) + 1
                total[cls] = total.get(cls, 0) + 1
                if cls in ("finding", "both_trap_kinds_differ", "kraken_only") and len(shown) < args.show:
                    shown.append((cls, k, detail))
            lack = " [CPU lacks %s: it executes a different instruction]" % ",".join(fr["needs_missing"]) \
                if fr.get("needs_missing") else ""
            verdict = "FINDING" if counts.get("finding") else "agree"
            print("  %-26s %-7s %s%s" % (fn, verdict, " ".join("%s %d" % kv for kv in sorted(counts.items())), lack))
            for cls, k, detail in shown:
                print("      %s input %d: %s" % (cls, k, detail.replace("x86=", "hw=").replace("QEMU=", "hw=")))
                if cls == "finding":
                    print("        init: " + " ".join("%s=%#x" % (r_, inputs[fn][k][r_]) for r_ in regs))
            prep["forms"][fn] = {"counts": counts, "examples": shown, "needs_missing": fr.get("needs_missing")}
        report["parts"].append(prep)
    print("\nSummary over %d part(s): %s" % (len(parts), ", ".join("%s %d" % kv for kv in sorted(total.items()))))
    if args.json:
        Path(args.json).write_text(json.dumps(report, indent=1))
    sys.exit(1 if total.get("finding") else 0)


if __name__ == "__main__":
    main()
