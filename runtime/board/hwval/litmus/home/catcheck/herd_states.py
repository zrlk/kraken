#!/usr/bin/env python3
"""Computes, with a pinned herd7, the final states our three .cat models allow for
every test the litmus kits run, for catcompare.py.

Usage:
  herd_states.py --herd HERD7 [--jobs N] [--only SUBSTRING] [--out FILE]

Models (cats/, copied unchanged from Kraken's WeakCore/cats/, see cats/SOURCE.txt):
  aarch64-pair      cats/aarch64-pair.cat, -variant mixed     every AArch64 test
  aarch64-lse2      cats/aarch64-lse2.cat, -variant mixed     AArch64 tests of the
                    lse2/ directories, corpus/aarch64-pairs and WeakCore's aarch64-lse2,
                    aarch64-wide and aarch64-pair suites (as on LSE2 hardware)
  x86tso-mixed-rmw  cats/x86tso-mixed-rmw.cat                 every x86 test
as WeakCore's check-herd.sh runs them: the AArch64 models with `-I` the Arm ARM M.d
model directory of the herd install (they `include "aarch64.cat"`), the x86 model
with `-I` the install's herd library (it includes `x86tso-mixed.cat`).

Pinning (as Kraken's Kraken/Litmus/herdpin.sh): `herd7 -version` must be exactly
HERD_VERSION; the M.d directory's `aarch64fences.cat` md5 and its manifest digest
(md5 of `md5sum *.cat`, sorted by name), and the md5 of every herd library file the
x86 model reads, must be the digests below; herd runs in a fresh empty directory with
absolute paths (it reads a model's includes from its current directory first).

Two adaptations, as Kraken's own herd oracles make them (corpus/lowering/gen.sh):
- an x86 test with `cmpxchg` runs as a twin with cmpxchg's operands swapped to
  herd's order (`cmpxchg (x),%reg`; the same instruction: memory destination,
  register source, comparand in rax); the record says "twin": true;
- if herd fails under `-variant mixed` (it cannot mask an address-valued location,
  e.g. the Treiber tests), the test runs again without it; the record says
  "variant": "none". Such a test has no pair access, so the pair axioms are vacuous.
Herd's messages are kept with the test path made relative.

Writes FILE (default cat_states.json next to this script): test -> model ->
{"states": [[obs=value, ...], ...], "verdict": word, "loop": bool} or {"error": ...},
where test is the key compare.py uses (path under ../../inputs or
../../../litmus-extra/inputs).
"""
import argparse
import concurrent.futures
import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
HWVAL = HERE.parent.parent.parent
INPUTS = {"litmus": HWVAL / "litmus" / "inputs", "litmus-extra": HWVAL / "litmus-extra" / "inputs"}
KITS = ["litmus/arm64", "litmus/x86_64-linux", "litmus-extra/x86_64-linux", "litmus-extra/arm64"]

HERD_VERSION = "7.58+1, Rev: 9574394fc4b2bcb1a7ba23dd7877f46bb28ebb34"
MD_FENCES = "192516e3"
MD_MANIFEST = "4d3e572c"
X64_CATS = {"x86tso-mixed.cat": "79d9937d", "x86fences.cat": "fc2198ba", "cos.cat": "3921bb8f",
            "cos-ok-opt.cat": "51731797", "cos-no-opt.cat": "3f9a573e", "cross.cat": "9bed30e1",
            "stdlib.cat": "c696fe0f"}
LOOP_RE = re.compile(r"^Loop\s+(Ok|No)\s*$")


def md5_8(path):
    try:
        return hashlib.md5(path.read_bytes()).hexdigest()[:8]
    except OSError:
        return "none"


def pin(herd):
    """Checks the herd binary and the model files; -> {model: herd arguments}."""
    v = subprocess.run([herd, "-version"], capture_output=True, text=True).stdout.strip()
    if v != HERD_VERSION:
        raise SystemExit(f"herd_states.py: {herd} -version is '{v}', want '{HERD_VERSION}'")
    share = pathlib.Path(herd).resolve().parent.parent / "share/herdtools7/herd"
    md = share / "aarch64/ArmARM-M.d"
    if md5_8(md / "aarch64fences.cat") != MD_FENCES:
        raise SystemExit(f"herd_states.py: {md}/aarch64fences.cat is not Arm ARM M.d's")
    listing = "".join(f"{hashlib.md5((md / c).read_bytes()).hexdigest()}  {c}\n"
                      for c in sorted(c.name for c in md.glob("*.cat")))
    if hashlib.md5(listing.encode()).hexdigest()[:8] != MD_MANIFEST:
        raise SystemExit(f"herd_states.py: {md}/*.cat manifest differs")
    for name, want in X64_CATS.items():
        if md5_8(share / name) != want:
            raise SystemExit(f"herd_states.py: {share}/{name} missing or changed")
    cats = HERE / "cats"
    return {
        "aarch64-pair": ["-I", str(md), "-model", str(cats / "aarch64-pair.cat"), "-variant", "mixed"],
        "aarch64-lse2": ["-I", str(md), "-model", str(cats / "aarch64-lse2.cat"), "-variant", "mixed"],
        "x86tso-mixed-rmw": ["-I", str(share), "-model", str(cats / "x86tso-mixed-rmw.cat")],
    }


def kit_tests():
    """-> {test key: absolute .litmus path}, for every test of every kit."""
    out = {}
    for kit in KITS:
        man = json.loads((HWVAL / kit / "MANIFEST.json").read_text())
        for c in man["corpora"].values():
            for t in c["tests"]:
                base = INPUTS["litmus-extra"] if t.startswith(("split/", "misalign-a64/")) else INPUTS["litmus"]
                out[t] = base / t
    return out


def models_for(test, path):
    arch = path.read_text().split(None, 1)[0]
    if arch == "AArch64":
        lse2 = "/lse2/" in test or test.startswith(("corpus/aarch64-pairs/", "weakcore/aarch64-lse2/",
                                                     "weakcore/aarch64-wide/", "weakcore/aarch64-pair/"))
        return ["aarch64-pair"] + (["aarch64-lse2"] if lse2 else [])
    return ["x86tso-mixed-rmw"]


def parse_herd(out):
    """herd's output -> (states, verdict, loop), states as sorted lists of obs=value."""
    states, verdict, loop, in_states = [], None, False, False
    for line in out.splitlines():
        if line.startswith("States "):
            in_states = True
            continue
        if in_states:
            if LOOP_RE.match(line.strip()):
                loop = True
                continue
            if line.startswith(("Ok", "No", "Flag ", "Witnesses")) or not line.strip():
                in_states = False
            else:
                states.append(sorted(e.strip() for e in line.strip().rstrip(";").split(";") if e.strip()))
                continue
        if line.startswith("Observation "):
            verdict = line.split()[2]
    return sorted(states), verdict, loop


CMPXCHG_RE = re.compile(r"(cmpxchg[bwlq]?)\s+(%[a-z0-9]*)\s*,\s*(\([^)]*\))")


def herd_once(herd, args, path, timeout):
    """-> (stdout, error message or None)."""
    with tempfile.TemporaryDirectory() as d:
        if any(p.suffix in (".cat", ".bell") for p in pathlib.Path(d).iterdir()):
            raise SystemExit("herd_states.py: a model file would shadow a pinned one")
        src = path
        if CMPXCHG_RE.search(path.read_text()):
            src = pathlib.Path(d) / "twin" / path.name
            src.parent.mkdir()
            src.write_text(CMPXCHG_RE.sub(r"\1 \3,\2", path.read_text()))
        try:
            p = subprocess.run([herd] + args + [str(src)], cwd=d, capture_output=True, text=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            return "", f"timeout after {timeout} s"
    if "Observation " not in p.stdout:
        msg = (p.stderr.strip() or p.stdout.strip() or f"exit {p.returncode}").splitlines()
        text = msg[-1] if msg else f"exit {p.returncode}"
        text = re.sub(r'File "[^"]*/([^/"]+)"', r'File "\1"', text)
        return "", text[:300]
    return p.stdout, None


def run_one(herd, args, path, timeout):
    out, err = herd_once(herd, args, path, timeout)
    rec = {}
    if err and "-variant" in args:
        i = args.index("-variant")
        out, err2 = herd_once(herd, args[:i] + args[i + 2:], path, timeout)
        if err2 is None:
            rec["variant"] = "none"
            rec["mixed_error"] = err
            err = None
        else:
            err = err + " (and without -variant mixed: " + err2 + ")"
    if err:
        return {"error": err}
    states, verdict, loop = parse_herd(out)
    rec.update({"states": states, "verdict": verdict, "loop": loop})
    if CMPXCHG_RE.search(path.read_text()):
        rec["twin"] = True
    return rec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--herd", required=True)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--only")
    ap.add_argument("--timeout", type=int, default=600)
    ap.add_argument("--out", default=str(HERE / "cat_states.json"))
    args = ap.parse_args()
    herd = os.path.abspath(args.herd)
    model_args = pin(herd)
    tests = {t: p for t, p in kit_tests().items() if not args.only or args.only in t}
    jobs = [(t, m) for t, p in sorted(tests.items()) for m in models_for(t, p)]
    res = {}
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as ex:
        futs = {ex.submit(run_one, herd, model_args[m], tests[t], args.timeout): (t, m) for t, m in jobs}
        for n, f in enumerate(concurrent.futures.as_completed(futs), 1):
            t, m = futs[f]
            res.setdefault(t, {})[m] = f.result()
            if n % 200 == 0:
                print(f"{n}/{len(jobs)}", file=sys.stderr, flush=True)
    cats = HERE / "cats"
    meta = {"herd_version": HERD_VERSION, "md_manifest": MD_MANIFEST, "md_fences": MD_FENCES, "x86_cats": X64_CATS,
            "models": {m: [a if not a.startswith("/") else os.path.relpath(a, cats) if a.startswith(str(cats)) else "<herd>/" +
                           os.path.basename(a) for a in v] for m, v in model_args.items()},
            "cat_md5": {c.name: hashlib.md5(c.read_bytes()).hexdigest() for c in sorted(cats.glob("*.cat"))}}
    pathlib.Path(args.out).write_text(json.dumps({"meta": meta, "tests": dict(sorted(res.items()))}, indent=1, sort_keys=True) + "\n")
    per = {}
    for t, ms in res.items():
        for m, r in ms.items():
            per.setdefault(m, [0, 0])[0 if "states" in r else 1] += 1
    for m, (ok, bad) in sorted(per.items()):
        print(f"{m}: {ok} tests with states, {bad} refused or failed")
    print(f"wrote {args.out} ({len(res)} tests)")


if __name__ == "__main__":
    sys.exit(main())
