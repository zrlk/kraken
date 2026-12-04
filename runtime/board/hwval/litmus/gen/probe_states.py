#!/usr/bin/env python3
"""Kraken's final states for the kit-local probes (../inputs/probe/), into
../home/kraken_states.json.

Usage:
  probe_states.py --kraken-a64 BIN [--alt-a64 BIN --alt-label TEXT] [--rev REV]

The probes are AArch64 tests written for the kits (not Kraken's corpora): dsbst/
(DSB ST and DSB LD between a store and a later access) and wb/ (MP+dmb.st with the
reader's store or load writing back its base register, the same without write-back,
and the address-dependency control). Each test gets an entry like the WeakCore
entries: Kraken's states and verdict from BIN (krakenlitmus_aarch64 -fuel 64, the
revision REV of the states file), with the binary's md5. With --alt-a64, a second
Kraken build (for example one with a pending model change) is run too and recorded
as "kraken_alt" {label, binary, states, verdict}; compare.py notes, for each finding
on such a test, whether that build allows the state. Entries of other tests are
left unchanged; probe entries no longer in inputs/probe/ are removed.
"""
import argparse
import hashlib
import json
import pathlib
import subprocess
import sys
import time

HERE = pathlib.Path(__file__).resolve().parent
INPUTS = HERE.parent / "inputs"
STATES = HERE.parent / "home" / "kraken_states.json"
FUEL = "64"


def md5(path):
    return hashlib.md5(pathlib.Path(path).read_bytes()).hexdigest()


def run_kraken(binary, rel):
    """-> (states [[obs=value, ...]], verdict, error, secs) of krakenlitmus on input rel."""
    t0 = time.time()
    proc = subprocess.run([binary, "-fuel", FUEL, rel], cwd=INPUTS, capture_output=True, text=True, timeout=600)
    secs = round(time.time() - t0, 2)
    lines = proc.stdout.splitlines()
    states, verdict, inside = [], None, False
    for line in lines:
        if line.startswith("States "):
            inside = True
            continue
        if inside:
            if line.strip() in ("Ok", "No"):
                inside = False
                continue
            states.append(sorted(e.strip() for e in line.split(";") if e.strip()))
        if line.startswith("Observation "):
            verdict = line.split()[2]
    if proc.returncode != 0 or verdict is None:
        err = (proc.stdout.strip() or proc.stderr.strip() or "no output").splitlines()[0]
        return [], None, err, secs
    return sorted(states), verdict, None, secs


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--kraken-a64", required=True)
    ap.add_argument("--alt-a64")
    ap.add_argument("--alt-label")
    ap.add_argument("--rev", help="Kraken revision of BIN (default: the states file's inputs revision)")
    args = ap.parse_args()
    if bool(args.alt_a64) != bool(args.alt_label):
        sys.exit("probe_states.py: --alt-a64 and --alt-label go together")
    data = json.loads(STATES.read_text())
    tests = data["tests"]
    rev = args.rev or "f676c1f2"
    label = f"krakenlitmus_aarch64 md5 {md5(args.kraken_a64)} (Kraken {rev})"
    probes = sorted(str(p.relative_to(INPUTS)) for p in (INPUTS / "probe").glob("*/*.litmus"))
    for t in [t for t in tests if t.startswith("probe/") and t not in probes]:
        del tests[t]
    for rel in probes:
        states, verdict, err, secs = run_kraken(args.kraken_a64, rel)
        rec = {"kraken_binary": label, "kraken_cmd": ["krakenlitmus_aarch64", "-fuel", FUEL],
               "name": pathlib.Path(rel).stem, "options": [], "row": str(pathlib.Path(rel).parent),
               "secs": secs, "states": states, "verdict": verdict,
               "status": "kraken only (kit-local probe)" if err is None else "UNSUPPORTED"}
        if err is not None:
            rec["kraken_error"] = err
        if args.alt_a64:
            a_states, a_verdict, a_err, _ = run_kraken(args.alt_a64, rel)
            rec["kraken_alt"] = {"label": args.alt_label, "binary": f"krakenlitmus_aarch64 md5 {md5(args.alt_a64)}",
                                 "states": a_states, "verdict": a_verdict}
            if a_err is not None:
                rec["kraken_alt"]["error"] = a_err
        tests[rel] = rec
        alt = f"; alt {rec['kraken_alt']['verdict']}" if args.alt_a64 else ""
        print(f"{rel}: {verdict or err}{alt}")
    data["meta"]["probe"] = ("probe/<dir>/<test> entries: kit-local probes (inputs/probe/), Kraken states from "
                             "probe_states.py with the binary named in each entry (fuel 64); \"kraken_alt\": the "
                             "same for a second Kraken build, named by its label")
    data["tests"] = dict(sorted(tests.items()))
    STATES.write_text(json.dumps(data, indent=1, sort_keys=True) + "\n")
    print(f"wrote {STATES.name}: {len(probes)} probe tests")


if __name__ == "__main__":
    sys.exit(main())
