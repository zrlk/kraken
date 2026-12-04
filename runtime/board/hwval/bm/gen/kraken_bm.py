#!/usr/bin/env python3
"""Kraken's allowed states for the kit's own litmus tests (inputs/), with a
krakenlitmus_x64 binary of a Kraken build (the one that made
../../litmus/home/kraken_states.json). Writes ../home/kraken_states_bm.json in
the same format: {"meta": ..., "tests": {"bm/<path>": {"name", "states",
"verdict", "kraken_cmd"}}}.

Usage: kraken_bm.py KRAKENLITMUS_X64
"""
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
INPUTS = HERE.parent / "inputs"
OUT = HERE.parent / "home" / "kraken_states_bm.json"


def states_of(binary, path):
    cmd = [binary, "-fuel", "64", str(path)]
    out = subprocess.run(cmd, capture_output=True, text=True, check=True).stdout
    lines = out.splitlines()
    name = verdict = None
    states = []
    for i, l in enumerate(lines):
        if l.startswith("Test "):
            name = l.split()[1]
        if l.startswith("States "):
            n = int(l.split()[1])
            for s in lines[i + 1:i + 1 + n]:
                states.append([e.strip() for e in s.strip().rstrip(";").split(";") if e.strip()])
        if l.startswith("Observation "):
            verdict = l.split()[2]
    return {"name": name, "states": states, "verdict": verdict,
            "kraken_cmd": ["krakenlitmus_x64", "-fuel", "64", "bm/" + str(path.relative_to(INPUTS))]}


def main():
    binary = sys.argv[1]
    tests = {}
    for p in sorted(INPUTS.rglob("*.litmus")):
        tests["bm/" + str(p.relative_to(INPUTS))] = states_of(binary, p)
    meta = {"generator": "runtime/board/hwval/bm/gen/kraken_bm.py",
            "kraken": "krakenlitmus_x64 of the build that wrote ../../litmus/home/kraken_states.json"}
    OUT.write_text(json.dumps({"meta": meta, "tests": tests}, indent=1, sort_keys=True) + "\n")
    for k, v in tests.items():
        print(k, v["verdict"], len(v["states"]))


if __name__ == "__main__":
    main()
