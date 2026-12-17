#!/usr/bin/env python3
"""Kraken's allowed states for the kit's own litmus tests (inputs/), with a
krakenlitmus_x64 binary of a Kraken build (the one that made
../../litmus/home/kraken_states.json). Writes ../home/kraken_states_bm.json in
the same format: {"meta": ..., "tests": {"bm/<path>": {"name", "states",
"verdict", "kraken_cmd"}}}.

Usage: kraken_bm.py KRAKENLITMUS_X64 KRAKEN_TREE

KRAKEN_TREE is the clean Kraken checkout the binary was built from; its HEAD
(which must be ../../litmus/inputs/SOURCE.txt's revision) and the binary's
md5 go into the file's meta (kraken_rev, kraken_tree, binary_md5), which
compare.check_ruleh_provenance checks and the image prints.
"""
import hashlib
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
    if len(sys.argv) != 3:
        sys.exit("usage: kraken_bm.py KRAKENLITMUS_X64 KRAKEN_TREE")
    binary, tree = sys.argv[1], sys.argv[2]
    git = lambda *a: subprocess.run(["git", "-C", tree, *a], capture_output=True, text=True, check=True).stdout.strip()
    if git("status", "--porcelain", "--untracked-files=no"):
        sys.exit(f"kraken_bm.py: {tree} has local changes")
    sys.path.insert(0, str(HERE.parent.parent / "litmus" / "home"))
    import compare  # noqa: E402
    rev = git("rev-parse", "HEAD")
    if rev != compare.inputs_rev():
        sys.exit(f"kraken_bm.py: {tree} is at {rev[:8]}, the inputs at {compare.inputs_rev()[:8]} (../../litmus/inputs/SOURCE.txt)")
    tests = {}
    for p in sorted(INPUTS.rglob("*.litmus")):
        tests["bm/" + str(p.relative_to(INPUTS))] = states_of(binary, p)
    meta = {"generator": "runtime/board/hwval/bm/gen/kraken_bm.py",
            "kraken": "krakenlitmus_x64 of the build that wrote ../../litmus/home/kraken_states.json",
            "kraken_rev": rev, "kraken_tree": git("rev-parse", "HEAD^{tree}"),
            "binary_md5": hashlib.md5(pathlib.Path(binary).read_bytes()).hexdigest()}
    OUT.write_text(json.dumps({"meta": meta, "tests": tests}, indent=1, sort_keys=True) + "\n")
    for k, v in tests.items():
        print(k, v["verdict"], len(v["states"]))


if __name__ == "__main__":
    main()
