#!/usr/bin/env python3
"""Generates the stress kits: barriers per core pair, and a second, harder pass.

Usage:
  gen_stress.py inputs                       writes ../inputs/barrier-a64/ and ../inputs/barrier-x86/
  gen_stress.py states --kraken-a64 BIN --kraken-x64 BIN --kraken-tree DIR [--herd HERD7]
                                             writes home/kraken_states_stress.json
  gen_stress.py kits [KIT...] [--litmus7 PATH]
                                             writes the kits (default: all four)

Kits (each a directory here, laid out like ../arm64/: src/<corpus>/, corpora.txt, KIT,
MANIFEST.json, REFUSED.txt and the scripts):

  arm64-pairs          the barrier tests (../inputs/barrier-a64/) and the kit's probes
                       (../inputs/probe/: DSB ST/LD ordering, SB across LSE RMWs, DMB ST with register
                       write-back),
                       AArch64, run on every ordered pair of CPUs (run_pairs.sh)
  x86_64-linux-pairs   the fence tests (../inputs/barrier-x86/), x86-64, likewise
  arm64-second         the whole corpus of ../arm64/ again, generated with litmus7's
                       indirect memory mode, run with a larger stride, random or scan
                       affinity and an optional memory-interference thread (run_second.sh)
  x86_64-linux-second  the same for ../x86_64-linux/

The barrier tests: each shape (SB, MP, R, S, 2+2W; two threads, two locations) with
every barrier X of the ISA in both threads (X+X), and, where X is not the strongest
barrier, X in one thread and the strongest barrier (AArch64 DMB SY, x86 MFENCE) in the
other (X+strong, and strong+X for the shapes whose threads differ: MP, R, S), plus the
shape with no barrier. AArch64 barriers: DMB and DSB with every option
{SY, LD, ST} x {full system, ISH, OSH, NSH}, and ISB. x86 barriers: MFENCE, LFENCE, SFENCE.

States: Kraken's final states for each barrier test, from krakenlitmus_aarch64 /
krakenlitmus_x64 (-fuel 64, as ../home/kraken_states.json), with the binary's md5;
with --herd (the pinned herd7 of ../home/catcheck/) also the states of our .cat
models (aarch64-pair.cat, x86tso-mixed-rmw.cat, as ../home/catcheck/cat_states.json). The second-pass kits use the tests and the
states of the main kits (../home/kraken_states.json).
"""
import argparse
import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
LITMUS = HERE.parent / "inputs"
sys.path.insert(0, str(HERE.parent / "gen"))
import gen_kits  # noqa: E402  (the main generator: gen_corpus, the corpora of the main kits)
import kraken_pin  # noqa: E402  (the Kraken tree of the binaries: rev, tree id, up to date)

STATES = HERE / "home" / "kraken_states_stress.json"

# ---- the barrier tests -------------------------------------------------------------

A64_OPTS = [("SY", "sy"), ("LD", "ld"), ("ST", "st"), ("ISH", "ish"), ("ISHLD", "ishld"), ("ISHST", "ishst"),
            ("OSH", "osh"), ("OSHLD", "oshld"), ("OSHST", "oshst"), ("NSH", "nsh"), ("NSHLD", "nshld"),
            ("NSHST", "nshst")]
# (name in test names, instruction or None for no barrier)
A64_BARRIERS = ([(f"dmb.{n}", f"DMB {o}") for o, n in A64_OPTS] + [(f"dsb.{n}", f"DSB {o}") for o, n in A64_OPTS]
                + [("isb", "ISB")])
A64_STRONG = "dmb.sy"
X86_BARRIERS = [("mfence", "mfence"), ("lfence", "lfence"), ("sfence", "sfence")]
X86_STRONG = "mfence"
SHAPES = ["SB", "MP", "R", "S", "2+2W"]
SYMMETRIC = {"SB", "2+2W"}  # both threads run the same code (up to the locations)

# per shape: (init per thread, code per thread with {B} for the barrier, exists); AArch64
A64 = {
    "SB": (["0:X1=x; 0:X2=y;", "1:X1=y; 1:X2=x;"],
           [["MOV W0,#1", "STR W0,[X1]", "{B}", "LDR W3,[X2]"]] * 2,
           "0:X3=0 /\\ 1:X3=0"),
    "MP": (["0:X1=x; 0:X2=y;", "1:X1=y; 1:X2=x;"],
           [["MOV W0,#1", "STR W0,[X1]", "{B}", "STR W0,[X2]"], ["LDR W0,[X1]", "{B}", "LDR W3,[X2]"]],
           "1:X0=1 /\\ 1:X3=0"),
    "R": (["0:X1=x; 0:X2=y;", "1:X1=y; 1:X2=x;"],
          [["MOV W0,#1", "STR W0,[X1]", "{B}", "STR W0,[X2]"], ["MOV W0,#2", "STR W0,[X1]", "{B}", "LDR W3,[X2]"]],
          "[y]=2 /\\ 1:X3=0"),
    "S": (["0:X1=x; 0:X2=y;", "1:X1=y; 1:X2=x;"],
          [["MOV W0,#2", "MOV W4,#1", "STR W0,[X1]", "{B}", "STR W4,[X2]"],
           ["LDR W0,[X1]", "{B}", "MOV W4,#1", "STR W4,[X2]"]],
          "[x]=2 /\\ 1:X0=1"),
    "2+2W": (["0:X1=x; 0:X2=y;", "1:X1=y; 1:X2=x;"],
             [["MOV W0,#1", "MOV W4,#2", "STR W0,[X1]", "{B}", "STR W4,[X2]"]] * 2,
             "[x]=1 /\\ [y]=1"),
}
# x86-64 (AT&T, as the corpus)
X86 = {
    "SB": ([["movl $1,(x)", "{B}", "movl (y),%eax"], ["movl $1,(y)", "{B}", "movl (x),%eax"]],
           "0:rax=0 /\\ 1:rax=0"),
    "MP": ([["movl $1,(x)", "{B}", "movl $1,(y)"], ["movl (y),%eax", "{B}", "movl (x),%ebx"]],
           "1:rax=1 /\\ 1:rbx=0"),
    "R": ([["movl $1,(x)", "{B}", "movl $1,(y)"], ["movl $2,(y)", "{B}", "movl (x),%eax"]],
          "[y]=2 /\\ 1:rax=0"),
    "S": ([["movl $2,(x)", "{B}", "movl $1,(y)"], ["movl (y),%eax", "{B}", "movl $1,(x)"]],
          "[x]=2 /\\ 1:rax=1"),
    "2+2W": ([["movl $1,(x)", "{B}", "movl $2,(y)"], ["movl $1,(y)", "{B}", "movl $2,(x)"]],
             "[x]=1 /\\ [y]=1"),
}


def pairs_of(shape, barriers, strong):
    """-> [(test name, barrier name of P0, barrier name of P1)]: X+X for every X (and the
    shape with no barrier), X+strong, and strong+X where the threads differ."""
    out = [(f"{shape}+pos", None, None)]
    for n, _ in barriers:
        out.append((f"{shape}+{n}s", n, n))
    for n, _ in barriers:
        if n == strong:
            continue
        out.append((f"{shape}+{n}+{strong}", n, strong))
        if shape not in SYMMETRIC:
            out.append((f"{shape}+{strong}+{n}", strong, n))
    return out


def table(cols):
    """Litmus code columns -> rows ` a | b ;` padded."""
    n = max(len(c) for c in cols)
    cols = [c + [""] * (n - len(c)) for c in cols]
    w = [max(len(x) for x in c + [f"P{i}"]) for i, c in enumerate(cols)]
    rows = [" " + " | ".join(f"P{i}".ljust(w[i]) for i in range(len(cols))) + " ;"]
    for r in range(n):
        rows.append(" " + " | ".join(cols[i][r].ljust(w[i]) for i in range(len(cols))) + " ;")
    return "\n".join(rows)


def code_with(code, ins):
    return [l for l in (ins if l == "{B}" else l for l in code) if l]


def a64_test(shape, name, b0, b1):
    inits, code, ex = A64[shape]
    ins = dict(A64_BARRIERS)
    cols = [code_with(code[0], ins.get(b0, "")), code_with(code[1], ins.get(b1, ""))]
    return (f"AArch64 {name}\n\"barrier test: {shape}, P0 {b0 or 'no barrier'}, P1 {b1 or 'no barrier'}\"\n"
            f"{{\n {inits[0]}\n {inits[1]}\n}}\n{table(cols)}\nexists ({ex})\n")


def x86_test(shape, name, b0, b1):
    code, ex = X86[shape]
    ins = dict(X86_BARRIERS)
    cols = [code_with(code[0], ins.get(b0, "")), code_with(code[1], ins.get(b1, ""))]
    return (f"X86_64 {name}\n\"barrier test: {shape}, P0 {b0 or 'no barrier'}, P1 {b1 or 'no barrier'}\"\n"
            f"{{\n}}\n{table(cols)}\nexists ({ex})\n")


def all_tests():
    """-> {relative path under ../inputs: litmus text}."""
    out = {}
    for shape in SHAPES:
        for name, b0, b1 in pairs_of(shape, A64_BARRIERS, A64_STRONG):
            out[f"barrier-a64/{name}.litmus"] = a64_test(shape, name, b0, b1)
        for name, b0, b1 in pairs_of(shape, X86_BARRIERS, X86_STRONG):
            out[f"barrier-x86/{name}.litmus"] = x86_test(shape, name, b0, b1)
    return out


def write_inputs():
    tests = all_tests()
    for d in ("barrier-a64", "barrier-x86"):
        p = LITMUS / d
        if p.exists():
            for f in p.glob("*.litmus"):
                f.unlink()
        p.mkdir(parents=True, exist_ok=True)
        (p / "SOURCE.txt").write_text(
            "Generated by ../../stress/gen_stress.py (`gen_stress.py inputs`); do not edit.\n"
            "One test per shape (SB, MP, R, S, 2+2W) and barrier pair; see the generator's docstring.\n")
    for rel, text in tests.items():
        (LITMUS / rel).write_text(text)
    for d in ("barrier-a64", "barrier-x86"):
        print(f"{d}: {len(list((LITMUS / d).glob('*.litmus')))} tests")


# ---- Kraken's (and herd's) states ----------------------------------------------------

STATE_LINE = re.compile(r"^\s*(\S+=\S+;\s*)+$")


def parse_checker(out):
    """krakenlitmus / herd7 output -> (states [[obs=value,...]], verdict) or (None, message)."""
    lines = out.splitlines()
    for i, l in enumerate(lines):
        m = re.match(r"^States (\d+)$", l)
        if m:
            n = int(m.group(1))
            st = [sorted(e.strip() for e in s.strip().rstrip(";").split(";") if e.strip()) for s in lines[i + 1:i + 1 + n]]
            ver = next((x.split()[2] for x in lines if x.startswith("Observation ")), None)
            return sorted(st), ver
    return None, " ".join(lines[-3:])[:300]


def md5(path):
    return hashlib.md5(pathlib.Path(path).read_bytes()).hexdigest()


def write_states(args):
    pin = kraken_pin.tree_pin(args.kraken_tree, [args.kraken_a64, args.kraken_x64], args.lake, "gen_stress.py")
    rows = {}
    bins = {"barrier-a64": args.kraken_a64, "barrier-x86": args.kraken_x64}
    meta = {"generated_by": "stress/gen_stress.py states",
            "kraken_cmd": "<binary> -fuel 64 <test>",
            "kraken_binaries": {d: f"{pathlib.Path(b).name} md5 {md5(b)}" for d, b in bins.items()},
            "kraken_rev": pin["kraken_rev"], "kraken_tree": pin["kraken_tree"],
            "states_format": "each state is a sorted list of 'obs=value' strings, as ../home/kraken_states.json",
            "cat": "pinned herd7 with our .cat models (../home/catcheck/herd_states.py)" if args.herd else "not run"}
    if args.herd:
        sys.path.insert(0, str(HERE.parent / "home" / "catcheck"))
        import herd_states  # noqa: E402
        models = herd_states.pin(args.herd)
        meta["herd_version"] = herd_states.HERD_VERSION
        cat_model = {"barrier-a64": "aarch64-pair", "barrier-x86": "x86tso-mixed-rmw"}
    for rel in sorted(all_tests()):
        d = rel.split("/")[0]
        p = subprocess.run([bins[d], "-fuel", "64", str(LITMUS / rel)], capture_output=True, text=True, timeout=600)
        st, ver = parse_checker(p.stdout + p.stderr)
        rec = {"name": pathlib.Path(rel).stem, "row": d, "kraken_cmd": [pathlib.Path(bins[d]).name, "-fuel", "64"]}
        if st is None:
            rec.update(status="UNSUPPORTED", kraken_error=ver, states=[], verdict=None)
        else:
            rec.update(status="ok", states=st, verdict=ver)
        if args.herd:
            m = cat_model[d]
            rec["cat"] = dict(herd_states.run_one(args.herd, models[m], LITMUS / rel, 600), model=m)
        rows[rel] = rec
        print(f"{rel}: Kraken {rec['verdict']}" + (f", cat {rec['cat'].get('verdict')}" if args.herd else ""))
    STATES.parent.mkdir(parents=True, exist_ok=True)
    STATES.write_text(json.dumps({"meta": meta, "tests": rows}, indent=1, sort_keys=True) + "\n")
    print(f"wrote {STATES} ({len(rows)} tests)")


# ---- the kits ------------------------------------------------------------------------

KITS = {
    "arm64-pairs": {"title": "AArch64 barriers and the kit's probes on every ordered CPU pair", "cfg": "arm64-pairs.cfg",
                    "corpora": ["barrier-a64", "probe/dsbst", "probe/lse_sb", "probe/wb"], "run": "run_pairs.sh"},
    "x86_64-linux-pairs": {"title": "x86-64 fences on every ordered CPU pair", "cfg": "x86_64-linux-pairs.cfg",
                           "corpora": ["barrier-x86"], "run": "run_pairs.sh"},
    "arm64-second": {"title": "AArch64 corpus, second pass (indirect memory, stride, affinity, interference)",
                     "cfg": "arm64-second.cfg", "corpora": gen_kits.KITS["arm64"]["corpora"], "run": "run_second.sh"},
    "x86_64-linux-second": {"title": "x86-64 corpus, second pass (indirect memory, stride, affinity, interference)",
                            "cfg": "x86_64-linux-second.cfg", "corpora": gen_kits.KITS["x86_64-linux"]["corpora"],
                            "run": "run_second.sh"},
}
# scripts every kit gets: the main kits' helpers, then this directory's
MAIN_SCRIPTS = ["build.sh", "machine_info.sh", "preflight.sh", "sysinfo_collect.sh", "topology.sh"]


def write_kits(names, litmus7):
    version = subprocess.run([litmus7, "-version"], capture_output=True, text=True).stdout.strip()
    for name in names:
        kit = KITS[name]
        kit_dir = HERE / name
        if kit_dir.exists():
            shutil.rmtree(kit_dir)
        (kit_dir / "src").mkdir(parents=True)
        cfg = HERE / "cfg" / kit["cfg"]
        manifest = {"kit": name, "title": kit["title"], "litmus7_version": version, "kraken_rev": gen_kits.git_rev(),
                    "cfg": cfg.read_text(), "corpora": {}}
        refused_lines = []
        n_in = 0
        for d in kit["corpora"]:
            inc, ref, warn, patched = gen_kits.gen_corpus(litmus7, cfg, d, kit_dir / "src" / gen_kits.corpus_id(d))
            dest = kit_dir / "src" / gen_kits.corpus_id(d)
            manifest["corpora"][gen_kits.corpus_id(d)] = {"dir": d, "tests": inc, "refused": ref, "warnings": warn,
                                                          "casp_or_mvn_fix": patched,
                                                          "input_fixes": {f: gen_kits.INPUT_FIXES[f][0] for f in inc
                                                                          if f in gen_kits.INPUT_FIXES},
                                                          "int128_full": gen_kits.int128_full(inc, dest)}
            n_in += len(inc)
            refused_lines += [f"{f}\t{r}" for f, r in sorted(ref.items())]
            print(f"{name}: {d}: {len(inc)} generated, {len(ref)} refused")
        for f in MAIN_SCRIPTS:
            shutil.copy2(HERE.parent / "gen" / "kit" / f, kit_dir / f)
        for f in sorted((HERE / "kit").iterdir()):
            shutil.copy2(f, kit_dir / f.name)
        shutil.copy2(cfg, kit_dir / "litmus7.cfg")
        (kit_dir / "KIT").write_text(f"{name}\n")
        (kit_dir / "corpora.txt").write_text("".join(gen_kits.corpus_id(d) + "\n" for d in kit["corpora"]))
        (kit_dir / "REFUSED.txt").write_text(
            f"# tests litmus7 {version} refused (file, litmus7's message)\n" + "".join(l + "\n" for l in refused_lines))
        (kit_dir / "MANIFEST.json").write_text(json.dumps(manifest, indent=1, sort_keys=True) + "\n")
        (kit_dir / "RUN").write_text(kit["run"] + "\n")
        for f in kit_dir.glob("*.sh"):
            f.chmod(0o755)
        (kit_dir / ".gitignore").write_text("build/\nresults/\n*.exe\n*.o\n*.s\n*.t\nstressor\ncasstress\n")
        print(f"{name}: {n_in} tests; written to {kit_dir}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("what", choices=["inputs", "states", "kits"])
    ap.add_argument("kits", nargs="*")
    ap.add_argument("--litmus7", default=shutil.which("litmus7") or os.path.expanduser("~/.opam/default/bin/litmus7"))
    ap.add_argument("--kraken-a64")
    ap.add_argument("--kraken-x64")
    ap.add_argument("--kraken-tree", help="the Kraken checkout whose .lake built both binaries (recorded; refused if it "
                    "has changes or the binaries are not its up-to-date outputs)")
    ap.add_argument("--lake", default=kraken_pin.LAKE)
    ap.add_argument("--herd")
    args = ap.parse_args()
    if args.what == "inputs":
        return write_inputs()
    if args.what == "states":
        if not (args.kraken_a64 and args.kraken_x64 and args.kraken_tree):
            ap.error("states needs --kraken-a64, --kraken-x64 and --kraken-tree")
        return write_states(args)
    write_kits(args.kits or list(KITS), args.litmus7)


if __name__ == "__main__":
    sys.exit(main())
