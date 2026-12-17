#!/usr/bin/env python3
"""Generates the native record kits for the Kraken instruction tests.

  python3 gen_kit.py --kraken KRAKEN_CHECKOUT [--out DIR] x86_64-linux|aarch64-linux

--kraken is the Kraken tree the tests and the gate harnesses are taken from
(Kraken/X64/Test, Kraken/AArch64/Test); --out (default: this script's
directory) receives <kit>/. The kit is self-contained source: the test files,
a verbatim copy of the gate harness (harness/asm_tests.py, used at home by
compare.py), the harness's boilerplate code extracted verbatim into
harness/boilerplate.py (python3 >= 3.6, used on the target: the full harness
needs python 3.12), the inputs (kit.json) and the scripts from kit_src/. The
target generates every assembly source itself with record.py and checks it
against the md5 recorded here, so the target assembles byte-for-byte what the
gate's get_boilerplate produces.

Inputs per test (each an entry of kit.json):
  gate     the gate's inputs. x86-64: the harness passes none (Linux starts the
           process with zeroed GPRs). AArch64: the registers the gate draws
           with its default --seed 42 (random.Random(42 + 1000*index) over the
           sorted test list at generation time).
  edge     fixed boundary values (0, 1, -1, INT_MIN, INT_MAX, ...).
  s<N>     random 64-bit registers from fixed seeds SEEDS (values stored).
x86-64 has no initial-register input in krakenrunner_x64, so non-gate inputs
are a movabsq prelude that is part of the test text: the same text is run
natively and by Kraken. rsp is never set; ymm registers are not fuzzed.
Native-only extras (traps expected): extra_x64/, extra_a64/ next to this script.
Kit-local gate tests: kraken_x64/, kraken_a64/ next to this script hold gate tests of
Kraken/<ISA>/Test/asm's form that are not in the Kraken tree. They are generated exactly as
if they were in that directory (same name, same order, gate inputs and Kraken comparison);
a name that exists in the tree as well is refused. kit.json lists them with their md5.
"""
import argparse
import sys as _sys
_sys.dont_write_bytecode = True
import ast
import hashlib
import importlib.util
import json
import random
import re
import shutil
import struct
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SEEDS = list(range(1, 17))
EDGE = [0, 1, (1 << 64) - 1, 1 << 63, (1 << 63) - 1, 0x80000000, 0x7FFFFFFF,
        0xFFFFFFFF, 0x100000000, 0x8000, 0xFFFF, 0x80, 0xFF, 2, 0xFFFFFFFF80000000,
        0x5555555555555555, 0xAAAAAAAAAAAAAAAA, 0x0123456789ABCDEF, 63, 64]
KITS = {
    "x86_64-linux": dict(isa="x64", alias="n200", harness="Kraken/X64/Test/asm_tests.py",
                         tests="Kraken/X64/Test/asm", extra="extra_x64", local="kraken_x64", readme="README_x86_64-linux.md",
                         as_default=["as"], as_flags=[], ld_default=["ld"], dump_bytes=(16 + 1) * 8 + 16 * 32,
                         boiler_names=["REGS", "SAFE_YMMS", "get_boilerplate"]),
    "aarch64-linux": dict(isa="a64", alias="arm64", harness="Kraken/AArch64/Test/asm_tests.py",
                          tests="Kraken/AArch64/Test/asm", extra="extra_a64", local="kraken_a64", readme="README_aarch64-linux.md",
                          as_default=["as"], as_flags=["-march=armv8.4-a"], ld_default=["ld"], dump_bytes=33 * 8,
                          boiler_names=["get_boilerplate"]),
}
X64_FUZZ_REGS = ["rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp",
                 "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"]
# CPU features a test needs, from its mnemonics and registers. RUN_ANYWAY
# features do not trap when absent (tzcnt/lzcnt execute as bsf/bsr): the test
# still runs and the result is annotated; the others are skipped.
X64_NEEDS = [(r"^v", "avx"), (r"%ymm", "avx"), (r"^vfn?m(add|sub)", "fma"), (r"^(adcx|adox)", "adx"),
             (r"^(mulx|shlx|shrx|sarx|rorx|pdep|pext|bzhi)", "bmi2"), (r"^popcnt", "popcnt"),
             (r"^(tzcnt|andn|blsr|blsi|blsmsk|bextr)", "bmi1"), (r"^lzcnt", "abm"),
             (r"^cmpxchg16b", "cx16"), (r"^movbe", "movbe")]
A64_NEEDS = [(r"^(cas|swp|ld(add|clr|eor|set|smax|smin|umax|umin)|st(add|clr|eor|set))", "atomics"),
             (r"^ldapr", "lrcpc")]
RUN_ANYWAY = ["abm", "bmi1"]


def needs_of(isa, text, extra):
    feats = set()
    for line in text.splitlines():
        line = re.split(r"#|//", line, maxsplit=1)[0].strip()
        if not line or line.endswith(":"):
            continue
        words = line.split()
        mn = words[1].lower() if words[0].lower() == "lock" and len(words) > 1 else words[0].lower()
        for rx, f in (X64_NEEDS if isa == "x64" else A64_NEEDS):
            if re.search(rx, line if rx.startswith("%") else mn):
                feats.add(f)
    if isa == "a64" and extra and "lse2" in text.lower():
        feats.add("uscat")
    return sorted(feats)


def load_module(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def extract_boilerplate(harness_src, names, origin, md5):
    """The top-level definitions `names` of the harness, verbatim, as a module."""
    tree = ast.parse(harness_src)
    lines = harness_src.splitlines(keepends=True)
    parts = []
    for name in names:
        for node in tree.body:
            tgt = node.name if isinstance(node, ast.FunctionDef) else (
                node.targets[0].id if isinstance(node, ast.Assign) and isinstance(node.targets[0], ast.Name) else None)
            if tgt == name:
                parts.append("".join(lines[node.lineno - 1:node.end_lineno]))
                break
        else:
            sys.exit("harness has no top-level %s" % name)
    head = ('"""Verbatim copy of %s from %s (md5 %s),\nextracted by gen_kit.py. '
            'Do not edit: regenerate."""\n\n' % (", ".join(names), origin, md5))
    return head + "\n\n".join(parts)


def x64_prelude(regs):
    lines = ["# --- hwval input prelude (not part of the test) ---"]
    lines += ["movabsq $%#x, %%%s" % (regs[r], r) for r in X64_FUZZ_REGS]
    return "\n".join(lines) + "\n"


def sse_boilerplate(text):
    """The x86 boilerplate for a CPU without AVX: the ymm dump becomes an xmm
    dump (movups) at the same offsets; the upper 16 bytes stay 0. Must equal
    record.py's copy of this function."""
    return re.sub(r"vmovups %ymm(\d+), ", r"movups %xmm\1, ", text)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("kit")
    ap.add_argument("--kraken", required=True, help="Kraken tree with Kraken/X64/Test and Kraken/AArch64/Test")
    ap.add_argument("--out", default=str(HERE))
    args = ap.parse_args()
    aliases = {c["alias"]: k for k, c in KITS.items()}
    name = aliases.get(args.kit, args.kit)
    if name not in KITS:
        sys.exit("unknown kit %s" % args.kit)
    cfg = KITS[name]
    root = Path(args.kraken).resolve()
    # The kit is generated from a committed tree only: a test or harness change not in HEAD
    # (modified, staged or untracked) is refused, so generated_from.commit names every input.
    st = subprocess.run(["git", "-C", str(root), "status", "--porcelain", "--", cfg["tests"], cfg["harness"]],
                        capture_output=True, text=True)
    head = subprocess.run(["git", "-C", str(root), "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    if st.returncode != 0 or not re.fullmatch(r"[0-9a-f]{40}", head):
        sys.exit("gen_kit.py: refused: %s is not a git checkout with a commit at HEAD" % root)
    if st.stdout.strip():
        sys.exit("gen_kit.py: refused: %s has test or harness changes against HEAD %s: %s"
                 % (root, head[:12], "; ".join(st.stdout.splitlines()[:5])))
    hpath = root / cfg["harness"]
    hsrc = hpath.read_text()
    hmd5 = hashlib.md5(hsrc.encode()).hexdigest()
    h = load_module(hpath, "harness_" + cfg["isa"])
    tdir = root / cfg["tests"]
    # the harness's order: by path under the tests directory; kit-local gate tests sort in by name
    local = sorted((HERE / cfg["local"]).glob("*.S"))
    clash = [f.name for f in local if (tdir / f.name).exists()]
    if clash:
        sys.exit("gen_kit.py: refused: kit-local tests also in %s: %s" % (cfg["tests"], " ".join(clash)))
    files = sorted(list(tdir.rglob("*.S")) + [tdir / f.name for f in local])
    local_src = {tdir / f.name: f for f in local}
    extras = sorted((HERE / cfg["extra"]).glob("*.S"))
    out = Path(args.out).resolve() / name
    if out.exists():
        shutil.rmtree(out)
    (out / "tests").mkdir(parents=True)
    (out / "harness").mkdir()
    (out / "harness" / "asm_tests.py").write_text(hsrc)
    bp_src = extract_boilerplate(hsrc, cfg["boiler_names"], cfg["harness"], hmd5)
    (out / "harness" / "boilerplate.py").write_text(bp_src)
    bp = load_module(out / "harness" / "boilerplate.py", "bp_" + cfg["isa"])

    entries, md5 = [], hashlib.md5()
    for idx, f in enumerate(files + extras):
        is_extra = idx >= len(files)
        rel = "extra/" + f.name if is_extra else f.relative_to(tdir).as_posix()
        text = (local_src.get(f, f)).read_text()
        md5.update(rel.encode() + b"\0" + text.encode())
        (out / "tests" / rel).parent.mkdir(parents=True, exist_ok=True)
        (out / "tests" / rel).write_text(text)
        stem = rel[:-2].replace("/", "__")
        needs = needs_of(cfg["isa"], text, is_extra)
        if cfg["isa"] == "x64":
            variants = [("gate", None), ("edge", {r: EDGE[i % len(EDGE)] for i, r in enumerate(X64_FUZZ_REGS)})]
            for s in SEEDS:
                rng = random.Random("hwval-x64:%d:%s" % (s, rel))
                variants.append(("s%d" % s, {r: rng.getrandbits(64) for r in X64_FUZZ_REGS}))
            for vname, regs in variants:
                prelude = "" if regs is None else x64_prelude(regs)
                full = h.get_boilerplate(prelude + text)
                if bp.get_boilerplate(prelude + text) != full:
                    sys.exit("extracted boilerplate differs from the harness for %s" % rel)
                e = {"id": "%s:%s" % (rel, vname), "test": rel, "variant": vname, "source": "%s.%s" % (stem, vname),
                     "needs": needs, "prelude": prelude,
                     "md5": hashlib.md5(full.encode()).hexdigest(),
                     "md5_sse": hashlib.md5(sse_boilerplate(full).encode()).hexdigest()}
                if regs is not None:
                    e["init_regs"] = {r: "%#x" % v for r, v in regs.items()}
                entries.append(e)
        else:
            full = h.get_boilerplate(text)
            if bp.get_boilerplate(text) != full:
                sys.exit("extracted boilerplate differs from the harness for %s" % rel)
            gate = h.generate_random_regs(random.Random(42 + idx * 1000)) if not is_extra else None
            variants = [("gate", gate)] if gate else []
            edge = {"x%d" % i: EDGE[i % len(EDGE)] for i in range(31)}
            edge["sp"] = 0
            variants.append(("edge", edge))
            for s in SEEDS:
                rng = random.Random("hwval-a64:%d:%s" % (s, rel))
                regs = {"x%d" % i: rng.getrandbits(64) for i in range(31)}
                regs["sp"] = 0
                variants.append(("s%d" % s, regs))
            for vname, regs in variants:
                stdin = struct.pack("<31Q", *[regs["x%d" % i] for i in range(31)])
                entries.append({"id": "%s:%s" % (rel, vname), "test": rel, "variant": vname, "source": stem,
                                "needs": needs, "md5": hashlib.md5(full.encode()).hexdigest(),
                                "stdin_hex": stdin.hex(), "init_regs": {r: "%#x" % v for r, v in regs.items()}})

    def git(*a):
        return subprocess.run(["git", "-C", str(root)] + list(a), capture_output=True, text=True).stdout.strip()
    kit = {
        "kit": name, "alias": cfg["alias"], "isa": cfg["isa"], "kit_version": 2,
        "generated_from": {"commit": git("rev-parse", "HEAD"), "tree": git("rev-parse", "HEAD^{tree}"), "tests_dir": cfg["tests"],
                           "tests_md5": md5.hexdigest(), "harness": cfg["harness"], "harness_md5": hmd5,
                           "uncommitted_test_changes": git("status", "--porcelain", "--", cfg["tests"],
                                                           cfg["harness"]).splitlines(),
                           "kit_local_tests": {"dir": cfg["local"],
                                               "files": {f.name: hashlib.md5(f.read_bytes()).hexdigest() for f in local}}},
        "as_default": cfg["as_default"], "as_flags": cfg["as_flags"], "ld_default": cfg["ld_default"],
        "dump_bytes": cfg["dump_bytes"], "seeds": SEEDS, "run_anyway": RUN_ANYWAY, "entries": entries,
    }
    (out / "kit.json").write_text(json.dumps(kit, indent=0, sort_keys=True) + "\n")
    for f in (HERE / "kit_src").iterdir():
        if f.name.startswith("README_"):
            if f.name == cfg["readme"]:
                shutil.copy(f, out / "README.md")
        else:
            shutil.copy(f, out / f.name)
    for f in list(out.glob("*.sh")) + [out / "record.py"]:
        f.chmod(0o755)
    print("%s: %d gate tests + %d extras, %d entries, tests_md5 %s -> %s"
          % (name, len(files), len(extras), len(entries), md5.hexdigest(), out))


if __name__ == "__main__":
    main()
