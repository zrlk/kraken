#!/usr/bin/env python3
"""Generates the litmus7 hardware-validation kits from Kraken's litmus corpora.

Usage:
  gen_kits.py [--litmus7 PATH] [KIT...]
  gen_kits.py --refresh-inputs KRAKEN_LITMUS_DIR    (see REGEN.md)

KIT is `x86_64-linux` (x86-64 Linux; `n200`, its first target, is an alias) or
`arm64` (AArch64 Linux user mode, FEAT_LSE2); the default is both. For every corpus directory of a kit, litmus7
turns its `.litmus` files into C sources (with `cfg/<kit>.cfg`), so that the
target needs only sh, gcc and make. The inputs are the copies in `../inputs/`
(see `../inputs/SOURCE.txt`); the kit is written to `../<kit>/`. litmus7 runs
in `../inputs/` with relative paths, so the generated files name no local path.

Tests that litmus7 refuses are left out and listed, with litmus7's message, in
`<kit>/REFUSED.txt` and `MANIFEST.json`.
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
BASE = HERE.parent
LITMUS = BASE / "inputs"

KITS = {
    # x86-64 Linux, any machine (first target: the Intel N200; the old name `n200` is an alias)
    "x86_64-linux": {
        "title": "x86-64 Linux (Intel N200, older Intel, AMD)",
        "cfg": "x86_64-linux.cfg",
        # `hand/` directories whose files are all copies of files in their parent
        # directory (where the gen scripts put them with their oracles) are left out
        "corpora": [
            "corpus/x86_64",
            "generated/x86_64",
            "corpus/lowering/x64",
            "corpus/x86_64-nt",
            "corpus/x86_64-nt/hand",
            # the 32-bit dialect: litmus7 compiles it for x86-64 (32-bit
            # registers and accesses in 64-bit mode)
            "corpus/x86",
            # WeakCore's suites (inputs/weakcore/SOURCE.txt)
            "weakcore/x86_64",
            "weakcore/gen-x86",
        ],
    },
    "arm64": {
        "title": "AArch64 Linux user mode, FEAT_LSE2",
        "cfg": "arm64.cfg",
        "corpora": [
            "corpus/aarch64",
            "generated/aarch64",
            "corpus/aarch64-views",
            "corpus/aarch64-noret",
            "corpus/aarch64-pairs",
            "corpus/aarch64-pairs/lse2",
            "corpus/aarch64-pairs/open",
            "corpus/lowering/aarch64",
            "corpus/lowering/aarch64/lse2",
            "corpus/lowering/aarch64/lse2/open",
            # WeakCore's suites (inputs/weakcore/SOURCE.txt)
            "weakcore/aarch64",
            "weakcore/aarch64-acq",
            "weakcore/aarch64-lse2",
            "weakcore/aarch64-pair",
            "weakcore/aarch64-wide",
            "weakcore/gen",
        ],
    },
}

# old kit name
ALIASES = {"n200": "x86_64-linux"}
RESULTS_RE = re.compile(r"^% Results for (\S+\.litmus) %$", re.M)
EXE_RE = re.compile(r"^\./(\S+)\.exe -q \$LITMUSOPTS$", re.M)


ASM_RE = re.compile(r'^asm __volatile__ \(\n(?P<tmpl>(?:"[^\n]*"\n)+):(?P<out>[^\n]*)\n:(?P<inp>[^\n]*)\n:(?P<clob>[^\n]*)\n\);$', re.M)
OPERAND_RE = re.compile(r'(?:\[(x\d+)\] "(=&r|r)"|"\[(x\d+)\]") \(((?:[^()]|\([^()]*\))*)\)')


def fix_casp(c_file):
    """CASP needs an even/odd pair of consecutive registers, but litmus7 7.58 lets
    the compiler choose its operands (which the assembler then rejects). In each
    asm block of `c_file` that has a CASP, bind every operand to the register of
    the same name in the test (`register uint64_t r asm("xN")`), write the
    registers into the template, load the inputs before the block and store the
    outputs after it. -> number of blocks rewritten."""
    text = c_file.read_text()

    def rewrite(m):
        tmpl = m.group("tmpl")
        if "casp" not in tmpl.lower():
            return m.group(0)
        regs, inputs, outputs = [], [], []
        for part, is_out in ((m.group("out"), True), (m.group("inp"), False)):
            for om in OPERAND_RE.finditer(part):
                reg = om.group(1) or om.group(3)
                expr = om.group(4)
                if reg not in regs:
                    regs.append(reg)
                if is_out:
                    if not expr.startswith("trashed_"):
                        outputs.append((reg, expr))
                else:
                    inputs.append((reg, expr))
        n_ops = len(re.findall(r'"(?:=&r|r)"|"\[x\d+\]"', m.group("out") + m.group("inp")))
        if n_ops != len(OPERAND_RE.findall(m.group("out") + m.group("inp"))):
            raise SystemExit(f"gen_kits.py: {c_file}: unexpected asm operands: {m.group('out')} / {m.group('inp')}")
        for r in regs:
            tmpl = tmpl.replace(f"%[{r}]", r).replace(f"%w[{r}]", "w" + r[1:])
        if re.search(r"%[a-z]*\[", tmpl):
            raise SystemExit(f"gen_kits.py: {c_file}: operand left in a CASP template")
        out = ["{ /* CASP register pairs: operands bound to the test's registers (gen_kits.py) */"]
        out += [f'register uint64_t _kr_{r} asm("{r}");' for r in regs]
        out += [f"_kr_{r} = (uint64_t)({e});" for r, e in inputs]
        out += ["asm __volatile__ (", tmpl.rstrip("\n"),
                ":" + ",".join(f'"+r" (_kr_{r})' for r in regs), ":", ":" + m.group("clob"), ");"]
        out += [f"{e} = _kr_{r};" for r, e in outputs]
        out.append("}")
        return "\n".join(out)

    new, n = ASM_RE.subn(rewrite, text)
    n = new.count("CASP register pairs: operands bound")
    if n:
        c_file.write_text(new)
    return n


MOVN_REG_RE = re.compile(r'"movn (%w?\[x\d+\]),(%w?\[x\d+\])\\n"')


def fix_mvn(c_file):
    """litmus7 7.58 prints AArch64 `MVN Wd,Wm` (register) as `movn Wd,Wm`, which the
    assembler rejects (MOVN takes an immediate). Write it as `mvn` (the assembler's
    alias of ORN Wd,WZR,Wm, the instruction the test means). -> number of rewrites."""
    text = c_file.read_text()
    new, n = MOVN_REG_RE.subn(r'"mvn \1,\2\\n"', text)
    if n:
        c_file.write_text(new)
    return n


def corpus_id(d):
    return d.replace("/", "_")


def git_rev():
    """The Kraken revision the inputs were copied from (../inputs/SOURCE.txt)."""
    m = re.search(r"revision ([0-9a-f]{40})", (LITMUS / "SOURCE.txt").read_text())
    return m.group(1) if m else "unknown"


# the corpora directories the kits use (--refresh-inputs copies their .litmus files)
def all_corpora():
    return sorted({d for k in KITS.values() for d in k["corpora"]})


def refresh_inputs(src):
    """Copies the .litmus files of every corpus directory from a Kraken/Litmus tree."""
    src = pathlib.Path(src)
    for d in all_corpora():
        dst = LITMUS / d
        if dst.exists():
            for f in dst.glob("*.litmus"):
                f.unlink()
        dst.mkdir(parents=True, exist_ok=True)
        for f in sorted((src / d).glob("*.litmus")):
            shutil.copy2(f, dst / f.name)
    print(f"copied the .litmus files of {len(all_corpora())} directories; update ../inputs/SOURCE.txt")


def gen_corpus(litmus7, cfg, d, dest):
    """-> (included files, {refused file: reason}, warnings)."""
    files = sorted(str(p.relative_to(LITMUS)) for p in (LITMUS / d).glob("*.litmus"))
    dest.mkdir(parents=True)
    env = dict(os.environ, PATH=os.path.dirname(os.path.abspath(litmus7)) + os.pathsep + os.environ.get("PATH", ""))
    proc = subprocess.run(["litmus7", "-mach", os.path.relpath(cfg, LITMUS), "-o", os.path.relpath(dest, LITMUS)] + files,
                          cwd=LITMUS, capture_output=True, text=True, env=env)
    if proc.returncode != 0:
        raise SystemExit(f"gen_kits.py: litmus7 failed on {d}:\n{proc.stderr}")
    run_sh = (dest / "run.sh").read_text() if (dest / "run.sh").exists() else ""
    included = sorted(set(RESULTS_RE.findall(run_sh)))
    # the kit's run.sh sets KIT_WRAP to a per-test watchdog (`timeout N`) where it can
    run_sh, n = EXE_RE.subn(r'$KIT_WRAP ./\1.exe -q $LITMUSOPTS || echo "KIT: \1.exe exit status $?"', run_sh)
    if n != len(included):
        raise SystemExit(f"gen_kits.py: {d}: {n} test runs in run.sh for {len(included)} tests")
    # named tests.sh: a file named run.sh is in the repository's trusted filter
    (dest / "tests.sh").write_text(run_sh)
    (dest / "run.sh").unlink()
    refused = {}
    warnings = []
    for line in proc.stderr.splitlines():
        m = re.match(r'^(?:Warning: )?File "([^"]+)"\s*(.*)$', line)
        if line.startswith("Warning"):
            warnings.append(line)
        elif m and m.group(1) not in included:
            refused.setdefault(m.group(1), re.sub(r'^File "[^"]+",\s*', "", m.group(2)))
    for f in files:
        if f not in included and f not in refused:
            refused[f] = "not generated (no message)"
    patched = sorted(c.name for c in dest.glob("*.c") if fix_casp(c))
    patched += sorted(c.name for c in dest.glob("*.c") if fix_mvn(c))
    return included, refused, warnings, patched




def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("kits", nargs="*", default=list(KITS))
    ap.add_argument("--litmus7", default=shutil.which("litmus7") or os.path.expanduser("~/.opam/default/bin/litmus7"))
    ap.add_argument("--refresh-inputs", metavar="KRAKEN_LITMUS_DIR")
    args = ap.parse_args()
    if args.refresh_inputs:
        return refresh_inputs(args.refresh_inputs)
    version = subprocess.run([args.litmus7, "-version"], capture_output=True, text=True).stdout.strip()
    for name in args.kits:
        name = ALIASES.get(name, name)
        kit = KITS[name]
        kit_dir = BASE / name
        if kit_dir.exists():
            shutil.rmtree(kit_dir)
        (kit_dir / "src").mkdir(parents=True)
        cfg = HERE / "cfg" / kit["cfg"]
        manifest = {"kit": name, "title": kit["title"], "litmus7_version": version,
                    "kraken_rev": git_rev(), "cfg": cfg.read_text(), "corpora": {}}
        refused_lines = []
        n_in = n_ref = 0
        for d in kit["corpora"]:
            inc, ref, warn, patched = gen_corpus(args.litmus7, cfg, d, kit_dir / "src" / corpus_id(d))
            manifest["corpora"][corpus_id(d)] = {"dir": d, "tests": inc, "refused": ref, "warnings": warn,
                                                 "casp_or_mvn_fix": patched}
            n_in += len(inc)
            n_ref += len(ref)
            refused_lines += [f"{f}\t{r}" for f, r in sorted(ref.items())]
            print(f"{name}: {d}: {len(inc)} generated, {len(ref)} refused, {len(warn)} warnings, "
                  f"{len(patched)} CASP/MVN fixes")
        for f in sorted((HERE / "kit").iterdir()):
            shutil.copy2(f, kit_dir / f.name)
        shutil.copy2(cfg, kit_dir / "litmus7.cfg")
        shutil.copy2(HERE / "readme" / f"{name}.md", kit_dir / "README.md")
        (kit_dir / "KIT").write_text(f"{name}\n")
        (kit_dir / "corpora.txt").write_text("".join(corpus_id(d) + "\n" for d in kit["corpora"]))
        (kit_dir / "REFUSED.txt").write_text(
            f"# tests litmus7 {version} refused (file, litmus7's message)\n" + "".join(l + "\n" for l in refused_lines))
        (kit_dir / "MANIFEST.json").write_text(json.dumps(manifest, indent=1, sort_keys=True) + "\n")
        for f in kit_dir.glob("*.sh"):
            f.chmod(0o755)
        (kit_dir / ".gitignore").write_text("build/\nresults/\n*.exe\n*.o\n*.s\n*.t\n")
        print(f"{name}: {n_in} tests, {n_ref} refused; written to {kit_dir}")


if __name__ == "__main__":
    sys.exit(main())
