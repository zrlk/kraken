#!/usr/bin/env python3
"""Adds the breadth runs to a generated instruction kit.

  python3 gen_breadth.py x86_64-linux|aarch64-linux [--count N]

Run after gen_kit.py (which replaces <kit>/). Writes <kit>/breadth.json and
copies the breadth tests (breadth_x64/ or breadth_a64/ next to this script)
to <kit>/tests/breadth/. The kit's own scripts (breadth.py, breadth_inputs.py,
kit_cpus.py) come from kit_src/ with gen_kit.py; this script copies them too,
so that it can refresh a kit without regenerating it.

A form is one test file run with COUNT inputs generated from fixed seeds
(kit_src/breadth_inputs.py). The forms are the instruction forms the compiler
emits (see FORMS). Gate tests are reused where their operands come from the
input registers; the other forms are tests written for the breadth runs.
breadth.json records, per form, the md5 of the source the target generates
(AArch64: the gate boilerplate around the test; x86-64: the same around the
placeholder prelude, with and without AVX), so the target assembles exactly
what was generated here.
"""
import argparse
import sys as _sys
_sys.dont_write_bytecode = True
import hashlib
import importlib.util
import json
import shutil
from pathlib import Path

HERE = Path(__file__).resolve().parent
KITS = {"x86_64-linux": ("x64", "breadth_x64"), "aarch64-linux": ("a64", "breadth_a64")}
# (form name, test path relative to <kit>/tests, native_only twin rule or None)
FORMS = {
    "x64": [
        ("xchg", "breadth/bx_xchg.S", None),
        ("lock_xadd", "breadth/bx_lock_xadd.S", None),
        ("lock_narrow_b_w", "breadth/bx_lock_narrow.S", None),
        ("div", "test_div.S", None),
        ("idiv_cqo", "test_idiv.S", None),
        ("divq_traps", "breadth/bx_divq_mix.S", None),
        ("idivq_traps", "breadth/bx_idivq_mix.S", None),
        ("divb_traps", "breadth/bx_divb_raw.S", None),
        ("idivb_traps", "breadth/bx_idivb_raw.S", None),
        ("cqo_popcnt", "test_cqto_popcnt.S", None),
        ("tzcnt", "breadth/bx_tzcnt.S", None),
        ("movfs_base0", "breadth/bx_movfs.S", None),
        ("movfs_base_nonzero", "breadth/bx_fsbase.S", "fsbase"),
        ("fences", "breadth/bx_fences.S", None),
    ],
    "a64": [
        ("ldar_stlr_all_widths", "test_ldar_stlr.S", None),
        ("swp_all_orders", "test_swp.S", None),
        ("ldadd_all_orders", "test_ldadd.S", None),
        ("dmb_dsb_isb", "test_barriers.S", None),
        ("tpidr_el0", "test_tpidr.S", None),
        ("strb_ldrb", "test_ldrb_strb.S", None),
        ("strh_ldrh", "test_ldrh_strh.S", None),
        ("narrow_rel_atomics_dsbld", "breadth/ba_narrow.S", None),
    ],
}


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("kit")
    ap.add_argument("--count", type=int, default=1000)
    args = ap.parse_args()
    isa, src = KITS[args.kit]
    kit = HERE / args.kit
    gk = load(HERE / "gen_kit.py", "gen_kit")
    bi = load(HERE / "kit_src" / "breadth_inputs.py", "breadth_inputs")
    bp = load(kit / "harness" / "boilerplate.py", "bp")
    for f in ("breadth.py", "breadth_inputs.py", "kit_cpus.py"):
        shutil.copy(HERE / "kit_src" / f, kit / f)
    (kit / "breadth.py").chmod(0o755)
    tdir = kit / "tests" / "breadth"
    if tdir.exists():
        shutil.rmtree(tdir)
    tdir.mkdir(parents=True)
    md5 = hashlib.md5()
    for f in sorted((HERE / src).glob("*.S")):
        shutil.copy(f, tdir / f.name)
        md5.update(f.name.encode() + b"\0" + f.read_bytes())
    forms = []
    for name, rel, twin in FORMS[isa]:
        text = (kit / "tests" / rel).read_text()
        fm = {"name": name, "test": rel, "needs": gk.needs_of(isa, text, False)}
        if twin:
            fm["native_only"] = twin
        if isa == "a64":
            fm["md5"] = hashlib.md5(bp.get_boilerplate(text).encode()).hexdigest()
        else:
            full = bp.get_boilerplate(bi.x64_prelude(bi.x64_sentinels()) + text)
            fm["md5_template"] = hashlib.md5(full.encode()).hexdigest()
            fm["md5_template_sse"] = hashlib.md5(gk.sse_boilerplate(full).encode()).hexdigest()
        forms.append(fm)
    kj = json.loads((kit / "kit.json").read_text())
    out = {"isa": isa, "count": args.count, "forms": forms,
           "generated_from": {"kit": kj["generated_from"]["commit"], "breadth_tests_md5": md5.hexdigest(),
                              "inputs_module_md5": hashlib.md5((HERE / "kit_src" / "breadth_inputs.py")
                                                               .read_bytes()).hexdigest()}}
    (kit / "breadth.json").write_text(json.dumps(out, indent=1, sort_keys=True) + "\n")
    print("%s: %d breadth forms x %d inputs -> %s" % (args.kit, len(forms), args.count, kit / "breadth.json"))


if __name__ == "__main__":
    main()
