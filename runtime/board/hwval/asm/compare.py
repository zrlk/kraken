#!/usr/bin/env python3
"""Compares native results recorded by a kit (record.py) with Kraken.

  python3 compare.py RESULTS --kraken-bin DIR [--kit DIR] [-j N] [--only S]
                    [--inject] [--json OUT]

RESULTS is results/results.json or the results tarball brought back from the
target. The kit directory defaults to <this directory>/<kit named in the
results>. --kraken-bin (or $KRAKEN_BIN) is the .lake/build/bin directory of a
Kraken build with krakenrunner_x64 / krakenrunner_aarch64 (the kits were made
from Kraken f676c1f2). For every entry, the runner runs the SAME test text with
the SAME initial registers; parse_raw_state, get_undefined_flags,
compare_states and run_kraken* are those of the gate harness copy in
<kit>/harness/asm_tests.py (python >= 3.12), so the flag masks are the
harness's.

Output, in this order:
 1. FINDINGS: the hardware produced a value (or ran to completion) that
    Kraken's model forbids: a register or unmasked flag differs, or Kraken
    rejects/crashes on a run the hardware completed. Single-threaded tests are
    deterministic in Kraken, so any difference is a finding.
 2. Kraken allows, hardware never showed: the hardware trapped where Kraken
    produced a final state (counted, not dangerous).
 3. Undefined-flag behaviour on this CPU: differences only in flags the test
    masks with '# Undefined flags:'. Information, not a finding.
 4. Both trapped/errored (agreement on a trap, for example ud2).
 5. Skipped on the target (the CPU lacks a feature the test needs).
Entries run on a CPU lacking a non-trapping feature (tzcnt/lzcnt without
BMI1/ABM execute as bsf/bsr) are marked "[CPU lacks ...]": such a difference
is the CPU executing a different instruction, which the report must say.
With "dump": "sse" (x86-64 without AVX) only the low 128 bits of each vector
register are compared.
Exit status 1 when there is at least one finding.
--inject flips one bit of one recorded register (self-test: it must be found).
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
import sys
import tarfile
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent


def load_harness(kitdir, isa, bindir):
    spec = importlib.util.spec_from_file_location("harness_" + isa, kitdir / "harness" / "asm_tests.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    if isa == "x64":
        mod.KRAKEN_RUNNER = bindir / "krakenrunner_x64"
    else:
        mod.KRAKEN_RUNNER_AARCH64 = bindir / "krakenrunner_aarch64"
    return mod


def load_results(path):
    if str(path).endswith((".tar.gz", ".tgz")):
        with tarfile.open(path) as t:
            for m in t.getmembers():
                if m.name.endswith("results/results.json"):
                    return json.load(io.TextIOWrapper(t.extractfile(m)))
        sys.exit("no results/results.json in " + str(path))
    return json.loads(Path(path).read_text())


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("results")
    ap.add_argument("--kit", default=None)
    ap.add_argument("--kraken-bin", default=os.environ.get("KRAKEN_BIN"))
    ap.add_argument("-j", type=int, default=min(8, os.cpu_count() or 1))
    ap.add_argument("--only", default=None)
    ap.add_argument("--inject", action="store_true")
    ap.add_argument("--json", default=None, help="write the classified result here")
    args = ap.parse_args()

    res = load_results(args.results)
    isa = res["isa"]
    kitdir = Path(args.kit) if args.kit else HERE / res["kit"]
    if not args.kraken_bin:
        sys.exit("give --kraken-bin DIR (a Kraken .lake/build/bin) or set KRAKEN_BIN")
    kit = json.loads((kitdir / "kit.json").read_text())
    if kit["kit"] != res["kit"]:
        sys.exit("results are for kit %s, kit dir is %s" % (res["kit"], kit["kit"]))
    if kit["generated_from"] != res["generated_from"]:
        sys.exit("results were recorded with a different kit build:\n %s\n %s"
                 % (res["generated_from"], kit["generated_from"]))
    h = load_harness(kitdir, isa, Path(args.kraken_bin).resolve())
    runner = h.KRAKEN_RUNNER if isa == "x64" else h.KRAKEN_RUNNER_AARCH64
    if not Path(runner).exists():
        sys.exit("missing %s (lake build it first)" % runner)

    entries = [e for e in kit["entries"] if not args.only or args.only in e["id"]]
    recs = res["results"]
    if args.inject:
        for e in entries:
            r = recs.get(e["id"])
            if r and "error" not in r:
                raw = bytearray(binascii.unhexlify(r["raw_hex"]))
                raw[8] ^= 1  # second register: rbx (x64) / x1 (a64)
                r["raw_hex"] = binascii.hexlify(bytes(raw)).decode()
                print("INJECTED: flipped bit 0 of %s in %s" % ("rbx" if isa == "x64" else "x1", e["id"]))
                break

    def one(e):
        r = recs.get(e["id"])
        test = kitdir / "tests" / e["test"]
        out = {"id": e["id"]}
        if r is None:
            out["cls"] = "missing"
            return out
        if "skipped" in r:
            out.update(cls="skipped", why=r["skipped"])
            return out
        if r.get("cpu_lacks"):
            out["lacks"] = r["cpu_lacks"]
        real, real_err = None, r.get("error")
        if not real_err:
            real = h.parse_raw_state(binascii.unhexlify(r["raw_hex"]))
        with tempfile.TemporaryDirectory() as td:
            td = Path(td)
            if isa == "x64":
                src = td / Path(e["test"]).name
                src.write_text(e.get("prelude", "") + test.read_text())
                kr, kr_err = h.run_kraken(src)
            else:
                init = {k: int(v, 16) for k, v in e["init_regs"].items()}
                kr, kr_err = h.run_kraken_aarch64(test, init, td)
        if real_err and kr_err:
            out.update(cls="both_error", hw=real_err + " " + r.get("signal", ""), kraken=kr_err[:300])
        elif kr_err:
            out.update(cls="finding", why="hardware completed, Kraken failed", kraken=kr_err[:500])
        elif real_err:
            out.update(cls="kraken_only", hw=real_err + " " + r.get("signal", ""))
        else:
            if res.get("dump") == "sse":
                m = (1 << 128) - 1
                kr.zmms = {k: "%x" % (int(v, 16) & m) for k, v in kr.zmms.items()}
                kr.zmms = {k: v for k, v in kr.zmms.items() if v != "0"}
                real.zmms = {k: v for k, v in real.zmms.items() if v != "0"}
            undef = h.get_undefined_flags(test)
            masked = h.compare_states(real, kr, undef)
            alld = h.compare_states(real, kr, [])
            if masked:
                out.update(cls="finding", why="value differs", diffs=masked)
            elif alld:
                out.update(cls="undef_flags", diffs=[d for d in alld if d not in masked])
            else:
                out.update(cls="agree")
        if "init_regs" in e and out["cls"] not in ("agree", "undef_flags"):
            out["init_regs"] = e["init_regs"]
        return out

    with concurrent.futures.ThreadPoolExecutor(max_workers=args.j) as ex:
        outs = list(ex.map(one, entries))
    by = {}
    for o in outs:
        by.setdefault(o["cls"], []).append(o)
    hw_name = "%s (%s; %s)" % (res["kit"], res.get("uname", "?"), res.get("model", "?"))
    print("\nCompared %d entries of %s recorded %s; Kraken %s" % (len(outs), hw_name, res.get("started"), runner))

    def show(title, cls, detail=True):
        lst = by.get(cls, [])
        print("\n== %s: %d" % (title, len(lst)))
        for o in lst:
            print("  " + o["id"] + ("  [" + o["why"] + "]" if "why" in o else "")
                  + ("  [CPU lacks %s: it executes a different instruction]" % ",".join(o["lacks"]) if o.get("lacks") else ""))
            if detail:
                for d in o.get("diffs", []):
                    print("      " + d.replace("QEMU=", "hw=").replace("x86=", "hw="))
                for k in ("hw", "kraken"):
                    if k in o:
                        print("      %s: %s" % (k, o[k].strip().replace("\n", " | ")[:300]))
                if "init_regs" in o and cls == "finding":
                    print("      init: " + " ".join("%s=%s" % kv for kv in o["init_regs"].items()))
    show("1. FINDINGS (hardware produced, Kraken forbids)", "finding")
    show("2. Kraken allows, hardware never showed (hardware trapped, Kraken completed)", "kraken_only")
    show("3. Undefined-flag behaviour on this CPU (masked flags; information)", "undef_flags")
    show("4. Both trapped or errored (agreement)", "both_error")
    show("5. Skipped on the target (CPU lacks a feature)", "skipped", False)
    if by.get("missing"):
        show("Missing from the results (not run)", "missing", False)
    print("\nSummary: agree %d, findings %d, kraken-only %d, undefined-flag-only %d, both-error %d, skipped %d, missing %d"
          % tuple(len(by.get(c, [])) for c in ("agree", "finding", "kraken_only", "undef_flags", "both_error", "skipped", "missing")))
    print("Target: dump %s, pinned CPU %s, features from %s" % (res.get("dump", "full"), res.get("pinned_cpu"),
                                                          res.get("cpu_features_source", "?")))
    if args.json:
        Path(args.json).write_text(json.dumps({"hw": hw_name, "entries": outs}, indent=1))
    sys.exit(1 if by.get("finding") else 0)


if __name__ == "__main__":
    main()
