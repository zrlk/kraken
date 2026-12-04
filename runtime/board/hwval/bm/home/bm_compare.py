#!/usr/bin/env python3
"""Compares a bare-metal kit result with Kraken's allowed states.

Usage: bm_compare.py RESULTS [--selftest]

RESULTS is the `kraken/bm-<time>/` directory the image wrote on its stick, or
a tarball of it. The logs are read with ../../litmus/home/compare.py.
- WB logs (logs/bm-wb.log): Kraken's x86-TSO model is meant to cover WB
  memory, so a state Kraken forbids is a FINDING (exit status 1).
- WT, UC, WC logs (bm-wt/..., bm-uc/..., bm-wc/... test names): Kraken has no
  memory types for ordinary memory. These are compared with the same states
  for INFORMATION only. A state outside them on WC is the expected weak
  behaviour; on UC or WT it would contradict the Intel SDM, not Kraken.
- Device tests (logs/bm-dev.log, P3a; logs/bm-gpu.log, P3b): a DEVSUM line with class=finding and
  seen>0 is a FINDING (exit status 1); class=information is not.
--selftest injects one Kraken-forbidden state into a copy of the WB log
(MP: 1:rax=1; 1:rbx=0;) and checks that it is reported.
"""
import argparse
import io
import json
import pathlib
import shutil
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
LITHOME = HERE.parent.parent / "litmus" / "home"
sys.dont_write_bytecode = True
sys.path.insert(0, str(LITHOME))
import compare  # noqa: E402

TYPES = ["wt", "uc", "wc"]


def states():
    s = json.loads((LITHOME / "kraken_states.json").read_text())
    for f in (LITHOME / "kraken_states_split.json", HERE / "kraken_states_bm.json"):
        if f.exists():
            s["tests"].update(json.loads(f.read_text())["tests"])
    return s


def devices(paths, out):
    """logs/bm-dev.log (P3a) and logs/bm-gpu.log (P3b): DEVSUM lines. -> number of findings."""
    logs = []
    for p in map(pathlib.Path, paths):
        for name in ("bm-dev.log", "bm-gpu.log"):
            if p.is_dir() and (p / "logs" / name).exists():
                logs.append((p / "logs" / name).read_text(errors="replace"))
    if not logs:
        return 0
    n = 0
    print("\n== Devices (P3a, P3b): Kraken/Promising/DevLitmusX64.lean; class=finding contradicts Views.pcoh", file=out)
    for text in logs:
        for line in text.splitlines():
            if line.startswith("DEVSUM "):
                kv = dict(x.split("=", 1) for x in line.split()[2:] if "=" in x)
                bad = kv.get("class") == "finding" and int(kv.get("seen", "0")) > 0
                n += bad
                print(("  FINDING " if bad else "  ") + line[7:], file=out)
            elif line.startswith(("DEVSKIP ", "DEVHUNG", "ioapic.regsel_restored", "pci.interrupt_line_restored",
                                 "gpu.not_used", "gpu.soft_scratch_restored", "gpu.forcewake_off")):
                print("  " + line, file=out)
    return n


def run(paths, out):
    st = states()
    with tempfile.TemporaryDirectory() as tmp:
        logs, expected, refused, failed = compare.load_results(paths, tmp)
    wb = {k: v for k, v in logs.items() if not k.startswith("bm-")}
    exp_wb = {k for k in (expected or set()) if not k.startswith("bm-")} or None
    print("== WB: findings (Kraken's model covers write-back memory)", file=out)
    n = compare.compare(st, wb, exp_wb, refused, failed, out=out)
    for ty in TYPES:
        pre = "bm-" + ty + "/"
        other = {k[len(pre):]: v for k, v in logs.items() if k.startswith(pre)}
        exp = {k[len(pre):] for k in (expected or set()) if k.startswith(pre)} or None
        if not other and not exp:
            continue
        print("\n== " + ty.upper() + ": information (Kraken has no memory types; not findings)", file=out)
        buf = io.StringIO()
        compare.compare(st, other, exp, {}, [], out=buf)
        print(buf.getvalue().replace("OBSERVED BUT KRAKEN FORBIDS", "OBSERVED OUTSIDE KRAKEN'S (TSO) STATES"), file=out, end="")
    return n + devices(paths, out)


def selftest(path):
    with tempfile.TemporaryDirectory() as tmp:
        p = pathlib.Path(path)
        if p.is_file():
            import tarfile
            with tarfile.open(p) as t:
                t.extractall(tmp)
            p = next(c for c in pathlib.Path(tmp).iterdir() if c.is_dir())
        d = pathlib.Path(tmp) / "copy"
        shutil.copytree(p, d)
        base = run([str(d)], io.StringIO())
        log = d / "logs" / "bm-wb.log"
        text = log.read_text()
        marker = "% Results for corpus/x86_64/MP.litmus %"
        i = text.index(marker)
        j = text.index("Histogram", i)
        k = text.index("\n", j) + 1
        text = text[:k] + "1 *>1:rax=1; 1:rbx=0; \n" + text[k:]
        log.write_text(text)
        buf = io.StringIO()
        n = run([str(d)], buf)
    ok = n == base + 1 and "FINDING corpus/x86_64/MP.litmus" in buf.getvalue()
    print("selftest: injected MP 1:rax=1; 1:rbx=0; -> %d finding(s), %d before: %s" % (n, base, "PASS" if ok else "FAIL"))
    return 0 if ok else 1


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("results")
    ap.add_argument("--selftest", action="store_true")
    a = ap.parse_args()
    if a.selftest:
        return selftest(a.results)
    return 1 if run([a.results], sys.stdout) else 0


if __name__ == "__main__":
    sys.exit(main())
