#!/usr/bin/env python3
"""Compares a bare-metal kit result with Kraken's allowed states.

Usage: bm_compare.py RESULTS [--selftest]
       bm_compare.py --selftest          (the positive-control fixtures only)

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
- Positive control (the condition under which the kit's own synchronisation is
  exempt from the runtime's ordering rules):
  the WB log must show SB's relaxed outcome ("Observation SB Sometimes N", N > 0),
  as qemu_bm.py requires under QEMU. Without it a "0 findings" run says nothing
  about the harness's sensitivity, so the run FAILS (exit status 1). A result
  with no litmus runs at all (P0 facts, device tests only: the image then writes
  no MANIFEST.json and no bm-*.log litmus log) makes no litmus claim; the control
  does not apply to it. Whether a result has litmus runs is read from those files,
  not from whether the logs parse.
--selftest injects one Kraken-forbidden state into a copy of the WB log
(MP: 1:rax=1; 1:rbx=0;) and checks that it is reported, and checks the
positive-control rule on synthetic WB logs (with and without the outcome).
"""
import argparse
import io
import json
import pathlib
import re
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


SB_RE = re.compile(r"Observation SB Sometimes (\d+)")


def sb_control(wb_text):
    """-> (ok, line): SB's relaxed outcome observed on WB (the same test as qemu_bm.py:269-273)."""
    m = SB_RE.search(wb_text)
    n = int(m.group(1)) if m else 0
    return n > 0, "SB relaxed outcomes (WB): %s" % (m.group(1) if m else "none")


def results_dir(path, tmp):
    """A results directory, or a tarball's top directory unpacked into tmp."""
    p = pathlib.Path(path)
    if p.is_file():
        import tarfile
        with tarfile.open(p) as t:
            t.extractall(tmp)
        p = next(c for c in pathlib.Path(tmp).iterdir() if c.is_dir())
    return p


def control(path, out):
    """The positive control of a result. -> True if it holds (or the result has no litmus runs)."""
    with tempfile.TemporaryDirectory() as tmp:
        d = results_dir(path, tmp)
        log = d / "logs" / "bm-wb.log"
        man = d / "MANIFEST.json"
        tests = [x for c in json.loads(man.read_text())["corpora"].values() for x in c["tests"]] if man.exists() else []
        litmus_logs = [x for x in ("bm-wb.log", "bm-wt.log", "bm-uc.log", "bm-wc.log") if (d / "logs" / x).exists()]
        if not tests and not litmus_logs:
            print("\n== Positive control: no litmus results (facts or device tests only); not applicable", file=out)
            return True
        ok, line = sb_control(log.read_text(errors="replace")) if log.exists() else (False, "no logs/bm-wb.log")
    print("\n== Positive control: " + line + ("" if ok else "; RUN FAILS (no evidence the harness can see "
                                                         "weak behaviour)"), file=out)
    return ok


def selftest_control():
    """sb_control on synthetic WB logs (the outcome seen passes; Never, 0 and absent fail), and
    control() on synthetic result directories: a litmus run without SB's relaxed outcome fails,
    with it passes, and a devices-only result (no litmus) is not applicable."""
    cases = [("Observation SB Sometimes 5 99995\n", True), ("Observation SB Never 0 100000\n", False),
             ("Observation SB Sometimes 0 100000\n", False), ("Observation MP Sometimes 3 7\n", False)]
    ok = all(sb_control(text)[0] == want for text, want in cases)
    sb = lambda obs: ("% Results for corpus/x86_64/SB.litmus %\nTest SB Allowed\nHistogram (1 states)\n"
                      "100   :>0:rax=1; 1:rax=1;\nOk\n\nObservation SB " + obs + "\n")
    old = ("% Results for bm/x86_64/SB+wb.litmus %\nTest SB+wb Allowed\nHistogram (1 states)\n"
           "100   :>0:rax=0; 1:rax=0;\nOk\n\nObservation SB+wb Sometimes 434 19566\n")
    dirs = [(sb("Never 0 100"), False), (sb("Sometimes 7 93"), True), (None, True), (old, False),
            ("garbage that does not parse\n", False)]
    with tempfile.TemporaryDirectory() as tmp:
        for i, (wb, want) in enumerate(dirs):
            d = pathlib.Path(tmp) / str(i) / "logs"
            d.mkdir(parents=True)
            (d / ("bm-wb.log" if wb else "bm-dev.log")).write_text(wb or "DEVSUM D2x class=information seen=0\n")
            ok = ok and control(str(d.parent), io.StringIO()) == want
    print("selftest control: SB relaxed seen passes; Never, 0 and no SB line fail; a litmus run without it fails; "
          "a devices-only result is not applicable; a log with only the old SB+wb name fails; an unparsable WB log "
          "fails (not N/A): %s" % ("PASS" if ok else "FAIL"))
    return ok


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
    return 0 if ok and selftest_control() else 1


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("results", nargs="?")
    ap.add_argument("--selftest", action="store_true")
    a = ap.parse_args()
    if a.selftest:
        return selftest(a.results) if a.results else (0 if selftest_control() else 1)
    if not a.results:
        ap.error("no results given")
    n = run([a.results], sys.stdout)
    ok = control(a.results, sys.stdout)
    return 1 if n or not ok else 0


if __name__ == "__main__":
    sys.exit(main())
