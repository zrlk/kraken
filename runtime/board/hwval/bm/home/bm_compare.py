#!/usr/bin/env python3
"""Compares a bare-metal kit result with Kraken's allowed states.

Usage: bm_compare.py RESULTS [--selftest]
       bm_compare.py --selftest          (the positive-control, stale-states and page-walk fixtures only)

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
- Page-walk test (logs/bm-awalk.log, menu key W, src/awalk.c): an AWTOTAL line with
  pf>0, bad_err>0 or wrong_token>0 is a FINDING (exit status 1): a page walk after the mark
  load missed a paging-structure store made before the mark store. Zero is
  evidence only. A run that stopped (AWHUNG, or awalk.hung: 1) fails as
  incomplete (exit status 1), not as a finding.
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
positive-control rule on synthetic WB logs (with and without the outcome), and
that stale copies of kraken_states_split.json (rule-H records from another
Kraken revision) are refused, and the page-walk rules on synthetic logs.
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


def states(extra=None):
    """Kraken's states: kraken_states.json, then the files in `extra` (default the split and
    bm files), each refused (SystemExit) if check_ruleh_provenance finds it stale (a revision
    other than the inputs', or a rule-H record without its provenance)."""
    main = LITHOME / "kraken_states.json"
    s = json.loads(main.read_text())
    bad = compare.check_ruleh_provenance(s)
    if bad:
        raise SystemExit(f"bm_compare.py: refused {main}: " + "; ".join(bad[:5]))
    for f in (extra if extra is not None else (LITHOME / "kraken_states_split.json", HERE / "kraken_states_bm.json")):
        if f.exists():
            d = json.loads(f.read_text())
            bad = compare.check_ruleh_provenance(d)
            if bad:
                raise SystemExit(f"bm_compare.py: refused {f}: " + "; ".join(bad[:5]))
            s["tests"].update(d["tests"])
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


AW_RE = re.compile(r"^AWTOTAL (\S+) (\S+) (.*)$")


def awalk(paths, out):
    """logs/bm-awalk.log (W): AWTOTAL lines. -> number of findings plus 1 if the run stopped."""
    logs = [p / "logs" / "bm-awalk.log" for p in map(pathlib.Path, paths)
            if p.is_dir() and (p / "logs" / "bm-awalk.log").exists()]
    if not logs:
        return 0
    n = 0
    print("\n== Page walks (W): a fault or a wrong token after the mark load is a FINDING", file=out)
    for log in logs:
        text = log.read_text(errors="replace")
        rows = 0
        for line in text.splitlines():
            m = AW_RE.match(line)
            if m:
                kv = dict(x.split("=", 1) for x in m.group(3).split() if "=" in x)
                bad = any(int(kv.get(k, "0")) > 0 for k in ("pf", "bad_err", "wrong_token"))
                n += bad
                rows += 1
                print(("  FINDING " if bad else "  ") + line[8:], file=out)
            elif line.startswith(("AWREC ", "AWWRONG ", "AWHUNG", "awalk.refused", "awalk.skipped", "awalk.neg",
                                  "awalk.length", "awalk.reading")):
                print("  " + line, file=out)
        hung = "AWHUNG" in text or "awalk.hung: 1" in text
        if hung:
            print("  RUN INCOMPLETE: the page-walk test stopped (not evidence)", file=out)
            n += 1
        elif not rows and "awalk.skipped" not in text and "awalk.refused" not in text:
            print("  RUN INCOMPLETE: no AWTOTAL line", file=out)
            n += 1
    return n


def selftest_awalk():
    """awalk() on synthetic logs: zero faults pass; a fault, a bad error code, a wrong token, a stop, or no
    totals fail."""
    row = "AWTOTAL V2 st iters=100 pf=%d multi=0 capskip=0 wrong_token=%d bad_err=%d\n"
    cases = [(row % (0, 0, 0) + "awalk.hung: 0\n", 0), (row % (3, 0, 0) + "awalk.hung: 0\n", 1),
             (row % (0, 1, 0) + "awalk.hung: 0\n", 1), (row % (0, 0, 2) + "awalk.hung: 0\n", 1),
             (row % (0, 0, 0) + "AWHUNG unexpected_pf\nawalk.hung: 1\n", 1),
             ("awalk.test: x\n", 1), ("awalk.skipped: not run, another key at the length prompt\n", 0)]
    ok = True
    with tempfile.TemporaryDirectory() as tmp:
        for i, (text, want) in enumerate(cases):
            d = pathlib.Path(tmp) / str(i) / "logs"
            d.mkdir(parents=True)
            (d / "bm-awalk.log").write_text(text)
            ok = ok and awalk([str(d.parent)], io.StringIO()) == want
    print("selftest awalk: 0 faults pass; a fault, a bad error code, a wrong token, a stop and a log without totals fail; "
          "a skipped test passes: %s" % ("PASS" if ok else "FAIL"))
    return ok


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
    return n + devices(paths, out) + awalk(paths, out)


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


def selftest_states():
    """states() on the shipped files loads; on stale fixtures it must refuse: copies of the split
    file with a rule-H record whose untorn states name another revision, one without
    states_input, one whose Kraken H names another revision, one whose meta.states_from is
    empty; and complete, self-consistent split and bm files at another revision than the
    inputs' (compare.at_other_rev)."""
    split = LITHOME / "kraken_states_split.json"
    try:
        good = len(states()["tests"])
    except SystemExit as e:
        print("selftest states: the shipped files are refused (%s): FAIL" % e)
        return False
    d = json.loads(split.read_text())
    rh = sorted(t for t, r in d["tests"].items() if r.get("ruleh"))
    if not rh:
        print("selftest states: no rule-H record in %s to make stale: FAIL" % split.name)
        return False
    t = rh[0]

    def rev(x):
        x["tests"][t]["states_kraken_rev"] = "0" * 40

    def noinput(x):
        del x["tests"][t]["states_input"]

    def khrev(x):
        x["tests"][t]["ruleh"]["kraken_h"] = dict(x["tests"][t]["ruleh"].get("kraken_h") or {}, kraken_rev="0" * 40)

    def nometa(x):
        x["meta"]["states_from"] = []

    ok = True
    bmf = HERE / "kraken_states_bm.json"
    with tempfile.TemporaryDirectory() as tmp:
        fixtures = []
        for name, edit in (("rev", rev), ("noinput", noinput), ("khrev", khrev), ("nometa", nometa)):
            x = json.loads(json.dumps(d))
            edit(x)
            fixtures.append((name, json.dumps(x), None))
        # complete, self-consistent files at another Kraken revision than the inputs'
        fixtures.append(("otherrev", compare.at_other_rev(split.read_text()), None))
        fixtures.append(("bm_otherrev", None, compare.at_other_rev(bmf.read_text())))
        for name, text, bmtext in fixtures:
            f = pathlib.Path(tmp) / ("stale_" + name + ".json")
            f.write_text(text if text is not None else split.read_text())
            g = pathlib.Path(tmp) / ("bm_" + name + ".json")
            g.write_text(bmtext if bmtext is not None else bmf.read_text())
            try:
                states([f, g])
                print("  stale fixture %s (%s): loaded, not refused" % (name, t))
                ok = False
            except SystemExit as e:
                if "refused" not in str(e):
                    ok = False
    print("selftest states: the shipped files load (%d tests); 6 stale fixtures are refused: 4 copies of %s "
          "(rule-H %s: other untorn revision, no states_input, other Kraken H revision, empty meta.states_from), "
          "the complete split file at %s and kraken_states_bm.json at %s: %s"
          % (good, split.name, t, compare.OTHER_REV[:8], compare.OTHER_REV[:8], "PASS" if ok else "FAIL"))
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
    return 0 if ok and selftest_control() and selftest_states() and selftest_awalk() else 1


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("results", nargs="?")
    ap.add_argument("--selftest", action="store_true")
    a = ap.parse_args()
    if a.selftest:
        return selftest(a.results) if a.results else (0 if selftest_control() and selftest_states() and selftest_awalk() else 1)
    if not a.results:
        ap.error("no results given")
    n = run([a.results], sys.stdout)
    ok = control(a.results, sys.stdout)
    return 1 if n or not ok else 0


if __name__ == "__main__":
    sys.exit(main())
