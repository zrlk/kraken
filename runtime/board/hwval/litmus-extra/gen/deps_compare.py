#!/usr/bin/env python3
"""Compares a dependency-edge kit run (arm64-deps) with Kraken, herd and the table.

Usage:
  deps_compare.py [--states FILE] RESULTS...
  deps_compare.py --selftest [--states FILE]

RESULTS: what ../arm64-deps/run_kit.sh produced (the tarball, its directory or the
litmus7 logs). FILE: ../../litmus/home/kraken_states_deps.json (deps_gen.py states).

Per test, one verdict:
  FINDING      the hardware produced a final state that Kraken forbids;
  information  every observed state is allowed by Kraken, but herd forbids one of
               them, or the test's `exists` outcome (the reordering the edge would
               forbid) was observed where Kraken allows it (no edge claimed), or the
               test did not run;
  agree        every observed state is allowed by Kraken and herd.
Then a table per edge class (tests, run, agree, FINDING, information, how many tests
Kraken / herd / the table forbid, and in how many the `exists` outcome was observed),
and the tests where Kraken, herd and the table disagree with each other. A second
Kraken binary recorded in the states ("alt") is shown per FINDING: whether it allows
the state.

Positive controls (compare.py's (5), keyed on the result's KIT file): the kit runs SB, MP, R
and 2+2W of corpus/aarch64 (src/controls_a64/); every state Kraken allows for each of them
(read from ../../litmus/home/kraken_states.json, --control-states) must have been observed, or
the run FAILS: an "agree" means nothing in a run whose threads did not overlap.

LB shape: the LB-shape tests' agreements are counted on a line of their own, never with the
MP-shape ones. On a core that never shows plain LB in the main AArch64 kit (0xd80: 0 of
111220000), an LB-shape "agree" is what the hardware gives whether or not the dependency
orders anything.

Exit status 1 if there is a FINDING or a control gap.

Both states files must be at the inputs' revision (../../litmus/inputs/SOURCE.txt): every
revision they record, as compare.py's check_ruleh_provenance checks it, and every
kraken_binary's Kraken revision. A stale file is refused (exit status 1) before anything is
compared; --selftest also checks that copies at another revision are refused.

Reading the logs, the state normalisation and the widths are compare.py's
(../../litmus/home/compare.py), so a state is the same here as there.
"""
import argparse
import collections
import importlib.util
import io
import json
import pathlib
import re
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
HOME = HERE.parent.parent / "litmus" / "home"
DEFAULT_STATES = HOME / "kraken_states_deps.json"
CONTROL_STATES = HOME / "kraken_states.json"
_spec = importlib.util.spec_from_file_location("compare", HOME / "compare.py")
C = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(C)


def exists_states(test, e):
    """-> the `exists` clause of a test as {obs: value} (a conjunction of equalities)."""
    src = next((d / test for d in C.INPUT_DIRS if (d / test).is_file()), None)
    if src is None:
        return None
    m = re.search(r"^exists\s*\((.*)\)\s*$", src.read_text(), re.M)
    if not m:
        return None
    return dict(C.norm_entry(t) for t in m.group(1).split("/\\"))


def matches(state, cond):
    d = dict(state)
    return all(d.get(k) == v for k, v in cond.items())


def classify(test, e, res):
    """-> (verdict, detail lines, exists observed or None, finding states)."""
    widths = C.obs_widths(test)
    if res is None or not res["histogram"]:
        why = "no result in the logs" if res is None else (res.get("error") or "no histogram (crashed or not built?)")
        return "information", [f"did not run: {why}"], None, {}
    observed = collections.Counter()
    for st, n in res["states"].items():
        observed[C.renorm(st, widths)] += n
    kr = {C.renorm(C.norm_state(s), widths) for s in e["states"]} if e.get("states") else None
    hd = {C.renorm(C.norm_state(s), widths) for s in e["herd"]["states"]} if e.get("herd", {}).get("states") else None
    cond = exists_states(test, e)
    ex = sum(n for st, n in observed.items() if cond and matches(st, cond)) if cond else None
    lines, bad = [], {}
    if kr is None:
        lines.append(f"no Kraken prediction ({e.get('kraken_error', 'no states')})")
    for st, n in sorted(observed.items(), key=lambda sc: C.show(sc[0])):
        if kr is not None and st not in kr:
            bad[st] = n
            alt = "; ".join(f"{lab}: {'allows' if st in {C.renorm(C.norm_state(s), widths) for s in a.get('states', [])} else 'forbids'}"
                            for lab, a in sorted(e.get("alt", {}).items()))
            lines.append(f"{C.show(st)} observed {n} times; Kraken forbids it"
                         + (f"; herd {'allows' if hd and st in hd else 'forbids' if hd else 'has no states'}")
                         + (f"; {alt}" if alt else ""))
        elif hd is not None and st not in hd:
            lines.append(f"{C.show(st)} observed {n} times; Kraken allows it, herd forbids it")
    total = sum(observed.values())
    if bad:
        return "FINDING", lines, ex, bad
    if lines:
        return "information", lines, ex, {}
    if ex and e.get("verdict") != "Never":
        return "information", [f"exists outcome observed {ex} of {total} (Kraken allows it: {e['table']} in the table)"], ex, {}
    return "agree", [], ex, {}


def compare(states, logs, expected, refused, failed, out=sys.stdout):
    p = lambda s="": print(s, file=out)
    tests = states["tests"]
    keys = sorted(k for k in tests if expected is None or k in expected or k in logs) if logs else sorted(tests)
    rows = collections.OrderedDict()
    findings, infos = [], []
    for k in sorted(tests):
        e = tests[k]
        res = logs.get(k)
        if res is None and k in refused:
            v, lines, ex, bad = "information", [f"not in the kit: refused by litmus7 ({refused[k][:80]})"], None, {}
        elif res is None and expected is not None and k not in expected and k not in logs:
            v, lines, ex, bad = "information", ["not in the kit"], None, {}
        else:
            v, lines, ex, bad = classify(k, e, res)
        r = rows.setdefault(e["class"], collections.Counter())
        r["tests"] += 1
        r["run"] += 1 if res is not None and res["histogram"] else 0
        r[v] += 1
        r["Kraken forbids"] += e.get("verdict") == "Never"
        r["herd forbids"] += (e.get("herd") or {}).get("verdict") == "Never"
        r["table forbids"] += e.get("table") == "forbid"
        r["exists seen"] += 1 if ex else 0
        if v == "FINDING":
            findings.append((k, e, lines))
        elif v == "information":
            infos.append((k, e, lines))
    run = sum(r["run"] for r in rows.values())
    p(f"dependency-edge tests: {len(tests)}, run {run}")
    p()
    p(f"FINDINGS (hardware state Kraken forbids): {len(findings)}")
    for k, e, lines in findings:
        for l in lines:
            p(f"  FINDING {k} [{e['class']}: {e['form']}]: {l}")
    p()
    p(f"information: {len(infos)}")
    for k, e, lines in infos:
        for l in lines:
            p(f"  info {k} [{e['class']}]: {l}")
    p()
    cols = ["tests", "run", "agree", "FINDING", "information", "Kraken forbids", "herd forbids", "table forbids", "exists seen"]
    p("per edge class:")
    p("  " + f"{'class':10}" + "".join(f"{c:>15}" for c in cols))
    for cls, r in rows.items():
        p("  " + f"{cls:10}" + "".join(f"{r[c]:>15}" for c in cols))
    p()
    dis = []
    for k, e in sorted(tests.items()):
        kv, hv = e.get("verdict"), (e.get("herd") or {}).get("verdict")
        tv = "Never" if e.get("table") == "forbid" else "Sometimes"
        if kv != tv or (hv and hv != kv) or (hv and kv and e.get("states") != e["herd"].get("states")):
            dis.append(f"  {k}: Kraken {kv}, herd {hv or 'no result'}, table {e.get('table')}"
                       + ("" if not hv or kv != hv or e.get("states") == e["herd"].get("states") else " (same verdict, different states)"))
    p(f"Kraken / herd / table disagreements (independent of the hardware): {len(dis)}")
    for d in dis:
        p(d)
    p()
    shape = lambda k: pathlib.Path(k).stem.split("+")[0]
    for sh, why in (("MP", "evidence once the controls pass"),
                    ("LB", "NOT agreement on a core that never shows plain LB in the main AArch64 kit "
                           "(0xd80: LB 0 of 111220000); no power on this core")):
        ks = [k for k in tests if shape(k) == sh]
        ran = [k for k in ks if logs.get(k) is not None and logs[k]["histogram"]]
        agree = sum(1 for k in ran if k not in {f for f, _, _ in findings} and k not in {i for i, _, _ in infos})
        forbid = sum(1 for k in ran if tests[k].get("verdict") == "Never")
        p(f"{sh}-shape tests: {len(ks)}, run {len(ran)}, Kraken forbids {forbid}, agree {agree}: {why}")
    return len(findings)


def selftest(states):
    """A synthetic run: every test shows Kraken's states, except one test where a state
    Kraken forbids is injected (must be a FINDING), one where a state Kraken allows and
    herd forbids is injected (must be information), and one left out (did not run)."""
    tests = states["tests"]
    keys = sorted(tests)
    victim = next(k for k in keys if tests[k]["verdict"] == "Never" and tests[k]["herd"].get("states"))
    herd_only = next((k for k in keys if tests[k]["verdict"] == "Sometimes" and tests[k]["herd"].get("verdict") == "Never"), None)
    dropped = next(k for k in keys if k not in (victim, herd_only))
    lines = []
    for k in keys:
        if k == dropped:
            continue
        e = tests[k]
        sts = list(e["states"])
        name = e["name"]
        lines += [f"% Results for {k} %", f"Test {name} Allowed", f"Histogram ({len(sts)} states)"]
        for i, s in enumerate(sts):
            lines.append(f"{1000 + i:<6}:>" + "; ".join(s) + ";")
        cond = exists_states(k, e)
        if k == victim:
            lines.append("7     *>" + "; ".join(f"{a}={v}" for a, v in sorted(cond.items())) + ";")
        lines += ["Ok", "", f"Observation {name} Sometimes 1 1", ""]
    with tempfile.TemporaryDirectory() as tmp:
        d = pathlib.Path(tmp)
        (d / "logs").mkdir()
        (d / "logs" / "deps-a64.log").write_text("\n".join(lines) + "\n")
        (d / "MANIFEST.json").write_text(json.dumps({"corpora": {"deps-a64": {"tests": keys, "refused": {}}}}))
        logs, expected, refused, failed = C.load_results([str(d)], tmp)
        buf = io.StringIO()
        n = compare(states, logs, expected, refused, failed, out=buf)
    text = buf.getvalue()
    print(text)
    ok = (n == 1 and f"FINDING {victim}" in text and f"info {dropped}" in text and "did not run" in text
          and (herd_only is None or f"info {herd_only}" in text and "Kraken allows it, herd forbids it" in text))
    print(f"SELFTEST {'PASS' if ok else 'FAIL'}: {len(keys)} tests, 1 injected forbidden state ({victim}), "
          f"herd-only state {'in ' + herd_only if herd_only else 'none available'}, 1 test left out ({dropped})")
    return 0 if ok else 1


def check_states_rev(d):
    """-> the reasons a states file may not be used: compare.py's check_ruleh_provenance (every
    revision it records must be the inputs' revision, ../../litmus/inputs/SOURCE.txt), and each
    "kraken_binary" naming its Kraken revision must name that one too."""
    bad = C.check_ruleh_provenance(d)
    want = C.inputs_rev()
    named = [("meta", d.get("meta", {}).get("kraken_binary"))]
    named += [(t, r.get("kraken_binary")) for t, r in sorted(d.get("tests", {}).items())]
    for where, b in named:
        for rev in re.findall(r"Kraken ([0-9a-f]{40})", b or ""):
            if rev != want:
                bad.append(f"{where}: kraken_binary from {rev[:8]}, not the inputs' revision {want[:8]}")
    return bad


def load_states(path):
    """A states file, refused (SystemExit) if check_states_rev finds it stale."""
    d = json.loads(pathlib.Path(path).read_text())
    bad = check_states_rev(d)
    if bad:
        raise SystemExit(f"deps_compare.py: refused {path}: " + "; ".join(bad[:5]) + (f" (+{len(bad) - 5})" if len(bad) > 5 else ""))
    return d


def selftest_states_rev(states):
    """The states file is usable; complete, self-consistent copies at another revision (the
    file, and one test's kraken_binary alone), and a meta naming no revision, are refused."""
    text = json.dumps(states)
    t0 = sorted(states["tests"])[0]
    one = json.loads(text)
    one["tests"][t0]["kraken_binary"] = f"krakenlitmus_aarch64 (Kraken {C.OTHER_REV})"
    nometa = json.loads(text)
    for k in ("kraken_rev", "inputs_rev", "states_from"):
        nometa["meta"].pop(k, None)
    cases = [("the file at another revision", json.loads(C.at_other_rev(text))),
             ("one test's kraken_binary from another revision", one), ("a meta naming no revision", nometa)]
    refused = [(why, bool(check_states_rev(c))) for why, c in cases]
    ok = not check_states_rev(states) and all(r for _, r in refused)
    print(f"SELFTEST states revision {'PASS' if ok else 'FAIL'}: the states file usable; refused: "
          + ", ".join(f"{why} ({'refused' if r else 'ACCEPTED'})" for why, r in refused))
    return ok


def controls(control_states, logs, kits, out=sys.stdout):
    """compare.py's (5) for this kit: -> the gaps (printed)."""
    ctl, gaps, na = C.kit_controls(kits)
    gaps += C.control_gaps(control_states, logs, ctl)
    if ctl or gaps:
        C.print_controls(ctl, gaps, out=out)
    for k in na:
        print(f"\n(5) POSITIVE CONTROLS: not applicable to kit {k} (no control in that kit yet)", file=out)
    return gaps


def selftest_controls(control_states):
    """A synthetic arm64-deps result with the four controls (every Kraken state): no gap; the
    same without SB's weak state: a gap on SB alone; without the controls: a gap on all four;
    without a KIT file: a KIT gap."""
    kraken = control_states["tests"]
    a64 = C.CONTROLS["arm64-deps"]
    sb = "corpus/aarch64/SB.litmus"
    weak = next(tuple(st) for st in kraken[sb]["states"] if all(e.endswith("=0") for e in st))

    def run(kit, drop_state=None, none=False):
        lines = []
        for t in ([] if none else a64):
            sts = [st for st in kraken[t]["states"] if (t, tuple(st)) != drop_state]
            lines += [f"% Results for {t} %", f"Test {pathlib.Path(t).stem} Allowed", f"Histogram ({len(sts)} states)"]
            for i, st in enumerate(sts):
                ents = [("[" + e.split("=")[0] + "]=" + e.split("=")[1]) if ":" not in e.split("=")[0]
                        and not e.startswith("[") else e for e in st]
                lines.append(f"{1000 + i:<6}:>" + "; ".join(ents) + ";")
            lines += ["Ok", ""]
        with tempfile.TemporaryDirectory() as tmp:
            d = pathlib.Path(tmp) / "r"
            (d / "logs").mkdir(parents=True)
            (d / "logs/controls_a64.log").write_text("\n".join(lines) + "\n")
            (d / "MANIFEST.json").write_text(json.dumps({"corpora": {"controls_a64": {"tests": a64, "refused": {}}}}))
            if kit:
                (d / "KIT").write_text(kit + "\n")
            info = {}
            logs, _, _, _ = C.load_results([str(d)], tmp, info)
        return [t for t, _ in controls(control_states, logs, info.get("kits", []), out=io.StringIO())]
    g = {"full": run("arm64-deps"), "SB no weak": run("arm64-deps", drop_state=(sb, weak)),
         "none": run("arm64-deps", none=True), "no KIT": run(None)}
    ok = g["full"] == [] and g["SB no weak"] == [sb] and g["none"] == a64 and g["no KIT"][:1] == ["KIT"]
    print(f"SELFTEST CONTROLS {'PASS' if ok else 'FAIL'}: " + "; ".join(f"{k} -> {v}" for k, v in g.items()))
    return ok


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("results", nargs="*")
    ap.add_argument("--states", default=str(DEFAULT_STATES))
    ap.add_argument("--control-states", default=str(CONTROL_STATES))
    ap.add_argument("--selftest", action="store_true")
    args = ap.parse_args()
    states = load_states(args.states)
    control_states = load_states(args.control_states)
    if args.selftest:
        r = selftest(states)
        return 0 if selftest_controls(control_states) and selftest_states_rev(states) and r == 0 else 1
    if not args.results:
        ap.error("no results given")
    with tempfile.TemporaryDirectory() as tmp:
        info = {}
        logs, expected, refused, failed = C.load_results(args.results, tmp, info)
        n = compare(states, logs, expected, refused, failed)
        gaps = controls(control_states, logs, info.get("kits", []))
    return 1 if n or gaps else 0


if __name__ == "__main__":
    sys.exit(main())
