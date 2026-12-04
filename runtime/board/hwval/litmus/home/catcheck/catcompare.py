#!/usr/bin/env python3
"""Compares litmus kit results with the final states our .cat models allow
(cat_states.json, from herd_states.py), next to compare.py's comparison with Kraken.

Usage:
  catcompare.py [--cat-states FILE] RESULTS...     results tarballs, directories or logs
  catcompare.py --static                           (b) and (c) only, no results needed
  catcompare.py --selftest                         synthetic log, two injected forbidden states

Prints
 (a) OBSERVED BUT MODEL FORBIDS: test, state, count, model. Findings against the .cat
     model (the hardware did what the model says it cannot). For the misaligned-access
     tests (split/, misalign-a64/) herd sees an aligned access: they are marked so.
 (b) per test, Kraken's allowed states (../kraken_states*.json) against each model's:
     same, Kraken stricter (Kraken's set is a proper subset), model stricter, or
     incomparable; counts per model, then every test that is not "same".
 (c) tests a model could not run (herd refused the test, or timed out), with the reason.
Exit status: 1 if (a) has a finding, else 0.
"""
import argparse
import collections
import json
import pathlib
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parent))
import compare  # noqa: E402  (the kits' comparison with Kraken: log parsing, state syntax)

ALIGNED_ONLY = ("split/", "misalign-a64/")


def known_note(test):
    """A note for a finding whose cause is known and documented."""
    if test.startswith(ALIGNED_ONLY):
        return " [misaligned access; herd sees an aligned one]"
    src = next((d / test for d in compare.INPUT_DIRS if (d / test).is_file()), None)
    if src is not None and "movnti" in src.read_text():
        return (" [movnti: herd's x86 models treat it as an ordinary TSO store; Kraken follows the SDM's"
                " weaker ordering (corpus/x86_64-nt, .litmus.sdm oracles)]")
    return ""


def load_kraken():
    tests = {}
    for name in ("kraken_states.json", "kraken_states_split.json"):
        p = HERE.parent / name
        if p.exists():
            tests.update(json.loads(p.read_text())["tests"])
    return tests


def norm_set(states, test):
    """Normalized states, values taken modulo each observable's width (compare.py's rule)."""
    w = compare.obs_widths(test)
    return {compare.renorm(compare.norm_state(s), w) for s in states}


def relation(k, m):
    if k == m:
        return "same"
    if k < m:
        return "Kraken stricter"
    if m < k:
        return "model stricter"
    return "incomparable"


def static_report(cat, kraken, out):
    """(b) and (c)."""
    p = lambda s="": print(s, file=out)
    rel = collections.defaultdict(collections.Counter)
    diffs = []
    refused = []
    for t, models in sorted(cat.items()):
        k = kraken.get(t)
        for m, r in sorted(models.items()):
            if "error" in r:
                refused.append((t, m, r["error"]))
                continue
            if not k or not k.get("states"):
                rel[m]["no Kraken states"] += 1
                continue
            ks, ms = norm_set(k["states"], t), norm_set(r["states"], t)
            x = relation(ks, ms)
            rel[m][x] += 1
            if x != "same":
                diffs.append((t, m, x, ks - ms, ms - ks, k.get("options", [])))
    p("(b) Kraken's allowed states against each model's:")
    for m in sorted(rel):
        p(f"  {m}: " + ", ".join(f"{n} {w}" for w, n in sorted(rel[m].items())))
    for t, m, x, konly, monly, opts in diffs:
        note = " [herd sees an aligned access]" if t.startswith(ALIGNED_ONLY) else ""
        p(f"  {t} [{m}; Kraken {' '.join(opts) or 'default'}]: {x}{note}")
        if konly:
            p("      Kraken only: " + " | ".join(compare.show(s) for s in sorted(konly, key=compare.show)))
        if monly:
            p("      model only:  " + " | ".join(compare.show(s) for s in sorted(monly, key=compare.show)))
    p()
    p(f"(c) tests a model could not run: {len(refused)}")
    for t, m, e in refused:
        p(f"  {t} [{m}]: {e}")


def observed_report(cat, logs, out):
    """(a); -> number of findings."""
    p = lambda s="": print(s, file=out)
    findings = []
    extra = {"unmapped": [], "low64": []}
    checked = collections.Counter()
    for t, res in sorted(logs.items()):
        if not res["histogram"] or t not in cat:
            continue
        for m, r in sorted(cat[t].items()):
            if "states" not in r:
                continue
            checked[m] += 1
            w, observed = compare.observed_for(t, res, [r["states"]], extra)
            allowed = {compare.renorm(compare.norm_state(s), w) for s in r["states"]}
            for st, n in sorted(observed.items(), key=lambda sc: compare.show(sc[0])):
                if st not in allowed:
                    findings.append((t, st, n, m))
    p("(a) OBSERVED BUT MODEL FORBIDS: " + str(len(findings)) + "   (tests checked per model: "
      + ", ".join(f"{m} {n}" for m, n in sorted(checked.items())) + ")")
    unexplained = sum(1 for t, _, _, _ in findings if not known_note(t))
    p(f"  of which with no known cause: {unexplained}")
    for t, st, n, m in findings:
        p(f"  FINDING {t}: {compare.show(st)} observed {n} times; forbidden by {m}{known_note(t)}")
    compare.print_extra(extra, p)
    not_in_cat = sorted(t for t, r in logs.items() if r["histogram"] and t not in cat)
    if not_in_cat:
        p(f"  observed tests with no model states: {len(not_in_cat)}: " + ", ".join(not_in_cat[:10])
          + (" ..." if len(not_in_cat) > 10 else ""))
    p()
    return len(findings)


def selftest(cat, kraken):
    """A synthetic log made of the states every model of a test allows, with one state
    that the models forbid injected per ISA: (a) must report exactly those two."""
    lines = []
    picks = {}
    for t, models in sorted(cat.items()):
        runs = [r for r in models.values() if "states" in r]
        if not runs:
            continue
        common = [st for st in runs[0]["states"] if all(compare.norm_state(st) in
                  {compare.norm_state(x) for x in r["states"]} for r in runs[1:])]
        if not common:
            continue
        lines += [f"% Results for {t} %", f"Test {pathlib.Path(t).stem} Allowed", f"Histogram ({len(common)} states)"]
        lines += [f"{100 + i:<6}:>" + "; ".join(st) + ";" for i, st in enumerate(common)]
        isa = "a64" if "x86tso-mixed-rmw" not in models else "x86"
        if isa not in picks:
            # a state no model allows: the first common state with one value changed to 99
            st = list(common[0])
            st[0] = st[0].split("=", 1)[0] + "=99"
            if all(compare.norm_state(st) not in {compare.norm_state(x) for x in r["states"]} for r in runs):
                picks[isa] = (t, st, len(runs))
                lines.append(f"{7:<6}*>" + "; ".join(st) + ";")
        lines += ["Ok", "", f"Observation {pathlib.Path(t).stem} Sometimes 1 1", ""]
    with tempfile.TemporaryDirectory() as d:
        (pathlib.Path(d) / "synthetic.log").write_text("\n".join(lines) + "\n")
        logs, _, _, _ = compare.load_results([str(pathlib.Path(d) / "synthetic.log")], d)
    import io
    buf = io.StringIO()
    n = observed_report(cat, logs, buf)
    text = buf.getvalue()
    print(text)
    want = sum(k for _, _, k in picks.values())   # one finding per model of each injected test
    ok = len(picks) == 2 and n == want and all(f"FINDING {t}: " in text for t, _, _ in picks.values())
    print(f"SELFTEST {'PASS' if ok else 'FAIL'}: {len(logs)} synthetic tests from the states all their models allow, "
          f"{len(picks)} injected forbidden states ({', '.join(t for t, _, _ in picks.values())}), {n} findings")
    return 0 if ok else 1


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("results", nargs="*")
    ap.add_argument("--cat-states", default=str(HERE / "cat_states.json"))
    ap.add_argument("--static", action="store_true")
    ap.add_argument("--selftest", action="store_true")
    args = ap.parse_args()
    cat = json.loads(pathlib.Path(args.cat_states).read_text())["tests"]
    kraken = load_kraken()
    if args.selftest:
        return selftest(cat, kraken)
    n = 0
    if not args.static:
        if not args.results:
            ap.error("no results given (or --static)")
        with tempfile.TemporaryDirectory() as tmp:
            logs, _, _, _ = compare.load_results(args.results, tmp)
        n = observed_report(cat, logs, sys.stdout)
    static_report(cat, kraken, sys.stdout)
    return 1 if n else 0


if __name__ == "__main__":
    sys.exit(main())
