#!/usr/bin/env python3
"""Compares the stress kits' results with Kraken's states.

Usage:
  stress_compare.py RESULTS... [--first FIRST_RESULTS...]
  stress_compare.py --selftest

RESULTS are results tarballs (or their directories) of the kits here:

* a per-pair run (run_pairs.sh of arm64-pairs, x86_64-linux-pairs, or of the extra kits
  ../../../litmus-extra/*; logs/pair-I-J.log): every observed state of every test on every
  ordered CPU pair is checked against Kraken's states (kraken_states_stress.json, next to
  this script, and ../../home/kraken_states.json and kraken_states_split.json for the
  probes and the extra kits' tests) and our .cat model's (the same files' "cat" record).
  A rule-H separating test (a "ruleh" record) is judged per pair as ../../home/compare.py
  judges it (torn, SIGBUS or completed; finding or information by its row). Prints:
  (1) FINDING: a state Kraken forbids, with the pairs (CPU numbers and parts) and counts;
  (2) CAT-FINDING: a state Kraken allows and our .cat model forbids (a finding against the
      model, not against Kraken);
  (3) per test: agree / FINDING / CAT-FINDING, then information: the share of
      Kraken-allowed states observed (over all pairs), and the count of the test's
      `exists` state (litmus7's positive count) per pair of CPU parts, e.g. 0xd81>0xd81;
  (4) pairs or tests that did not run;
  (4b) RULE-H PER PAIR: per rule-H test, the pairs where it tore, raised SIGBUS or
      completed untorn, the iterations, and whether it tore on no pair (the condition
      for loosening a strict-until-tested row);
  (5) the CAS-counter stress (logs/cas.log): FINDING for every run whose counter is short
      of its successful CASes (a successful CAS that did not write; Kraken forbids it),
      then runs and successful CASes per mode, variant and pair of CPU parts.
* a second-pass kit (arm64-second, x86_64-linux-second; logs/<corpus>.log): the findings
  exactly as ../../home/compare.py reports them for the first pass (the same states
  files), then (5) STRESS QUALITY: per test, the share of Kraken-allowed states observed;
  with --first (the first-pass tarball of the same machine), the share in both passes and
  which pass saw more, per corpus and in total.

Exit status: 1 if there is a FINDING (Kraken forbids), else 0.
"""
import argparse
import collections
import io
import json
import os
import pathlib
import re
import sys
import tarfile
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent.parent / "home"))
import compare  # noqa: E402  (../../home/compare.py: log parsing, state normalisation, first-pass compare)

STATES = HERE / "kraken_states_stress.json"
OBS_RE = re.compile(r"^Observation (\S+) (\S+) (\d+) (\d+)")
PAIR_RE = re.compile(r"^pair-(\d+)-(\d+)\.log$")
CPU_RE = re.compile(r"^KIT-CPU (P[01]) cpu (\d+) (.*)$")
CAS_RE = re.compile(r"^KIT-CAS mode=(\S+) variant=(\S+) cpus=(\S+) seconds=\S+ successes=(\d+) counter=(\S+) "
                    r"failures=(\d+) fills=\d+ flush=(\S+) result=(\S+)(?: parts=(\S+))?")


def unpack(p, tmp):
    p = pathlib.Path(p)
    if p.is_file() and p.name.endswith((".tar.gz", ".tgz")):
        d = pathlib.Path(tempfile.mkdtemp(dir=tmp))
        with tarfile.open(p) as t:
            t.extractall(d, filter="data") if hasattr(tarfile, "data_filter") else t.extractall(d)
        p = next((c for c in d.iterdir() if c.is_dir()), d)
    return p


def kit_of(d):
    f = d / "KIT"
    return f.read_text().strip() if f.is_file() else ""


def part_of(ident):
    """`midr 0x... part 0xd81` -> 0xd81; `type atom` -> atom."""
    m = re.search(r"part (\S+)", ident) or re.search(r"type (\S+)", ident)
    return m.group(1) if m else "?"


def positives(text):
    """-> {test name: (positive, negative)} from litmus7's Observation lines."""
    return {m.group(1): (int(m.group(3)), int(m.group(4))) for m in map(OBS_RE.match, text.splitlines()) if m}


def allowed_sets(rec, test):
    w = compare.obs_widths(test)
    kr = {compare.renorm(compare.norm_state(s), w) for s in rec["states"]} if rec.get("states") else None
    cat = rec.get("cat") or {}
    ca = {compare.renorm(compare.norm_state(s), w) for s in cat["states"]} if cat.get("states") else None
    return kr, ca, w


# ---- per-pair kits --------------------------------------------------------------------

def compare_pairs(dirs, states, out):
    p = lambda *a: print(*a, file=out)  # noqa: E731
    tests = states["tests"]
    findings = collections.defaultdict(list)      # (test, state) -> [(pair, parts, count)]
    catf = collections.defaultdict(list)
    seen = collections.defaultdict(collections.Counter)  # test -> state -> count
    pos = collections.defaultdict(collections.Counter)   # test -> part pair -> positives
    tot = collections.defaultdict(collections.Counter)   # test -> part pair -> iterations
    ran = collections.defaultdict(set)                   # test -> pairs
    expected = set()
    failed = set()
    pairs = set()
    problems = []
    ruleh = collections.defaultdict(list)                # test -> [(pair, parts, kind, outcome, iterations)]
    for d in dirs:
        feats = compare.machine_features(d)
        man = d / "MANIFEST.json"
        run = d / "corpora_run.txt"   # the corpora run_pairs.sh ran (pairs_corpora.txt, KIT_CORPORA)
        only = set(run.read_text().split()) if run.is_file() else None
        if man.is_file():
            for cid, c in json.loads(man.read_text())["corpora"].items():
                if only is None or cid in only:
                    expected |= set(c["tests"])
        for f in ("build_FAILED.txt",):
            if (d / f).is_file():
                failed |= {l.strip() for l in (d / f).read_text().splitlines() if l.strip()}
        for f in sorted((d / "logs").glob("pair-*.log")):
            m = PAIR_RE.match(f.name)
            if not m:
                continue
            pair = (int(m.group(1)), int(m.group(2)))
            pairs.add(pair)
            text = f.read_text(errors="replace")
            ids = {cm.group(1): cm.group(3) for cm in map(CPU_RE.match, text.splitlines()) if cm}
            parts = f"{part_of(ids.get('P0', ''))}>{part_of(ids.get('P1', ''))}"
            obs = positives(text)
            for test, res in compare.parse_log(text, f.name).items():
                rec = tests.get(test)
                if rec and rec.get("ruleh") and rec.get("states") and (
                        res["histogram"] or (res.get("error") or "").startswith("exit status 77")):
                    res["features"] = feats
                    w = compare.obs_widths(test)
                    kind, verdict, line, bad = compare.ruleh_outcome(test, rec, res, w)
                    ran[test].add(pair)
                    for st, n in (bad.items() if kind == "finding" else ()):
                        findings[(test, st)].append((pair, parts, n))
                    for st, n in res["states"].items():
                        seen[test][compare.renorm(st, w)] += n
                    outcome = line.split(": ", 1)[1].split("; row ")[0]
                    ruleh[test].append((pair, parts, kind, outcome, sum(res["states"].values()), verdict))
                    continue
                if not res["histogram"]:
                    problems.append(f"{test} on pair {pair[0]},{pair[1]}: {res.get('error') or 'no histogram'}")
                    continue
                ran[test].add(pair)
                if rec is None:
                    problems.append(f"{test}: no Kraken states")
                    continue
                kr, ca, w = allowed_sets(rec, test)
                for st, n in res["states"].items():
                    st = compare.renorm(st, w)
                    seen[test][st] += n
                    if kr is not None and st not in kr:
                        findings[(test, st)].append((pair, parts, n))
                    elif ca is not None and st not in ca:
                        catf[(test, st)].append((pair, parts, n))
                name = res["name"] or pathlib.Path(test).stem
                if name in obs:
                    pos[test][parts] += obs[name][0]
                    tot[test][parts] += sum(obs[name])
                if kr is None:
                    problems.append(f"{test}: Kraken has no prediction ({rec.get('kraken_error', '')[:60]})")

    def where(lst):
        lst = sorted(lst)
        s = ", ".join(f"{a},{b} ({parts}) x{n}" for (a, b), parts, n in lst[:12])
        return s + (f", ... ({len(lst)} pairs)" if len(lst) > 12 else "")

    p(f"pairs: {len(pairs)}; tests: {len(expected) or len(ran)}")
    p(f"(1) OBSERVED BUT KRAKEN FORBIDS: {len(findings)}")
    for (test, st), lst in sorted(findings.items(), key=lambda x: (x[0][0], compare.show(x[0][1]))):
        rec = tests[test]
        ca = allowed_sets(rec, test)[1]
        cv = "no cat states" if ca is None else ("cat forbids too" if st not in ca else "cat allows")
        p(f"  FINDING {test}: {compare.show(st)} observed {sum(n for _, _, n in lst)} times on {len(lst)} pairs; "
          f"{cv}; pairs: {where(lst)}")
    p(f"(2) OBSERVED, KRAKEN ALLOWS, OUR .CAT MODEL FORBIDS: {len(catf)}")
    for (test, st), lst in sorted(catf.items(), key=lambda x: (x[0][0], compare.show(x[0][1]))):
        model = tests[test].get("cat", {}).get("model", "cat")
        p(f"  CAT-FINDING {test}: {compare.show(st)} observed {sum(n for _, _, n in lst)} times on {len(lst)} pairs; "
          f"{model} forbids; pairs: {where(lst)}")
    p("(3) PER TEST: verdict; Kraken-allowed states observed; exists-state count per pair of CPU parts (P0>P1)")
    ftests = {t for t, _ in findings}
    ctests = {t for t, _ in catf}
    for test in sorted(set(ran) | expected):
        rec = tests.get(test, {})
        kr = allowed_sets(rec, test)[0] if rec else None
        v = "FINDING" if test in ftests else ("CAT-FINDING" if test in ctests else ("agree" if test in ran else "not run"))
        share = f"{len(set(seen[test]) & kr)}/{len(kr)}" if kr else "-"
        per = " ".join(f"{k}:{pos[test][k]}/{tot[test][k]}" for k in sorted(tot[test]))
        p(f"  {v:11s} {test}: Kraken {rec.get('verdict')}, cat {rec.get('cat', {}).get('verdict')}; "
          f"allowed states seen {share}; exists {per}")
    nr = sorted(t for t in expected if t not in ran)
    if pairs:
        part = sorted(t for t in ran if t in expected and len(ran[t]) < len(pairs))
    else:
        part = []
    p(f"(4) NOT RUN: {len(nr)} tests on no pair, {len(part)} tests on some pairs only, {len(problems)} problems")
    for t in nr:
        p(f"  {t}: " + ("failed to build" if t.split('/')[-1].replace('.litmus', '') in str(failed) else "no result"))
    for t in part:
        p(f"  {t}: {len(ran[t])} of {len(pairs)} pairs")
    for x in sorted(set(problems))[:50]:
        p(f"  {x}")
    if ruleh:
        p(f"(4b) RULE-H PER PAIR: {len(ruleh)} tests (a tear is a finding on a one-event or strict-until-tested "
          "row, and on every row while Kraken H is pending; see ../../home/compare.py)")
        for test in sorted(ruleh):
            lst = ruleh[test]
            torn = [x for x in lst if x[3].startswith("torn")]
            sig = [x for x in lst if x[3].startswith("SIGBUS")]
            ok = [x for x in lst if x[3].startswith("completed")]
            its = sum(x[4] for x in lst)
            verdict = lst[0][5]
            tag = "FINDING " if any(x[2] == "finding" for x in lst) else ""
            p(f"  {tag}{test}: {verdict} under H; {len(lst)} pairs, {its} iterations: torn on {len(torn)}, SIGBUS on "
              f"{len(sig)}, completed untorn on {len(ok)}"
              + ("; no tear on any pair" if not torn else "; torn on " + where([(a, b, 1) for a, b, *_ in torn]))
              + ("; Kraken stricter, evidence for loosening" if not torn and not sig and ok
                 and "strict until tested" in verdict else ""))
    return len(findings) + compare_cas(dirs, out)


def compare_cas(dirs, out):
    p = lambda *a: print(*a, file=out)  # noqa: E731
    lost, other = [], []
    summ = collections.defaultdict(lambda: [0, 0, 0, set()])  # runs, successes, lost runs, flush values
    for d in dirs:
        f = d / "logs" / "cas.log"
        if not f.is_file():
            continue
        for line in f.read_text(errors="replace").splitlines():
            m = CAS_RE.match(line)
            if not m:
                if line.strip():
                    other.append(line.strip()[:200])
                continue
            mode, var, cpus, succ, cnt, fail, flush, res, parts = m.groups()
            c = summ[(mode, var, parts or "?")]
            c[0] += 1
            c[1] += int(succ)
            c[3].add(flush)
            counts = [int(x) for x in cnt.split("/")]
            short = any(x != int(succ) for x in counts)
            if res != "OK" or short:
                c[2] += 1
                lost.append(f"  FINDING CAS {mode} {var} cpus {cpus} ({parts}): {succ} successful CASes, counter {cnt}")
    p(f"(5) CAS-COUNTER STRESS: {sum(c[0] for c in summ.values())} runs, {len(lost)} with a lost write")
    for x in lost:
        p(x)
    for (mode, var, parts), c in sorted(summ.items()):
        p(f"  {mode:8s} {var:10s} {parts}: {c[0]} runs, {c[1]} successful CASes, {c[2]} short; "
          f"cache maintenance at EL0: {'/'.join(sorted(c[3]))}")
    for x in other[:20]:
        p(f"  not a KIT-CAS line: {x}")
    return len(lost)


# ---- second pass -----------------------------------------------------------------------

def coverage(logs, states):
    """-> {test: (allowed seen, allowed total)} over the tests with Kraken states and a histogram."""
    out = {}
    for test, res in logs.items():
        rec = states["tests"].get(test)
        if not rec or not res["histogram"] or not rec.get("states"):
            continue
        kr, _, w = allowed_sets(rec, test)
        seen = {compare.renorm(s, w) for s in res["states"]}
        out[test] = (len(seen & kr), len(kr))
    return out


def compare_second(paths, first, states, out, tmp):
    p = lambda *a: print(*a, file=out)  # noqa: E731
    logs, expected, refused, failed = compare.load_results(paths, tmp)
    n = compare.compare(states, logs, expected, refused, failed, out=out)
    cov2 = coverage(logs, states)
    cov1 = coverage(compare.load_results(first, tmp)[0], states) if first else {}
    p()
    p("(5) STRESS QUALITY: share of Kraken-allowed states observed per test" + (" (second pass vs first)" if first else ""))
    by = collections.defaultdict(lambda: [0, 0, 0, 0, 0, 0, 0])  # seen2, total, seen1, more, fewer, same, tests
    for test in sorted(cov2):
        s2, t = cov2[test]
        c = by[os.path.dirname(test)]
        c[0] += s2; c[1] += t; c[6] += 1
        line = f"  {test}: {s2}/{t}"
        if test in cov1:
            s1 = cov1[test][0]
            c[2] += s1
            c[3 if s2 > s1 else 4 if s2 < s1 else 5] += 1
            line += f" (first pass {s1}/{t}{', more' if s2 > s1 else ', fewer' if s2 < s1 else ''})"
        p(line)
    p("  per corpus: states seen / Kraken-allowed" + (" (first pass; tests where the second pass saw more / fewer / the same)" if first else ""))
    T = [0] * 7
    for corpus, c in sorted(by.items()):
        T = [a + b for a, b in zip(T, c)]
        p(f"  {corpus}: {c[0]}/{c[1]} = {100 * c[0] / max(c[1], 1):.1f}% over {c[6]} tests"
          + (f" (first {c[2]}/{c[1]} = {100 * c[2] / max(c[1], 1):.1f}%; {c[3]} / {c[4]} / {c[5]})" if first else ""))
    p(f"  TOTAL: {T[0]}/{T[1]} = {100 * T[0] / max(T[1], 1):.1f}% over {T[6]} tests"
      + (f" (first {T[2]}/{T[1]} = {100 * T[2] / max(T[1], 1):.1f}%; more {T[3]}, fewer {T[4]}, same {T[5]})" if first else ""))
    return n


def load_states(paths):
    """The states files merged; rule-H records checked as ../../home/compare.py checks them."""
    return compare.load_states_files(paths)


def main_states():
    d = compare.DEFAULT_STATES
    return [str(d)] + [str(q) for q in [d.with_name("kraken_states_split.json")] if q.exists()]


# ---- selftest --------------------------------------------------------------------------

def synth_log(tests, states, inject, name_prefix=""):
    """litmus7-style log with every Kraken (and cat) allowed state of each test seen once,
    plus the injected {test: state text}."""
    lines = []
    for t in tests:
        r = states["tests"][t]
        sts = r["states"]
        if r.get("cat", {}).get("states"):
            cs = {compare.norm_state(x) for x in r["cat"]["states"]}
            sts = [x for x in sts if compare.norm_state(x) in cs] or sts[:1]
        name = r.get("name") or pathlib.Path(t).stem
        lines += [f"% Results for {t} %", f"Test {name} Allowed", f"Histogram ({len(sts)} states)"]
        for i, s in enumerate(sts):
            ents = [("[" + e.split("=")[0] + "]=" + e.split("=")[1]) if ":" not in e.split("=")[0]
                    and not e.startswith("[") else e for e in s]
            lines.append(f"{100 + i:<6}:>" + "; ".join(ents) + ";")
        if t in inject:
            lines.append(f"9     *>{inject[t]}")
        lines += ["Ok", "", f"Observation {name} Sometimes 1 {100 * len(sts)}", ""]
    return "\n".join(lines) + "\n"


def selftest():
    ok = True
    states = load_states([STATES])
    a64 = sorted(t for t in states["tests"] if t.startswith("barrier-a64/"))
    x86 = sorted(t for t in states["tests"] if t.startswith("barrier-x86/"))
    with tempfile.TemporaryDirectory() as tmp:
        # per-pair: an AArch64 kit on 3 CPUs (two parts), one forbidden state injected on one
        # pair (SB+dmb.sys: both loads 0), and an x86 kit with one cat-only state
        # (SB+lfences, Kraken allows, x86tso-mixed-rmw forbids) and one Kraken-forbidden state
        # (SB+mfences), one test missing on one pair
        d = pathlib.Path(tmp) / "a64"
        (d / "logs").mkdir(parents=True)
        (d / "KIT").write_text("arm64-pairs\n")
        (d / "MANIFEST.json").write_text(json.dumps({"corpora": {"barrier-a64": {"tests": a64, "refused": {}}}}))
        midr = {0: "midr 0x00000000410fd801 part 0xd80", 1: "midr 0x00000000410fd811 part 0xd81",
                2: "midr 0x00000000410fd811 part 0xd81"}
        for i in range(3):
            for j in range(3):
                if i == j:
                    continue
                inj = {"barrier-a64/SB+dmb.sys.litmus": "0:X3=0; 1:X3=0;"} if (i, j) == (2, 1) else {}
                head = f"KIT-PAIR {i} {j}\nKIT-CPU P0 cpu {i} {midr[i]}\nKIT-CPU P1 cpu {j} {midr[j]}\n"
                (d / "logs" / f"pair-{i}-{j}.log").write_text(head + synth_log(a64, states, inj))
        (d / "logs" / "cas.log").write_text(
            "KIT-CAS mode=contend variant=casal cpus=0,1 seconds=1 successes=100 counter=100 failures=3 fills=0 "
            "flush=yes result=OK parts=0xd80>0xd81\n"
            "KIT-CAS mode=linefill variant=caspal cpus=1,0 seconds=1 successes=100 counter=99/100 failures=0 fills=7 "
            "flush=yes result=LOST parts=0xd81>0xd80\n")
        e = pathlib.Path(tmp) / "x86"
        (e / "logs").mkdir(parents=True)
        (e / "KIT").write_text("x86_64-linux-pairs\n")
        (e / "MANIFEST.json").write_text(json.dumps({"corpora": {"barrier-x86": {"tests": x86, "refused": {}}}}))
        for i, j in ((0, 1), (1, 0)):
            ts = [t for t in x86 if not ((i, j) == (1, 0) and t.endswith("/MP+pos.litmus"))]
            inj = {"barrier-x86/SB+lfences.litmus": "0:rax=0; 1:rax=0;"} if (i, j) == (0, 1) else \
                {"barrier-x86/SB+mfences.litmus": "0:rax=0; 1:rax=0;"}
            head = f"KIT-PAIR {i} {j}\nKIT-CPU P0 cpu {i} type core\nKIT-CPU P1 cpu {j} type atom\n"
            (e / "logs" / f"pair-{i}-{j}.log").write_text(head + synth_log(ts, states, inj))
        buf = io.StringIO()
        n = compare_pairs([d], states, buf) + compare_pairs([e], states, buf)
        text = buf.getvalue()
        print(text)
        want = ["FINDING barrier-a64/SB+dmb.sys.litmus: 0:X3=0; 1:X3=0; observed 9 times on 1 pairs; cat forbids too; "
                "pairs: 2,1 (0xd81>0xd81) x9",
                "CAT-FINDING barrier-x86/SB+lfences.litmus: 0:rax=0; 1:rax=0; observed 9 times on 1 pairs; "
                "x86tso-mixed-rmw forbids; pairs: 0,1 (core>atom) x9",
                "FINDING barrier-x86/SB+mfences.litmus: 0:rax=0; 1:rax=0; observed 9 times on 1 pairs; cat forbids too; "
                "pairs: 1,0 (core>atom) x9",
                "barrier-x86/MP+pos.litmus: 1 of 2 pairs",
                "FINDING CAS linefill caspal cpus 1,0 (0xd81>0xd80): 100 successful CASes, counter 99/100",
                "(5) CAS-COUNTER STRESS: 2 runs, 1 with a lost write"]
        good = n == 3 and all(w in text for w in want) and text.count("  FINDING barrier") == 2 and text.count("forbids; pairs: ") == 1
        print(f"SELFTEST pairs {'PASS' if good else 'FAIL'}: 2 injected Kraken-forbidden states (AArch64, x86), "
              "1 injected cat-only state, 1 test missing on one pair, 1 injected lost CASP write")
        ok &= good
        # second pass: two corpus tests with every allowed state but one in the first pass, all in
        # the second, and one Kraken-forbidden state injected in the second
        main = load_states(main_states())
        t1, t2 = "corpus/x86_64/SB.litmus", "corpus/x86_64/SB+mfences.litmus"
        f1 = pathlib.Path(tmp) / "first"
        (f1 / "logs").mkdir(parents=True)
        first = {"tests": {t: dict(main["tests"][t], states=main["tests"][t]["states"][:-1]) for t in (t1, t2)}}
        (f1 / "logs/x.log").write_text(synth_log([t1, t2], first, {}))
        s2 = pathlib.Path(tmp) / "second"
        (s2 / "logs").mkdir(parents=True)
        (s2 / "KIT").write_text("x86_64-linux-second\n")
        (s2 / "logs/x.log").write_text(synth_log([t1, t2], main, {t2: "0:rax=0; 1:rax=0;"}))
        buf = io.StringIO()
        n = compare_second([str(s2)], [str(f1)], main, buf, tmp)
        text = buf.getvalue()
        print(text)
        k1, k2 = len(main["tests"][t1]["states"]), len(main["tests"][t2]["states"])
        want = [f"FINDING {t2}: 0:rax=0; 1:rax=0; observed 9 times",
                f"{t1}: {k1}/{k1} (first pass {k1 - 1}/{k1}, more)",
                f"TOTAL: {k1 + k2}/{k1 + k2} = 100.0% over 2 tests (first {k1 + k2 - 2}/{k1 + k2}"]
        good = n == 1 and all(w in text for w in want)
        print(f"SELFTEST second {'PASS' if good else 'FAIL'}: 1 injected Kraken-forbidden state, coverage vs a first pass")
        ok &= good
    ok &= selftest_extra_pairs()
    print(f"SELFTEST {'PASS' if ok else 'FAIL'}")
    return 0 if ok else 1


def selftest_extra_pairs():
    """A per-pair run of the AArch64 extra kit's rule-H tests and of the probes (states from
    ../../home/): on 3 ordered pairs of an LSE2 machine, a tear injected on one pair of a
    strict-until-tested test, a SIGBUS on one pair of another, and a Kraken-forbidden state
    on one pair of a probe. Two phases, as ../../home/compare.py --selftest: with Kraken H
    pending (the states files without their recorded kraken_h) all three are findings; with
    the recorded Kraken H (fault on both rows) the SIGBUS on the strict-until-tested row is
    information and the other two stay findings. The other strict-until-tested tests tore on
    no pair."""
    states = load_states(main_states() + [STATES])
    rh = sorted(t for t, r in states["tests"].items() if t.startswith("ruleh-a64/") and r.get("states"))
    probes = sorted(t for t, r in states["tests"].items() if t.startswith("probe/") and r.get("states"))
    tear, sig, probe = ("ruleh-a64/H-a64-LDAR8o4+stlr+ldar.litmus", "ruleh-a64/H-a64-SWP8o4+2W.litmus",
                        "probe/wb/MP+dmb.st+addr.litmus")
    if not (tear in rh and sig in rh and probe in probes):
        print("SELFTEST pairs (rule-H, probes) FAIL: tests missing from the states files")
        return False
    # Kraken H pending: the states without the recorded kraken_h
    pending = dict(states, tests={t: (dict(r, ruleh={k: v for k, v in r["ruleh"].items() if k != "kraken_h"})
                                      if r.get("ruleh") else r) for t, r in states["tests"].items()})
    ok = selftest_extra_pairs_phase(pending, rh, probes, tear, sig, probe, recorded=False)
    rec = [t for t in rh if isinstance(states["tests"][t]["ruleh"].get("kraken_h"), dict)]
    if rec:
        if len(rec) != len(rh):
            print(f"SELFTEST pairs (rule-H, probes) FAIL: Kraken H recorded for {len(rec)} of {len(rh)} rule-H tests")
            return False
        ok = selftest_extra_pairs_phase(states, rh, probes, tear, sig, probe, recorded=True) and ok
    return ok


def selftest_extra_pairs_phase(states, rh, probes, tear, sig, probe, recorded):
    with tempfile.TemporaryDirectory() as tmp:
        d = pathlib.Path(tmp) / "extra"
        (d / "logs").mkdir(parents=True)
        (d / "machine").mkdir()
        (d / "machine/cpuinfo.txt").write_text("Features\t: fp asimd atomics lrcpc uscat\n")
        (d / "KIT").write_text("arm64-extra\n")
        (d / "MANIFEST.json").write_text(json.dumps({"corpora": {"ruleh_a64": {"tests": rh, "refused": {}},
                                                                 "probe": {"tests": probes, "refused": {}}}}))
        midr = {0: "midr 0x00000000410fd801 part 0xd80", 1: "midr 0x00000000410fd811 part 0xd81",
                2: "midr 0x00000000410fd821 part 0xd82"}
        for i, j in ((0, 1), (1, 0), (0, 2)):
            inj = {tear: "1:X2=4660;"} if (i, j) == (1, 0) else ({probe: "1:X0=1; 1:X4=0;"} if (i, j) == (0, 2) else {})
            text = synth_log(rh + probes, states, inj)
            if (i, j) == (0, 1):
                name = pathlib.Path(sig).stem
                text = re.sub(rf"(Observation {re.escape(name)} [^\n]*\n)",
                              rf"\1Harness: SIGBUS (AArch64: an alignment fault)\nKIT: {name}.exe exit status 77\n", text)
            head = f"KIT-PAIR {i} {j}\nKIT-CPU P0 cpu {i} {midr[i]}\nKIT-CPU P1 cpu {j} {midr[j]}\n"
            (d / "logs" / f"pair-{i}-{j}.log").write_text(head + text)
        buf = io.StringIO()
        n = compare_pairs([d], states, buf)
    text = buf.getvalue()
    print(text)
    sig_finding = [f"FINDING {sig}: SIGBUS=1; observed 1 times on 1 pairs",
                   f"FINDING {sig}: fault (strict until tested) under H; 3 pairs"]
    want = [f"FINDING {probe}: 1:X0=1; 1:X4=0; observed 9 times on 1 pairs; no cat states; pairs: 0,2 (0xd80>0xd82) x9",
            f"FINDING {tear}: 1:X2=4660; observed 9 times on 1 pairs",
            f"FINDING {tear}: fault (strict until tested) under H; 3 pairs",
            "torn on 1, SIGBUS on 0, completed untorn on 2; torn on 1,0 (0xd81>0xd80)",
            "torn on 0, SIGBUS on 1, completed untorn on 2; no tear on any pair\n",
            "ruleh-a64/H-a64-CASAL8o4+2W.litmus: fault (strict until tested) under H; 3 pairs",
            "completed untorn on 3; no tear on any pair; Kraken stricter, evidence for loosening"]
    absent = []
    if recorded:   # a SIGBUS on a strict-until-tested row where Kraken H faults: information
        want.append(f"  {sig}: fault (strict until tested) under H; 3 pairs")
        absent = sig_finding
    else:
        want += sig_finding
    good = n == (2 if recorded else 3) and all(w in text for w in want) and not any(a in text for a in absent)
    for w in want:
        if w not in text:
            print(f"  missing: {w}")
    for a in absent:
        if a in text:
            print(f"  unexpected: {a}")
    what = ("Kraken H recorded: 2 findings, the SIGBUS information" if recorded
            else "Kraken H pending: 3 findings")
    print(f"SELFTEST pairs (rule-H, probes) {'PASS' if good else 'FAIL'}: on 3 pairs, 1 tear and 1 SIGBUS injected "
          f"in strict-until-tested rule-H tests and 1 Kraken-forbidden state in a probe: {what}; "
          "the untorn strict-until-tested tests reported as evidence for loosening")
    return good


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("results", nargs="*")
    ap.add_argument("--first", nargs="*", default=[], help="first-pass results of the same machine (second-pass kits)")
    ap.add_argument("--selftest", action="store_true")
    args = ap.parse_args()
    if args.selftest:
        return selftest()
    if not args.results:
        ap.error("no results given")
    n = 0
    with tempfile.TemporaryDirectory() as tmp:
        dirs = [unpack(r, tmp) for r in args.results]
        pairs = [d for d in dirs if kit_of(d).endswith("-pairs") or any((d / "logs").glob("pair-*.log"))]
        second = [d for d in dirs if d not in pairs]
        if pairs:
            n += compare_pairs(pairs, load_states(main_states() + [STATES]), sys.stdout)
        if second:
            n += compare_second([str(d) for d in second], args.first, load_states(main_states()), sys.stdout, tmp)
    return 1 if n else 0


if __name__ == "__main__":
    sys.exit(main())
