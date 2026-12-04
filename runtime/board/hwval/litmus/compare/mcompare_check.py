#!/usr/bin/env python3
"""An independent check of compare.py and catcompare.py with herdtools' mcompare7.

Usage:
  mcompare_check.py RESULTS... [--mcompare7 PATH]
  mcompare_check.py --selftest [--mcompare7 PATH]

RESULTS are results tarballs (or their directories) of the litmus kits (../arm64/,
../x86_64-linux/, the extra kits ../../litmus-extra/* including arm64-deps, the second-pass
kits ../stress/*-second/;
not the per-pair logs). For every log in logs/ (one per corpus, litmus7's format), this
script writes the same tests' predicted final states as a herd-style log (Test / States /
Observation, the format herd7 and krakenlitmus print): once from Kraken's states
(../home/kraken_states.json, kraken_states_split.json, kraken_states_deps.json,
../stress/home/kraken_states_stress.json)
and once per .cat model from ../home/catcheck/cat_states.json. It then runs

  mcompare7 -nohash -int32 false PREDICTED.log HARDWARE.log

and reads mcompare7's positive differences (a state in the hardware column, marked `+`,
that the predicted column lacks). mcompare7 compares the states as herdtools does, by test
name and by the text of each state, independently of compare.py's parsing and
normalisation. The script then compares, per (test, state):

  Kraken: mcompare7's positive differences against Kraken's log  vs  compare.py's (1)
          findings in which Kraken forbids the state (rule-H tests included);
  .cat:   mcompare7's positive differences against a model's log  vs  catcompare.py's
          findings "forbidden by <model>".

Every (test, state) on one side only is a DISAGREEMENT. It is labelled with a known cause
when compare.py documents one: "unmapped address" (compare.py does not compare an address
that is no location's start), "low 64 bits only" (an __int128 value of an older kit,
compared modulo 2^64), "value width" (equal once both are read at the observable's width:
litmus7 prints a 32-bit register as a signed or unsigned number, or a 64-bit value signed),
or "test name not unique in the log" (mcompare7 keys by name). Anything else is UNEXPLAINED.
Exit status 1 if there is an unexplained disagreement.

--selftest builds a synthetic results directory from Kraken's states (every allowed state
of the AArch64 corpus tests observed once), injects one Kraken-forbidden state, one
.cat-forbidden state and one unmapped address, and checks that both tools report the
forbidden states, that the unmapped address is a labelled disagreement, and that a finding
removed from compare.py's side is reported as UNEXPLAINED.
"""
import argparse
import collections
import io
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
HOME = HERE.parent / "home"
sys.dont_write_bytecode = True
sys.path.insert(0, str(HOME))
sys.path.insert(0, str(HOME / "catcheck"))
import compare  # noqa: E402
import catcompare  # noqa: E402

STATE_FILES = [HOME / "kraken_states.json", HOME / "kraken_states_split.json", HOME / "kraken_states_deps.json",
               HERE.parent / "stress" / "home" / "kraken_states_stress.json"]
CAT_STATES = HOME / "catcheck" / "cat_states.json"
RESULTS_RE = re.compile(r"^% Results for (\S+\.litmus) %$", re.M)
TEST_RE = re.compile(r"^Test (\S+) ", re.M)
# a state in mcompare7's table: [a=1; [x]=2;], positive difference: +[...]
POS_RE = re.compile(r"\+\[((?:[^\[\]]|\[[^\[\]]*\])*)\]")
FINDING_RE = re.compile(r"^  FINDING (\S+\.litmus): (.*?) observed (\d+) times(.*)$")


def default_mcompare():
    return shutil.which("mcompare7") or os.path.expanduser("~/.opam/default/bin/mcompare7")


def load_kraken():
    st = {}
    for p in STATE_FILES:
        if p.is_file():
            st.update(json.loads(p.read_text())["tests"])
    return st


def herd_entry(o_v):
    """'x=1' -> '[x]=1' (herd's spelling of a location); registers unchanged."""
    o, v = o_v.split("=", 1)
    if ":" not in o and not o.startswith("["):
        o = f"[{o}]"
    return f"{o}={v};"


def herd_log(tests, states_of):
    """A herd-style log of the given (path, name) tests, with states_of(path) -> (states, verdict)."""
    out = []
    for path, name in tests:
        sts, verdict = states_of(path)
        if not sts:
            continue
        out += [f"Test {name} Allowed", f"States {len(sts)}"]
        out += [" ".join(herd_entry(e) for e in s) for s in sts]
        out += ["Ok" if verdict != "Never" else "No", "Witnesses", "Positive: 0 Negative: 0",
                f"Observation {name} {verdict or 'Sometimes'} 0 0", ""]
    return "\n".join(out) + "\n"


def log_tests(text):
    """-> [(path, name)] of a kit log, in order (the name from its `Test` line)."""
    out = []
    marks = list(RESULTS_RE.finditer(text))
    for i, m in enumerate(marks):
        chunk = text[m.end():marks[i + 1].start() if i + 1 < len(marks) else len(text)]
        t = TEST_RE.search(chunk)
        out.append((m.group(1), t.group(1) if t else pathlib.Path(m.group(1)).stem))
    return out


BIG_RE = re.compile(r"=(-?\d+)")


def split_big(text):
    """-> (the log without the tests that print a value beyond 64 bits, [their paths]):
    mcompare7 reads values as 64-bit integers and stops on a larger one (an __int128 or
    %xmm value)."""
    marks = list(RESULTS_RE.finditer(text))
    if not marks:
        return text, []
    keep, big = [text[:max(0, text.rfind("\n", 0, marks[0].start()) + 1)]], []
    for i, m in enumerate(marks):
        start = text.rfind("\n", 0, m.start()) + 1
        end = text.rfind("\n", 0, marks[i + 1].start()) + 1 if i + 1 < len(marks) else len(text)
        chunk = text[start:end]
        hist = chunk[chunk.find("Histogram"):] if "Histogram" in chunk else ""
        if any(not -(1 << 63) <= int(v) < (1 << 64) for v in BIG_RE.findall(hist.split("\nOk")[0])):
            big.append(m.group(1))
        else:
            keep.append(chunk)
    return "".join(keep), big


def mcompare_pos(mcompare7, predicted, hardware, tmp):
    """-> {test name: [state text]}: mcompare7's positive differences of hardware vs predicted."""
    pl = pathlib.Path(tmp) / "predicted.log"
    pl.write_text(predicted)
    proc = subprocess.run([mcompare7, "-nohash", "-int32", "false", str(pl), str(hardware)],
                          capture_output=True, text=True)
    if proc.returncode != 0:
        raise SystemExit(f"mcompare_check.py: mcompare7 failed on {hardware}:\n{proc.stderr[:2000]}")
    pos = collections.defaultdict(list)
    test = None
    for line in proc.stdout.splitlines():
        if "|" not in line:
            continue
        head, _, rest = line.partition("|")
        if head.strip():
            test = head.strip()
        rest = rest.partition("|")[2]
        for m in POS_RE.finditer(rest):
            pos[test].append(m.group(1))
    return pos


def unpack(p, tmp):
    p = pathlib.Path(p)
    if p.is_file():
        d = pathlib.Path(tempfile.mkdtemp(dir=tmp))
        with tarfile.open(p) as t:
            t.extractall(d, filter="data") if hasattr(tarfile, "data_filter") else t.extractall(d)
        p = next((c for c in d.iterdir() if c.is_dir()), d)
    return p


def key(path, text):
    """A state's comparison key: compare.py's parsing at the observable's width."""
    return compare.renorm(compare.parse_state_text(text), compare.obs_widths(path))


def tool_findings(text, section_start, section_end):
    """-> [(test, state text, tail)] of the FINDING lines of a report section."""
    i = text.find(section_start)
    j = text.find(section_end, i + 1) if i >= 0 else -1
    body = text[i:j if j >= 0 else len(text)] if i >= 0 else ""
    return [(m.group(1), m.group(2), m.group(4)) for m in map(FINDING_RE.match, body.splitlines()) if m]


def kraken_forbids(tail):
    """A compare.py (1) line in which Kraken forbids the state (not a .cat-only finding)."""
    return not tail.startswith(("; Kraken allows;", "; Kraken no prediction"))


def check_dir(d, mcompare7, kraken, cat, tmp, out, drop=None):
    """Cross-checks one results directory; -> (agreements, unexplained disagreements).
    drop: a test whose findings are removed from compare.py's side (self-test only)."""
    p = lambda s="": print(s, file=out)  # noqa: E731
    logs, expected, refused, failed = compare.load_results([str(d)], tmp)
    buf = io.StringIO()
    compare.compare({"tests": kraken}, logs, expected, refused, failed, out=buf)
    ctext = buf.getvalue()
    buf = io.StringIO()
    catcompare.observed_report(cat, logs, buf)
    ktext = buf.getvalue()
    # compare.py's and catcompare.py's sides
    side_k = {}
    for t, st, tail in tool_findings(ctext, "(1) OBSERVED BUT KRAKEN FORBIDS", "(2) Kraken allows"):
        if kraken_forbids(tail) and t != drop:
            side_k[(t, key(t, st))] = st
    side_c = {}
    for t, st, tail in tool_findings(ktext, "(a) OBSERVED BUT MODEL FORBIDS", "\n(b)"):
        m = re.search(r"; forbidden by (\S+)", tail)
        side_c[(t, key(t, st), m.group(1) if m else "?")] = st
    # mcompare7's side, log by log
    mc_k, mc_c, dup, big = {}, {}, set(), []
    for lf in sorted((d / "logs").glob("*.log")):
        if lf.name.startswith("pair-"):
            continue
        text, b = split_big(lf.read_text(errors="replace"))
        if b:
            big += b
            lf = pathlib.Path(tmp) / ("small-" + lf.name)
            lf.write_text(text)
        tests = log_tests(text)
        names = collections.Counter(n for _, n in tests)
        dup |= {pth for pth, n in tests if names[n] > 1}
        by_name = {n: pth for pth, n in tests if names[n] == 1}

        def kstates(pth):
            r = kraken.get(pth) or {}
            return r.get("states"), r.get("verdict")
        for name, sts in mcompare_pos(mcompare7, herd_log(tests, kstates), lf, tmp).items():
            if name in by_name:
                for s in sts:
                    mc_k[(by_name[name], key(by_name[name], s))] = s
        models = sorted({m for pth, _ in tests for m, r in cat.get(pth, {}).items() if "states" in r})
        for m in models:
            def cstates(pth, m=m):
                r = cat.get(pth, {}).get(m, {})
                return r.get("states"), r.get("verdict")
            for name, sts in mcompare_pos(mcompare7, herd_log(tests, cstates), lf, tmp).items():
                if name in by_name:
                    for s in sts:
                        mc_c[(by_name[name], key(by_name[name], s), m)] = s
    # labels for the disagreements
    extra = {"unmapped": [], "low64": []}
    for t, res in logs.items():
        if res["histogram"] and (kraken.get(t) or {}).get("states"):
            compare.observed_for(t, res, [kraken[t]["states"]], extra)
    unmapped = {(t, st) for t, c in extra["unmapped"] for st in c}
    low64 = set(extra["low64"])

    if big:
        p(f"  not checked by mcompare7 (a value beyond 64 bits, which it cannot read): {len(big)} tests: "
          + ", ".join(sorted(big)))

    def label(t, k, allowed):
        if t in big:
            return "not checked by mcompare7 (a value beyond 64 bits)"
        if t in dup:
            return "test name not unique in the log"
        if (t, k) in unmapped:
            return "unmapped address"
        if t in low64:
            return "low 64 bits only"
        if any(o == "SIGBUS" for o, _ in k):
            return "SIGBUS (exit status 77: no state in the log for mcompare7)"
        if allowed is not None and k in {compare.renorm(compare.norm_state(s), compare.obs_widths(t)) for s in allowed}:
            return "value width"
        return None

    agree = unexplained = 0
    for what, mc, side, tool in (("Kraken", mc_k, side_k, "compare.py"), (".cat", mc_c, side_c, "catcompare.py")):
        both = set(mc) & set(side)
        agree += len(both)
        p(f"  {what}: mcompare7 {len(mc)} positive differences, {tool} {len(side)} findings, {len(both)} in both")
        groups = collections.defaultdict(list)   # labelled disagreements: (who, label, test, model) -> states
        for k in sorted(set(mc) ^ set(side), key=str):
            t = k[0]
            allowed = (kraken.get(t) or {}).get("states") if what == "Kraken" else cat.get(t, {}).get(k[2], {}).get("states")
            lab = label(t, k[1], allowed)
            who = "mcompare7 only" if k in mc else f"{tool} only"
            st = (mc.get(k) or side.get(k)).strip()
            model = f" [{k[2]}]" if what == ".cat" else ""
            if lab is None:
                unexplained += 1
                p(f"    DISAGREEMENT ({who}) {t}: {st}{model}  UNEXPLAINED")
            else:
                groups[(who, lab, t, model)].append(st)
        for (who, lab, t, model), sts in sorted(groups.items()):
            p(f"    DISAGREEMENT ({who}; {lab}) {t}{model}: {len(sts)} states, e.g. {sts[0]}")
    return agree, unexplained


def run(results, mcompare7, out):
    kraken = load_kraken()
    cat = json.loads(CAT_STATES.read_text())["tests"]
    total_u = 0
    with tempfile.TemporaryDirectory() as tmp:
        for r in results:
            d = unpack(r, tmp)
            print(f"{pathlib.Path(r).name}:", file=out)
            a, u = check_dir(d, mcompare7, kraken, cat, tmp, out)
            print(f"  agree on {a} (test, state) findings; {u} unexplained disagreements", file=out)
            total_u += u
    return total_u


def selftest(mcompare7):
    kraken = load_kraken()
    cat = json.loads(CAT_STATES.read_text())["tests"]
    forb = ("corpus/aarch64-views/SB+dsb.sts.litmus", "0:X3=0; 1:X3=0;")      # Kraken and the model forbid it
    catonly = ("weakcore/aarch64-pair/CASPReadTear.litmus", "0:X2=2; 0:X3=0;")  # Kraken allows, the model forbids
    addr = "corpus/lowering/aarch64/TreiberPop+casl+ldr-addr-casal.litmus"     # an address that is no location
    tests = sorted(t for t, r in kraken.items() if t.startswith("corpus/aarch64-views/") and r.get("states"))
    tests += [catonly[0], addr]
    lines = []
    for t in tests:
        r = kraken[t]
        sts = r["states"]
        if t == catonly[0]:   # the states both allow
            cs = {compare.norm_state(x) for x in cat[t]["aarch64-pair"]["states"]}
            sts = [x for x in sts if compare.norm_state(x) in cs]
        name = r.get("name") or pathlib.Path(t).stem
        lines += ["%" * 20, f"% Results for {t} %", "%" * 20, f"Test {name} Allowed", f"Histogram ({len(sts)} states)"]
        lines += [f"{100 + i:<6}:>" + " ".join(herd_entry(e) for e in s) for i, s in enumerate(sts)]
        if t == forb[0]:
            lines.append("7     *>" + forb[1])
        if t == catonly[0]:
            lines.append("5     *>" + catonly[1])
        if t == addr:
            sym = next(e for e in sts[0] if not re.match(r"^.*=-?\d+$", e))
            lines.append("3     :>" + " ".join(herd_entry(e if e != sym else sym.split("=")[0] + "=4660") for e in sts[0]))
        lines += ["Ok", "", "Witnesses", "Positive: 1, Negative: 1", f"Observation {name} Sometimes 1 1", ""]
    with tempfile.TemporaryDirectory() as tmp:
        d = pathlib.Path(tmp) / "synthetic"
        (d / "logs").mkdir(parents=True)
        (d / "logs" / "synthetic.log").write_text("\n".join(lines) + "\n")
        (d / "MANIFEST.json").write_text(json.dumps({"corpora": {"x": {"tests": tests, "refused": {}}}}))
        buf = io.StringIO()
        a, u = check_dir(d, mcompare7, kraken, cat, tmp, buf)
        text = buf.getvalue()
        buf2 = io.StringIO()
        a2, u2 = check_dir(d, mcompare7, kraken, cat, tmp, buf2, drop=forb[0])
        text2 = buf2.getvalue()
    print(text)
    print(text2)
    ok = (u == 0 and "Kraken: mcompare7 2 positive differences, compare.py 1 findings, 1 in both" in text
          and f"DISAGREEMENT (mcompare7 only; unmapped address) {addr}: 1 states" in text
          and catonly[0] not in text and u2 == 1 and f"DISAGREEMENT (mcompare7 only) {forb[0]}" in text2 and "UNEXPLAINED" in text2)
    cat_ok = all(f"DISAGREEMENT" not in l or "unmapped address" in l for l in text.split(".cat:")[1].splitlines())
    ok = ok and cat_ok and a >= 3
    print(f"SELFTEST {'PASS' if ok else 'FAIL'}: {len(tests)} synthetic tests; mcompare7 and compare.py/catcompare.py "
          f"agree on the injected Kraken-forbidden and .cat-forbidden states ({a} agreements), the unmapped address is a "
          "labelled disagreement, and a finding removed from compare.py's side is an UNEXPLAINED disagreement")
    return 0 if ok else 1


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("results", nargs="*")
    ap.add_argument("--mcompare7", default=default_mcompare())
    ap.add_argument("--selftest", action="store_true")
    args = ap.parse_args()
    if args.selftest:
        return selftest(args.mcompare7)
    if not args.results:
        ap.error("no results given")
    return 1 if run(args.results, args.mcompare7, sys.stdout) else 0


if __name__ == "__main__":
    sys.exit(main())
