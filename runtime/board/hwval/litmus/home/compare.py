#!/usr/bin/env python3
"""Compares litmus7 results from a target machine with Kraken's allowed states.

Usage:
  compare.py [--states FILE] RESULTS...
  compare.py --selftest [--states FILE]

RESULTS are what a kit's run_kit.sh produced: a results tarball
(`results/<host>-<mode>-<date>.tar.gz`), its directory, or single litmus7 log
files. FILE is Kraken's states (default: kraken_states.json and
kraken_states_split.json next to this script; kraken_states.json comes from
Kraken's litmus_tests.py run at the inputs' revision, ../inputs/SOURCE.txt).

Prints three lists:
 (1) OBSERVED BUT KRAKEN FORBIDS: test, state and count. These are findings:
     (for WeakCore's tests, weakcore/..., the entry also holds our .cat model's
     states: a state that Kraken OR the model forbids is a finding, and the line
     says which, with WeakCore's expected.txt claim)
     the hardware produced a final state that Kraken's model does not allow
     (Kraken stricter than hardware). Tests Kraken has no prediction for
     (unsupported by Kraken) are listed after them, with what was observed.
 (2) Kraken allows, never observed: counts only (expected; per corpus).
 (3) Tests that did not run: refused by litmus7, failed to build, crashed,
     timed out, or missing from the logs.
Exit status: 1 if list (1) has a finding, else 0.

States are compared as sets of `location=value` entries, as litmus_tests.py
compares Kraken with herd: litmus7's `[x]` is read as `x`, values as integers
(decimal or 0x hex; a negative value as 64-bit two's complement; 128-bit
values are kept whole). A hardware state that misses only
because of a value's width (equal modulo 2^32) or whose locations differ from
Kraken's is still listed in (1), with a note, never dropped.
"""
import argparse
import collections
import json
import os
import pathlib
import re
import sys
import tarfile
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
DEFAULT_STATES = HERE / "kraken_states.json"
# where the tests' .litmus sources are (a test key is a path under one of them)
INPUT_DIRS = [HERE.parent / "inputs", HERE.parent.parent / "litmus-extra" / "inputs"]
C_SIZES = {"int8_t": 1, "uint8_t": 1, "char": 1, "int16_t": 2, "uint16_t": 2, "short": 2, "int": 4, "int32_t": 4,
           "uint32_t": 4, "long": 8, "int64_t": 8, "uint64_t": 8, "intptr_t": 8, "__int128": 16, "unsigned __int128": 16}
X86_64BIT = {"rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp", "rsp"} | {f"r{n}" for n in range(8, 16)}
X86_32BIT = {"eax", "ebx", "ecx", "edx", "esi", "edi", "ebp", "esp"} | {f"r{n}d" for n in range(8, 16)}
X86_FULL = {"eax": "rax", "ebx": "rbx", "ecx": "rcx", "edx": "rdx", "esi": "rsi", "edi": "rdi", "ebp": "rbp", "esp": "rsp"}
_WIDTHS = {}


def obs_widths(test):
    """-> {observable: bytes} for a test, read from its .litmus source: a location's
    declared C type (undeclared: unknown); an AArch64 register Xn that its thread uses
    only as Wn: 4; an x86 register that its thread uses only by its 32-bit name: 4;
    other registers 8; a declared register type wins. Unknown test or observable: absent.
    Values are compared modulo 2^(8 * bytes), so a signed -1 and an unsigned 0xffffffff
    of a 32-bit observable are the same value."""
    if test in _WIDTHS:
        return _WIDTHS[test]
    w = {}
    src = next((d / test for d in INPUT_DIRS if (d / test).is_file()), None)
    if src is not None:
        text = src.read_text()
        arch = text.split(None, 1)[0]
        body = text[text.index("{") + 1:]
        init, rest = body.split("}", 1)
        for item in [x.strip() for x in init.replace("\n", " ").split(";") if x.strip()]:
            m = re.match(r"^((?:unsigned\s+)?[A-Za-z_]\w*)\s+(\d+:)?(\w+)(\[\d+\])?(\s*=.*)?$", item)
            if m and m.group(1) in C_SIZES and not m.group(4):
                name = (m.group(2) or "") + m.group(3)
                if m.group(2) and arch != "AArch64":
                    name = m.group(2) + X86_FULL.get(m.group(3).lower(), m.group(3).lower())
                elif m.group(2):
                    name = m.group(2) + "X" + m.group(3)[1:]
                w[name] = C_SIZES[m.group(1)]
        rows = [l for l in rest.split("\n") if "|" in l or l.strip().endswith(";")]
        cols = {}
        for l in rows:
            for k, cell in enumerate(l.rstrip().rstrip(";").split("|")):
                cols.setdefault(k, []).append(cell)
        for k, cells in cols.items():
            code = " ".join(cells)
            if arch == "AArch64":
                xs = {int(n) for n in re.findall(r"\b[Xx](\d+)\b", code)}
                for n in {int(n) for n in re.findall(r"\b[Ww](\d+)\b", code)} - xs:
                    w.setdefault(f"{k}:X{n}", 4)
            else:
                names = {r.lower() for r in re.findall(r"%(\w+)", code)}
                for r in names & X86_32BIT:
                    full = X86_FULL.get(r, r[:-1])
                    if full not in names:
                        w.setdefault(f"{k}:{full}", 4)
    _WIDTHS[test] = w
    return w


def renorm(state, widths):
    """A normalized state with each integer value taken modulo its observable's width
    (128-bit and unknown-width observables unchanged)."""
    if not widths:
        return state
    return frozenset((k, v % (1 << (8 * widths[k])) if isinstance(v, int) and widths.get(k, 16) < 16 else v)
                     for k, v in state)

HEADER_RE = re.compile(r"^% Results for (\S+\.litmus) %$")
STATE_RE = re.compile(r"^(\d+)\s*[*:]>(.*)$")
KIT_EXIT_RE = re.compile(r"^KIT: (\S+)\.exe exit status (\d+)")
KIT_SKIP_RE = re.compile(r"^KIT: (\S+)\.exe skipped: (.*)$")
EXIT_NOTES = {"124": " (watchdog timeout)", "77": " (SIGBUS: split lock stopped by the kernel)"}


def norm_entry(e):
    """'[x] = 0x2' -> ('x', 2); non-integer values stay strings."""
    e = e.strip()
    if "=" not in e:
        return (e, None)
    k, v = e.split("=", 1)
    k = k.strip()
    if k.startswith("[") and k.endswith("]"):
        k = k[1:-1].strip()
    v = v.strip()
    try:
        v = int(v, 0)
        # a negative value is its two's complement in 64 bits; 128-bit values
        # (xmm registers, __int128 locations) keep their high half
        if v < 0:
            v %= 1 << 64
    except ValueError:
        v = re.sub(r"\s+", "", v)
    return (k, v)


def norm_state(entries):
    return frozenset(norm_entry(e) for e in entries if e.strip())


def parse_state_text(text):
    return norm_state(text.strip().rstrip(";").split(";"))


def show(state):
    return "; ".join(f"{k}={v}" for k, v in sorted(state, key=lambda kv: kv[0])) + ";"


def parse_log(text, source):
    """-> {test path: {"name", "states": {state: count}, "observation", "error"}}."""
    out = {}
    cur = None
    in_hist = False
    for line in text.splitlines():
        m = HEADER_RE.match(line)
        if m:
            cur = {"name": None, "states": collections.Counter(), "observation": None, "error": None,
                   "source": source, "histogram": False}
            out[m.group(1)] = cur
            in_hist = False
            continue
        if cur is None:
            continue
        if line.startswith("Test ") and cur["name"] is None:
            cur["name"] = line.split()[1]
        elif line.startswith("Histogram"):
            in_hist = True
            cur["histogram"] = True
        elif in_hist and STATE_RE.match(line):
            c, st = STATE_RE.match(line).groups()
            cur["states"][parse_state_text(st)] += int(c)
        else:
            in_hist = False
            if line.startswith("Observation "):
                cur["observation"] = line.split()[2] if len(line.split()) > 2 else "?"
            km = KIT_EXIT_RE.match(line)
            if km:
                cur["error"] = f"exit status {km.group(2)}" + EXIT_NOTES.get(km.group(2), "")
            ks = KIT_SKIP_RE.match(line)
            if ks:
                cur["error"] = "skipped: " + ks.group(2)
    return out


def load_results(paths, tmp):
    """-> (logs {test: result}, expected tests or None, refused {test: reason}, build failures [corpus/test])."""
    logs = {}
    expected = None
    refused = {}
    failed = []
    for p in map(pathlib.Path, paths):
        if p.is_file() and p.name.endswith((".tar.gz", ".tgz")):
            d = pathlib.Path(tempfile.mkdtemp(dir=tmp))
            with tarfile.open(p) as t:
                t.extractall(d, filter="data") if hasattr(tarfile, "data_filter") else t.extractall(d)
            p = next((c for c in d.iterdir() if c.is_dir()), d)
        if p.is_dir():
            man = p / "MANIFEST.json"
            if man.exists():
                m = json.loads(man.read_text())
                expected = set(expected or set())
                for c in m["corpora"].values():
                    expected |= set(c["tests"])
                    refused.update(c["refused"])
            for f in ("build_FAILED.txt", "FAILED.txt"):
                if (p / f).exists():
                    failed = [l.strip() for l in (p / f).read_text().splitlines() if l.strip()]
                    break
            for f in sorted((p / "logs").glob("*.log") if (p / "logs").is_dir() else p.glob("*.log")):
                logs.update(parse_log(f.read_text(errors="replace"), str(f.name)))
        else:
            logs.update(parse_log(p.read_text(errors="replace"), p.name))
    return logs, expected, refused, failed


def compare_with_cat(test, k, cat, res, widths, findings, counters):
    """One test with both Kraken's states (possibly none) and a .cat model's: appends a
    finding for every observed state that either forbids, saying which; counts the
    states that both allow and were never observed."""
    allowed_total, allowed_unseen, allowed_unseen_tests, corpus = counters
    kr = {renorm(norm_state(s), widths) for s in k["states"]} if k.get("states") else None
    ca = {renorm(norm_state(s), widths) for s in cat["states"]} if cat.get("states") else None
    observed = collections.Counter()
    for st, n in res["states"].items():
        observed[renorm(st, widths)] += n
    for st, count in sorted(observed.items(), key=lambda sc: show(sc[0])):
        kf = kr is not None and st not in kr
        cf = ca is not None and st not in ca
        if kf or cf:
            v = {"kraken": "no prediction (" + k.get("kraken_error", "no states")[:60] + ")" if kr is None
                 else ("forbids" if kf else "allows"),
                 "model": cat.get("model", "model"),
                 "cat": "no states (" + cat.get("error", "")[:60] + ")" if ca is None else ("forbids" if cf else "allows"),
                 "expected": cat.get("expected", "none")}
            findings.append((test, st, count, v, len(kr or ca), ""))
    both = (kr & ca) if kr is not None and ca is not None else (kr if kr is not None else ca)
    unseen = both - set(observed)
    allowed_total[corpus] += len(both)
    allowed_unseen[corpus] += len(unseen)
    allowed_unseen_tests[corpus] += 1 if unseen else 0


def compare(states_json, logs, expected, refused, failed, out=sys.stdout):
    """Prints the three lists; -> number of findings."""
    kraken = states_json["tests"]
    findings = []
    no_pred = []
    allowed_unseen = collections.Counter()
    allowed_unseen_tests = collections.Counter()
    allowed_total = collections.Counter()
    not_run = []
    compared = 0
    for test in sorted(set(logs) | (expected or set())):
        res = logs.get(test)
        corpus = os.path.dirname(test)
        if res is None or not res["histogram"]:
            if test in refused:
                why = "refused by litmus7: " + refused[test]
            elif res is None:
                why = "no result in the logs"
            else:
                why = res["error"] or "no histogram in the log (crashed or not built?)"
            not_run.append((test, why))
            continue
        k = kraken.get(test)
        # WeakCore's tests also carry the .cat model's states ("cat"); a finding is a state
        # that Kraken or the model forbids (Kraken may have no states for a test it rejects)
        cat = (k or {}).get("cat")
        cat_ok = bool(cat and cat.get("states"))
        if (k is None or not k.get("states")) and not cat_ok:
            reason = "not in the Kraken states file" if k is None else \
                f"Kraken {k.get('status')}: {k.get('kraken_error', 'no states')}"
            no_pred.append((test, reason, res["states"]))
            continue
        compared += 1
        widths = obs_widths(test)
        if cat is not None:
            compare_with_cat(test, k, cat, res, widths, findings,
                             (allowed_total, allowed_unseen, allowed_unseen_tests, corpus))
            continue
        allowed = {renorm(norm_state(s), widths) for s in k["states"]}
        observed = collections.Counter()
        for st, n in res["states"].items():
            observed[renorm(st, widths)] += n
        # the width note is for 64-bit values only (a 128-bit value's halves are not a width issue)
        mod32 = lambda s: frozenset((a, v % (1 << 32) if isinstance(v, int) and v < 1 << 64 else v) for a, v in s)
        allowed32 = {mod32(s) for s in allowed}
        keysets = {frozenset(a for a, _ in s) for s in allowed}
        seen = set()
        for st, count in sorted(observed.items(), key=lambda sc: show(sc[0])):
            if st in allowed:
                seen.add(st)
                continue
            note = ""
            if frozenset(a for a, _ in st) not in keysets:
                note = "locations differ from Kraken's states (format?)"
            elif mod32(st) in allowed32:
                note = "equal to a Kraken state in the low 32 bits: a torn access, or a value-width issue"
            findings.append((test, st, count, k.get("verdict"), len(allowed), note))
        unseen = allowed - seen
        allowed_total[corpus] += len(allowed)
        allowed_unseen[corpus] += len(unseen)
        allowed_unseen_tests[corpus] += 1 if unseen else 0
    for test, reason in sorted(refused.items()):
        if test not in logs and (expected is None or test not in expected) and (test, "refused by litmus7: " + reason) not in not_run:
            not_run.append((test, "refused by litmus7: " + reason))
    for f in failed:
        not_run.append((f, "failed to build (build/FAILED.txt)"))
    p = lambda s="": print(s, file=out)
    p(f"compared {compared} tests ({sum(len(r['states']) for r in logs.values())} observed states)")
    p()
    p(f"(1) OBSERVED BUT KRAKEN FORBIDS: {len(findings)}")
    for test, st, count, verdict, n, note in findings:
        if isinstance(verdict, dict):   # a test with a .cat verdict too
            p(f"  FINDING {test}: {show(st)} observed {count} times; Kraken {verdict['kraken']}; "
              f"{verdict['model']} {verdict['cat']} (expected.txt: {verdict['expected']})" + (f" [{note}]" if note else ""))
            continue
        p(f"  FINDING {test}: {show(st)} observed {count} times; Kraken allows {n} states (verdict {verdict})"
          + (f" [{note}]" if note else ""))
    if no_pred:
        p(f"  no Kraken prediction ({len(no_pred)} tests; observed states listed):")
        for test, reason, sts in no_pred:
            p(f"    {test}: {reason}: " + " | ".join(f"{show(s)} x{c}" for s, c in sorted(sts.items(), key=lambda sc: show(sc[0]))))
    p()
    p(f"(2) Kraken allows, never observed: {sum(allowed_unseen.values())} of {sum(allowed_total.values())} allowed states, "
      f"in {sum(allowed_unseen_tests.values())} tests")
    for c in sorted(allowed_total):
        p(f"  {c}: {allowed_unseen[c]} of {allowed_total[c]} states, {allowed_unseen_tests[c]} tests")
    p()
    p(f"(3) tests that did not run: {len(not_run)}")
    for test, why in sorted(not_run):
        p(f"  {test}: {why}")
    return len(findings)


def selftest(states_json):
    """A synthetic result from Kraken's own states for both kits' main corpora and
    WeakCore's suites, one test left out, one forbidden state injected for each ISA,
    and, in WeakCore's tests, one state only the .cat model forbids and one in a test
    Kraken rejects: compare must report exactly these four."""
    kraken = states_json["tests"]
    tests = sorted(t for t, r in kraken.items() if r.get("states") and (
        t.startswith(("corpus/x86_64/", "generated/x86_64/", "corpus/x86_64-nt/", "corpus/aarch64/",
                      "generated/aarch64/", "corpus/lowering/aarch64/", "weakcore/"))))
    # a torn CASP read: Kraken allows it, aarch64-pair.cat forbids it
    victim3 = "weakcore/aarch64-pair/CASPReadTear.litmus"
    # Kraken rejects this test (mixed-size); the model forbids the injected state
    victim4 = "weakcore/aarch64-wide/WideOrderedRead.litmus"
    tests.append(victim4)
    tests.sort()
    victim = "corpus/x86_64/SB+mfences.litmus"
    # both the CASPAL and the CASAL succeed: Kraken (and herd) forbid it
    victim2 = "corpus/lowering/aarch64/lse2/CAS+caspal-arr+casal.litmus"
    dropped = "corpus/x86_64/MP.litmus"
    assert victim in tests and victim2 in tests and dropped in tests, "self-test needs its three tests in the states file"
    lines = []
    for t in tests:
        if t == dropped:
            continue
        r = kraken[t]
        sts = r["states"] or r["cat"]["states"]
        if r.get("cat", {}).get("states") and r["states"]:
            # the states both Kraken and the model allow
            cs = {norm_state(x) for x in r["cat"]["states"]}
            sts = [x for x in r["states"] if norm_state(x) in cs]
        lines += [f"% Results for {t} %", f"Test {r.get('name') or pathlib.Path(t).stem} Allowed", f"Histogram ({len(sts)} states)"]
        for i, s in enumerate(sts):
            # litmus7's spelling: `[x]` for memory, and counts
            ents = [("[" + e.split("=")[0] + "]=" + e.split("=")[1])
                    if ":" not in e.split("=")[0] and not e.startswith("[") else e for e in s]
            lines.append(f"{1000 + i:<6}:>" + "; ".join(ents) + ";")
        if t == victim:
            lines.append("7     *>0:rax=0; 1:rax=0;")
        if t == victim2:
            lines.append("3     *>0:X0=0; 1:X5=0; t={1,2};")
        if t == victim3:
            lines.append("5     *>0:X2=2; 0:X3=0;")
        if t == victim4:
            lines.append("4     *>" + "; ".join(e.split("=")[0] + "=77" for e in sts[0]) + ";")
        lines += ["Ok", "", f"Observation {r.get('name') or pathlib.Path(t).stem} Sometimes 1 1", ""]
    with tempfile.TemporaryDirectory() as tmp:
        d = pathlib.Path(tmp)
        (d / "logs").mkdir()
        (d / "logs/synthetic.log").write_text("\n".join(lines) + "\n")
        man = {"corpora": {"x": {"tests": tests, "refused": {"corpus/lowering/x64/CAS16+cmpxchg16bs.litmus": "unexpected 'cmpxchg16b' (in prog)"}}}}
        (d / "MANIFEST.json").write_text(json.dumps(man))
        logs, expected, refused, failed = load_results([str(d)], tmp)
        buf = __import__("io").StringIO()
        n = compare(states_json, logs, expected, refused, failed, out=buf)
    text = buf.getvalue()
    print(text)
    want = f"FINDING {victim}: 0:rax=0; 1:rax=0; observed 7 times"
    want2 = f"FINDING {victim2}: 0:X0=0; 1:X5=0; t={{1,2}}; observed 3 times"
    want3 = f"FINDING {victim3}: 0:X2=2; 0:X3=0; observed 5 times; Kraken allows; aarch64-pair forbids"
    want4 = f"FINDING {victim4}: "
    ok = (n == 4 and want in text and want2 in text and want3 in text and want4 in text and "Kraken no prediction" in text
          and f"{dropped}: no result in the logs" in text and "CAS16+cmpxchg16bs" in text)
    print(f"SELFTEST {'PASS' if ok else 'FAIL'}: {len(tests) - 1} synthetic tests (x86-64 and AArch64, WeakCore's "
          "suites included), 4 injected forbidden states (2 Kraken, 1 .cat only, 1 in a test Kraken rejects), 1 test left out")
    return 0 if ok else 1


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("results", nargs="*")
    ap.add_argument("--states", action="append",
                    help="Kraken states (repeatable); default kraken_states.json and, if present, kraken_states_split.json")
    ap.add_argument("--selftest", action="store_true")
    args = ap.parse_args()
    paths = args.states or [str(DEFAULT_STATES)] + [str(q) for q in [DEFAULT_STATES.with_name("kraken_states_split.json")] if q.exists()]
    states_json = {"tests": {}}
    for sp in paths:
        states_json["tests"].update(json.loads(pathlib.Path(sp).read_text())["tests"])
    if args.selftest:
        return selftest(states_json)
    if not args.results:
        ap.error("no results given")
    with tempfile.TemporaryDirectory() as tmp:
        logs, expected, refused, failed = load_results(args.results, tmp)
        n = compare(states_json, logs, expected, refused, failed)
    return 1 if n else 0


if __name__ == "__main__":
    sys.exit(main())
