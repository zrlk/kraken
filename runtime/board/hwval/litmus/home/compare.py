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
Exit status: 1 if list (1) has a finding, or if (5) has a gap, else 0.
 (5) POSITIVE CONTROLS, keyed on the result's KIT file (CONTROLS below): the
     x86-64 kits (x86_64-linux, x86_64-linux-extra) run SB, SB+mfences, MP, R and 2+2W
     of corpus/x86_64; the AArch64 kit (arm64) runs SB, MP, R and 2+2W of
     corpus/aarch64. Every state Kraken allows for each control test (read from the
     states file) must have been observed: on x86-64 that is SB's and R's TSO-relaxed
     outcome and the others' TSO states; on AArch64 the weak outcomes too. A KIT with
     controls whose result is missing a control, a result with no KIT file, a KIT
     name in neither CONTROLS nor NO_CONTROLS, or no result directory at all (bare log
     files) is a gap. The extra AArch64 kits (arm64-extra, arm64-deps) run the arm64 kit's
     four controls too. NO_CONTROLS kits print "not applicable" (none at present). A control state never observed means the run did not show
     that the harness can see weak or overlapping behaviour, so a "0 findings" result
     would not mean anything: the run FAILS (the condition under which these kits'
     own synchronisation is exempt from the runtime's ordering rules).

Rule-H separating tests (the misaligned-access tests of ../../litmus-extra, whose
entries in kraken_states_split.json carry a "ruleh" record) are labelled "rule-H
separating" and listed in (4) with the hardware's outcome: completed, torn (a state
Kraken's one-event states do not have) or SIGBUS. Under rule H (Kraken's single-copy
atomicity shaped per ISA) each test is either "one event" on this machine's row, where a
torn value or a SIGBUS is a finding, or "fault", where Kraken stops the program and
claims nothing, so a torn value or a SIGBUS is information, not a finding. The row is
x86 for x86-64, and lse2 or base for AArch64, read from the results' machine record
(the cpuinfo feature uscat = FEAT_LSE2). Kraken's own verdicts from a rule-H build are
used when the record has them ("kraken_h"); until then it says "pending H", and a
torn value or SIGBUS is a finding on every row (against the Kraken binary that
produced the states, which makes every access one event): it becomes information
only when Kraken H's recorded verdict for the row is a fault.

States are compared as sets of `location=value` entries, as litmus_tests.py
compares Kraken with herd: litmus7's `[x]` is read as `x`, values as integers
(decimal or 0x hex; a negative value as 64-bit two's complement; 128-bit
values are kept whole). A hardware state that misses only
because of a value's width (equal modulo 2^32) or whose locations differ from
Kraken's is still listed in (1), with a note, never dropped.

Address-valued observables (Kraken's states name a location, e.g. `[top]=n`) are
compared by name: the kit prints them by location name (litmus7's pretty_addr). A
value that is no location's start (the kit prints `?unmapped`; older kits printed
a raw number) cannot be compared: such a state is listed as "unmapped address",
counted, and is not a finding. An __int128 location printed by a kit that keeps
only its low 64 bits (a litmus7 7.58 kit without gen_kits.py's int128 fix: its
MANIFEST.json does not list the test in "int128_full") is compared modulo 2^64,
with a note.

A test whose entry has "kraken_alt" (the kit-local probes, gen/probe_states.py: the
states of a second Kraken build, such as one with a pending model change) is compared
with the first build's states as usual; each of its findings is noted with whether
the second build allows that state.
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
EXIT_NOTES = {"124": " (watchdog timeout)",
              "77": " (SIGBUS: x86-64 split lock stopped by the kernel, or an AArch64 alignment fault)"}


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


def machine_features(d):
    """-> the CPU feature names of a results directory's machine record (AArch64
    "Features", x86 "flags"), or None if it has none."""
    for f in (d / "machine" / "cpuinfo.txt", d / "machine" / "cpuinfo_model_flags.txt"):
        if f.is_file():
            for line in f.read_text(errors="replace").splitlines():
                m = re.match(r"^\s*(?:\d+\s+)?(Features|flags)\s*:(.*)$", line)
                if m:
                    return set(m.group(2).split())
    return None


def ruleh_row(test, res):
    """-> (the rule-H row of this machine for a test, why); AArch64: lse2 if the machine
    has uscat (FEAT_LSE2), base if its features lack it, unknown without a machine record."""
    if test.startswith(("split/", "ruleh-x86/")):
        return "x86", "x86-64"
    feats = res.get("features")
    if feats is None:
        return None, "no machine record: FEAT_LSE2 unknown"
    return ("lse2", "uscat in cpuinfo") if "uscat" in feats else ("base", "no uscat in cpuinfo")


STU = "fault (strict until tested)"   # as litmus-extra/gen/gen_extra.py


def ruleh_outcome(test, k, res, widths):
    """One rule-H separating test -> (kind, verdict, line, finding states): kind is
    "finding" or "info"; the states are the torn ones (for a finding)."""
    rh = k["ruleh"]
    row, why = ruleh_row(test, res)
    rows = [row] if row else sorted(rh["h"])
    verdicts = {rh["h"][r] for r in rows}
    verdict = verdicts.pop() if len(verdicts) == 1 else "one event or fault (row unknown)"
    kh = rh.get("kraken_h", "pending H")
    h_known = isinstance(kh, dict) and row in kh
    if h_known:
        got = "fault" if "fault" in kh[row] else "one event"
        if got == "fault" and verdict == STU:
            got = STU
        kh_text = f"Kraken H ({kh.get('kraken_rev', '?')[:8]}): {got}" + ("" if got == verdict else f" (the spec says {verdict})")
        verdict = got
        allowed_src = kh[row].get("states") or k["states"]
    else:
        kh_text = "Kraken H: pending H"
        allowed_src = k["states"]
    allowed = {renorm(norm_state(s), widths) for s in allowed_src}
    sigbus = bool(res.get("error") and res["error"].startswith("exit status 77"))
    observed = collections.Counter()
    for st, n in res["states"].items():
        observed[renorm(st, widths)] += n
    torn = {st: n for st, n in observed.items() if st not in allowed}
    if sigbus:
        outcome = "SIGBUS" + (f" after {sum(observed.values())} iterations" if observed else "")
    elif torn:
        outcome = f"torn ({sum(torn.values())} of {sum(observed.values())}: " + " | ".join(
            f"{show(st)} x{n}" for st, n in sorted(torn.items(), key=lambda sc: show(sc[0]))[:4]) + ")"
    elif observed:
        outcome = f"completed, never torn ({sum(observed.values())} iterations)"
        if verdict == STU:
            outcome += "; Kraken stricter, evidence for loosening"
    else:
        outcome = "no histogram: " + (res.get("error") or "did not run")
    # until a rule-H build's verdict is recorded, the states are those of the Kraken binary
    # that produced them (base: every access one event), so a tear or SIGBUS is a finding
    # against it on every row; with Kraken H's verdict, only on a one-event row
    # on a strict-until-tested row a torn value is a finding even under H (it would rule
    # out loosening); a SIGBUS or an untorn completion is information
    bad = (bool(sigbus or torn) and (verdict == "one event" or not h_known)) or (bool(torn) and verdict == STU)
    line = (f"{test}: {outcome}; row {row or '?'} ({why}): {verdict} under H; {kh_text}; "
            f"natural: {rh.get('natural', '?')}; Kraken today (base): one event"
            + ("; a finding against the Kraken that produced the states (base), information once Kraken H "
               "(a rule-H build) says fault" if bad and verdict == "fault" else "")
            + ("; a torn value on a strict-until-tested row: a finding (against base now, and against "
               "loosening the rule)" if torn and verdict == STU else "")
            + ("; a finding against the Kraken that produced the states (base), information once Kraken H "
               "(a rule-H build) says fault" if sigbus and verdict == STU and not h_known else "")
            + f"; separates: {rh.get('separates', '')}")
    return ("finding" if bad else "info"), verdict, line, (torn if torn else ({frozenset([("SIGBUS", 1)]): 1} if sigbus else {}))


UNMAPPED = "?unmapped"


def observed_for(test, res, state_lists, extra):
    """The observed states of a test result, normalized for comparison with the
    states in state_lists (Kraken's, a model's). -> (widths, Counter of states).
    States with an address value that names no location go to extra["unmapped"]
    (not compared); a result whose __int128 values hold only their low 64 bits
    (res["low64"]) is compared modulo 2^64 and noted in extra["low64"]."""
    widths = obs_widths(test)
    shown = {o for st in res["states"] for o, _ in st}
    if res.get("low64") and any(widths.get(o) == 16 for o in shown):
        widths = {o: 8 if b == 16 else b for o, b in widths.items()}
        extra["low64"].append(test)
    # observables that some allowed state gives an address (a location name): the
    # integers (0 = null) they may hold besides names
    allowed = [norm_state(s) for states in state_lists for s in states]
    addr = {o for st in allowed for o, v in st if isinstance(v, str)}
    sym = {o: {v for st in allowed for a, v in st if a == o and isinstance(v, int)} for o in addr}
    observed, unmapped = collections.Counter(), collections.Counter()
    for st, n in res["states"].items():
        st = renorm(st, widths)
        bad = any(v == UNMAPPED or (o in sym and isinstance(v, int) and v not in sym[o]) for o, v in st)
        (unmapped if bad else observed)[st] += n
    if unmapped:
        extra["unmapped"].append((test, unmapped))
    return widths, observed


def print_extra(extra, p):
    """The unmapped-address and low-64-bit lines of observed_for's extra."""
    um = extra["unmapped"]
    if um:
        p(f"  unmapped address (not findings: a value that is no location's start, so not comparable): "
          f"{sum(len(c) for _, c in um)} states, {sum(sum(c.values()) for _, c in um)} times, in {len(um)} tests")
        for test, c in um:
            ex = max(c.items(), key=lambda sc: sc[1])
            p(f"    {test}: {len(c)} states, {sum(c.values())} times; most frequent: {show(ex[0])} x{ex[1]}")
    for test in sorted(set(extra["low64"])):
        p(f"  low 64 bits only: {test}: this kit printed only the low 64 bits of its __int128 values "
          "(litmus7's 64-bit outcomes), so its states are compared modulo 2^64")


X86_CONTROLS = ["corpus/x86_64/SB.litmus", "corpus/x86_64/SB+mfences.litmus", "corpus/x86_64/MP.litmus",
                "corpus/x86_64/R.litmus", "corpus/x86_64/2+2W.litmus"]
# (5): the control tests per kit (the KIT file of a result). corpus/aarch64/LB is left out: its
# load-buffering outcome is allowed but has not been seen on the cores we have (0xd80).
A64_CONTROLS = ["corpus/aarch64/SB.litmus", "corpus/aarch64/MP.litmus", "corpus/aarch64/R.litmus",
                "corpus/aarch64/2+2W.litmus"]
# arm64-extra runs them in its own harness (litmus-extra/gen/gen_extra.py CONTROLS_A64), arm64-deps
# in litmus7's (litmus-extra/gen/deps_gen.py).
CONTROLS = {"x86_64-linux": X86_CONTROLS, "x86_64-linux-extra": X86_CONTROLS,
            "arm64": A64_CONTROLS, "arm64-extra": A64_CONTROLS, "arm64-deps": A64_CONTROLS}
# Kits with no control: none. (5) would print "not applicable" for one; any other KIT name is a gap.
NO_CONTROLS = set()


def load_results(paths, tmp, info=None):
    """-> (logs {test: result}, expected tests or None, refused {test: reason}, build failures [corpus/test]).
    info, when given, is a dict that gets "kits": the KIT file of each result directory (None: no KIT file)."""
    logs = {}
    expected = None
    refused = {}
    failed = []
    full128 = set()
    litmus7_kit = False   # a gen_kits.py kit: litmus7 7.58 prints __int128 values' low half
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
                litmus7_kit = "litmus7_version" in m
                for c in m["corpora"].values():
                    expected |= set(c["tests"])
                    refused.update(c["refused"])
                    full128 |= set(c.get("int128_full", []))
            for f in ("build_FAILED.txt", "FAILED.txt"):
                if (p / f).exists():
                    failed = [l.split()[0] for l in (p / f).read_text().splitlines() if l.strip()]
                    break
            if info is not None:
                kit = p / "KIT"
                info.setdefault("kits", []).append(kit.read_text().strip() if kit.is_file() else None)
            feats = machine_features(p)
            for f in sorted((p / "logs").glob("*.log") if (p / "logs").is_dir() else p.glob("*.log")):
                got = parse_log(f.read_text(errors="replace"), str(f.name))
                for t, r in got.items():
                    r["features"] = feats
                    r["low64"] = litmus7_kit and t not in full128
                logs.update(got)
        else:
            logs.update(parse_log(p.read_text(errors="replace"), p.name))
    return logs, expected, refused, failed


def compare_with_cat(test, k, cat, res, findings, counters, extra):
    """One test with both Kraken's states (possibly none) and a .cat model's: appends a
    finding for every observed state that either forbids, saying which; counts the
    states that both allow and were never observed."""
    allowed_total, allowed_unseen, allowed_unseen_tests, corpus = counters
    widths, observed = observed_for(test, res, [k.get("states") or [], cat.get("states") or []], extra)
    kr = {renorm(norm_state(s), widths) for s in k["states"]} if k.get("states") else None
    ca = {renorm(norm_state(s), widths) for s in cat["states"]} if cat.get("states") else None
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
    ruleh = []
    extra = {"unmapped": [], "low64": []}
    compared = 0
    for test in sorted(set(logs) | (expected or set())):
        res = logs.get(test)
        corpus = os.path.dirname(test)
        k = kraken.get(test)
        if k and k.get("ruleh") and k.get("states") and res is not None and (
                res["histogram"] or (res.get("error") or "").startswith("exit status 77")):
            compared += 1
            kind, verdict, line, bad = ruleh_outcome(test, k, res, obs_widths(test))
            ruleh.append((kind, line))
            for st, n in bad.items() if kind == "finding" else ():
                findings.append((test, st, n, k.get("verdict"), len(k["states"]),
                                 f"rule-H separating: {verdict} under H on this machine's row"
                                 + ("; Kraken H pending, so a finding against base"
                                    if verdict != "one event" and "Kraken H: pending H" in line else "")))
            continue
        if res is None or not res["histogram"]:
            if test in refused:
                why = "refused by litmus7: " + refused[test]
            elif res is None:
                why = "no result in the logs"
            else:
                why = res["error"] or "no histogram in the log (crashed or not built?)"
            not_run.append((test, why))
            continue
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
        if cat is not None:
            compare_with_cat(test, k, cat, res, findings,
                             (allowed_total, allowed_unseen, allowed_unseen_tests, corpus), extra)
            continue
        widths, observed = observed_for(test, res, [k["states"]], extra)
        allowed = {renorm(norm_state(s), widths) for s in k["states"]}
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
            alt = k.get("kraken_alt")
            if alt and alt.get("verdict"):
                ok = st in {renorm(norm_state(s), widths) for s in alt["states"]}
                note = "; ".join(x for x in (note, f"{'allowed' if ok else 'also forbidden'} by {alt['label']}") if x)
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
    print_extra(extra, p)
    p()
    p(f"(2) Kraken allows, never observed: {sum(allowed_unseen.values())} of {sum(allowed_total.values())} allowed states, "
      f"in {sum(allowed_unseen_tests.values())} tests")
    for c in sorted(allowed_total):
        p(f"  {c}: {allowed_unseen[c]} of {allowed_total[c]} states, {allowed_unseen_tests[c]} tests")
    p()
    p(f"(3) tests that did not run: {len(not_run)}")
    for test, why in sorted(not_run):
        p(f"  {test}: {why}")
    if ruleh:
        p()
        p(f"(4) RULE-H SEPARATING TESTS: {len(ruleh)} ({sum(k == 'finding' for k, _ in ruleh)} with findings, listed in (1) "
          "too; while Kraken H is pending every tear or SIGBUS is a finding against base; once a rule-H build "
          "says fault for the row, it is information)")
        for kind, line in ruleh:
            p(f"  {'FINDING ' if kind == 'finding' else ''}rule-H separating {line}")
    return len(findings)


def kit_controls(kits):
    """(5): -> (control tests, gaps, not-applicable kits) for the KIT names of the results: the union
    of their controls. No result directory at all, a result with no KIT file, or a KIT that is in
    neither CONTROLS nor NO_CONTROLS is a gap: the gate cannot be skipped by leaving the file out,
    renaming the kit or giving bare log files."""
    tests, gaps, na = [], [], []
    if not kits:
        gaps.append(("KIT", "no result directory with a KIT file was given, so the controls are unknown"))
    for k in kits:
        if k is None:
            gaps.append(("KIT", "a result directory has no KIT file, so its controls are unknown"))
        elif k in NO_CONTROLS:
            na.append(k)
        elif k not in CONTROLS:
            gaps.append(("KIT", f"unknown kit {k!r}: neither CONTROLS nor NO_CONTROLS names it"))
        for t in CONTROLS.get(k, []):
            if t not in tests:
                tests.append(t)
    return tests, gaps, na


def control_gaps(states_json, logs, controls):
    """(5): -> [(test, why)] for each control test that did not run or left a Kraken-allowed state unobserved."""
    gaps = []
    for test in controls:
        k = states_json["tests"].get(test)
        res = logs.get(test)
        if not k or not k.get("states"):
            gaps.append((test, "no Kraken states for the control"))
            continue
        if res is None or not res["histogram"]:
            gaps.append((test, "the control did not run"))
            continue
        widths, observed = observed_for(test, res, [k["states"]], {"unmapped": [], "low64": []})
        unseen = {renorm(norm_state(s), widths) for s in k["states"]} - set(observed)
        if unseen:
            gaps.append((test, "allowed but never observed: " + " | ".join(sorted(show(s) for s in unseen))))
    return gaps


def print_controls(controls, gaps, out=sys.stdout):
    print(f"\n(5) POSITIVE CONTROLS: {len(set(controls) - {t for t, _ in gaps})} of {len(controls)} controls "
          "showed every allowed state" + ("; RUN FAILS (no evidence the harness can see weak behaviour)" if gaps else ""),
          file=out)
    for test, why in gaps:
        print(f"  CONTROL GAP {test}: {why}", file=out)


def selftest_controls(states_json):
    """(5): synthetic results per kit. Each kit's full control set passes; x86 SB without its relaxed
    state, x86 R not run, and AArch64 MP without its weak state each fail on exactly that control;
    a result with no KIT file fails; arm64-extra and arm64-deps pass with their four and fail
    with SB's weak state missing; a result with none of its controls fails on all four."""
    kraken = states_json["tests"]
    if not all(kraken.get(t, {}).get("states") for ts in CONTROLS.values() for t in ts):
        print("SELFTEST CONTROLS FAIL: a control has no Kraken states")
        return False

    def gaps_for(kit, drop_state=None, drop_test=None):
        tests = CONTROLS.get(kit, X86_CONTROLS)
        lines = []
        for t in tests:
            if t == drop_test or drop_test == "*all*":
                continue
            sts = [s for s in kraken[t]["states"] if (t, tuple(s)) != drop_state]
            lines += [f"% Results for {t} %", f"Test {pathlib.Path(t).stem} Allowed", f"Histogram ({len(sts)} states)"]
            for i, s in enumerate(sts):
                ents = [("[" + e.split("=")[0] + "]=" + e.split("=")[1])
                        if ":" not in e.split("=")[0] and not e.startswith("[") else e for e in s]
                lines.append(f"{1000 + i:<6}:>" + "; ".join(ents) + ";")
            lines += ["Ok", ""]
        with tempfile.TemporaryDirectory() as tmp:
            d = pathlib.Path(tmp) / "r"
            (d / "logs").mkdir(parents=True)
            (d / "logs/synthetic.log").write_text("\n".join(lines) + "\n")
            (d / "MANIFEST.json").write_text(json.dumps({"corpora": {"c": {"tests": tests, "refused": {}}}}))
            if kit is not None:
                (d / "KIT").write_text(kit + "\n")
            info = {}
            logs, _, _, _ = load_results([str(d)], tmp, info)
        ctl, gaps, na = kit_controls(info["kits"])
        return ctl, gaps + control_gaps(states_json, logs, ctl), na

    sb, r_, mp = "corpus/x86_64/SB.litmus", "corpus/x86_64/R.litmus", "corpus/aarch64/MP.litmus"
    mp_weak = next((tuple(s) for s in kraken[mp]["states"] if s[0].endswith("=1") and s[1].endswith("=0")), None)
    sb64 = "corpus/aarch64/SB.litmus"
    sb64_weak = next((tuple(s) for s in kraken[sb64]["states"] if all(e.endswith("=0") for e in s)), None)
    res = {
        "x86 full": gaps_for("x86_64-linux-extra"),
        "x86 main full": gaps_for("x86_64-linux"),
        "a64 full": gaps_for("arm64"),
        "x86 SB no relaxed": gaps_for("x86_64-linux", drop_state=(sb, ("0:rax=0", "1:rax=0"))),
        "x86 R not run": gaps_for("x86_64-linux-extra", drop_test=r_),
        "a64 MP no weak": gaps_for("arm64", drop_state=(mp, mp_weak)),
        "no KIT": gaps_for(None),
        "arm64-extra": gaps_for("arm64-extra"),
        "arm64-deps": gaps_for("arm64-deps"),
        "a64x SB no weak": gaps_for("arm64-extra", drop_state=(sb64, sb64_weak)),
        "a64d SB no weak": gaps_for("arm64-deps", drop_state=(sb64, sb64_weak)),
        "a64x none run": gaps_for("arm64-extra", drop_test="*all*"),
        "unknown KIT": gaps_for("x86_64-linux-v2"),
    }
    bare = kit_controls([])
    g = {k: [t for t, _ in v[1]] for k, v in res.items()}
    ok = (g["x86 full"] == [] and g["x86 main full"] == [] and g["a64 full"] == [] and g["x86 SB no relaxed"] == [sb]
          and g["x86 R not run"] == [r_] and mp_weak is not None and g["a64 MP no weak"] == [mp]
          and g["no KIT"] == ["KIT"] and res["arm64-extra"][0] == A64_CONTROLS and g["arm64-extra"] == []
          and g["arm64-deps"] == [] and res["arm64-extra"][2] == [] and res["arm64-deps"][2] == []
          and sb64_weak is not None and g["a64x SB no weak"] == [sb64] and g["a64d SB no weak"] == [sb64]
          and g["a64x none run"] == A64_CONTROLS and g["unknown KIT"] == ["KIT"]
          and [t for t, _ in bare[1]] == ["KIT"])
    print(f"SELFTEST CONTROLS {'PASS' if ok else 'FAIL'}: " + "; ".join(f"{k} -> {v}" for k, v in g.items())
          + f"; not applicable {res['arm64-extra'][2] + res['arm64-deps'][2]}; bare logs (no KIT) -> {[t for t, _ in bare[1]]}")
    return ok


def selftest(states_json):
    """A synthetic result from Kraken's own states for both kits' main corpora and
    WeakCore's suites, one test left out, one forbidden state injected for each ISA,
    and, in WeakCore's tests, one state only the .cat model forbids and one in a test
    Kraken rejects: compare must report exactly these four."""
    kraken = states_json["tests"]
    tests = sorted(t for t, r in kraken.items() if r.get("states") and (
        t.startswith(("corpus/x86_64/", "generated/x86_64/", "corpus/x86_64-nt/", "corpus/aarch64/",
                      "generated/aarch64/", "corpus/lowering/aarch64/", "weakcore/", "probe/"))))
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
    # probes with a second Kraken build ("kraken_alt", given here to two probes Kraken forbids
    # the state of): it allows the first state, forbids the second
    victim5 = "probe/wb/MP+dmb.st+addr.litmus"
    victim6 = "probe/dsbst/SB+dsb.sts.litmus"
    alt_label = "a second Kraken build (selftest)"
    states_json = dict(states_json, tests=dict(states_json["tests"]))
    kraken = states_json["tests"]
    for t, extra in ((victim5, [["1:X0=1", "1:X4=0"]]), (victim6, [])):
        if t in kraken:
            kraken[t] = dict(kraken[t], kraken_alt={"label": alt_label, "states": kraken[t]["states"] + extra,
                                                     "verdict": "Sometimes" if extra else kraken[t]["verdict"]})
    assert all(t in tests for t in (victim, victim2, dropped, victim5, victim6)), "self-test needs its tests in the states file"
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
        if t == victim5:
            lines.append("6     *>1:X0=1; 1:X4=0;")
        if t == victim6:
            lines.append("2     *>0:X3=0; 1:X3=0;")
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
    alt = alt_label
    want5 = f"FINDING {victim5}: 1:X0=1; 1:X4=0; observed 6 times; Kraken allows 3 states (verdict Never) [allowed by {alt}]"
    want6 = f"FINDING {victim6}: 0:X3=0; 1:X3=0; observed 2 times; Kraken allows 3 states (verdict Never) [also forbidden by {alt}]"
    ok = (n == 6 and want in text and want2 in text and want3 in text and want4 in text and want5 in text and want6 in text
          and "Kraken no prediction" in text
          and f"{dropped}: no result in the logs" in text and "CAS16+cmpxchg16bs" in text)
    print(f"SELFTEST {'PASS' if ok else 'FAIL'}: {len(tests) - 1} synthetic tests (x86-64 and AArch64, WeakCore's "
          "suites and the probes included), 6 injected forbidden states (2 Kraken, 1 .cat only, 1 in a test Kraken rejects, "
          "2 in probes with a second Kraken build: one it allows, one it forbids), 1 test left out")
    ok2 = selftest_ruleh(states_json)
    ok3 = selftest_controls(states_json)
    return 0 if ok and ok2 and ok3 else 1


def selftest_ruleh(states_json):
    """The rule-H separating tests, on a synthetic AArch64 machine with FEAT_LSE2 and an x86
    one: Kraken's states for each, plus a torn value or a SIGBUS injected on one-event, fault
    and strict-until-tested rows. Once Kraken H is recorded, only a tear or SIGBUS on a
    one-event row and a tear on a strict-until-tested row may be findings."""
    kraken = states_json["tests"]
    rh = sorted(t for t, r in kraken.items() if r.get("ruleh") and r.get("states"))
    if not rh:
        print("SELFTEST rule-H: no rule-H tests in the states files")
        return False
    ok_pending = selftest_ruleh_phase(states_json, rh, pending=True)
    # the same with Kraken H filled in from the spec (fault rows fault, one-event rows keep the states)
    filled = {"tests": {}}
    for t, r in kraken.items():
        r = dict(r)
        if r.get("ruleh"):
            r["ruleh"] = dict(r["ruleh"], kraken_h=dict(
                {row: ({"fault": "synthetic"} if "fault" in v else {"states": r["states"], "verdict": r.get("verdict")})
                 for row, v in r["ruleh"]["h"].items()}, kraken_rev="selftest"))
        filled["tests"][t] = r
    ok_filled = selftest_ruleh_phase(filled, rh, pending=False)
    print(f"SELFTEST rule-H {'PASS' if ok_pending and ok_filled else 'FAIL'}: {len(rh)} rule-H separating tests on an x86 "
          "and an LSE2 AArch64 machine, 8 torn/SIGBUS injections: Kraken H pending, all 8 are findings (against base); "
          "Kraken H recorded, 3 are findings (a tear on a one-event row, two tears on strict-until-tested rows) and "
          "5 information (on fault rows, and SIGBUS on strict-until-tested rows); an untorn strict-until-tested "
          "test is reported as evidence for loosening")
    return ok_pending and ok_filled


def selftest_ruleh_phase(states_json, rh, pending):
    kraken = states_json["tests"]
    inject = {   # test -> (injection, finding expected once Kraken H is recorded)
        "split/U4o2+movs.litmus": ("torn", True),                       # x86 one event
        "ruleh-x86/H-x86-U4o6+movs.litmus": ("torn", False),           # x86 fault
        "ruleh-x86/H-x86-L8o60+2W.litmus": ("sigbus", False),          # split lock: fault
        "ruleh-a64/H-a64-LDAR8o4+stlr+ldar.litmus": ("torn", True),    # lse2 strict until tested: a tear
        "ruleh-a64/H-a64-LDADD8o4+2W.litmus": ("torn", True),          # lse2 strict until tested: a tear
        "ruleh-a64/H-a64-SWP8o4+2W.litmus": ("sigbus", False),         # lse2 strict until tested: SIGBUS
        "ruleh-a64/H-a64-LDXR8o4+loop.litmus": ("sigbus", False),      # exclusive: fault
        "ruleh-a64/H-a64-U8o12+str+ldr.litmus": ("torn", False),       # crosses 16: fault
    }
    if not all(t in rh for t in inject):
        print(f"SELFTEST rule-H FAIL: missing {[t for t in inject if t not in rh]}")
        return False
    with tempfile.TemporaryDirectory() as tmp:
        dirs = []
        for arch, feats in (("x86", "flags\t\t: fpu sse2 cx16"), ("a64", "Features\t: fp asimd atomics lrcpc uscat")):
            d = pathlib.Path(tmp) / arch
            (d / "logs").mkdir(parents=True)
            (d / "machine").mkdir()
            (d / "machine/cpuinfo.txt").write_text(feats + "\n")
            mine = [t for t in rh if t.startswith(("split/", "ruleh-x86/")) == (arch == "x86")]
            lines = []
            for t in mine:
                r = kraken[t]
                lines += [f"% Results for {t} %", f"Test {r['name']} Allowed", f"Histogram ({len(r['states'])} states)"]
                for i, st in enumerate(r["states"]):
                    lines.append(f"{1000 + i:<6}:>" + "; ".join(
                        ("[" + e.split("=")[0] + "]=" + e.split("=")[1])
                        if ":" not in e.split("=")[0] and not e.startswith("[") else e for e in st) + ";")
                how = inject.get(t, (None,))[0]
                if how == "torn":
                    lines.append("9     *>" + "; ".join(e.split("=")[0] + "=0x1234" for e in r["states"][0]) + ";")
                lines += ["Ok", "", f"Observation {r['name']} Sometimes 1 1", ""]
                if how == "sigbus":
                    lines += ["Harness: SIGBUS (x86-64: split_lock_detect stopped a split lock; AArch64: an alignment fault)",
                              f"KIT: {r['name']}.exe exit status 77"]
            (d / "logs/synthetic.log").write_text("\n".join(lines) + "\n")
            (d / "MANIFEST.json").write_text(json.dumps({"corpora": {"x": {"tests": mine, "refused": {}}}}))
            dirs.append(str(d))
        logs, expected, refused, failed = load_results(dirs, tmp)
        buf = __import__("io").StringIO()
        n = compare(states_json, logs, expected, refused, failed, out=buf)
    text = buf.getvalue()
    print(text[text.index("(4) RULE-H"):] if "(4) RULE-H" in text else text)
    want_find = list(inject) if pending else [t for t, (_, f) in inject.items() if f]
    ok = (all(f"FINDING rule-H separating {t}:" in text for t in want_find)
          and not any(f"FINDING rule-H separating {t}:" in text for t in inject if t not in want_find)
          and text.count("FINDING rule-H separating") == len(want_find)
          and n == sum(1 for t in want_find) and "(3) tests that did not run: 0" in text
          and all(f"rule-H separating {t}: SIGBUS" in text for t, (h, _) in inject.items() if h == "sigbus")
          and (pending or "rule-H separating ruleh-a64/H-a64-CASAL8o4+2W.litmus: completed, never torn "
               in text and "Kraken stricter, evidence for loosening" in text))
    print(f"  phase {'Kraken H pending' if pending else 'Kraken H recorded'}: {'ok' if ok else 'FAIL'} "
          f"({len(want_find)} findings expected, {n} reported)")
    return ok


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
        info = {}
        logs, expected, refused, failed = load_results(args.results, tmp, info)
        n = compare(states_json, logs, expected, refused, failed)
    ctl, gaps, na = kit_controls(info.get("kits", []))
    gaps += control_gaps(states_json, logs, ctl)
    if ctl or gaps:
        print_controls(ctl, gaps)
    for k in na:
        print(f"\n(5) POSITIVE CONTROLS: not applicable to kit {k} (no control in that kit yet)")
    return 1 if n or gaps else 0


if __name__ == "__main__":
    sys.exit(main())
