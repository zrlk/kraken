#!/usr/bin/env python3
"""Step 1 of the hardware validation: reruns Kraken's litmus comparison
(`Kraken/Litmus/litmus_tests.py`) on every corpus of the table in
`Kraken/Litmus/KNOWN_GAPS.md`, with the options its notes give, and saves
Kraken's own final states per test for the hardware comparison (`compare.py`).

Usage:
  kraken_states.py --kraken-tree TREE --out DIR [--jobs N] [--only ROW...] [--keep-probe FILE] [--lake LAKE]

TREE is the Kraken checkout whose Kraken/Litmus/litmus_tests.py, KNOWN_GAPS.md and
.lake/build/bin/krakenlitmus_{x64,aarch64} are used. Its HEAD and the Kraken/ subtree id are
recorded; kraken_pin refuses (exit 1) a TREE with changes against HEAD, or binaries that
`lake build --no-build` reports as not up to date with it (this starts lake, which loads
the whole Kraken workspace). --keep-probe FILE carries the probe/ entries and the
"probe" meta note over from FILE (probe_states.py writes those, not this script).
--herd HERD7 (the pinned herd, see ../home/catcheck/herd_states.py) adds the WeakCore pass to the
weakcore/<suite>/<test> rows: the binary named with its md5 and the tree's revision, an x86
cmpxchg test run as a twin with the operands in AT&T order (WeakCore writes them in herd's
order), and "cat": WeakCore's expected verdict and the pinned herd's states for the suite's
model. Without --herd the weakcore rows keep litmus_tests.py's records.

Each row runs `litmus_tests.py -v` in-process (so its counts are exactly the
script's), and the `krakenlitmus_<isa>` report of every test is captured as it
runs. Writes, in DIR (default docs/validation/litmus):
  step1.log            every row's verbose output, then per-row and total counts
                       against the table
  kraken_states.json   test -> Kraken's allowed final states (each a sorted
                       list of `obs=value`), the Observation verdict word,
                       litmus_tests.py's status, the row and the options
  rows/<row>.log       one row's output
No run time is recorded in kraken_states.json (only the logs show timing), so a run at the
same revision writes the same file; compare.py refuses a states file whose records carry one.
Rows marked `extra` are directories outside the table (hand-written or open
tests that the hardware kits also run); they are counted separately.
"""
import argparse
import concurrent.futures
import contextlib
import io
import json
import os
import pathlib
import re
import subprocess
import sys
import time

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import kraken_pin  # noqa: E402  (the Kraken tree: rev, clean, binaries up to date)

# The Kraken tree (--kraken-tree); a row child gets it from the environment.
ROOT = pathlib.Path(os.environ.get("KRAKEN_STATES_TREE", "/nonexistent")).resolve()
LITMUS = ROOT / "Kraken/Litmus"

WC = "../../WeakCore/litmus/"   # relative to LITMUS


def key_of(rel):
    """A test's key: its path under Kraken/Litmus, or weakcore/<suite>/<test>."""
    return "weakcore/" + rel[len(WC):] if rel.startswith(WC) else rel


# (row key as in the KNOWN_GAPS.md table, directories, litmus_tests.py options, in table)
ROWS = [
    ("corpus/aarch64", ["corpus/aarch64"], [], True),
    ("corpus/x86_64", ["corpus/x86_64"], ["--isa", "x64"], True),
    ("corpus/x86", ["corpus/x86"], ["--isa", "x64"], True),
    ("generated/aarch64", ["generated/aarch64"], [], True),
    ("generated/x86_64", ["generated/x86_64"], ["--isa", "x64"], True),
    ("corpus/x86_64-instructions", ["corpus/x86_64-instructions"], ["--isa", "x64"], True),
    ("corpus/aarch64-instructions", ["corpus/aarch64-instructions"], ["--slow"], True),
    ("corpus/x86_64-vector", ["corpus/x86_64-vector"], ["--isa", "x64"], True),
    ("corpus/x86_64-nt", ["corpus/x86_64-nt", "corpus/x86_64-nt/hand"], ["--isa", "x64"], True),
    ("corpus/aarch64-views", ["corpus/aarch64-views"], [], True),
    ("corpus/aarch64-noret", ["corpus/aarch64-noret"], [], True),
    ("corpus/aarch64-pairs", ["corpus/aarch64-pairs"], [], True),
    ("corpus/aarch64-pairs/lse2", ["corpus/aarch64-pairs/lse2"], ["--lse2"], True),
    ("corpus/lowering/aarch64", ["corpus/lowering/aarch64"], [], True),
    ("corpus/lowering/x64", ["corpus/lowering/x64"], ["--isa", "x64"], True),
    ("corpus/lowering/aarch64/lse2", ["corpus/lowering/aarch64/lse2"], ["--lse2"], True),
    # outside the table: the kits run them too (the other `hand/` directories hold
    # copies of files of their parent directory, which the parent's row runs)
    ("corpus/aarch64-pairs/open", ["corpus/aarch64-pairs/open"], [], False),
    ("corpus/lowering/aarch64/lse2/open", ["corpus/lowering/aarch64/lse2/open"], ["--lse2"], False),
    # WeakCore's litmus suites (keys weakcore/<suite>/<test>); the LSE2 suites run on
    # Kraken's FEAT_LSE2 machine, as check-herd.sh checks them with aarch64-lse2.cat
    ("weakcore/aarch64", [WC + "aarch64"], [], False),
    ("weakcore/aarch64-acq", [WC + "aarch64-acq"], [], False),
    ("weakcore/aarch64-lse2", [WC + "aarch64-lse2"], ["--lse2"], False),
    ("weakcore/aarch64-pair", [WC + "aarch64-pair"], [], False),
    ("weakcore/aarch64-wide", [WC + "aarch64-wide"], ["--lse2"], False),
    ("weakcore/gen", [WC + "gen"], [], False),
    ("weakcore/x86_64", [WC + "x86_64"], ["--isa", "x64"], False),
    ("weakcore/gen-x86", [WC + "gen-x86"], ["--isa", "x64"], False),
]

SUMMARY_RE = re.compile(r"^(\d+) match, (\d+) mismatch, (\d+) unsupported(?:, (\d+) skipped \(slow\))?, of (\d+)", re.M)
ROW_RE = re.compile(r"^(match|MISMATCH|UNSUPPORTED|NO-ORACLE|BAD-SDM|SKIPPED)\s+(\S+)", re.M)


def table_counts():
    """-> {row key: (agree, mismatch, unsupported)} from KNOWN_GAPS.md's status table."""
    out = {}
    for line in (LITMUS / "KNOWN_GAPS.md").read_text().splitlines():
        m = re.match(r"^\| `([^`]+)`[^|]*\| (\d+) \| (\d+) \| (\d+) \|$", line)
        if m and m.group(1) not in out:
            out[m.group(1)] = tuple(int(g) for g in m.group(2, 3, 4))
    return out


def run_row(key, dirs, opts):
    """Runs one row in a child process (`--row`), -> (log text, {test: record})."""
    proc = subprocess.run([sys.executable, __file__, "--row", key], capture_output=True, text=True,
                          env=dict(os.environ, KRAKEN_STATES_TREE=str(ROOT), PYTHONDONTWRITEBYTECODE="1"))
    if proc.returncode not in (0, 1) or not proc.stdout.startswith("{"):
        raise SystemExit(f"kraken_states.py: row {key} failed:\n{proc.stdout[-2000:]}\n{proc.stderr[-4000:]}")
    data = json.loads(proc.stdout)
    return data["log"], data["tests"]


def rel(c):
    """A command argument with the repository's absolute path made repository-relative
    (no absolute or home paths in the committed states file)."""
    return rel_text(str(c))


def rel_text(text):
    return text.replace(str(ROOT) + os.sep, "")


def row_child(key):
    """In a child: runs litmus_tests.py on the row in-process, capturing Kraken's reports."""
    _, dirs, opts, _ = next(r for r in ROWS if r[0] == key)
    sys.dont_write_bytecode = True  # no __pycache__ under Kraken/ (trusted)
    sys.path.insert(0, str(LITMUS))
    import litmus_tests  # noqa: E402
    sys.setrecursionlimit(10000)
    captured = {}
    real_run = subprocess.run

    def run(cmd, *a, **kw):
        if isinstance(cmd, list) and cmd and os.path.basename(str(cmd[0])).startswith("krakenlitmus_"):
            f = key_of(os.path.relpath(os.path.abspath(cmd[-1]), LITMUS))
            t0 = time.time()
            try:
                proc = real_run(cmd, *a, **kw)
            except subprocess.TimeoutExpired:
                captured[f] = {"stdout": "", "timeout": True, "secs": time.time() - t0}
                raise
            captured[f] = {"stdout": proc.stdout, "timeout": False, "secs": round(time.time() - t0, 2),
                           "cmd": [os.path.basename(str(cmd[0]))] + [rel(c) for c in cmd[1:-1]]}
            return proc
        return real_run(cmd, *a, **kw)

    litmus_tests.subprocess.run = run
    sys.argv = ["litmus_tests.py"] + opts + ["-v"] + [str(LITMUS / d) for d in dirs]
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        rc = litmus_tests.main()
    log = buf.getvalue()
    status = {}
    for m in ROW_RE.finditer(log):
        status.setdefault(m.group(2), []).append(m.group(1))
    files = []
    for d in dirs:
        files += sorted(key_of(os.path.relpath(p, LITMUS)) for p in (LITMUS / d).glob("*.litmus"))
    tests = {}
    for f in files:
        base = os.path.basename(f)
        st = status.get(base, ["?"]).pop(0) if status.get(base) else "?"
        rec = {"row": key, "options": opts, "status": st, "states": [], "verdict": None, "name": None}
        cap = captured.get(f)
        if cap:
            rec["kraken_cmd"] = cap.get("cmd")
            if cap["timeout"]:
                rec["kraken_error"] = "timeout"
            parsed = litmus_tests.parse_report(cap["stdout"])
            if parsed:
                (name, (states, obs, _)), = parsed.items()
                rec["name"] = name
                rec["verdict"] = obs
                rec["states"] = sorted(sorted(s) for s in states)
                # rule H: Kraken refuses the test's access (it reports the fault and no
                # outcome); the row's status says so, so that no reader takes the empty
                # states for a mismatch or a crash
                fault = [l for l in cap["stdout"].split("\n") if l.startswith("Fault ")]
                if fault and not rec["states"]:
                    rec["kraken_error"] = fault[0].split(": ", 1)[-1]
                    rec["status"] = RULEH_FAULT
            elif not cap["timeout"]:
                rec["kraken_error"] = rel_text(cap["stdout"].strip().split("\n")[0] if cap["stdout"].strip() else "no output")
        else:
            rec["kraken_error"] = "not run"
        tests[f] = rec
    json.dump({"log": log, "rc": rc, "tests": tests}, sys.stdout)
    return 0


RULEH_FAULT = "rule-H fault (Kraken refuses the access; see kraken_error)"


# ---- the WeakCore pass ----------------------------------------------------------------------
WC_STATUS = 'kraken only (WeakCore suite; .cat verdict in "cat")'
WC_MODEL = {"aarch64": "aarch64-pair", "aarch64-acq": "aarch64-pair", "aarch64-pair": "aarch64-pair",
            "gen": "aarch64-pair", "aarch64-lse2": "aarch64-lse2", "aarch64-wide": "aarch64-lse2",
            "x86_64": "x86tso-mixed-rmw", "gen-x86": "x86tso-mixed-rmw"}
WC_TWIN = "cmpxchg operands in AT&T order (herd order in the test)"
HERD_ORDER_RE = re.compile(r"(cmpxchg[bwlq]?)\s+(\([^)]*\))\s*,\s*(%[a-z0-9]*)")
WEAKCORE_META = "weakcore/<suite>/<test> entries: WeakCore litmus suites at Kraken %s (inputs/weakcore); Kraken states from the binary named in each entry (fuel 64, --lse2 for aarch64-lse2 and aarch64-wide, x86 cmpxchg tests as an AT&T-order twin); \"cat\": the pinned herd7 7.58+1 9574394f states with our model (home/catcheck/herd_states.py) and the suite's expected.txt claim"


def weakcore_pass(tests, rev, herd):
    import hashlib
    import tempfile
    sys.path.insert(0, str(HERE.parent / "home" / "catcheck"))
    import herd_states  # noqa: E402
    models = herd_states.pin(herd)
    bins = {isa: ROOT / ".lake/build/bin" / ("krakenlitmus_" + isa) for isa in ("x64", "aarch64")}
    label = {isa: f"{b.name} md5 {hashlib.md5(b.read_bytes()).hexdigest()} (Kraken {rev[:8]})" for isa, b in bins.items()}
    expected = {}
    for k, rec in sorted(tests.items()):
        if not k.startswith("weakcore/"):
            continue
        suite, name = k.split("/")[1], k.split("/")[2]
        path = LITMUS / WC / suite / name
        if suite not in expected:
            expected[suite] = {}
            for line in (path.parent / "expected.txt").read_text().splitlines():
                f = line.split()
                if len(f) >= 3:
                    expected[suite][f[0]] = " ".join(f[1:3])
        isa = "x64" if "--isa" in rec["options"] else "aarch64"
        text = path.read_text()
        if isa == "x64" and HERD_ORDER_RE.search(text):
            with tempfile.TemporaryDirectory() as d:
                twin = pathlib.Path(d) / name
                twin.write_text(HERD_ORDER_RE.sub(r"\1 \3,\2", text))
                cmd = [str(bins[isa]), "-fuel", "64"] + (["-lse2"] if "--lse2" in rec["options"] else []) + [str(twin)]
                t0 = time.time()
                proc = subprocess.run(cmd, capture_output=True, text=True, timeout=600)
            sys.path.insert(0, str(LITMUS))
            import litmus_tests  # noqa: E402
            parsed = litmus_tests.parse_report(proc.stdout)
            if not parsed:
                raise SystemExit(f"kraken_states.py: {k}: the AT&T twin is not supported either: {proc.stdout[:200]}")
            (nm, (states, obs, _)), = parsed.items()
            rec.pop("kraken_error", None)
            rec.update(name=nm, verdict=obs, states=sorted(sorted(x) for x in states),
                       kraken_twin=WC_TWIN)
        rec["kraken_binary"] = label[isa]
        rec["status"] = "unsupported by Kraken" if "kraken_error" in rec else WC_STATUS
        model = WC_MODEL[suite]
        cat = herd_states.run_one(herd, models[model], path, 600)
        if "error" in cat:
            raise SystemExit(f"kraken_states.py: {k}: herd: {cat['error']}")
        rec["cat"] = {"expected": expected[suite].get(rec["name"] or name[:-len(".litmus")], "none"),
                      "model": model, "states": cat["states"], "verdict": cat["verdict"]}
        extra = sorted(set(cat) - {"states", "verdict", "loop", "twin"})
        if extra or cat.get("loop"):
            rec["cat"]["herd_notes"] = {x: cat[x] for x in extra + (["loop"] if cat.get("loop") else [])}
    print(f"WeakCore pass: {sum(1 for k in tests if k.startswith('weakcore/'))} entries")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--kraken-tree", help="the Kraken checkout (required except in a row child)")
    ap.add_argument("--out", help="directory for kraken_states.json, step1.log and rows/ (required)")
    ap.add_argument("--keep-probe", help="an existing kraken_states.json whose probe/ entries are carried over")
    ap.add_argument("--lake", default=kraken_pin.LAKE)
    ap.add_argument("--herd", help="the pinned herd7 (herd_states.py), for the WeakCore pass")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--only", nargs="*")
    ap.add_argument("--row", help=argparse.SUPPRESS)
    args = ap.parse_args()
    if args.row:
        return row_child(args.row)
    if not args.kraken_tree or not args.out:
        ap.error("--kraken-tree and --out are required")
    global ROOT, LITMUS
    ROOT = pathlib.Path(args.kraken_tree).resolve()
    LITMUS = ROOT / "Kraken/Litmus"
    bins = [str(ROOT / ".lake/build/bin" / b) for b in kraken_pin.TARGETS]
    pin = kraken_pin.tree_pin(ROOT, bins, args.lake, "kraken_states.py")
    keep = None
    if args.keep_probe:
        keep = json.loads(pathlib.Path(args.keep_probe).read_text())
    out = pathlib.Path(args.out)
    (out / "rows").mkdir(parents=True, exist_ok=True)
    rows = [r for r in ROWS if not args.only or r[0] in args.only]
    expect = table_counts()
    rev = pin["kraken_rev"]
    results = {}
    t0 = time.time()
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as ex:
        futs = {ex.submit(run_row, k, d, o): k for k, d, o, _ in rows}
        for fut in concurrent.futures.as_completed(futs):
            k = futs[fut]
            log, tests = fut.result()
            results[k] = (log, tests)
            (out / "rows" / (k.replace("/", "_") + ".log")).write_text(log)
            print(f"[{time.time() - t0:7.0f}s] {k}: {SUMMARY_RE.search(log).group(0) if SUMMARY_RE.search(log) else 'no summary'}", flush=True)
    lines = [f"# Kraken litmus comparison (litmus_tests.py), rev {rev}, Kraken/ tree "
             + subprocess.run(["git", "-C", str(ROOT), "rev-parse", "HEAD:Kraken"], capture_output=True, text=True).stdout.strip(), f"# {time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())}", ""]
    table = ["", "| Row | Agree | Mismatch | Unsupported | Table | Same |", "|---|---|---|---|---|---|"]
    tot = [0, 0, 0]
    tot_t = [0, 0, 0]
    extra_tot = [0, 0, 0]
    all_tests = {}
    for k, d, o, in_table in rows:
        log, tests = results[k]
        all_tests.update(tests)
        cmd = "python3 Kraken/Litmus/litmus_tests.py " + " ".join(o + ["-v"] + ["Kraken/Litmus/" + x for x in d])
        lines += [f"## {k}{'' if in_table else ' (extra, not in the table)'}", f"$ {cmd}", log.rstrip(), ""]
        m = SUMMARY_RE.search(log)
        got = tuple(int(m.group(i)) for i in (1, 2, 3)) if m else None
        if in_table:
            want = expect.get(k)
            if got:
                tot = [a + b for a, b in zip(tot, got)]
            if want:
                tot_t = [a + b for a, b in zip(tot_t, want)]
            same = "yes" if got == want else "NO"
            table.append(f"| {k} | {' | '.join(map(str, got)) if got else '? | ? | ?'} | {'/'.join(map(str, want)) if want else 'none'} | {same} |")
        else:
            if got:
                extra_tot = [a + b for a, b in zip(extra_tot, got)]
            table.append(f"| {k} (extra) | {' | '.join(map(str, got)) if got else '? | ? | ?'} | - | - |")
    table.append(f"| TOTAL (table rows) | {tot[0]} | {tot[1]} | {tot[2]} | {'/'.join(map(str, tot_t))} | {'yes' if tot == tot_t else 'NO'} |")
    table.append(f"| extra rows | {extra_tot[0]} | {extra_tot[1]} | {extra_tot[2]} | - | - |")
    (out / "step1.log").write_text("\n".join(lines + table) + "\n")
    git = lambda *a: subprocess.run(["git", "-C", str(ROOT)] + list(a), capture_output=True, text=True).stdout.strip()
    meta = {"kraken_rev": rev, "fuel": 64, "generated_by": "tools/hwval/litmus/kraken_states.py",
            # the tree of Kraken/ (sources, litmus corpora and oracles) and its local changes
            "kraken_tree": git("rev-parse", "HEAD:Kraken"),
            "kraken_local_changes": git("status", "--short", "--", "Kraken").splitlines(),
            "states_format": "each state is a sorted list of 'obs=value' strings, as litmus_tests.py compares them"}
    meta["generated_by"] = "litmus/gen/kraken_states.py"
    if args.herd:
        weakcore_pass(all_tests, rev, args.herd)
        meta["weakcore"] = WEAKCORE_META % rev[:8]
    if keep is not None:
        probes = {k: v for k, v in keep["tests"].items() if k.startswith("probe/")}
        all_tests.update(probes)
        if "probe" in keep.get("meta", {}):
            meta["probe"] = keep["meta"]["probe"]
        print(f"kept {len(probes)} probe/ entries from {args.keep_probe}")
    (out / "kraken_states.json").write_text(json.dumps({"meta": meta, "tests": all_tests}, indent=1, sort_keys=True) + "\n")
    print("\n".join(table))
    print(f"wrote {out}/step1.log, {out}/kraken_states.json ({len(all_tests)} tests) in {time.time() - t0:.0f}s")
    return 0


if __name__ == "__main__":
    sys.exit(main())
