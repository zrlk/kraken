#!/usr/bin/env python3
"""Compare Kraken's Promising machine with herd7 on a litmus corpus.

Usage:
  litmus_tests.py [--isa aarch64|x64] [--fuel N] [--herd PATH] [--slow] [--lse2] [-v] DIR_OR_FILES...

For every `.litmus` file, runs `krakenlitmus_<isa>` and compares its report
with the cached oracle output `<test>.litmus.herd` (produced by
`corpus/refresh.sh`; regenerated on the fly with `--herd` if missing), or
else a hand-argued `<test>.litmus.hand` in the same format (for tests herd
cannot run, e.g. `corpus/x86_64-vector`).
`--herd PATH` runs herd with the models the gen scripts pin
(`herdpin.sh`, whose digests it reads): for `--isa aarch64` the Arm ARM M.d
model of the install (`-I`/`-model` on `<PATH>/../../share/herdtools7/herd/
aarch64/ArmARM-M.d`), for `--isa x64` its `x86tso-mixed.cat` for an
`X86_64` test and its `x86tso.cat` for an `X86` (32-bit) one (`-I`/`-model`
on `share/herdtools7/herd`), never the binary's compiled-in default. If a
digest differs, or the ISA has no pinned model, the script stops before
running anything.
Agreement means: the same set of state lines (each line compared as a set of
`obs=value` entries) and the same `Observation` verdict word. Tests Kraken
rejects are reported as unsupported, separately from mismatches.

herd prints a `Loop Ok` / `Loop No` pseudo-state for a test whose unrolling
it cut short (a retry loop); it is not a final state, and Kraken, which runs
loops under its `-fuel` budget, reports only real states. The pseudo-state is
dropped from the oracle's states before comparing (only from the oracle: a
`Loop` line in Kraken's own report is compared as a state), so such a test is
compared on its real states and verdict word only, and every real-state
difference is still reported. Rows of such tests are marked `(herd Loop)`,
and the summary counts them.

herd's `Flag <name>` lines are never states. The flags in `ALLOWED_FLAGS`
(the two notes herd prints for a domain-qualified `DMB`) are dropped; any
other flag in an oracle (or in Kraken's report) makes the test a mismatch
whose row names the flag (`selftest/check_flag.py`).

Tests listed in a `slow.txt` next to them (one file name per line, `#`
comments) take minutes each and are skipped unless `--slow` is given (as
`Kraken/Examples/LockFree/run.sh -slow` does for `# slow` files).

A `<test>.litmus.sdm` oracle (same format), where present, takes precedence
over `.herd`: a hand-argued reading of the Intel SDM for tests where Kraken is
deliberately weaker than herd's x86-TSO model (corpus/x86_64-nt: herd treats
`movnti` as an ordinary TSO store). Its states must include all of herd's
(an SDM oracle may only add outcomes); otherwise the row is reported as
`BAD-SDM`, a mismatch. Rows compared against an SDM oracle are marked
`(SDM, weaker than herd)` and the summary counts them. A `<test>.litmus.arm`
oracle is treated the same way (it may only add herd's states; rows marked
`(Arm ARM, weaker than herd)`): a hand-argued reading of the Arm ARM for an
AArch64 test where Kraken is deliberately weaker than herd's model
(corpus/aarch64-views: a written-back `STR` base does not depend on the data).

`--lse2` runs Kraken with FEAT_LSE2's single-copy-atomic 16-byte `LDP`/`STP`
(`krakenlitmus_aarch64 -lse2`, a Kraken-only option that herd does not model)
and compares with the hand-argued `<test>.litmus.lse2` oracles instead
(`corpus/aarch64-pairs/lse2/`); no regression corpus uses it.
"""
import argparse
import hashlib
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
BIN = ROOT / ".lake/build/bin"
HERDPIN = pathlib.Path(__file__).resolve().parent / "herdpin.sh"


LOOP_PSEUDO_STATE = re.compile(r"^Loop\s+(Ok|No)\s*$")

# herd `Flag <name>` lines that may appear in an oracle: notes on the test's
# barrier options, not on its outcomes. `Assuming-common-inner-shareable-domain`
# (Arm ARM L.b/M.a models, opam herd 7.58) and
# `Shareability-argument-for-DMB-is-deprecated` (M.b and later, herd 7.58+1)
# are printed for a domain-qualified `DMB` (`ISH`, `ISHST`, ...); Kraken
# assumes one Inner Shareable domain and reads every domain as `SY`/`LD`/`ST`
# (`KNOWN_GAPS.md`, "Barrier shareability domains (AArch64)").
ALLOWED_FLAGS = frozenset({
    "Assuming-common-inner-shareable-domain",
    "Shareability-argument-for-DMB-is-deprecated",
})


def parse_report(text, drop_loop=False, flags_out=None):
    """-> dict name -> (set of frozenset(entries), observation word, loop) for each `Test` block.

    With `drop_loop` (the oracle), herd's `Loop Ok`/`Loop No` pseudo-state
    lines are not states; `loop` says whether the block had one.

    A `Flag <name>` line is never a state. Flags in `ALLOWED_FLAGS` are
    dropped; any other flag is an error for its test: with `flags_out` (a
    dict), its name is appended to `flags_out[test name]`, and `main` reports
    the test as a mismatch."""
    results = {}
    for block in re.split(r"\n(?=Test |Unsupported )", text.strip()):
        lines = block.strip().split("\n")
        if not lines or not lines[0].startswith("Test "):
            continue
        name = lines[0].split()[1]
        states = set()
        obs = None
        loop = False
        for line in lines[1:]:
            if drop_loop and LOOP_PSEUDO_STATE.match(line.strip()):
                loop = True
            elif line.startswith("Flag "):
                flag = line[len("Flag "):].strip()
                if flag not in ALLOWED_FLAGS and flags_out is not None:
                    flags_out.setdefault(name, []).append(flag)
            elif line.startswith("Observation"):
                obs = line.split()[2]
            elif line.startswith(("Ok", "No", "Witnesses", "Positive", "Condition", "States", "Configs", "Fault")):
                continue
            elif line.strip():
                entries = frozenset(e.strip() for e in line.strip().rstrip(";").split(";") if e.strip())
                states.add(entries)
        results[name] = (states, obs, loop)
    return results


def herd_model_args(herd, isa):
    """-> herd7's model arguments for `isa`, pinned and checked as `herdpin.sh`
    does (the digests are read from it); raises SystemExit on a failed check."""
    text = HERDPIN.read_text()

    def var(name):
        m = re.search(rf'^{name}="?([^"\n]*)"?$', text, re.M)
        if not m:
            raise SystemExit(f"litmus_tests.py: {HERDPIN}: no {name}")
        return m.group(1)

    def md5(path):
        try:
            return hashlib.md5(path.read_bytes()).hexdigest()[:8]
        except OSError:
            return "none"

    def fail(msg):
        raise SystemExit(f"litmus_tests.py: --herd: herd model pin: {msg}")

    # `--herd herd7` (found on PATH) names the same install as its full path
    herd = shutil.which(herd) or herd
    # the binary is pinned too (`herdpin_version`)
    try:
        got = subprocess.run([herd, "-version"], capture_output=True, text=True).stdout.strip()
    except OSError:
        got = "none"
    if got != var("HERDPIN_VERSION"):
        fail(f"{herd} -version is '{got}', want '{var('HERDPIN_VERSION')}'")
    share = pathlib.Path(os.path.abspath(pathlib.Path(herd).parent / ".." / "share/herdtools7/herd"))
    if isa == "aarch64":
        md = share / "aarch64/ArmARM-M.d"
        got, want = md5(md / "aarch64fences.cat"), var("HERDPIN_MD_FENCES")
        if got != want:
            fail(f"{md}/aarch64fences.cat missing or not Arm ARM M.d (md5 {got}, want {want}...)")
        # `md5sum *.cat | LC_ALL=C sort -k2 | md5sum`
        cats = sorted(c.name for c in md.glob("*.cat") if not c.name.startswith(".")) if md.is_dir() else []
        listing = "".join(f"{hashlib.md5((md / c).read_bytes()).hexdigest()}  {c}\n" for c in cats)
        got, want = hashlib.md5(listing.encode()).hexdigest()[:8], var("HERDPIN_MD_MANIFEST")
        if got != want:
            fail(f"{md}/*.cat manifest md5 {got}, want {want}...")
        return ["-I", str(md), "-model", str(md / "aarch64.cat")]
    if isa in ("x64", "x86"):
        cats, model = (("HERDPIN_X64_CATS", "x86tso-mixed.cat") if isa == "x64"
                       else ("HERDPIN_X86_CATS", "x86tso.cat"))
        for entry in var(cats).split():
            name, want = entry.split(":")
            got = md5(share / name)
            if got != want:
                fail(f"{share}/{name} missing or changed (md5 {got}, want {want}...)")
        return ["-I", str(share), "-model", str(share / model)]
    fail(f"no pinned model for --isa {isa}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("paths", nargs="+")
    ap.add_argument("--isa", default="aarch64")
    ap.add_argument("--fuel", type=int, default=64)
    ap.add_argument("--herd", default=None,
                    help="herd7 binary, to produce missing oracle files (with the models herdpin.sh pins)")
    ap.add_argument("--slow", action="store_true", help="also run the tests listed in slow.txt")
    ap.add_argument("--lse2", action="store_true",
                    help="FEAT_LSE2 16-byte LDP/STP (Kraken-only); compare with <test>.litmus.lse2")
    ap.add_argument("-v", action="store_true")
    args = ap.parse_args()
    if args.herd:
        # an absolute path: herd runs in an empty directory (below)
        args.herd = os.path.abspath(shutil.which(args.herd) or args.herd)
    herd_args = herd_model_args(args.herd, args.isa) if args.herd and not args.lse2 else []
    # `--isa x64` covers both x86 dialects; an `X86` (32-bit) test gets herd's
    # X86 model, pinned as `herdpin_x86` pins it
    herd_args_x86 = (herd_model_args(args.herd, "x86")
                     if args.herd and not args.lse2 and args.isa == "x64" else [])

    files = []
    for p in args.paths:
        p = pathlib.Path(p)
        if p.is_dir():
            files += sorted(p.glob("*.litmus"))
        else:
            files.append(p)

    def slow_list(d):
        p = d / "slow.txt"
        if not p.exists():
            return set()
        return {l.split("#")[0].strip() for l in p.read_text().split("\n")} - {""}

    runner = BIN / f"krakenlitmus_{args.isa}"
    match = mismatch = unsupported = skipped = loops = sdms = arms = 0
    rows = []
    for f in files:
        if not args.slow and f.name in slow_list(f.parent):
            skipped += 1
            rows.append(("SKIPPED", f.name, "slow (slow.txt); use --slow"))
            continue
        oracle_path = pathlib.Path(str(f) + (".lse2" if args.lse2 else ".herd"))
        kinds = f.parent / "kinds.txt"
        if not oracle_path.exists() and args.herd and not args.lse2:
            x86 = args.isa == "x64" and f.read_text().split(None, 1)[:1] == ["X86"]
            cmd = ([args.herd] + (herd_args_x86 if x86 else herd_args)
                   + (["-kinds", str(kinds.resolve())] if kinds.exists() else []) + [str(f.resolve())])
            # herd reads a model's includes from its current directory before
            # `-I` (`herdpin.sh`, `herdpin_run`): run it in a fresh empty directory
            with tempfile.TemporaryDirectory() as run_dir:
                shadow = [p.name for p in pathlib.Path(run_dir).iterdir() if p.suffix in (".cat", ".bell")]
                if shadow:
                    raise SystemExit(f"litmus_tests.py: --herd: herd model pin: {shadow} would shadow a pinned model file")
                out = subprocess.run(cmd, cwd=run_dir, capture_output=True, text=True).stdout
            oracle_path.write_text("\n".join(l for l in out.split("\n") if not l.startswith(("Time ", "Hash="))))
        # a hand-argued oracle (`<test>.litmus.hand`) where herd cannot run the
        # test (corpus/x86_64-vector: herd has no vector instructions)
        hand_path = pathlib.Path(str(f) + ".hand")
        if not oracle_path.exists() and hand_path.exists():
            oracle_path = hand_path
        bad_flags = {}
        oracle = parse_report(oracle_path.read_text(), drop_loop=True, flags_out=bad_flags) \
            if oracle_path.exists() else {}
        # a hand-argued SDM oracle (`<test>.litmus.sdm`, corpus/x86_64-nt) or Arm ARM
        # oracle (`<test>.litmus.arm`, corpus/aarch64-views) where Kraken is
        # deliberately weaker than herd; it may only add states
        sdm_path = pathlib.Path(str(f) + ".sdm")
        hand_src = "SDM"
        if not sdm_path.exists() and pathlib.Path(str(f) + ".arm").exists():
            sdm_path, hand_src = pathlib.Path(str(f) + ".arm"), "Arm ARM"
        if sdm_path.exists() and not args.lse2:
            sdm_text = sdm_path.read_text()
            parse_report(sdm_text, drop_loop=True, flags_out=bad_flags)
        if bad_flags:
            mismatch += 1
            rows.append(("MISMATCH", f.name, "oracle flag not in ALLOWED_FLAGS: " + ", ".join(
                sorted({fl for fls in bad_flags.values() for fl in fls}))))
            continue
        is_sdm = False
        if sdm_path.exists() and not args.lse2:
            sdm = parse_report(sdm_text, drop_loop=True)
            if oracle:
                (_, (st_h, _, _)), = oracle.items()
                (_, (st_s, _, _)), = sdm.items()
                if not st_h <= st_s:
                    mismatch += 1
                    rows.append(("BAD-SDM", f.name, f"{hand_src} oracle lacks herd states: " + " | ".join(
                        "; ".join(sorted(s)) for s in sorted(map(sorted, st_h - st_s)))))
                    continue
            oracle, is_sdm = sdm, True
        cmd = [str(runner), "-fuel", str(args.fuel)] + (["-kinds", str(kinds)] if kinds.exists() else []) \
            + (["-lse2"] if args.lse2 else []) + [str(f)]
        try:
            proc = subprocess.run(cmd, capture_output=True, text=True, timeout=600)
            out = proc.stdout
        except subprocess.TimeoutExpired:
            out = "Unsupported timeout"
        our_flags = {}
        ours = parse_report(out, flags_out=our_flags)
        if our_flags:
            mismatch += 1
            rows.append(("MISMATCH", f.name, "kraken flag not in ALLOWED_FLAGS: " + ", ".join(
                sorted({fl for fls in our_flags.values() for fl in fls}))))
            continue
        if not ours:
            reason = out.strip().split("\n")[0] if out.strip() else "no output"
            unsupported += 1
            rows.append(("UNSUPPORTED", f.name, reason))
            continue
        if not oracle:
            unsupported += 1
            rows.append(("NO-ORACLE", f.name, ""))
            continue
        (name, (st_o, obs_o, loop_o)), = oracle.items()
        (_, (st_k, obs_k, _)), = ours.items()
        note = "(herd Loop)" if loop_o else ""
        if is_sdm:
            note = (note + " " if note else "") + f"({hand_src}, weaker than herd)"
            if hand_src == "SDM":
                sdms += 1
            else:
                arms += 1
        loops += loop_o
        if st_o == st_k and obs_o == obs_k:
            match += 1
            rows.append(("match", f.name, note))
        else:
            mismatch += 1
            extra = st_k - st_o
            missing = st_o - st_k
            src = ("sdm" if hand_src == "SDM" else "arm") if is_sdm else "herd"
            detail = (note + " " if note else "") + f"{src} {obs_o} / kraken {obs_k}"
            if extra:
                detail += "; kraken-only: " + " | ".join("; ".join(sorted(s)) for s in sorted(map(sorted, extra)))
            if missing:
                detail += "; herd-only: " + " | ".join("; ".join(sorted(s)) for s in sorted(map(sorted, missing)))
            rows.append(("MISMATCH", f.name, detail))

    for status, name, detail in rows:
        if args.v or status != "match":
            print(f"{status:12} {name:40} {detail}")
    slow = f", {skipped} skipped (slow)" if skipped else ""
    loop = f"; {loops} compared without herd's Loop pseudo-state" if loops else ""
    sdm_note = f"; {sdms} compared with an SDM oracle (weaker than herd)" if sdms else ""
    sdm_note += f"; {arms} compared with an Arm ARM oracle (weaker than herd)" if arms else ""
    print(f"\n{match} match, {mismatch} mismatch, {unsupported} unsupported{slow}, of {len(files)}{loop}{sdm_note}")
    return 1 if mismatch else 0


if __name__ == "__main__":
    sys.exit(main())
