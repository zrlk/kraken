"""The Kraken tree a generator's Kraken results come from, pinned so that the pin can be refused.

tree_pin(TREE, BINARIES) returns {"kraken_rev": <40-hex commit>, "kraken_tree": <40-hex tree id>}
of the git checkout TREE, or exits with status 1 (SystemExit with a message) when:
  - TREE is not a git checkout, or HEAD is not a 40-hex commit;
  - TREE has changes against HEAD: modified, staged or untracked files (`git status
    --porcelain`; files git ignores, such as .lake/, do not count);
  - a binary is not exactly TREE/.lake/build/bin/<its name> (krakenlitmus_x64,
    krakenlitmus_aarch64), compared after resolving links;
  - `lake build --no-build <the binaries' targets>` in TREE does not exit 0, i.e. the binaries
    are not lake's up-to-date outputs of TREE's sources. lake is $LAKE, or `lake` on PATH when
    LAKE is unset; it loads the workspace and compiles nothing.
If lake cannot be started (it was not found), it exits with status 2.
With no binaries (a generator that records the revision but runs no Kraken binary) only the
first two checks apply.

The lake check starts lake, which loads the whole Kraken workspace.
"""
import os
import pathlib
import re
import subprocess
import sys

LAKE = os.environ.get("LAKE", "lake")
TARGETS = ("krakenlitmus_x64", "krakenlitmus_aarch64")


def _git(tree, *args):
    return subprocess.run(["git", "-C", str(tree)] + list(args), capture_output=True, text=True)


def tree_pin(tree, binaries=(), lake=LAKE, who="generator"):
    t = pathlib.Path(tree).resolve()
    head = _git(t, "rev-parse", "HEAD")
    rev = head.stdout.strip()
    if head.returncode != 0 or not re.fullmatch(r"[0-9a-f]{40}", rev):
        raise SystemExit(f"{who}: refused: {t} is not a git checkout with a commit at HEAD")
    status = _git(t, "status", "--porcelain")
    if status.returncode != 0:
        raise SystemExit(f"{who}: refused: git status failed in {t}")
    if status.stdout.strip():
        lines = status.stdout.splitlines()
        raise SystemExit(f"{who}: refused: {t} has changes against HEAD {rev[:12]} "
                         f"({len(lines)}: {'; '.join(lines[:5])})")
    tree_id = _git(t, "rev-parse", "HEAD^{tree}").stdout.strip()
    targets = []
    for b in binaries:
        name = pathlib.Path(b).name
        if name not in TARGETS:
            raise SystemExit(f"{who}: refused: {b} is not one of {', '.join(TARGETS)}")
        want = (t / ".lake" / "build" / "bin" / name).resolve()
        if pathlib.Path(b).resolve() != want:
            raise SystemExit(f"{who}: refused: {b} is not {want}, the binary of the tree {t}")
        targets.append(name)
    if targets:
        try:
            r = subprocess.run([lake, "build", "--no-build"] + sorted(set(targets)), cwd=t,
                               capture_output=True, text=True)
        except FileNotFoundError:
            # lake never ran: not a verdict on the binaries
            print(f"{who}: lake not found: {lake} (set LAKE or put lake on PATH)", file=sys.stderr)
            raise SystemExit(2)
        if r.returncode != 0:
            raise SystemExit(f"{who}: refused: {' '.join(sorted(set(targets)))} not up to date with {t} "
                             f"(lake build --no-build exit {r.returncode}: {(r.stdout + r.stderr).strip()[-200:]})")
    return {"kraken_rev": rev, "kraken_tree": tree_id}
