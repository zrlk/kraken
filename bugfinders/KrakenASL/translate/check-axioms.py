#!/usr/bin/env python3
"""Fail unless `Axioms.lean` checks the axioms of every theorem `comparator.json` names.

`lake comparator` compares the theorems of `comparator.json` with the challenge and checks their
axioms against its `permitted_axioms`; `Axioms.lean`, part of `lake build KrakenASL`, checks them
in every build. A theorem added to one and not the other is checked by one only. So for every
name in `comparator.json`'s `theorem_names`, `Axioms.lean` must have

    /--
    info: 'NAME' depends on axioms: [...]
    -/
    #guard_msgs in
    #print axioms NAME

with every axiom in the list among `permitted_axioms`. `Axioms.lean` may check more (helper
theorems the comparator does not compare); those are not this script's business.

Usage: python3 bugfinders/KrakenASL/translate/check-axioms.py [--self-test]   (exit 1 on a gap)
`--self-test` also checks that a missing block, an unguarded `#print axioms` and an axiom outside
`permitted_axioms` are caught.
"""
import argparse
import json
import pathlib
import re
import sys

ASL = pathlib.Path(__file__).resolve().parents[1]
BLOCK = re.compile(
    r"/--\s*\ninfo: '(?P<info>[\w.]+)' depends on axioms: \[(?P<axioms>[^\]]*)\]\s*\n-/\s*\n"
    r"#guard_msgs in\s*\n#print axioms (?P<name>[\w.]+)")


def gaps(config, axioms_lean):
    """One message for each theorem of `config` (comparator.json, parsed) that `axioms_lean`
    (the text of Axioms.lean) does not check, or checks with an axiom outside the permitted
    ones."""
    permitted = set(config["permitted_axioms"])
    checked = {}
    for m in BLOCK.finditer(axioms_lean):
        if m.group("info") == m.group("name"):
            axioms = m.group("axioms").split(",")
            checked[m.group("name")] = {a.strip() for a in axioms if a.strip()}
    out = []
    for name in config["theorem_names"]:
        if name not in checked:
            out.append(f"{name}: in comparator.json, but Axioms.lean has no `#guard_msgs` check of "
                       "its axioms")
        elif not checked[name] <= permitted:
            out.append(f"{name}: Axioms.lean expects {sorted(checked[name] - permitted)}, not in "
                       "comparator.json's permitted_axioms")
    return out


def self_test():
    """The check catches a missing block, an unguarded `#print axioms`, and an unpermitted
    axiom."""
    cfg = {"theorem_names": ["A.x", "A.y"], "permitted_axioms": ["propext", "Quot.sound"]}

    def block(n, ax="propext, Quot.sound", guard=True):
        return (f"/--\ninfo: '{n}' depends on axioms: [{ax}]\n-/\n"
                + ("#guard_msgs in\n" if guard else "") + f"#print axioms {n}\n\n")

    assert not gaps(cfg, block("A.x") + block("A.y") + block("A.helper"))
    assert gaps(cfg, block("A.x")), "a missing block"
    assert gaps(cfg, block("A.x") + block("A.y", guard=False)), "an unguarded #print axioms"
    assert gaps(cfg, block("A.x") + block("A.y", ax="propext, sorryAx")), "an unpermitted axiom"
    print("self-test: a missing check, an unguarded one and an unpermitted axiom are caught")


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()
    if args.self_test:
        self_test()
    config = json.loads((ASL / "comparator.json").read_text())
    bad = gaps(config, (ASL / "Axioms.lean").read_text())
    for b in bad:
        print(b)
    print(f"check-axioms.py: {len(config['theorem_names'])} theorems in comparator.json; "
          f"{len(bad)} not checked by Axioms.lean")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
