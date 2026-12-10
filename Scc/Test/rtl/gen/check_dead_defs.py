#!/usr/bin/env python3
"""Reports the blocks of a unit's own sources that its checked program never reaches (untrusted).

Usage: check_dead_defs.py UNIT.w SRC.u...

UNIT.w is the whole checked program; SRC.u are the unit's own sources (its core, its wait, its
unit file), whose blocks it defines. A block is reached from main, setup or a device declaration
through the names the bodies mention. Prints the unreached blocks defined in SRC.u and exits 1
if there is one, 0 otherwise. Blocks of shared modules (Scc/Test/ping, DevFrame.u, ...) are not
reported: a unit uses only part of a library.
"""
import re
import sys

DEF = re.compile(r"^((?:[a-z]+(?:\[[^\]]*\])? )*)def («[^»\n]+»|\w+)", re.M)


def blocks(text):
    """{name: (qualifiers, body text)} for every block of a .w or .u text."""
    starts = [(m.start(), m.group(1), m.group(2)) for m in DEF.finditer(text)]
    out = {}
    for i, (at, quals, name) in enumerate(starts):
        end = starts[i + 1][0] if i + 1 < len(starts) else len(text)
        out[name] = (quals, text[at:end])
    return out


def reached(prog):
    """The names of prog's blocks reached from main, setup and the device declarations."""
    names = set(prog)
    refs = {}
    for name, (_, body) in prog.items():
        head = body.split("\n", 1)[0]
        refs[name] = {w for w in re.findall(r"«[^»\n]+»|\b\w+\b", body[len(head):]) if w in names}
    todo = [n for n, (q, _) in prog.items() if n in ("main", "setup") or "device" in q.split()]
    seen = set()
    while todo:
        n = todo.pop()
        if n not in seen:
            seen.add(n)
            todo.extend(refs[n])
    return seen


def main():
    if len(sys.argv) < 3:
        sys.exit(__doc__)
    prog = blocks(open(sys.argv[1]).read())
    own = set()
    for src in sys.argv[2:]:
        own |= set(blocks(open(src).read()))
    dead = sorted((own & set(prog)) - reached(prog))
    for name in dead:
        print("check_dead_defs: %s: block %s is never reached" % (sys.argv[1], name))
    print("check_dead_defs: %s: %d own blocks, %d unreached" % (sys.argv[1], len(own & set(prog)), len(dead)))
    sys.exit(1 if dead else 0)


if __name__ == "__main__":
    main()
