#!/usr/bin/env python3
"""Ghost compare (untrusted tool; see tools/ghost/README.md).

  ghost_cmp.py BASE.tsv NEW.tsv [--names REGEX]

Compares two ghost dumps (ghost_dump.sh) by constant name: a constant of BASE missing from NEW,
a changed kind or statement (Expr hash of the type, and the type's text with hygienic names
normalised), or a changed definition body (a theorem's proof is not compared). Constants only in
NEW are listed, not failures. --names restricts both sides to the names matching REGEX.
Exit status 0 when nothing of BASE is removed or changed, 1 otherwise, 2 on bad input."""
import hashlib
import re
import sys


def norm(t):
    return re.sub(r"_@\.[A-Za-z0-9_.]*?\._hygCtx\._hyg\.\d+", "_@", t)


def load(path, keep):
    d = {}
    for n, line in enumerate(open(path), 1):
        line = line.rstrip("\n")
        if not line:
            continue
        f = line.split("\t", 4)
        if len(f) != 5:
            sys.exit(f"ghost_cmp: {path}:{n}: not a ghost dump line")
        name, kind, th, vh, text = f
        if keep(name):
            d[name] = (kind, th, hashlib.md5(norm(text).encode()).hexdigest()[:16], vh)
    return d


def main(argv):
    args = list(argv)
    rx = None
    if "--names" in args:
        i = args.index("--names")
        rx = re.compile(args[i + 1])
        del args[i:i + 2]
    if len(args) != 2:
        print(__doc__, file=sys.stderr)
        return 2
    keep = (lambda n: rx.search(n) is not None) if rx else (lambda n: True)
    a, b = load(args[0], keep), load(args[1], keep)
    removed = sorted(k for k in a if k not in b)
    stmt = sorted(k for k in a if k in b and a[k][:3] != b[k][:3])
    body = sorted(k for k in a if k in b and a[k][:3] == b[k][:3] and a[k][3] != b[k][3])
    new = sorted(k for k in b if k not in a)
    print(f"GHOSTCMP base {len(a)} new {len(b)}: removed {len(removed)}, statement changed {len(stmt)}, "
          f"body changed {len(body)}, only in new {len(new)}")
    for tag, ks in (("REMOVED", removed), ("STATEMENT", stmt), ("BODY", body), ("NEW", new)):
        for k in ks[:50]:
            print(f"  {tag} {k}")
    return 1 if removed or stmt or body else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
