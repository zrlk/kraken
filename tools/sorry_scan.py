#!/usr/bin/env python3
"""The Lean files with a `sorry` or `native_decide` in code (untrusted).

Usage: tools/sorry_scan.py REV        the files at git revision REV, one per line, sorted
       tools/sorry_scan.py --self-test

A hit is the word `sorry` or `native_decide` outside a comment. Comments are line comments
(`--` to the end of the line) and block comments (`/-` ... `-/`, nested, including the `/--`
and `/-!` doc forms). A `--` or `/-` inside a string literal (`"..."`, raw `r#"..."#`), a
character literal (`'"'`) or a `«...»` name does not start a comment. String literals are
searched like code, so a `sorry` in a string still counts: the scan errs towards a hit.
"""
import re
import subprocess
import sys

WORD = re.compile(r"\b(sorry|native_decide)\b")
IDENT = re.compile(r"[\w'!?.\u00c0-\uffff]")
CHAR = re.compile(r"'(\\u\{[0-9a-fA-F]+\}|\\x[0-9a-fA-F]{2}|\\.|[^\\'\n])'")
RAW = re.compile(r'r(#*)"')


def code_only(src):
    """`src` with every comment replaced by spaces (newlines kept)."""
    out, i, n = [], 0, len(src)
    while i < n:
        c = src[i]
        prev = src[i - 1] if i else "\n"
        if src.startswith("--", i):
            j = src.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i)); i = j
        elif src.startswith("/-", i):
            depth, j = 1, i + 2
            while j < n and depth:
                if src.startswith("/-", j):
                    depth += 1; j += 2
                elif src.startswith("-/", j):
                    depth -= 1; j += 2
                else:
                    j += 1
            out.append(re.sub(r"[^\n]", " ", src[i:j])); i = j
        elif c == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            j = min(j + 1, n)
            out.append(src[i:j]); i = j
        elif c == "r" and not IDENT.match(prev) and RAW.match(src, i):
            m = RAW.match(src, i)
            end = '"' + m.group(1)
            j = src.find(end, m.end())
            j = n if j < 0 else j + len(end)
            out.append(src[i:j]); i = j
        elif c == "'" and not IDENT.match(prev) and CHAR.match(src, i):
            j = CHAR.match(src, i).end()
            out.append(src[i:j]); i = j
        elif c == "\u00ab":
            j = src.find("\u00bb", i)
            j = n if j < 0 else j + 1
            out.append(src[i:j]); i = j
        else:
            out.append(c); i += 1
    return "".join(out)


def has_hit(src):
    return WORD.search(code_only(src)) is not None


def scan(rev):
    ls = subprocess.run(["git", "ls-tree", "-r", rev], capture_output=True, text=True, check=True).stdout
    blobs = [(l.split("\t", 1)[1], l.split()[2]) for l in ls.splitlines() if l.endswith(".lean")]
    cat = subprocess.Popen(["git", "cat-file", "--batch"], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    hits = []
    for path, sha in blobs:
        cat.stdin.write((sha + "\n").encode()); cat.stdin.flush()
        size = int(cat.stdout.readline().split()[2])
        if has_hit(cat.stdout.read(size + 1)[:size].decode("utf-8", errors="replace")):
            hits.append(path)
    cat.stdin.close(); cat.wait()
    return sorted(hits)


# (source, expected hit)
CASES = [
    ("theorem t : True := sorry\n", True),
    ("theorem t : True := by native_decide\n", True),
    ("theorem t : 1 - 1 = 0 := sorry\n", True),
    ("theorem t : True := trivial -- sorry\n", False),
    ("-- native_decide\n", False),
    ("/- sorry -/\ntheorem t : True := trivial\n", False),
    ("/-- doc: sorry -/\ntheorem t : True := trivial\n", False),
    ("/-! sorry -/\n", False),
    ("/- a /- nested -/ sorry -/\n", False),
    ("/- a /- nested -/ b -/ theorem t : True := sorry\n", True),
    ("/-- doc -/ theorem t : True := sorry\n", True),
    ("/-\n```lean\ntheorem t : True := by\n  sorry\n```\n-/\n", False),
    ('def s := "/-"\ntheorem t : True := sorry\n', True),
    ('def s := "--"\ntheorem t : True := sorry\n', True),
    ('def s := "a\\"/-"\ntheorem t : True := sorry\n', True),
    ("def c := '\"'\ntheorem t : True := sorry\n", True),
    ("def c := '-'\ndef d := '-'\ntheorem t : True := sorry\n", True),
    ("theorem h' : True := trivial -- sorry\n", False),
    ('def s := r#"/-"#\ntheorem t : True := sorry\n', True),
    ("def \u00aba--b\u00bb : True := sorry\n", True),
    ("theorem sorry_free : True := trivial\n", False),
    ("/- unterminated sorry\n", False),
]


def self_test():
    bad = [(s, e) for s, e in CASES if has_hit(s) != e]
    for s, e in bad:
        print(f"sorry_scan self-test FAIL: expected {'a hit' if e else 'no hit'}: {s!r}")
    print(f"sorry_scan self-test: {len(CASES) - len(bad)}/{len(CASES)} ok")
    return 1 if bad else 0


def main(argv):
    if argv == ["--self-test"]:
        return self_test()
    if len(argv) != 1 or argv[0].startswith("-"):
        print(__doc__.split("\n\n")[1], file=sys.stderr)
        return 2
    print("\n".join(scan(argv[0])))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
