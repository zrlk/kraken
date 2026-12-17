#!/usr/bin/env bash
# Trusted-file check: which files under the trusted filter differ from a pinned list.
#
# Usage:
#   tools/trusted_check.sh REV [LIST]     compare REV with LIST (default tools/trusted_paths.md5)
#   tools/trusted_check.sh --write REV    print the list for REV (to regenerate LIST)
#   tools/trusted_check.sh --write-imports REV   print the import-edge list for REV (IMPORTS)
#
# The trusted filter selects every tracked file whose path matches TRUSTED_RE
# (below), every file under Scc/Test/elf/, and every file whose basename is in
# TRUSTED_NAMES. These are the files a reviewer must read when they change: the
# Kraken semantics, the certificate generator and the runtime certificates, the
# source and target semantics, the trusted shell drivers (certify, elf, a64link,
# run) and the ELF fixtures.
#
# LIST holds one line per file, `md5  path` (md5 of the file's contents at the
# pinned revision), sorted by path. The comparison prints
#   ADDED <path>      under the filter at REV, not in LIST
#   REMOVED <path>    in LIST, not at REV
#   CHANGED <path>    contents differ
# then a summary: per top-level directory the number of trusted files and of
# differences, and for Kraken/ the differences per second-level directory.
#
# Import edges. IMPORTS (default tools/trusted_imports.txt, or $TRUSTED_IMPORTS)
# lists every edge from a trusted .lean file to an untrusted module: one line
# per edge, `importer<TAB>module<TAB>class<TAB>reason`, sorted, `#` lines are
# comments. An edge is an `import` in the file header (the rule of
# tools/closure.py) whose module is a tracked .lean file at REV outside the
# filter. The comparison prints
#   NEW_EDGE <importer> <module>          an edge at REV that IMPORTS does not list
#   GONE_EDGE <importer> <module>         listed, not an edge at REV
#   UNREVIEWED_EDGE <importer> <module>   listed with class `?` (no reason yet)
#   WEAKCORE_CHANGED <old> <new>          the WeakCore release differs from the pin
#   MODULE_CHANGED <module> <old> <new>   a pinned module's file differs from its pin
# The pin is the line `@weakcore<TAB><tree>.<md5>` of IMPORTS: the git tree id of
# WeakCore/ and the md5 of WeakCore.lean (the release's module list) at REV.
# Every module that a class-C edge imports is pinned by a line
# `@pin<TAB><module><TAB><md5>` (md5 of its file at REV, `none` if absent).
# A pin covers the module's own file only, not the modules it imports; the pins
# are a stopgap until the C edges are closed.
# A class outside P T G L D S C W ?, a second line for the same edge, a second
# @pin line for the same module, or an edge of a class other than ? with an
# empty reason is a usage error (exit 2).
# --write-imports keeps the class and reason of every edge already listed and
# gives a new edge class `?` and reason TODO.
# Exit status: 0 when REV matches LIST and IMPORTS exactly, 1 otherwise, 2 on
# usage errors.
#
# Release use: the gate runs `tools/trusted_check.sh HEAD`; any line other
# than the summary must be reviewed, and LIST is then regenerated with
# --write at the new release commit and committed with it.
set -u
ROOT=$(cd "$(dirname "$0")/.." && pwd)
cd "$ROOT" || exit 2
WRITE=0
if [ "${1:-}" = --write ]; then WRITE=1; shift
elif [ "${1:-}" = --write-imports ]; then WRITE=2; shift; fi
REV=${1:-}
[ -n "$REV" ] || { sed -n '2,8p' "$0" >&2; exit 2; }
LIST=${2:-$ROOT/tools/trusted_paths.md5}
IMPORTS=${TRUSTED_IMPORTS:-$ROOT/tools/trusted_imports.txt}
git rev-parse --verify -q "$REV^{tree}" > /dev/null || { echo "trusted_check: unknown revision $REV" >&2; exit 2; }
[ "$WRITE" != 0 ] || [ -f "$LIST" ] || { echo "trusted_check: no list $LIST" >&2; exit 2; }
[ "$WRITE" != 0 ] || [ -f "$IMPORTS" ] || { echo "trusted_check: no import list $IMPORTS" >&2; exit 2; }

TRUSTED_RE='^Scc/Test/run[.]sh$|Scc/Cert/Gen|^Scc/Cli[.]lean$|^Main|certify|Scc/Cert/Spawn|Scc/Sem|a64link|elf.sh|^Kraken/|Scc/Cert/Rt/|Frontend|CertTest|Scc/Test/Rt|Spike/Test/Cert|Cert/Link.lean|LinkImage|Maps[A-Za-z0-9]*[.]lean|Scc/Config|Lower/Spec|OutStage(X64|A64)[.]lean|Cert/SrcTerm[.]lean|Scc/Test/Src[.]lean|^Scc/Test/hello[.]w$|^tools/trusted_check[.]sh$|^tools/trusted_imports[.]txt$|^Scc[.]lean$|^Scc/MainX64[.]lean$|^Scc/MainArm[.]lean$'
TRUSTED_NAMES='HelloLinkedX64.lean ElfTest.lean Kraken.lean'
export TRUSTED_RE TRUSTED_NAMES

python3 - "$WRITE" "$REV" "$LIST" "$IMPORTS" <<'EOF'
import collections, hashlib, os, re, subprocess, sys

write, rev, listfile, importsfile = sys.argv[1] == "1", sys.argv[2], sys.argv[3], sys.argv[4]
write_imports = sys.argv[1] == "2"
pat = re.compile(os.environ["TRUSTED_RE"])
names = set(os.environ["TRUSTED_NAMES"].split())

def trusted(path):
    return bool(pat.search(path)) or path.startswith("Scc/Test/elf/") or path.rsplit("/", 1)[-1] in names

out = subprocess.run(["git", "ls-tree", "-r", "-z", rev], capture_output=True, check=True).stdout
blobs = {}
tracked = set()
for rec in out.split(b"\0"):
    if not rec:
        continue
    meta, path = rec.split(b"\t", 1)
    kind, sha = meta.split()[1:3]
    path = path.decode()
    if kind == b"blob":
        tracked.add(path)
    if kind == b"blob" and trusted(path):
        blobs[path] = sha.decode()

cat = subprocess.Popen(["git", "cat-file", "--batch"], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
md5 = {}
leans = {}
for path in sorted(blobs):
    cat.stdin.write((blobs[path] + "\n").encode())
    cat.stdin.flush()
    size = int(cat.stdout.readline().split()[2])
    data = cat.stdout.read(size + 1)[:size]
    md5[path] = hashlib.md5(data).hexdigest()
    if path.endswith(".lean"):
        leans[path] = data.decode("utf-8", "replace")
cat.stdin.close()
cat.wait()

def header_imports(text):  # the modules imported by the header (same rule as tools/closure.py)
    i, n, mods = 0, len(text), []
    while i < n:
        c = text[i]
        if c.isspace():
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j + 1
        elif text.startswith("/-", i):
            depth, i = 1, i + 2
            while i < n and depth:
                if text.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif text.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
        else:
            j = i
            while j < n and not text[j].isspace():
                j += 1
            word = text[i:j]
            if word in ("module", "prelude", "public", "meta", "private"):
                i = j
            elif word == "import":
                i = j
                while True:
                    while i < n and text[i].isspace():
                        i += 1
                    k = i
                    while k < n and not text[k].isspace():
                        k += 1
                    name = text[i:k]
                    i = k
                    if name != "all":
                        break
                if name:
                    mods.append(name)
            else:
                break
    return mods

edges = set()  # (trusted importer, untrusted module)
for path, text in leans.items():
    for mod in header_imports(text):
        target = mod.replace(".", "/") + ".lean"
        if target in tracked and target not in md5:
            edges.add((path, mod))

def weakcore_pin():
    tree = subprocess.run(["git", "rev-parse", "-q", "--verify", f"{rev}:WeakCore"],
                          capture_output=True, text=True).stdout.strip() or "none"
    root = subprocess.run(["git", "show", f"{rev}:WeakCore.lean"], capture_output=True).stdout
    return f"{tree}.{hashlib.md5(root).hexdigest()}"

def file_md5(path):
    r = subprocess.run(["git", "show", f"{rev}:{path}"], capture_output=True)
    return hashlib.md5(r.stdout).hexdigest() if r.returncode == 0 else "none"

CLASSES = {"P", "T", "G", "L", "D", "S", "C", "W", "?"}
listed = {}  # (importer, module) -> (class, reason)
header = []
pinned_wc = "none"
pins = {}  # module -> md5
if os.path.exists(importsfile):
    with open(importsfile) as f:
        for line in f:
            line = line.rstrip("\n")
            if not line.strip() or line.startswith("#"):
                if not listed:
                    header.append(line)
                continue
            if line.startswith("@weakcore\t"):
                pinned_wc = line.split("\t", 1)[1]
                continue
            fields = line.split("\t")
            if fields[0] == "@pin" and len(fields) == 3:
                if fields[1] in pins:
                    print(f"trusted_check: {importsfile}: duplicate pin: {fields[1]}", file=sys.stderr)
                    sys.exit(2)
                pins[fields[1]] = fields[2]
                continue
            if len(fields) != 4 or fields[0].startswith("@"):
                print(f"trusted_check: {importsfile}: malformed line: {line}", file=sys.stderr)
                sys.exit(2)
            if fields[2] not in CLASSES:
                print(f"trusted_check: {importsfile}: unknown class {fields[2]!r}: {line}", file=sys.stderr)
                sys.exit(2)
            if fields[2] != "?" and not fields[3].strip():
                print(f"trusted_check: {importsfile}: empty reason: {fields[0]} {fields[1]}", file=sys.stderr)
                sys.exit(2)
            if (fields[0], fields[1]) in listed:
                print(f"trusted_check: {importsfile}: duplicate edge: {fields[0]} {fields[1]}", file=sys.stderr)
                sys.exit(2)
            listed[(fields[0], fields[1])] = (fields[2], fields[3])

if write_imports:
    for line in header:
        print(line)
    print(f"@weakcore\t{weakcore_pin()}")
    for m in sorted({e[1] for e in edges if listed.get(e, ("?",))[0] == "C"}):
        print(f"@pin\t{m}\t{file_md5(m.replace('.', '/') + '.lean')}")
    for e in sorted(edges):
        cls, why = listed.get(e, ("?", "TODO"))
        print(f"{e[0]}\t{e[1]}\t{cls}\t{why}")
    sys.exit(0)

if write:
    for path in sorted(md5):
        print(f"{md5[path]}  {path}")
    sys.exit(0)

pinned = {}
with open(listfile) as f:
    for line in f:
        line = line.rstrip("\n")
        if line:
            h, path = line.split("  ", 1)
            pinned[path] = h

diffs = []
for path in sorted(set(md5) | set(pinned)):
    if path not in pinned:
        diffs.append(("ADDED", path))
    elif path not in md5:
        diffs.append(("REMOVED", path))
    elif md5[path] != pinned[path]:
        diffs.append(("CHANGED", path))
for kind, path in diffs:
    print(f"{kind} {path}")
ediffs = [("NEW_EDGE", e) for e in sorted(edges - set(listed))]
ediffs += [("GONE_EDGE", e) for e in sorted(set(listed) - edges)]
ediffs += [("UNREVIEWED_EDGE", e) for e in sorted(edges & set(listed)) if listed[e][0] == "?"]
wc = weakcore_pin()
if wc != pinned_wc:
    ediffs.append(("WEAKCORE_CHANGED", (pinned_wc, wc)))
cmods = {mod for (imp, mod), (cls, _) in listed.items() if cls == "C"}
for m in sorted(cmods | set(pins)):
    now = file_md5(m.replace(".", "/") + ".lean")
    if m not in cmods:
        ediffs.append(("MODULE_CHANGED", (m, f"{pins[m]} (no C edge)")))
    elif pins.get(m, "none") != now:
        ediffs.append(("MODULE_CHANGED", (m, f"{pins.get(m, 'none')} {now}")))
for kind, (imp, mod) in ediffs:
    print(f"{kind} {imp} {mod}")

def top(path, depth):
    parts = path.split("/")
    return "/".join(parts[:depth]) + ("/" if len(parts) > depth else "")

files = collections.Counter(top(p, 1) for p in md5)
ndiff = collections.Counter(top(p, 1) for _, p in diffs)
print(f"trusted_check: {rev}: {len(md5)} trusted files, {len(pinned)} pinned, "
      f"{len(diffs)} differences (" + ", ".join(
          f"{k} {sum(1 for d in diffs if d[0] == k)}" for k in ("ADDED", "REMOVED", "CHANGED")) + ")")
print(f"trusted_check: {rev}: {len(edges)} import edges from trusted to untrusted, {len(listed)} listed, "
      f"{len(ediffs)} differences (" + ", ".join(
          f"{k} {sum(1 for d in ediffs if d[0] == k)}" for k in ("NEW_EDGE", "GONE_EDGE", "UNREVIEWED_EDGE", "WEAKCORE_CHANGED", "MODULE_CHANGED")) + ")")
for d in sorted(set(files) | set(ndiff)):
    print(f"  {d:<24} {files[d]:>5} files, {ndiff[d]} differ")
def kdir(path):  # Kraken/<dir>/, or Kraken/* for the files directly under Kraken/
    d = top(path, 2)
    return d if d.endswith("/") else "Kraken/*"

kfiles = collections.Counter(kdir(p) for p in md5 if p.startswith("Kraken/"))
kdiff = collections.Counter(kdir(p) for _, p in diffs if p.startswith("Kraken/"))
if kfiles or kdiff:
    print("  Kraken/ by directory:")
    for d in sorted(set(kfiles) | set(kdiff)):
        print(f"    {d:<32} {kfiles[d]:>5} files, {kdiff[d]} differ")
sys.exit(1 if diffs or ediffs else 0)
EOF
