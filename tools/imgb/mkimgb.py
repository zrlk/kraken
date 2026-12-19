#!/usr/bin/env python3
"""IMG-B's build-time check: the files to ship under /EFI/KRAKEN.

Usage: tools/imgb/mkimgb.py [--board] [--manifest M] [--euasm PATH]
                            [--user VAR=PATH]... [--root DIR] OUTDIR

The runtime holds no table of blobs: a unit states each blob it needs as a
constant (NAME, H, n), with H its SHA-256 and n its size, and asks for it
with blob(NAME, H, n) (runtime/efi/stub/imgb_x64.h), which refuses on any
mismatch. This script reproduces the bytes and checks them against those
constants before they are shipped, so that a mismatch fails the build, not
the boot. It emits nothing into the runtime.

The manifest (default tools/imgb/imgb.tsv) has one row per file, tab-separated:
  NAME     the 8.3 upper-case name under /EFI/KRAKEN
  SHA256   64 hex digits, or "-" while the pin is still empty
  BYTES    decimal size
  SOURCE   file:<path in the repository> | euasm:<file.eus in the repository>
           (assembled with --euasm, the gfxdev assembler) | user:<VAR> (an
           external file given as --user VAR=PATH, never inside the
           repository: the GuC blob is never committed)
  CLASS    board (shipped in board images) | test (QEMU and test images only)
  CITE     <path in the repository>:<hash identifier>[:<size identifier>]: the
           unit source stating the constant. The hash identifier's definition
           (from the identifier to the next ";") must hold the digest, as a hex
           string or as 32 0xNN bytes in order; the size identifier's
           definition must hold the size in decimal (without a size identifier,
           the hash identifier's definition must hold both). Each identifier
           must be defined exactly once (an assignment such as `kX = ...`
           elsewhere counts as a second definition and is refused), and only
           its initializer is searched (not an array bound). The path must
           lie inside the repository. So the manifest cannot drift from the
           unit, and a row cannot borrow another constant's size.
Lines starting with # and blank lines are ignored. Repository paths are
relative to --root (default: this repository; the host test sets another).
Every repository path (a file: or euasm: source, and a CITE path) must
resolve, by realpath, inside --root; an absolute or ../ path, or a symlink
pointing out, is refused.

Shipped rows: CLASS board with --board, else CLASS test. A board build refuses
a shipped row with an empty pin. Each shipped file is copied to OUTDIR/NAME
and OUTDIR/mkesp.args gets "--add NAME OUTDIR/NAME" in manifest order (the
order mkesp.py writes and the capture reads). Exit status 0 if every shipped
row checks out, else 1 with one line per refusal.
"""
import hashlib
import os
import re
import shutil
import subprocess
import sys

ROOT = os.path.realpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
NAME83 = re.compile(r"^[A-Z0-9_$~!#%&'(){}@^`-]{1,8}(\.[A-Z0-9_$~!#%&'(){}@^`-]{1,3})?$")


# This repository, whatever --root says: an external file is refused inside
# either.
REPO = ROOT


def inside_repo(path):
    p = os.path.realpath(path)
    return any(p == r or p.startswith(r + os.sep) for r in (ROOT, REPO))


def in_root(rel):
    """The realpath of ROOT/rel if it lies inside ROOT, else None."""
    p = os.path.realpath(os.path.join(ROOT, rel))
    return p if p.startswith(ROOT + os.sep) else None


def definition(text, ident):
    """The text of ident's one definition, from the identifier to the next
    ";" (a declaration whose identifier is followed by "=", "[" or "{"), or
    None if there is none or more than one."""
    if not ident or not re.match(r"^[A-Za-z_][A-Za-z0-9_]*$", ident):
        return None
    found = [m.start() for m in re.finditer(r"\b%s\b\s*(?:\[[^\]]*\]\s*)?[={]" % re.escape(ident), text)]
    if len(found) != 1:
        return None
    end = text.find(";", found[0])
    d = text[found[0]:end if end >= 0 else len(text)]
    # From the initializer on: an array bound such as [32] is not a value.
    m = re.search(r"[={]", d)
    return d[m.start():]


def main(argv):
    global ROOT
    board = False
    manifest = None
    euasm = None
    users = {}
    rest = []
    i = 0
    while i < len(argv):
        a = argv[i]
        if a == "--board":
            board = True
            i += 1
        elif a in ("--manifest", "--euasm", "--user", "--root"):
            v = argv[i + 1]
            if a == "--root":
                ROOT = os.path.realpath(v)
            elif a == "--manifest":
                manifest = v
            elif a == "--euasm":
                euasm = v
            else:
                k, _, p = v.partition("=")
                users[k] = p
            i += 2
        else:
            rest.append(a)
            i += 1
    if len(rest) != 1:
        print(__doc__.split("\n\n")[1], file=sys.stderr)
        return 2
    out = rest[0]
    if manifest is None:
        manifest = os.path.join(ROOT, "tools", "imgb", "imgb.tsv")
    os.makedirs(out, exist_ok=True)
    refusals = []
    shipped = []
    names = set()
    for ln, line in enumerate(open(manifest), 1):
        line = line.rstrip("\n")
        if not line.strip() or line.startswith("#"):
            continue
        f = line.split("\t")
        where = "%s:%d" % (os.path.basename(manifest), ln)
        if len(f) != 6:
            refusals.append("%s: %d fields, not 6" % (where, len(f)))
            continue
        name, h, n, src, cls, cite = f
        if not NAME83.match(name) or name in names:
            refusals.append("%s: %s: not a plain 8.3 upper-case name, or a repeat" % (where, name))
            continue
        names.add(name)
        if cls not in ("board", "test"):
            refusals.append("%s: %s: class %s, not board or test" % (where, name, cls))
            continue
        if cls != ("board" if board else "test"):
            continue
        if h == "-":
            refusals.append("%s: %s: the pin is empty%s" % (where, name, " (a board build needs it)" if board else ""))
            continue
        if not re.match(r"^[0-9a-f]{64}$", h) or not n.isdigit() or int(n) == 0:
            refusals.append("%s: %s: SHA256 must be 64 lower-case hex digits and BYTES a positive size" % (where, name))
            continue
        parts = cite.split(":")
        cpath, hident = parts[0], parts[1] if len(parts) > 1 else ""
        nident = parts[2] if len(parts) > 2 else hident
        cfull = in_root(cpath)
        try:
            # Confined to the root: an absolute or ../ path is refused.
            ctext = open(cfull).read() if cfull is not None else None
        except OSError:
            ctext = None
        hdef = definition(ctext, hident) if ctext is not None and len(parts) in (2, 3) else None
        ndef = definition(ctext, nident) if hdef is not None else None
        # The digest as a hex string or as 32 0xNN bytes in order: compared
        # with "0x", separators, quotes and braces removed.
        norm = re.sub(r"0x|[\s,'\"{}]", "", hdef.lower()) if hdef is not None else ""
        if hdef is None or ndef is None or h not in norm or \
                not re.search(r"(?<![0-9A-Za-z_])%s(?:u?ll?|ull)?(?![0-9A-Za-z_])" % n, ndef):
            refusals.append("%s: %s: %s does not define %s with this digest and size" % (where, name, cpath, cite))
            continue
        kind, _, arg = src.partition(":")
        if kind in ("file", "euasm") and in_root(arg) is None:
            refusals.append("%s: %s: %s is not inside --root" % (where, name, src))
            continue
        if kind == "file":
            data = open(in_root(arg), "rb").read()
        elif kind == "euasm":
            if not euasm:
                refusals.append("%s: %s: an euasm source needs --euasm" % (where, name))
                continue
            tmp = os.path.join(out, name + ".euasm")
            subprocess.run([sys.executable, euasm, in_root(arg), "-o", tmp], check=True)
            data = open(tmp, "rb").read()
            os.remove(tmp)
        elif kind == "user":
            p = users.get(arg)
            if not p:
                refusals.append("%s: %s: needs --user %s=PATH" % (where, name, arg))
                continue
            if inside_repo(p):
                refusals.append("%s: %s: %s is inside the repository (external files are never committed)" % (where, name, p))
                continue
            data = open(p, "rb").read()
        else:
            refusals.append("%s: %s: source kind %s" % (where, name, kind))
            continue
        got = hashlib.sha256(data).hexdigest()
        if len(data) != int(n) or got != h:
            refusals.append("%s: %s: the file is %d bytes, sha256 %s; the unit states %s bytes, %s" %
                            (where, name, len(data), got[:16], n, h[:16]))
            continue
        dst = os.path.join(out, name)
        with open(dst, "wb") as w:
            w.write(data)
        shipped.append((name, dst))
    for r in refusals:
        print("mkimgb: refused: " + r, file=sys.stderr)
    if refusals:
        return 1
    with open(os.path.join(out, "mkesp.args"), "w") as w:
        for name, dst in shipped:
            w.write("--add\n%s\n%s\n" % (name, dst))
    print("mkimgb: %d file(s), %d bytes, %s build" % (len(shipped), sum(os.path.getsize(d) for _, d in shipped),
                                                     "board" if board else "test"))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
