#!/usr/bin/env python3
"""The parts of scc's raw-unit interface the runtime and the raw-unit checkers use,
read from scc's sources (untrusted).

Usage: runtime/efi/scc_abi.py header OUT.h      (build.sh: the runtime's constants)
       runtime/efi/scc_abi.py slots x64|arm     (the routine slots, one name per line)
       runtime/efi/scc_abi.py where             (which scc sources are read)
       runtime/efi/scc_abi.py vendor            (rewrite runtime/efi/scc_abi.txt from them)

`header` and `slots` give the values checked in as runtime/efi/scc_abi.txt,
so that a clone or archive of this tree builds without scc's sources. When
those sources are readable (below), the values are read from them as well and
must equal the checked-in ones (exit 2 otherwise: run `vendor` and review the
diff). When they are not readable, one note says so and the checked-in values
are used; SCC_ABI_STRICT=1 makes that an error instead (a release build).

The scc read is SCC_SRC (a directory holding Scc/IR/Core.lean and
Scc/Lower/Runtime.lean) if set; else SCC_REV, a commit of this repository
(`git show`), if set; else the commit named in runtime/efi/scc_rev: the
compiler whose raw units this runtime runs (its board texts, Scc/Test/rtl/
board, are that compiler's output). The scc under Scc/ in this tree is not
read: it is older than the runtime and lists 14 slots.

From Scc/IR/Core.lean (namespace Tcb, and `maxSpawnArgs`): the TCB field
offsets (self .. kabi), `Tcb.size`, `Tcb.headroom`, `maxSpawnArgs`, and the
slot lists `kabiSlots` and `kabiSlotsDev` (an x86-64 unit has both,
`kabiSlotsX64`; an AArch64 unit the first); from Scc/Lower/Runtime.lean:
`growSlack`. Each slot list must be numbered 0, 1, ... in order with no name
twice, and the device slots must follow the base slots.

`header` writes C++ constants (kSccAbi*) that runtime_x64.h and stack_x64.cc
use in place of copies; the file is rewritten only when its text changes, and
its text does not depend on where the tree or the scc sources are. Exit
status 0, or 2 when the checked-in values are missing or disagree with scc's
sources, or (SCC_ABI_STRICT=1, or `vendor`) when scc's sources are not
readable.

AArch64: the same TCB layout is scc's for both ISAs (Core.lean has one Tcb);
`slots arm` gives the base slots. The AArch64 runtime can include the same
header when it runs raw units.
"""

import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
TCB_FIELDS = ["self", "stackLimit", "permit", "exited", "stackBase", "stackTop", "badMask",
              "index", "depth", "allocBlk", "rseqDesc", "ckpt", "kabi"]


VENDORED = os.path.join(HERE, "scc_abi.txt")
INT_KEYS = TCB_FIELDS + ["size", "headroom", "maxSpawnArgs", "growSlack"]


class Missing(Exception):
    pass


class Unreadable(Missing):
    """scc's sources cannot be read here (as opposed to: read, but malformed)."""


def source():
    """(description, reader) for the scc sources."""
    src = os.environ.get("SCC_SRC")
    if src:
        def read(path):
            try:
                return open(os.path.join(src, path)).read()
            except OSError as e:
                # Named explicitly: an error, not a fallback to the checked-in values.
                raise Missing(f"SCC_SRC={src}: {path}: {e.strerror}")
        return f"SCC_SRC={src}", read
    rev = os.environ.get("SCC_REV")
    how = "SCC_REV"
    if not rev:
        try:
            rev = open(os.path.join(HERE, "scc_rev")).read().split()[0]
        except (OSError, IndexError):
            raise Unreadable("runtime/efi/scc_rev: no commit named")
        how = "runtime/efi/scc_rev"

    def read(path):
        r = subprocess.run(["git", "-C", ROOT, "show", f"{rev}:{path}"],
                           capture_output=True, text=True)
        if r.returncode != 0:
            # Only the default (runtime/efi/scc_rev) falls back to the checked-in
            # values; an SCC_REV named explicitly must be readable.
            raise (Unreadable if how == "runtime/efi/scc_rev" else Missing)(
                f"{how} {rev}: {path}: not readable here "
                f"({r.stderr.strip()}); set SCC_SRC to an scc checkout")
        return r.stdout
    return f"{how} {rev}", read


def rev_name(where):
    """The commit of the scc a description names, without a local path. For
    SCC_SRC: its checkout's HEAD, which must be clean; else Missing, so that
    scc_abi.txt always records a commit."""
    if not where.startswith("SCC_SRC="):
        return where.split()[-1]
    src = where[len("SCC_SRC="):]
    head = subprocess.run(["git", "-C", src, "rev-parse", "HEAD"], capture_output=True, text=True)
    dirty = subprocess.run(["git", "-C", src, "status", "--porcelain", "--", "Scc/IR/Core.lean",
                            "Scc/Lower/Runtime.lean"], capture_output=True, text=True)
    if head.returncode != 0 or dirty.returncode != 0 or dirty.stdout.strip():
        raise Missing(f"vendor: SCC_SRC={src} is not a clean git checkout of scc; "
                      "use SCC_REV=<commit> (or a clean checkout) so scc_abi.txt names a commit")
    return head.stdout.strip()


def vendor_text(where, abi):
    lines = [
        "# scc's raw-unit interface as the x86-64 runtime uses it (runtime/efi/scc_abi.py).",
        "# Generated by `runtime/efi/scc_abi.py vendor`; do not edit. Checked against scc's",
        "# sources by every build that can read them.",
        f"scc {rev_name(where)}",
    ]
    lines += [f"{k} {abi[k]}" for k in INT_KEYS]
    lines.append("slots_x64 " + " ".join(abi["slots_x64"]))
    lines.append("slots_arm " + " ".join(abi["slots_arm"]))
    return "\n".join(lines) + "\n"


def read_vendored():
    try:
        text = open(VENDORED).read()
    except OSError as e:
        raise Missing(f"runtime/efi/scc_abi.txt: {e.strerror}")
    kv = {}
    for line in text.splitlines():
        if line and not line.startswith("#"):
            k, _, v = line.partition(" ")
            kv[k] = v
    try:
        abi = {k: int(kv[k]) for k in INT_KEYS}
        abi["slots_x64"] = kv["slots_x64"].split()
        abi["slots_arm"] = kv["slots_arm"].split()
        scc = kv["scc"]
    except (KeyError, ValueError) as e:
        raise Missing(f"runtime/efi/scc_abi.txt: missing or bad entry {e}")
    return f"runtime/efi/scc_abi.txt (scc {scc})", abi


def checked_abi():
    """The checked-in values, compared with scc's sources when those can be read."""
    where, abi = read_vendored()
    try:
        swhere, sabi = read_abi()
    except Unreadable as e:
        if os.environ.get("SCC_ABI_STRICT") == "1":
            raise
        print(f"scc_abi: note: scc's sources are not readable here ({e}); "
              f"using {where}", file=sys.stderr)
        return where, abi
    diff = [k for k in INT_KEYS + ["slots_x64", "slots_arm"] if abi[k] != sabi[k]]
    if diff:
        raise Missing(f"{where} disagrees with {swhere} on {', '.join(diff)}: "
                      "run runtime/efi/scc_abi.py vendor and review the diff")
    return where, abi


def nat_def(src, name, path):
    m = re.search(r"^def " + name + r" : Nat := (\d+)\s*$", src, re.M)
    if not m:
        raise Missing(f"{path}: no `def {name} : Nat := <n>`")
    return int(m.group(1))


def tcb_block(core):
    m = re.search(r"^namespace Tcb\b(.*?)^end Tcb\b", core, re.M | re.S)
    if not m:
        raise Missing("Scc/IR/Core.lean: no `namespace Tcb`")
    return m.group(1)


def slot_list(src, name):
    m = re.search(r"def " + name + r" : List \(String × Nat\) :=\s*\[(.*?)\]", src, re.S)
    if not m:
        raise Missing(f"Scc/IR/Core.lean: no `def {name}`")
    return [(a, int(b)) for a, b in re.findall(r'\("([^"]+)",\s*(\d+)\)', m.group(1))]


def read_abi():
    where, read = source()
    core = read("Scc/IR/Core.lean")
    rt = read("Scc/Lower/Runtime.lean")
    tcb = tcb_block(core)
    abi = {f: nat_def(tcb, f, "Scc/IR/Core.lean (Tcb)") for f in TCB_FIELDS}
    abi["size"] = nat_def(tcb, "size", "Scc/IR/Core.lean (Tcb)")
    abi["headroom"] = nat_def(tcb, "headroom", "Scc/IR/Core.lean (Tcb)")
    abi["maxSpawnArgs"] = nat_def(core, "maxSpawnArgs", "Scc/IR/Core.lean")
    abi["growSlack"] = nat_def(rt, "growSlack", "Scc/Lower/Runtime.lean")
    base = slot_list(tcb, "kabiSlots")
    dev = slot_list(tcb, "kabiSlotsDev")
    for name, lst, first in (("kabiSlots", base, 0), ("kabiSlotsDev", dev, len(base))):
        nums = [n for _, n in lst]
        if nums != list(range(first, first + len(lst))):
            raise Missing(f"Scc/IR/Core.lean: {name} is not numbered {first}, {first + 1}, ...")
    names = [a for a, _ in base + dev]
    if len(set(names)) != len(names):
        raise Missing("Scc/IR/Core.lean: a slot name appears twice")
    abi["slots_arm"] = [a for a, _ in base]
    abi["slots_x64"] = names
    return where, abi


def camel(f):
    return f[0].upper() + f[1:]


def header(where, abi):
    lines = [
        "// Generated by runtime/efi/scc_abi.py (build.sh) from",
        f"// {where}: scc's Scc/IR/Core.lean (Tcb, maxSpawnArgs) and",
        "// Scc/Lower/Runtime.lean (growSlack). Not checked in; do not edit.",
        "// Include after <stdint.h>.",
        "#pragma once",
        "",
    ]
    for f in TCB_FIELDS:
        lines.append(f"constexpr uint64_t kSccAbiTcb{camel(f)} = {abi[f]};  // Tcb.{f}")
    lines += [
        f"constexpr uint64_t kSccAbiTcbSize = {abi['size']};  // Tcb.size",
        f"constexpr uint64_t kSccAbiTcbHeadroom = {abi['headroom']};  // Tcb.headroom",
        f"constexpr uint64_t kSccAbiMaxSpawnArgs = {abi['maxSpawnArgs']};  // maxSpawnArgs",
        f"constexpr uint64_t kSccAbiGrowSlack = {abi['growSlack']};  // growSlack",
        f"constexpr uint64_t kSccAbiSlotCountX64 = {len(abi['slots_x64'])};  // Tcb.kabiSlotsX64",
        "",
    ]
    return "\n".join(lines)


def main(argv):
    try:
        if len(argv) == 3 and argv[1] == "header":
            text = header(*checked_abi())
            old = open(argv[2]).read() if os.path.exists(argv[2]) else None
            if old != text:
                os.makedirs(os.path.dirname(os.path.abspath(argv[2])), exist_ok=True)
                with open(argv[2], "w") as f:
                    f.write(text)
            return 0
        if len(argv) == 3 and argv[1] == "slots" and argv[2] in ("x64", "arm"):
            _, abi = checked_abi()
            print("\n".join(abi["slots_" + argv[2]]))
            return 0
        if len(argv) == 2 and argv[1] == "vendor":
            text = vendor_text(*read_abi())
            with open(VENDORED, "w") as f:
                f.write(text)
            return 0
        if len(argv) == 2 and argv[1] == "where":
            print(source()[0])
            return 0
    except Missing as e:
        print(f"scc_abi: {e}", file=sys.stderr)
        return 2
    print(__doc__.split("\n\n")[1], file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
