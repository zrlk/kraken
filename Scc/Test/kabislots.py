#!/usr/bin/env python3
"""The kernel routine slots: every copy of the list agrees (untrusted).

Usage: Scc/Test/kabislots.py [--rt-rev REV]...   (from anywhere; reads this repository)

`--host raw` units reach the kernel's routines through a table of routine words, one per slot.
The slot list has several copies:

* scc: `Tcb.kabiSlots` (Scc/IR/Core.lean), which the emitters and the unit routine table read,
  and `Tcb.kabiSlotsDev`, the device-memory slots after them, which every x86-64 unit has
  (`Tcb.kabiSlotsX64`; AArch64 units have the base slots only);
* scc: `Raw.slots_names` and `Raw.slotsDev_names` (Scc/Lower/Raw.lean), the same lists spelt with
  the `Names` symbols (Scc/Lower/Term.lean, Scc/Lower/Raw.lean);
* scc: `SLOTS` and `SLOTS_DEV` in Scc/Test/rawcheck.py, the raw-unit checker's copy;
* the runtime: `enum SccKabiSlot` with `kSccKabiSlotCount` (runtime/efi/stub/runtime_x64.h) and
  the routine table `gKabi` (runtime/efi/stub/runtime_x64.cc);
* the platform spec's `enum scc_kabi_slot` (not in this repository; not checked here).

**The rule.** Slots are append-only: a number, once given, never changes and is never reused, and
a routine gets the next free number in the commit that implements it. So scc and the runtime may
be at different lengths: scc lists the routines its output calls, the runtime the routines it
implements. What must hold, and what this script checks (scc's list is the x86-64 one: the base
slots followed by the device-memory slots):

1. every copy is numbered contiguously from 0, in order, with no name twice;
2. the scc copies are one list (same names, same numbers, same length);
3. on the common prefix, scc's names are the runtime's (`scc_rt_foo_bar` is the enum constant
   `kSccRtFooBar` and the routine `SccRtFooBar`), and the enum and `gKabi` agree;
4. scc's x86-64 count (base + device memory, the slot count of every x86-64 unit) is at most the
   runtime's `kSccKabiSlotCount` (the loader, `CheckUnitKabi`, refuses a unit whose table has
   more slots than the kernel).

The runtime is read from the working tree, and also from each `--rt-rev REV` (`git show`), so a
runtime branch can be checked against this scc. Exit status 0 when every check holds, 1 when one
fails, 2 on a usage or parse error.
"""
import ast
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
RT_H = "runtime/efi/stub/runtime_x64.h"
RT_CC = "runtime/efi/stub/runtime_x64.cc"


class ParseError(Exception):
    pass


def read_tree(path):
    with open(os.path.join(ROOT, path)) as f:
        return f.read()


def read_rev(rev, path):
    r = subprocess.run(["git", "-C", ROOT, "show", f"{rev}:{path}"], capture_output=True, text=True)
    if r.returncode != 0:
        raise ParseError(f"git show {rev}:{path}: {r.stderr.strip()}")
    return r.stdout


def camel(name):
    """`scc_rt_foo_bar` -> `FooBar`."""
    if not name.startswith("scc_rt_"):
        raise ParseError(f"slot name {name!r} does not start with scc_rt_")
    return "".join(p.capitalize() for p in name[len("scc_rt_"):].split("_"))


def scc_core(name="kabiSlots"):
    """`Tcb.kabiSlots` (or `Tcb.kabiSlotsDev`): [(name, n)]."""
    src = read_tree("Scc/IR/Core.lean")
    m = re.search(r"def " + name + r" : List \(String × Nat\) :=\s*\[(.*?)\]", src, re.S)
    if not m:
        raise ParseError(f"Scc/IR/Core.lean: no `def {name}`")
    return [(a, int(b)) for a, b in re.findall(r'\("([^"]+)",\s*(\d+)\)', m.group(1))]


def scc_raw(thm="slots_names", lhs="slots"):
    """`Raw.slots_names` (or `Raw.slotsDev_names`), with each `Names.x` resolved to its symbol."""
    names = {}
    for path in ("Scc/Lower/Term.lean", "Scc/Lower/Raw.lean"):
        for k, v in re.findall(r'^def (\w+) : Sym := "([^"]+)"', read_tree(path), re.M):
            names[k] = v
    core = read_tree("Scc/IR/Core.lean")
    sp = re.search(r'def spawnSym : String := "([^"]+)"', core)
    if sp:
        for k in re.findall(r"^def (\w+) : Sym := Tcb\.spawnSym", read_tree("Scc/Lower/Raw.lean"), re.M):
            names[k] = sp.group(1)
    m = re.search(r"theorem " + thm + r" : " + lhs + r" =\s*\[(.*?)\]\s*:= rfl",
                  read_tree("Scc/Lower/Raw.lean"), re.S)
    if not m:
        raise ParseError(f"Scc/Lower/Raw.lean: no `theorem {thm}`")
    out = []
    for k, n in re.findall(r"\(Names\.(\w+),\s*(\d+)\)", m.group(1)):
        if k not in names:
            raise ParseError(f"Scc/Lower/Raw.lean: Names.{k} has no `def {k} : Sym := \"...\"`")
        out.append((names[k], int(n)))
    return out


def scc_rawcheck(name="SLOTS", start=0):
    """`SLOTS` (or `SLOTS_DEV`, from `start`) of Scc/Test/rawcheck.py, numbered by position."""
    tree = ast.parse(read_tree("Scc/Test/rawcheck.py"))
    for node in tree.body:
        if isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id == name for t in node.targets):
            return [(s, start + i) for i, s in enumerate(ast.literal_eval(node.value))]
    raise ParseError(f"Scc/Test/rawcheck.py: no {name}")


def runtime(read):
    """The runtime's enum [(constant, n)], its kSccKabiSlotCount, and gKabi's routines in order."""
    h = read(RT_H)
    m = re.search(r"enum SccKabiSlot : uint32_t \{(.*?)\};", h, re.S)
    if not m:
        raise ParseError(f"{RT_H}: no `enum SccKabiSlot`")
    body = re.sub(r"//[^\n]*", "", m.group(1))
    enum, count = [], None
    for k, n in re.findall(r"\b(kScc\w+)\s*=\s*(\d+)", body):
        if k == "kSccKabiSlotCount":
            count = int(n)
        else:
            enum.append((k, int(n)))
    if count is None:
        raise ParseError(f"{RT_H}: no kSccKabiSlotCount")
    cc = read(RT_CC)
    # The KABI_* shorthands of the ordinary build (not the GC_DUMP thunks).
    alias = {k: v for k, v in re.findall(r"#define (KABI_\w+) KABI\((\w+)\)", cc) if not v.startswith("SccGcDump")}
    t = re.search(r"const SccKabi gKabi = \{\{(.*?)\}\};", cc, re.S)
    if not t:
        raise ParseError(f"{RT_CC}: no `const SccKabi gKabi`")
    tab = []
    for tok in re.findall(r"KABI\((\w+)\)|\b(KABI_\w+)\b", re.sub(r"/\*.*?\*/", "", t.group(1), flags=re.S)):
        f, a = tok
        if a:
            if a not in alias:
                raise ParseError(f"{RT_CC}: gKabi entry {a} has no `#define {a} KABI(...)`")
            f = alias[a]
        tab.append(f)
    return enum, count, tab


def contiguous(label, xs, fails):
    nums = [n for _, n in xs]
    if nums != list(range(len(xs))):
        fails.append(f"{label}: numbers {nums} are not 0..{len(xs) - 1} in order")
    names = [a for a, _ in xs]
    dups = sorted({a for a in names if names.count(a) > 1})
    if dups:
        fails.append(f"{label}: names listed twice: {dups}")


def check_runtime(label, scc, rt, fails):
    enum, count, tab = rt
    contiguous(f"{label} enum SccKabiSlot", enum, fails)
    if count != len(enum):
        fails.append(f"{label}: kSccKabiSlotCount = {count}, but the enum has {len(enum)} slots")
    if len(tab) != count:
        fails.append(f"{label}: gKabi has {len(tab)} routines, kSccKabiSlotCount = {count}")
    for (k, n), f in zip(enum, tab):
        if k != "k" + f:
            fails.append(f"{label}: slot {n}: enum {k}, gKabi routine {f}")
    for (s, n), (k, _) in zip(scc, enum):
        if k != "kSccRt" + camel(s):
            fails.append(f"{label}: slot {n}: scc {s}, runtime {k}")
    if len(scc) > count:
        fails.append(f"{label}: scc lists {len(scc)} slots, the runtime only {count} "
                     f"(CheckUnitKabi refuses every x86-64 unit)")
        return f"{label}: runtime {count} slots, scc {len(scc)}: prefix TOO LONG"
    return f"{label}: runtime {count} slots, scc {len(scc)}: prefix ok"


def main(argv):
    revs, i = [], 0
    while i < len(argv):
        if argv[i] == "--rt-rev" and i + 1 < len(argv):
            revs.append(argv[i + 1]); i += 2
        else:
            print(__doc__.split("\n\n")[1], file=sys.stderr); return 2
    fails = []
    try:
        base, raw, rc = scc_core(), scc_raw(), scc_rawcheck()
        dev = scc_core("kabiSlotsDev")
        rawd = scc_raw("slotsDev_names", "slotsDev")
        rcd = scc_rawcheck("SLOTS_DEV", len(rc))
        core, raw, rc = base + dev, raw + rawd, rc + rcd
        for label, xs in (("Core.lean kabiSlots ++ kabiSlotsDev", core),
                          ("Raw.lean slots_names ++ slotsDev_names", raw),
                          ("rawcheck.py SLOTS + SLOTS_DEV", rc)):
            contiguous(label, xs, fails)
        if raw != core:
            fails.append(f"Raw.lean slots {raw} differ from Core.lean's {core}")
        if rc != core:
            fails.append(f"rawcheck.py slots {[a for a, _ in rc]} differ from Core.lean's")
        lines = [f"scc: {len(core)} x86-64 slots, {len(base)} base + {len(dev)} device memory "
                 f"(Core.lean, Raw.lean, rawcheck.py)"]
        lines.append(check_runtime("tree", core, runtime(read_tree), fails))
        for rev in revs:
            lines.append(check_runtime(rev, core, runtime(lambda p, r=rev: read_rev(r, p)), fails))
    except ParseError as e:
        print(f"kabislots: {e}", file=sys.stderr)
        return 2
    for l in lines:
        print(l)
    for f in fails:
        print("FAIL: " + f)
    print("kabislots: " + ("ok" if not fails else f"{len(fails)} failures"))
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
