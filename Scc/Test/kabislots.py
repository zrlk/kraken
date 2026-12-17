#!/usr/bin/env python3
"""The kernel routine slots: every copy of the list agrees (untrusted).

Usage: Scc/Test/kabislots.py [--strict] [--rt-rev REV]...   (from anywhere; reads this repository)
       Scc/Test/kabislots.py --self-test

`--host raw` units reach the kernel's routines through a table of routine words, one per slot.
The slot list has several copies:

* scc: `Tcb.kabiSlots` (Scc/IR/Core.lean), which the emitters and the unit routine table read,
  and `Tcb.kabiSlotsDev`, the device-memory slots after them, which every x86-64 unit has
  (`Tcb.kabiSlotsX64`; AArch64 units have the base slots only);
* scc: `Raw.slots_names` and `Raw.slotsDev_names` (Scc/Lower/Raw.lean), the same lists spelt with
  the `Names` symbols (Scc/Lower/Term.lean, Scc/Lower/Raw.lean);
* scc: `SLOTS` and `SLOTS_DEV` in Scc/Test/rawcheck.py, the raw-unit checker's copy;
* the runtime: `enum SccKabiSlot` with `kSccKabiSlotCount` (runtime/efi/stub/runtime_x64.h) and
  the routine table `gKabi` (runtime/efi/stub/runtime_x64.cc). `gKabi` holds either the routines
  themselves (the in-tree runtime) or, in the full runtime, slot entries `SccKabiEntry<n>`, which
  move to the kernel stack and call `gSccKabiTarget[n]`, and leaf entries `SccKabiLeaf<n>`, which
  handle a fast case themselves and otherwise go on to that same routine; an entry of either kind
  stands for `gSccKabiTarget[n]`;
* the platform spec's `enum scc_kabi_slot` (not in this repository; not checked here).

**The rule.** Slots are append-only: a number, once given, never changes and is never reused, and
a routine gets the next free number in the commit that implements it. scc gives every x86-64
unit all of its slots. The runtime accepts a table of exactly its own slot count and, if it
declares `kSccKabiSlotCountDevmem`, also one of that many slots (the units made before its later
slots; it fills only those), so scc's list must be one of those lengths. What must hold, and what this script checks (scc's list is the
x86-64 one: the base slots followed by the device-memory slots):

1. every copy is numbered contiguously from 0, in order, with no name twice;
2. the scc copies are one list (same names, same numbers, same length);
3. slot by slot, scc's names are the runtime's (`scc_rt_foo_bar` is the enum constant
   `kSccRtFooBar` and the routine `SccRtFooBar`), and the enum and `gKabi` agree (through
   `gSccKabiTarget` for a slot entry);
4. scc's x86-64 count (base + device memory, the slot count of every x86-64 unit) is a count the
   runtime accepts: `kSccKabiSlotCount`, or `kSccKabiSlotCountDevmem` where declared (the loader,
   `CheckUnitKabi`, refuses a unit whose table has any other number of slots).

`--self-test` runs the runtime comparison on made-up runtimes (no repository files): each must be
accepted or refused as stated.

The runtime is read from the working tree, and also from each `--rt-rev REV` (`git show`), so a
runtime branch can be checked against this scc.

**Known issues.** `KNOWN_ISSUES` lists the documented exceptions to check 4. One is reported as a
`KNOWN ISSUE:` line instead of a failure only when it matches its entry exactly: the runtime's label
(the working tree, not a `--rt-rev`), scc's slot count, the runtime's count, and the names of the
slots the runtime lacks. Any other mismatch, or a further failure on the same runtime, still fails.
`--strict` treats known issues as failures.

Exit status 0 when every check holds (possibly with known issues), 1 when one fails, 2 on a usage
or parse error.
"""
import ast
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
RT_H = "runtime/efi/stub/runtime_x64.h"
RT_CC = "runtime/efi/stub/runtime_x64.cc"

# Documented exceptions to check 4: (name, runtime label, scc count, runtime count, missing slots).
# None today: the in-tree runtime accepts every slot count scc emits (the old "kabislots 17/14"
# entry went when the in-tree runtime reached 17 slots).
KNOWN_ISSUES = []

# The self-test's example of an entry (the shape of the former "kabislots 17/14"), so that the
# known-issue matching stays tested while KNOWN_ISSUES is empty.
EXAMPLE_ISSUE = ("example 17/14", "tree", 17, 14,
                 ("scc_rt_devmem_create", "scc_rt_devmem_map", "scc_rt_devmem_unmap"))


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
    """The runtime's enum [(constant, n)], its kSccKabiSlotCount, the slot counts its loader
    accepts (kSccKabiSlotCount and, if declared, kSccKabiSlotCountDevmem), gKabi's routines in
    order (a slot or leaf entry SccKabiEntry<n> / SccKabiLeaf<n> resolved to gSccKabiTarget[n]),
    and the failures found on the way."""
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
    accepted = {count}
    d = re.search(r"constexpr uint64_t kSccKabiSlotCountDevmem = (\d+);", h)
    if d:
        accepted.add(int(d.group(1)))
    cc = read(RT_CC)
    # The KABI_* shorthands of the ordinary build (not the GC_DUMP or GC_VERIFY ones).
    alias = {k: v for k, v in re.findall(r"#define (KABI_\w+) KABI\((\w+)\)", cc)
             if not v.startswith(("SccGcDump", "SccGcVerify"))}

    def table(label, body):
        out = []
        for tok in re.findall(r"KABI\((\w+)\)|\b(KABI_\w+)\b", re.sub(r"/\*.*?\*/", "", body, flags=re.S)):
            f, a = tok
            if a:
                if a not in alias:
                    raise ParseError(f"{RT_CC}: {label} entry {a} has no `#define {a} KABI(...)`")
                f = alias[a]
            out.append(f)
        return out

    t = re.search(r"const SccKabi gKabi = \{\{(.*?)\}\};", cc, re.S)
    if not t:
        raise ParseError(f"{RT_CC}: no `const SccKabi gKabi`")
    tab, fails = table("gKabi", t.group(1)), []
    entries = [re.fullmatch(r"SccKabi(?:Entry|Leaf)(\d+)", f) for f in tab]
    if any(entries):
        g = re.search(r"const void\* const gSccKabiTarget\[kSccKabiSlotCount\] = \{(.*?)\};", cc, re.S)
        if not g:
            raise ParseError(f"{RT_CC}: gKabi holds slot entries, but there is no `gSccKabiTarget`")
        target = table("gSccKabiTarget", g.group(1))
        if len(target) != count:
            fails.append(f"gSccKabiTarget has {len(target)} routines, kSccKabiSlotCount = {count}")
        for i, m in enumerate(entries):
            if m:
                n = int(m.group(1))
                if n != i:
                    fails.append(f"gKabi slot {i} holds the entry of slot {n}")
                tab[i] = target[n] if n < len(target) else tab[i]
    return enum, count, accepted, tab, fails


def contiguous(label, xs, fails):
    nums = [n for _, n in xs]
    if nums != list(range(len(xs))):
        fails.append(f"{label}: numbers {nums} are not 0..{len(xs) - 1} in order")
    names = [a for a, _ in xs]
    dups = sorted({a for a in names if names.count(a) > 1})
    if dups:
        fails.append(f"{label}: names listed twice: {dups}")


def known_issue(label, scc, count, issues=None):
    """The entry of `issues` (default `KNOWN_ISSUES`) that is exactly this slot-count mismatch, or None."""
    missing = tuple(a for a, _ in scc[count:])
    for name, lab, n_scc, n_rt, miss in (KNOWN_ISSUES if issues is None else issues):
        if (lab, n_scc, n_rt, miss) == (label, len(scc), count, missing):
            return name
    return None


def check_runtime(label, scc, rt, fails, known=None, issues=None):
    enum, count, accepted, tab, rt_fails = rt
    n0 = len(fails)
    fails.extend(f"{label}: {f}" for f in rt_fails)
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
    counts = " or ".join(str(c) for c in sorted(accepted))
    if len(scc) not in accepted:
        msg = (f"{label}: scc lists {len(scc)} slots, the runtime accepts {counts} "
               f"(CheckUnitKabi refuses every x86-64 unit)")
        name = known_issue(label, scc, count, issues)
        if name is not None and known is not None and len(fails) == n0:
            known.append(f"{name}: {msg}")
            return (f"{label}: runtime {count} slots (accepts {counts}), scc {len(scc)}: "
                    f"COUNTS DIFFER (known issue {name})")
        fails.append(msg)
        return f"{label}: runtime {count} slots (accepts {counts}), scc {len(scc)}: COUNTS DIFFER"
    return f"{label}: runtime {count} slots (accepts {counts}), scc {len(scc)}: ok"


def self_test_counts():
    """check_runtime on made-up runtimes: (name, scc length, runtime, expected ok)."""
    names = [f"scc_rt_s{i}" for i in range(24)]
    scc17 = [(n, i) for i, n in enumerate(names[:17])]

    def rt(n, accepted, tab=None):
        enum = [("kSccRt" + camel(x), i) for i, x in enumerate(names[:n])]
        return enum, n, set(accepted), tab or ["SccRt" + camel(x) for x in names[:n]], []

    renamed = rt(24, {24, 17})
    renamed[3][5] = "SccRtOther"
    cases = [("17 slots, accepts 17", rt(17, {17}), True),
             ("24 slots, accepts 24 or 17", rt(24, {24, 17}), True),
             ("24 slots, accepts 24 only", rt(24, {24}), False),
             ("18 slots, accepts 18 only", rt(18, {18}), False),
             ("18 slots, accepts 18 or 16", rt(18, {18, 16}), False),
             ("14 slots, accepts 14", rt(14, {14}), False),
             ("24 slots, gKabi slot 5 another routine", renamed, False)]
    ok = True
    for name, r, want in cases:
        fails = []
        check_runtime(name, scc17, r, fails)
        got = not fails
        print(f"self-test: {name}: {'ok' if got == want else 'WRONG'}"
              f" ({'accepted' if got else 'refused: ' + fails[0]})")
        ok = ok and got == want
    print("self-test: " + ("PASS" if ok else "FAIL"))
    return 0 if ok else 1


def self_test_known():
    """Known-issue matching on synthetic runtimes: only the exact documented case is downgraded.
    Uses EXAMPLE_ISSUE, not KNOWN_ISSUES, so it holds whatever KNOWN_ISSUES lists (even nothing)."""
    names = [f"scc_rt_s{i}" for i in range(14)] + list(EXAMPLE_ISSUE[4])
    scc = [(a, i) for i, a in enumerate(names)]

    def rt(n, bad=None):
        enum = [("kSccRt" + camel(a), i) for i, a in enumerate(names[:n])]
        if bad is not None:
            enum[bad] = ("kSccRtOther", bad)
        return enum, n, {n}, [k[1:] for k, _ in enum], []

    cases = [  # (label, scc, runtime, known list given, expect known, expect fails)
        ("tree", scc, rt(14), True, 1, 0),
        ("tree", scc, rt(14), False, 0, 1),          # --strict
        ("tree", scc, rt(17), True, 0, 0),
        ("tree", scc, rt(15), True, 0, 1),
        ("tree", scc, rt(13), True, 0, 1),
        ("tree", scc[:16], rt(14), True, 0, 1),
        ("tree", scc[:14] + [("scc_rt_x", 14), ("scc_rt_y", 15), ("scc_rt_z", 16)], rt(14), True, 0, 1),
        ("abc1234", scc, rt(14), True, 0, 1),        # a --rt-rev runtime
        ("tree", scc, rt(14, bad=3), True, 0, 2),    # a name mismatch as well
    ]
    bad = 0
    for i, (label, s_, r, give, ek, ef) in enumerate(cases):
        fails, known = [], ([] if give else None)
        check_runtime(label, s_, r, fails, known, issues=[EXAMPLE_ISSUE])
        if (len(known or []), len(fails)) != (ek, ef):
            bad += 1
            print(f"kabislots self-test FAIL: case {i}: known {len(known or [])} fails {len(fails)}, "
                  f"expected {ek} {ef}")
    print(f"kabislots self-test: {len(cases) - bad}/{len(cases)} ok")
    return 1 if bad else 0


def self_test():
    """Both self-tests: the accepted slot counts, then the known-issue matching."""
    return max(self_test_counts(), self_test_known())


def main(argv):
    if argv == ["--self-test"]:
        return self_test()
    revs, i, strict = [], 0, False
    while i < len(argv):
        if argv[i] == "--rt-rev" and i + 1 < len(argv):
            revs.append(argv[i + 1]); i += 2
        elif argv[i] == "--strict":
            strict = True; i += 1
        else:
            print(__doc__.split("\n\n")[1], file=sys.stderr); return 2
    fails = []
    known = None if strict else []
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
        lines.append(check_runtime("tree", core, runtime(read_tree), fails, known))
        for rev in revs:
            lines.append(check_runtime(rev, core, runtime(lambda p, r=rev: read_rev(r, p)), fails, known))
    except ParseError as e:
        print(f"kabislots: {e}", file=sys.stderr)
        return 2
    for l in lines:
        print(l)
    for k in known or []:
        print("KNOWN ISSUE: " + k)
    for f in fails:
        print("FAIL: " + f)
    if fails:
        print(f"kabislots: {len(fails)} failures")
    elif known:
        print(f"kabislots: ok ({len(known)} known issue{'s' if len(known) > 1 else ''}: "
              + ", ".join(k.split(":", 1)[0] for k in known) + ")")
    else:
        print("kabislots: ok")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
