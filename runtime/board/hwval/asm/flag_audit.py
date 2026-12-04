#!/usr/bin/env python3
"""Audits the '# Undefined flags:' headers of the x86-64 instruction tests.

  python3 flag_audit.py [TESTS_DIR] [--md OUT.md]

TESTS_DIR defaults to x86_64-linux/tests (the kit's copy of Kraken/X64/Test/asm;
breadth/ and extra/ are skipped). The harness compares the final flags only,
so a flag needs masking exactly when its final value is undefined. For every
test this walks the instructions in program order (following unconditional
jmp to its label) and tracks, per flag, whether the SDM leaves its final value
defined ("Flags Affected" of each instruction, Intel SDM vol. 2; citations
below are to the section titles), and reports:
  over-masked   a masked flag whose final value the SDM defines: the mask hides
                a check (proposal: drop it from the header);
  under-masked  an unmasked flag the SDM leaves undefined (a false finding on
                some CPU is possible; proposal: add it);
  depends       the value depends on a register shift count (not decided).
Nothing is changed in the tests: the proposed headers are printed (and written
with --md) for Kraken's maintainers. Exit status 0.
"""
import argparse
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ALL = ["cf", "pf", "af", "zf", "sf", "of"]
# SDM vol. 2 sections ("Flags Affected" of each instruction).
CITE = {
    "add": "ADD", "adc": "ADC", "sub": "SUB", "sbb": "SBB", "cmp": "CMP", "neg": "NEG", "xadd": "XADD",
    "cmpxchg": "CMPXCHG", "inc": "INC", "dec": "DEC", "and": "AND", "or": "OR", "xor": "XOR",
    "test": "TEST", "not": "NOT", "mul": "MUL", "imul": "IMUL", "div": "DIV", "idiv": "IDIV",
    "shift": "SAL/SAR/SHL/SHR", "rotate": "RCL/RCR/ROL/ROR", "shld": "SHLD", "shrd": "SHRD",
    "tzcnt": "TZCNT", "lzcnt": "LZCNT", "popcnt": "POPCNT", "bsf": "BSF", "bsr": "BSR",
    "cmpxchg16b": "CMPXCHG8B/CMPXCHG16B",
    "none": "the instruction's Flags Affected: None",
}
ARITH = {"add", "adc", "sub", "sbb", "cmp", "neg", "xadd", "cmpxchg"}
LOGIC = {"and", "or", "xor", "test"}
NOFLAGS = re.compile(r"^(mov|movabs|movs|movz|lea|push|pop|xchg|bswap|cqto|cltd|cwtd|cltq|cbtw|cwtl|cqo|cdq|cwd|"
                     r"set|cmov|nop|not|mfence|lfence|sfence|movnti|v|vzero|j|call|ret|ud2|syscall|prefetch|"
                     r"pxor|por|pand|padd|psub|paddq|pshuf|unpck|shufp|addp|adds|subs|subp|mulp|muls|divs|divp|"
                     r"movap|movup|movdq|movd|movq|movs[sd]|cvt|sqrt|maxs|mins|xorp|andp|orp)")


def size_of(mn):
    return {"b": 8, "w": 16, "l": 32, "q": 64}.get(mn[-1:], 64)


def imm_count(ops):
    m = re.match(r"\$(-?(0x[0-9a-fA-F]+|\d+))", ops[0]) if ops else None
    return int(m.group(1), 0) if m else None


def effect(mn, ops):
    """(defined flags, undefined flags, citation key, note); flags not listed are unaffected."""
    base = mn
    for b in sorted(ARITH | LOGIC | {"inc", "dec", "mul", "imul", "div", "idiv", "tzcnt", "lzcnt", "popcnt",
                                     "bsf", "bsr", "shld", "shrd"}, key=len, reverse=True):
        if mn == b or (mn.startswith(b) and len(mn) == len(b) + 1 and mn[-1] in "bwlq"):
            base = b
            break
    if mn in ("cmpxchg8b", "cmpxchg16b"):
        return {"zf"}, set(), "cmpxchg16b", ""
    if base in ARITH:
        return set(ALL), set(), base, ""
    if base in ("inc", "dec"):
        return set(ALL) - {"cf"}, set(), base, ""
    if base in LOGIC:
        return set(ALL) - {"af"}, {"af"}, base, ""
    if base in ("mul", "imul"):
        return {"cf", "of"}, {"sf", "zf", "af", "pf"}, base, ""
    if base in ("div", "idiv"):
        return set(), set(ALL), base, ""
    if base in ("tzcnt", "lzcnt"):
        return {"cf", "zf"}, {"of", "sf", "pf", "af"}, base, ""
    if base == "popcnt":
        return set(ALL), set(), base, ""
    if base in ("bsf", "bsr"):
        return {"zf"}, set(ALL) - {"zf"}, base, ""
    m = re.match(r"^(shl|sal|shr|sar|rol|ror|rcl|rcr|shld|shrd)([bwlq]?)$", mn)
    if m:
        op, sz = m.group(1), size_of(mn)
        if len(ops) == 1 and op not in ("shld", "shrd"):
            cnt = 1
        else:
            cnt = imm_count(ops)
        if cnt is None:
            return None, None, ("shift" if op in ("shl", "sal", "shr", "sar") else
                                "rotate" if op in ("rol", "ror", "rcl", "rcr") else op), "count in a register"
        cnt &= 63 if sz == 64 else 31
        if op in ("rol", "ror", "rcl", "rcr"):
            if cnt == 0:
                return set(), set(), "rotate", "masked count 0: no flags affected"
            return ({"cf", "of"}, set(), "rotate", "1-bit rotate") if cnt == 1 else \
                ({"cf"}, {"of"}, "rotate", "multi-bit rotate: OF undefined")
        if op in ("shld", "shrd"):
            if cnt == 0:
                return set(), set(), op, "count 0: no flags affected"
            if cnt > sz:
                return set(), set(ALL), op, "count larger than the operand size: all undefined"
            return ({"cf", "sf", "zf", "pf", "of"}, {"af"}, op, "1-bit shift") if cnt == 1 else \
                ({"cf", "sf", "zf", "pf"}, {"of", "af"}, op, "multi-bit shift: OF undefined")
        if cnt == 0:
            return set(), set(), "shift", "masked count 0: no flags affected"
        dfn, und = {"cf", "sf", "zf", "pf"}, {"af"}
        if cnt == 1:
            dfn.add("of")
        else:
            und.add("of")
        if cnt >= sz and op in ("shl", "sal", "shr"):
            dfn.discard("cf")
            und.add("cf")
        return dfn, und, "shift", "count %d" % cnt
    if NOFLAGS.match(mn):
        return set(), set(), "none", ""
    return None, None, None, "unknown mnemonic %s" % mn


def parse(text):
    """[(label set, mnemonic, operands)] in program order."""
    out, labels = [], []
    for line in text.splitlines():
        line = line.split("#", 1)[0].strip()
        while True:
            m = re.match(r"^([A-Za-z_.$][\w.$]*):\s*(.*)$", line)
            if not m:
                break
            labels.append(m.group(1))
            line = m.group(2).strip()
        if not line or line.startswith("."):
            continue
        w = line.split(None, 1)
        mn = w[0].lower()
        rest = w[1] if len(w) > 1 else ""
        if mn == "lock":
            w = rest.split(None, 1)
            mn, rest = w[0].lower(), (w[1] if len(w) > 1 else "")
        ops = [o.strip() for o in re.split(r",(?![^(]*\))", rest)] if rest else []
        out.append((labels, mn, ops))
        labels = []
    return out


def audit(path):
    text = path.read_text()
    first = text.splitlines()[0] if text else ""
    masked = [f.strip() for f in first.split(":", 1)[1].split(",") if f.strip()] \
        if first.startswith("# Undefined flags:") else []
    ins = parse(text)
    where = {}
    for i, (labs, _, _) in enumerate(ins):
        for lab in labs:
            where[lab] = i
    state = {f: ("init", "the initial flags (no instruction writes it)") for f in ALL}
    notes, i, steps = [], 0, 0
    while i < len(ins) and steps < 10000:
        steps += 1
        _, mn, ops = ins[i]
        if mn == "jmp" and ops and ops[0] in where:
            i = where[ops[0]]
            continue
        if mn.startswith("j") and mn != "jmp":
            notes.append("conditional branch %s: the walk takes the fall-through path" % mn)
        dfn, und, key, note = effect(mn, ops)
        if dfn is None:
            for f in ALL:
                state[f] = ("depends", "%s %s (%s)" % (mn, ",".join(ops), note))
            notes.append(note)
        else:
            for f in dfn:
                state[f] = ("def", "%s (SDM %s)" % (mn, CITE[key]))
            for f in und:
                state[f] = ("undef", "%s (SDM %s%s)" % (mn, CITE[key], ": " + note if note else ""))
        i += 1
    over = [f for f in masked if state[f][0] in ("def", "init")]
    under = [f for f in ALL if f not in masked and state[f][0] == "undef"]
    dep = [f for f in ALL if state[f][0] == "depends"]
    return masked, state, over, under, dep, sorted(set(notes))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("tests", nargs="?", default=str(HERE / "x86_64-linux" / "tests"))
    ap.add_argument("--md", default=None)
    args = ap.parse_args()
    root = Path(args.tests)
    files = sorted(p for p in root.rglob("*.S") if p.relative_to(root).parts[0] not in ("breadth", "extra"))
    rows, md = [], []
    for p in files:
        rel = p.relative_to(root).as_posix()
        masked, state, over, under, dep, notes = audit(p)
        if not (masked or under or dep):
            continue
        keep = [f for f in masked if f not in over]
        prop = keep + [f for f in under if f not in keep]
        prop = [f for f in ALL if f in prop]
        verdict = "ok" if not (over or under) else "PROPOSE"
        rows.append((rel, masked, over, under, dep, prop, verdict))
        line = "%-28s %-8s masked [%s]" % (rel, verdict, ", ".join(masked))
        if over:
            line += "  over-masked [%s]" % ", ".join(over)
        if under:
            line += "  under-masked [%s]" % ", ".join(under)
        if dep:
            line += "  depends [%s]" % ", ".join(dep)
        print(line)
        for f in ALL:
            if f in masked or f in under:
                print("      %s: %s, last set by %s" % (f, state[f][0], state[f][1]))
        for n in notes:
            print("      note: " + n)
        if over or under:
            hdr = "# Undefined flags: " + ", ".join(prop) if prop else "(no header)"
            print("      proposed header: " + hdr)
        md.append((rel, masked, state, over, under, dep, prop, notes))
    print("\n%d tests with a header or an undefined final flag; %d need a header change"
          % (len(rows), sum(1 for r in rows if r[6] != "ok")))
    if args.md:
        out = ["# Flag-mask audit of the x86-64 instruction tests", "",
               "Generated by `flag_audit.py` from the kit's copy of the tests. The harness compares",
               "only the final flags, so a flag needs a mask exactly when the last instruction that",
               "writes it leaves it undefined (Intel SDM vol. 2, \"Flags Affected\" of each instruction;",
               "the section is named per flag). Over-masked: the SDM defines the final value, the mask",
               "hides a check. Under-masked: the SDM leaves it undefined, the test does not mask it.",
               "This is a proposal for Kraken's tests; the tests themselves are unchanged.", "",
               "\"Unchanged\" means no instruction of the test writes the flag, so its final value is",
               "the initial one: Linux starts a process with the status flags clear, the gate",
               "boilerplate restores them after its own xorl, and Kraken's initial flags are clear too",
               "(the unmasked tests without flag writes, such as test_xchg and test_fences, rely on",
               "this and agree on hardware). A walk through a conditional branch takes the",
               "fall-through path and says so.", "",
               "| test | header masks | over-masked | under-masked | proposed header |", "|---|---|---|---|---|"]
        for rel, masked, state, over, under, dep, prop, notes in md:
            out.append("| %s | %s | %s | %s | %s |" % (
                rel, ", ".join(masked) or "-", ", ".join(over) or "-", ", ".join(under) or "-",
                ("`# Undefined flags: %s`" % ", ".join(prop) if prop else "no header")
                if (over or under) else "unchanged"))
        out += ["", "## Per test: where each flag's final value comes from", ""]
        for rel, masked, state, over, under, dep, prop, notes in md:
            out.append("- **%s**: " % rel + "; ".join(
                "%s %s by %s" % (f, {"def": "defined", "undef": "undefined", "init": "unchanged",
                                     "depends": "count-dependent"}[state[f][0]], state[f][1])
                for f in ALL if f in masked or f in under) + ("" if not notes else " (" + "; ".join(notes) + ")"))
        Path(args.md).write_text("\n".join(out) + "\n")
        print("wrote " + args.md)


if __name__ == "__main__":
    main()
