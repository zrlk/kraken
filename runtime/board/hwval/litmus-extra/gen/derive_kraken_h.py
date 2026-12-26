#!/usr/bin/env python3
"""Fill the rule-H records' "kraken_h" in ../../litmus/home/kraken_states_split.json from Kraken's rule H as
written in the model, without running Kraken: for every access of every rule-H separating test, the access's size
and byte offset in its 64-byte line (from gen_extra.py's location offsets and the instruction's immediate), then
Kraken's atomicOK at the pinned model revision MODEL_REV:

  AArch64 (Kraken/Promising/AArch64.lean): lse2PlainRow = false, so atomicOK = naturally aligned on both rows
    (theorem atomicOK_eq), for plain and strict accesses alike; a CASP is aligned to the pair's total size.
  x86-64 (Kraken/Promising/X64.lean): locked: addr % 64 + n <= 64; plain: naturally aligned, or n < 8 and
    addr % 8 + n <= 8.

A test is "fault" on a row if any of its accesses fails atomicOK (Kraken stops the program there), else
"one event" (its states are the base Kraken states already in the file). Each record says it is derived, not a
Kraken run. compare.py then uses these verdicts instead of "pending H", and notes where the model's verdict
differs from the RULEH_SPEC row.

Usage: derive_kraken_h.py [--check]   (--check: print the table and compare with the file; write nothing)
"""
import json
import pathlib
import re
import sys

import gen_extra

MODEL_REV = "d7a84f33b04e149a9ecf03d89d6984409fd407d1"
SOURCE = "derived from atomicOK at d7a84f33, not a Kraken run"
BASE = pathlib.Path(__file__).resolve().parent.parent
SPLIT_JSON = BASE.parent / "litmus/home/kraken_states_split.json"

X86_SIZE = {"q": 8, "l": 4, "w": 2, "b": 1}
A64_SIZE = {"X": 8, "W": 4}


def x86_accesses(text, loc_off):
    """-> [(mnemonic, n, offset, locked)] for every memory operand of an x86 test body."""
    out = []
    for cell in re.split(r"[|;\n]", text):
        cell = cell.strip()
        m = re.match(r"(lock\s+)?([a-z]+)\s+(.*)$", cell)
        if not m or "(" not in m.group(3):
            continue
        mn = m.group(2)
        mo = re.search(r"(-?\d*)\((x|%r\w+)\)", m.group(3))
        imm = int(mo.group(1) or 0)
        n = X86_SIZE[mn[-1]]
        locked = bool(m.group(1)) or mn.startswith("xchg")
        out.append((("lock " if m.group(1) else "") + mn, n, loc_off + imm, locked))
    return out


def a64_accesses(init, text, loc_off):
    """-> [(mnemonic, n, offset, strict)] for every memory access of an AArch64 test body: a register that the
    init block sets to x holds x (at loc_off in its line); ADD Xd,Xn,#imm adds to it."""
    out = []
    regoff = {m.group(1): loc_off for m in re.finditer(r"\d+:(X\d+)=x\b", init)}
    rows = [r for r in text.split("\n") if "|" in r or ";" in r]
    for row in rows:
        for cell in row.split("|"):
            cell = cell.strip().rstrip(";").strip()
            m = re.match(r"ADD\s+(X\d+),(X\d+),#(\d+)$", cell)
            if m:
                regoff[m.group(1)] = regoff[m.group(2)] + int(m.group(3))
                continue
            m = re.match(r"([A-Z]+)\s+(.*)\[(X\d+)(?:,#(\d+))?\]$", cell)
            if not m:
                continue
            mn, ops, base, imm = m.group(1), [o.strip() for o in m.group(2).split(",") if o.strip()], m.group(3), m.group(4)
            if mn == "CASP":
                n = 2 * A64_SIZE[ops[0][0]]          # the pair's total size
            elif mn in ("STXR", "STLXR"):
                n = A64_SIZE[ops[1][0]]              # STXR Ws, Xt, [Xn]: the data register
            else:
                n = A64_SIZE[ops[-1][0]] if mn.startswith(("CAS", "SWP", "LDADD")) else A64_SIZE[ops[0][0]]
            strict = mn not in ("LDR", "STR")
            out.append((mn, n, regoff[base] + int(imm or 0), strict))
    return out


def natural(n, off):
    return off % n == 0


def x86_ok(n, off, locked):
    a = off
    return (a % 64 + n <= 64) if locked else (natural(n, a) or (n < 8 and a % 8 + n <= 8))


def derive(test):
    """-> ({row: verdict}, [accesses], why) for one rule-H test path."""
    f = BASE / "inputs" / test
    init, rest = f.read_text().split("{", 1)[1].split("}", 1)
    body = rest.split("exists")[0]
    base = pathlib.PurePath(test).stem
    if test.startswith("split/"):
        loc_off = gen_extra.SPLIT[base][0]["x"]
        acc = x86_accesses(body, loc_off)
        bad = [a for a in acc if not x86_ok(a[1], a[2], a[3])]
        return {"x86": "fault" if bad else "one event"}, acc, bad
    if test.startswith("ruleh-x86/"):
        acc = x86_accesses(body, 0)
        bad = [a for a in acc if not x86_ok(a[1], a[2], a[3])]
        return {"x86": "fault" if bad else "one event"}, acc, bad
    loc_off = gen_extra.MISALIGN_A64[base]["x"] if test.startswith("misalign-a64/") else 0
    acc = a64_accesses(init, body, loc_off)
    bad = [a for a in acc if not natural(a[1], a[2])]
    v = "fault" if bad else "one event"
    return {"lse2": v, "base": v}, acc, bad


def main():
    check = "--check" in sys.argv[1:]
    raw = SPLIT_JSON.read_text()
    d = json.loads(raw)
    rows_out, differ = [], 0
    for test, r in sorted(d["tests"].items()):
        rh = r.get("ruleh")
        if not rh:
            continue
        got, acc, bad = derive(test)
        if not acc:
            raise SystemExit(f"derive_kraken_h.py: {test}: no memory access parsed")
        if set(got) != set(rh["h"]):
            raise SystemExit(f"derive_kraken_h.py: {test}: rows {sorted(got)} vs spec {sorted(rh['h'])}")
        rec = {"kraken_rev": MODEL_REV, "source": SOURCE}
        for row, v in got.items():
            why = ("; ".join(f"{a[0]} {a[1]} bytes at line offset {a[2] % 64}" for a in bad) + " fails atomicOK"
                   if bad else "every access passes atomicOK")
            rec[row] = {"fault": why} if v == "fault" else {"verdict": "one event", "why": why}
            spec = rh["h"][row]
            same = (v == "fault") == ("fault" in spec)
            differ += not same
            rows_out.append(f"{test:52s} {row:5s} model {v:9s} spec {spec:27s} {'same' if same else 'DIFFERS'}  "
                            + ", ".join(f"{a[0]}/{a[1]}@{a[2]}" for a in acc))
        rh["kraken_h"] = rec
    print("\n".join(rows_out))
    print(f"{len(rows_out)} rows, {differ} where the model's verdict differs from RULEH_SPEC (fault vs one event)")
    new = json.dumps(d, indent=1, sort_keys=True) + "\n"
    if check:
        print("file is " + ("UP TO DATE" if new == raw else "NOT up to date"))
        return 0 if new == raw else 1
    SPLIT_JSON.write_text(new)
    print(f"wrote {SPLIT_JSON}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
