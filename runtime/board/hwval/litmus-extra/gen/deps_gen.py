#!/usr/bin/env python3
"""AArch64 dependency-edge litmus tests, generated from Kraken's dependency table.

Usage:
  deps_gen.py tests                     write ../inputs/deps-a64/*.litmus and EDGES.json
  deps_gen.py states --kraken BIN [--kraken-alt LABEL=BIN] --herd-root DIR --herdpin FILE
                                        run Kraken and the pinned herd on every test and write
                                        ../../litmus/home/kraken_states_deps.json
  deps_gen.py kit [--litmus7 PATH]      write the litmus7 kit ../arm64-deps/
  deps_gen.py --selftest                check the generator's own invariants

Each test isolates ONE register dependency that Kraken's table claims (or claims
is absent): `Operation.deps` in Kraken/AArch64/Deps.lean, refined per state by
`deps` and `depsLSE2` in Kraken/Promising/AArch64.lean, and turned into views by
`instrViews`/`finishInstr` in Kraken/Promising/Machine.lean. Two shapes:

- MP (read-to-read): P0 writes x, DMB ST, writes y; P1 reads y, carries the value
  through the edge under test into the address of a read of x.
  `exists (1:Xs=1 /\\ 1:Xr=0)` is forbidden exactly when the edge orders the reads.
- LB (read-to-write): P0 reads x, carries the value through the edge under test
  into the data, address or control of a write of y; P1 reads y, DMB SY, writes x.
  `exists (0:X0=1 /\\ 1:X0=1)` is forbidden exactly when the edge orders the write.

Everything else in a test (DMB ST, DMB SY, plain accesses) is the same in every
test of a shape, so the edge is the only thing that can forbid the outcome. Where
an acquire or release would order the accesses by itself (LDAR/LDAPR as the first
read, STLR/STLXR/CASL as the write), the combination is left out and listed in
EDGES.json "excluded". The table's verdict for each test ("table": forbid when
the edge is claimed, allow when the table claims no edge) is recorded next to
Kraken's and herd's, so a transcription error shows up as Kraken != table.
"""
import argparse
import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
EXTRA = HERE.parent                                  # litmus-extra/
INPUTS = EXTRA / "inputs"
CORPUS = "deps-a64"
OUT = INPUTS / CORPUS
KIT_DIR = EXTRA / "arm64-deps"
STATES = EXTRA.parent / "litmus" / "home" / "kraken_states_deps.json"
KRAKEN_REV = "147dae44"

# --------------------------------------------------------------------------
# test model

class T:
    """One test. claim: the table claims the edge (forbid) or not (allow);
    claim_lse2: the same under FEAT_LSE2 (`depsLSE2`) when it differs."""

    def __init__(self, name, cls, form, claim, clause, shape, p0, p1, exists, decls=None, regs=None,
                 note="", claim_lse2=None):
        self.name, self.cls, self.form, self.claim, self.clause = name, cls, form, claim, clause
        self.shape, self.p0, self.p1, self.exists = shape, p0, p1, exists
        self.decls = decls or ["int64_t x", "int64_t y", "int64_t z"]
        self.regs = regs or {}
        self.note, self.claim_lse2 = note, claim_lse2

    def text(self):
        init = " " + "; ".join(self.decls) + ";\n"
        lines = []
        regs = dict(self.regs)
        # every register a thread reads before writing starts at 0 (litmus7 leaves it undefined)
        for p, code in ((0, self.p0), (1, self.p1)):
            for r in read_first(code):
                regs.setdefault((p, r), "0")
        # registers are declared with their type (64-bit if the thread names them as Xn anywhere),
        # so that litmus7 does not guess `int` for them; registers holding a location stay untyped
        for p, code in ((0, self.p0), (1, self.p1)):
            text = " ".join(code)
            names = {int(n) for n in re.findall(r"\b[XW](\d+)\b", text)} | {int(r[1:]) for (q, r) in regs if q == p}
            items = []
            for n in sorted(names):
                v = regs.get((p, f"X{n}"))
                ty = "int64_t" if re.search(rf"\bX{n}\b", text) or v is not None else "int32_t"
                if v is not None and not re.fullmatch(r"-?\d+", v):
                    items.append(f"{p}:X{n}={v}")
                else:
                    items.append(f"{ty} {p}:X{n}" + (f"={v}" if v is not None else ""))
            lines.append(" " + "; ".join(items) + ";")
        w0 = max(len(s) for s in self.p0 + ["P0"]) + 1
        w1 = max(len(s) for s in self.p1 + ["P1"]) + 1
        rows = [f" {'P0':<{w0}}| {'P1':<{w1}};"]
        for i in range(max(len(self.p0), len(self.p1))):
            a = self.p0[i] if i < len(self.p0) else ""
            b = self.p1[i] if i < len(self.p1) else ""
            rows.append(f" {a:<{w0}}| {b:<{w1}};")
        return (f"AArch64 {self.name}\n{{\n{init}" + "\n".join(lines) + "\n}\n" + "\n".join(rows)
                + f"\nexists ({self.exists})\n")

    def record(self):
        r = {"class": self.cls, "form": self.form, "shape": self.shape,
             "table": "forbid" if self.claim else "allow", "clause": self.clause}
        if self.claim_lse2 is not None:
            r["table_lse2"] = "forbid" if self.claim_lse2 else "allow"
        if self.note:
            r["note"] = self.note
        return r


RMW_OPS = ("SWP", "LDADD", "LDCLR", "LDEOR", "LDSET", "LDSMAX", "LDSMIN", "LDUMAX", "LDUMIN")


def read_first(code):
    """The registers (as Xn) a thread's code reads before it writes them."""
    written, first = set(), []
    for ins in code:
        if ins.endswith(":") or " " not in ins:
            continue
        mn, rest = ins.split(None, 1)
        mn = mn.upper()
        addr = re.search(r"\[[^\]]*\]", rest)
        ops = [f"X{n}" for n in re.findall(r"\b[XW](\d+)\b", rest[:addr.start()] if addr else rest)]
        base = [f"X{n}" for n in re.findall(r"\b[XW](\d+)\b", addr.group(0))] if addr else []
        if mn.startswith(("STR", "STUR", "STP", "STLR")):
            rd, wr = ops, []
        elif mn.startswith(("STXR", "STLXR", "STXP", "STLXP")):
            rd, wr = ops[1:], ops[:1]
        elif mn in ("CMP", "CMN", "TST", "CCMP", "CCMN", "CBZ", "CBNZ", "TBZ", "TBNZ"):
            rd, wr = ops, []
        elif mn.startswith("CASP"):
            rd, wr = ops, ops[:2]
        elif mn.startswith("CAS"):
            rd, wr = ops, ops[:1]
        elif mn.startswith(RMW_OPS):
            rd, wr = ops[:1], ops[1:]
        elif mn.startswith(("LDP", "LDXP", "LDAXP")):
            rd, wr = [], ops[:2]
        elif mn.startswith("LD"):
            rd, wr = [], ops[:1]
        elif mn in ("BFI", "BFXIL", "MOVK"):
            rd, wr = ops, ops[:1]
        elif mn.startswith("B") or mn in ("DMB", "DSB", "ISB"):
            rd, wr = [], []
        else:
            rd, wr = ops[1:], ops[:1]
        for r in rd + base:
            if r not in written and r not in first:
                first.append(r)
        written |= set(wr)
    return first


def safe(s):
    """A test-name fragment: letters, digits, '.', '-' only."""
    s = s.replace("#", "").replace("!", "pre").replace(",", "-").replace(" ", "")
    return re.sub(r"[^A-Za-z0-9.\-]", "", s)


# --------------------------------------------------------------------------
# shapes

# every location is accessed in one width only (Kraken refuses mixed-size accesses):
# the fixed halves of the shapes use the width of the access under test
TY = {8: "int64_t", 4: "int32_t", 2: "int16_t", 1: "int8_t"}
ST = {8: "STR X9", 4: "STR W9", 2: "STRH W9", 1: "STRB W9"}
LD = {8: "LDR X0", 4: "LDR W0", 2: "LDRH W0", 1: "LDRB W0"}


def width(mn, reg):
    """Access width in bytes of an instruction form (mnemonic, register)."""
    if mn in ("LDRSW", "LDURSW", "LDPSW"):
        return 4
    if mn[-1] in "BH" and mn not in ("SMULH", "UMULH"):
        return {"B": 1, "H": 2}[mn[-1]]
    return 4 if reg[0] == "W" else 8


def mp_p0(wx=8, wy=8, y1=False):
    return ["MOV X9,#1", f"{ST[wx]},[X1]", "DMB ST", f"{ST[wy]},[X2" + (f",#{wy}]" if y1 else "]")]


def lb_p1(wy=8, y1=False):
    return [f"{LD[wy]},[X2" + (f",#{wy}]" if y1 else "]"), "DMB SY", "MOV X9,#1", "STR X9,[X1]"]


MP_P0 = mp_p0()
LB_P1 = lb_p1()


def mp(name, cls, form, claim, clause, p1, src="X0", res="X5", y_pair=False, x_pair=False, decls=None,
       regs=None, note="", claim_lse2=None, extra_exists="", src_y1=False, wx=8, wy=8, wz=8):
    """P1 reads y into `src`, ..., reads x into `res`. P1's registers: X2=y, X6=x, X3=z."""
    d = decls or [f"{TY[wx]} x{'[2]' if x_pair else ''}", f"{TY[wy]} y{'[2]' if y_pair or src_y1 else ''}",
                  f"{TY[wz]} z[2]"]
    r = {(0, "X1"): "x", (0, "X2"): "y", (1, "X2"): "y", (1, "X6"): "x", (1, "X3"): "z"}
    r.update(regs or {})
    ex = f"1:{src}=1 /\\ 1:{res}=0" + extra_exists
    return T(name, cls, form, claim, clause, "MP", mp_p0(wx, wy, src_y1), p1, ex, d, r, note, claim_lse2)


def lb(name, cls, form, claim, clause, p0, y_pair=False, read_y1=False, decls=None, regs=None, note="",
       claim_lse2=None, extra_exists="", p1=None, wy=8, wz=8):
    """P0 reads x into X0, ..., writes y. P0's registers: X1=x, X2=y, X3=z."""
    d = decls or ["int64_t x", f"{TY[wy]} y{'[2]' if y_pair or read_y1 else ''}", f"{TY[wz]} z[2]"]
    r = {(0, "X1"): "x", (0, "X2"): "y", (0, "X3"): "z", (1, "X1"): "x", (1, "X2"): "y"}
    r.update(regs or {})
    ex = "0:X0=1 /\\ 1:X0=1" + extra_exists
    return T(name, cls, form, claim, clause, "LB", p0, p1 or lb_p1(wy, read_y1), ex, d, r, note, claim_lse2)


# --------------------------------------------------------------------------
# the table, transcribed (Kraken f676c1f2). Each clause names the lines it is from.

C_ADDR = "Deps.lean load/loadA/loadU/LDP/LDAR/LDXP/CAS/SWP/LDOP/CASP: addrRegs = base ++ offset register (AddrExpr.addrRegs)"
C_LOADDEFS = "Deps.lean: loads put their destinations in loadDefs (LDP/LDXP/CASP: both; CAS: Rs; SWP/LDOP: Rt); Machine.lean finishInstr: fromLoads"
C_ALU = "Deps.lean alu: dataRegs = sources, defs = destination (BFM, MOVK: the destination is a source; ADC/SBC: nzcv is a source; MOVZ/MOVN: no source)"
C_FLAGS = "Deps.lean alu ... true: flag-setting ops define nzcv; ADC/SBC read nzcv as data; CCMP/CCMN: dataRegs = sources, condRegs = nzcv, defs = nzcv"
C_WB_ST = "Deps.lean store: defs = AddrExpr.wbDefs (written-back base), dataRegsPer = [src] with write-back; Machine.lean instrViews: the data feeds the store only, the written-back base gets the address views"
C_WB_STP = "Deps.lean STP: dataRegsPer = [src1, src2]; Machine.lean instrViews: per-store data feeds the stores only, not the written-back base"
C_WB_LD = "Deps.lean load: defs = wbDefs; the written-back base gets the address views only (the loaded value is in loadDefs)"
C_DATA = "Deps.lean store/storeU/STP/STLR/SWP/LDOP/CAS/CASP: dataRegs = data register(s) (STP: dataRegsPer per store)"
C_STX = "Promising/AArch64.lean deps: STXR/STXP dataRegs := [] (herd reads them with read_reg_ord)"
C_ADDR_ST = "Deps.lean store/storeU/STP/STXR/SWP/LDOP/CAS/CASP: addrRegs = base ++ offset register"
C_CTRL = "Deps.lean condBranch: CBZ/CBNZ/TBZ/TBNZ condRegs = tested register, B.cond condRegs = nzcv, isBranch; Machine.lean: vCAP joins the condition's write view (orders later writes only)"
C_CTRL_ISB = "Deps.lean condBranch (isBranch, vCAP) and the ISB step of Promising/AArch64.lean: control dependency followed by ISB orders later reads"
C_PICK = "Promising/AArch64.lean deps: CSEL family dataRegs := the selected source only; Deps.lean pick: condRegs = nzcv, isPick (Machine.lean: the condition joins the write view only)"
C_CAS = "Deps.lean CAS/CASP: condRegs = Rs (comparand orders the write), casLike; Machine.lean finishInstr: after a successful CAS, Rs depends on its old value OR on the read (both executions)"
C_NONE = "Deps.lean: MOVZ/MOVN (alu dst []), B (no registers), a redefinition kills the old dependency"

SHIFT = {"X": 3, "W": 2, "H": 1, "B": 0}
MODES_ALL = ["base", "reg", "lsl", "sxtw", "uxtw", "pre", "post"]
MODES_3 = ["base", "reg", "post"]


def addr_mode(mode, size, base_reg, dep):
    """-> (setup lines, operand) for an access whose address depends on `dep` (a zero
    with a dependency), in the given mode; base_reg holds the location."""
    if mode in ("base", "pre", "post", "imm"):
        setup = [f"ADD X8,{base_reg},{dep}"]
        return setup, {"base": "[X8]", "pre": "[X8,#0]!", "post": "[X8],#0", "imm": "[X8,#0]"}[mode]
    w = "W" + dep[1:]
    return [], {"reg": f"[{base_reg},{dep}]", "lsl": f"[{base_reg},{dep},LSL #{SHIFT[size]}]",
                "sxtw": f"[{base_reg},{w},SXTW]", "uxtw": f"[{base_reg},{w},UXTW]"}[mode]


def gen_addr():
    """MP: the address of P1's second read (of x) depends on the first read (of y)."""
    out = []
    plain = [("LDR", "X5", "X", MODES_ALL), ("LDR", "W5", "W", MODES_ALL), ("LDRB", "W5", "B", MODES_ALL),
             ("LDRH", "W5", "H", MODES_ALL), ("LDRSB", "X5", "B", MODES_3), ("LDRSB", "W5", "B", MODES_3),
             ("LDRSH", "X5", "H", MODES_3), ("LDRSH", "W5", "H", MODES_3), ("LDRSW", "X5", "W", MODES_3)]
    for mn, rd, size, modes in plain:
        for mode in modes:
            setup, a = addr_mode(mode, size, "X6", "X7")
            form = f"{mn} {rd[0]} {mode}"
            out.append(mp(f"MP+addr-{safe(mn)}{rd[0]}-{mode}", "addr", form, True, C_ADDR,
                          ["LDR X0,[X2]", "EOR X7,X0,X0"] + setup + [f"{mn} {rd},{a}"], wx=width(mn, rd)))
    for mn, rd in [("LDUR", "X5"), ("LDUR", "W5"), ("LDURB", "W5"), ("LDURH", "W5"), ("LDURSB", "X5"),
                   ("LDURSH", "X5"), ("LDURSW", "X5")]:
        out.append(mp(f"MP+addr-{mn}{rd[0]}", "addr", f"{mn} {rd[0]} imm", True, C_ADDR,
                      ["LDR X0,[X2]", "EOR X7,X0,X0", "ADD X8,X6,X7", f"{mn} {rd},[X8,#0]"], wx=width(mn, rd)))
    for mn, r1, r2 in [("LDP", "X5", "X4"), ("LDP", "W5", "W4"), ("LDPSW", "X5", "X4")]:
        for mode in ("base", "pre", "post"):
            setup, a = addr_mode(mode, "X", "X6", "X7")
            out.append(mp(f"MP+addr-{mn}{r1[0]}-{mode}", "addr", f"{mn} {r1[0]} {mode}", True, C_ADDR,
                          ["LDR X0,[X2]", "EOR X7,X0,X0"] + setup + [f"{mn} {r1},{r2},{a}"], x_pair=True,
                          wx=width(mn, r1)))
    for mn, rd in [("LDAR", "X5"), ("LDAR", "W5"), ("LDARB", "W5"), ("LDARH", "W5"), ("LDAPR", "X5"),
                   ("LDAPR", "W5"), ("LDAPRB", "W5"), ("LDAPRH", "W5"), ("LDXR", "X5"), ("LDXR", "W5"),
                   ("LDXRB", "W5"), ("LDXRH", "W5"), ("LDAXR", "X5")]:
        out.append(mp(f"MP+addr-{mn}{rd[0]}", "addr", f"{mn} {rd[0]}", True, C_ADDR,
                      ["LDR X0,[X2]", "EOR X7,X0,X0", "ADD X8,X6,X7", f"{mn} {rd},[X8]"], wx=width(mn, rd)))
    for mn in ("LDXP", "LDAXP"):
        out.append(mp(f"MP+addr-{mn}", "addr", f"{mn} X", True, C_ADDR,
                      ["LDR X0,[X2]", "EOR X7,X0,X0", "ADD X8,X6,X7", f"{mn} X5,X4,[X8]"], x_pair=True))
    # read part of an RMW (X9 = 0: SWP/LDADD... leave x unchanged where they can)
    for mn, rs, rt in [("SWP", "X9", "X5"), ("SWP", "W9", "W5"), ("SWPB", "W9", "W5"), ("SWPH", "W9", "W5"),
                       ("SWPA", "X9", "X5"), ("LDADD", "X9", "X5"), ("LDADD", "W9", "W5"), ("LDADDB", "W9", "W5"),
                       ("LDADDH", "W9", "W5"), ("LDADDA", "X9", "X5"), ("LDCLR", "X9", "X5"), ("LDEOR", "X9", "X5"),
                       ("LDSET", "X9", "X5"), ("LDSMAX", "X9", "X5"), ("LDSMIN", "X9", "X5"), ("LDUMAX", "X9", "X5"),
                       ("LDUMIN", "X9", "X5")]:
        out.append(mp(f"MP+addr-{mn}{rs[0]}", "addr", f"{mn} {rs[0]} (read)", True, C_ADDR,
                      ["LDR X0,[X2]", "EOR X7,X0,X0", "ADD X8,X6,X7", f"{mn} {rs},{rt},[X8]"], wx=width(mn, rs)))
    # CAS: comparand X5 = 0 (initial value): reads 0 -> succeeds and X5 stays 0; reads 1 -> X5 = 1
    for mn, rs, rt in [("CAS", "X5", "X9"), ("CAS", "W5", "W9"), ("CASB", "W5", "W9"), ("CASH", "W5", "W9"),
                       ("CASA", "X5", "X9")]:
        out.append(mp(f"MP+addr-{mn}{rs[0]}", "addr", f"{mn} {rs[0]} (read)", True, C_ADDR,
                      ["LDR X0,[X2]", "EOR X7,X0,X0", "ADD X8,X6,X7", f"{mn} {rs},{rt},[X8]"], wx=width(mn, rs)))
    for r in ("X", "W"):
        out.append(mp(f"MP+addr-CASP{r}", "addr", f"CASP {r} (read)", True, C_ADDR,
                      ["LDR X0,[X2]", "EOR X7,X0,X0", "ADD X8,X6,X7", f"CASP {r}4,{r}5,{r}10,{r}11,[X8]"],
                      res="X4", x_pair=True, wx=width("CASP", r)))
    return out


def gen_src():
    """MP: the register a load form writes carries the dependency (fixed sink: EOR + register-offset LDR)."""
    out = []
    sink = lambda s: [f"EOR X7,{s},{s}", "LDR X5,[X6,X7]"]
    for mn, rd, a in [("LDR", "W0", "[X2]"), ("LDRB", "W0", "[X2]"), ("LDRH", "W0", "[X2]"), ("LDRSB", "X0", "[X2]"),
                      ("LDRSB", "W0", "[X2]"), ("LDRSH", "X0", "[X2]"), ("LDRSW", "X0", "[X2]"),
                      ("LDUR", "X0", "[X2,#0]"), ("LDURB", "W0", "[X2,#0]"), ("LDURSW", "X0", "[X2,#0]"),
                      ("LDR", "X0", "[X2,X10]"), ("LDR", "X0", "[X2],#0"), ("LDR", "X0", "[X2,#0]!"),
                      ("LDXR", "X0", "[X2]"), ("LDXR", "W0", "[X2]"), ("LDXRB", "W0", "[X2]")]:
        mode = {"[X2]": "", "[X2,#0]": "", "[X2,X10]": "-reg", "[X2],#0": "-post", "[X2,#0]!": "-pre"}[a]
        out.append(mp(f"MP+src-{mn}{rd[0]}{mode}", "src", f"{mn} {rd[0]}{mode}", True, C_LOADDEFS,
                      [f"{mn} {rd},{a}"] + sink("X0"), wy=width(mn, rd)))
    for mn, r in [("LDP", "X"), ("LDP", "W"), ("LDPSW", "X"), ("LDXP", "X")]:
        for slot in (1, 2):
            regs = f"{r}0,{r}4" if slot == 1 else f"{r}4,{r}0"
            out.append(mp(f"MP+src-{mn}{r}-dst{slot}", "src", f"{mn} {r} destination {slot}", True, C_LOADDEFS,
                          [f"{mn} {regs},[X2]"] + sink("X0"), y_pair=True, src_y1=(slot == 2), wy=width(mn, r)))
    for mn, rs, rt in [("SWP", "X10", "X0"), ("SWPB", "W10", "W0"), ("LDADD", "X10", "X0"), ("LDADDH", "W10", "W0"),
                       ("LDCLR", "X10", "X0"), ("LDEOR", "X10", "X0"), ("LDSET", "X10", "X0"), ("LDSMAX", "X10", "X0"),
                       ("LDUMIN", "X10", "X0")]:
        out.append(mp(f"MP+src-{mn}{rt[0]}", "src", f"{mn} {rt[0]} Rt", True, C_LOADDEFS,
                      [f"{mn} {rs},{rt},[X2]"] + sink("X0"), wy=width(mn, rt)))
    for mn, rs, rt in [("CAS", "X0", "X10"), ("CAS", "W0", "W10"), ("CASB", "W0", "W10")]:
        out.append(mp(f"MP+src-{mn}{rs[0]}", "src", f"{mn} {rs[0]} Rs (failed compare: the value read)", True,
                      C_LOADDEFS, [f"{mn} {rs},{rt},[X2]"] + sink("X0"), wy=width(mn, rs)))
    for slot in (1, 2):
        out.append(mp(f"MP+src-CASP-rs{slot}", "src", f"CASP X Rs pair register {slot}", True, C_LOADDEFS,
                      ["CASP X0,X1,X10,X11,[X2]"] + sink("X0" if slot == 1 else "X1"),
                      src="X0" if slot == 1 else "X1", y_pair=True, src_y1=(slot == 2)))
    return out


# (label, lines, destination register, claim, clause)
ALU = [
    ("ADD-imm", ["ADD X8,X0,#1"], True), ("ADD-reg1", ["ADD X8,X0,X10"], True), ("ADD-reg2", ["ADD X8,X10,X0"], True),
    ("ADD-lsl", ["ADD X8,X10,X0,LSL #2"], True), ("ADD-uxtw", ["ADD X8,X10,W0,UXTW"], True),
    ("ADD-sxtw", ["ADD X8,X10,W0,SXTW"], True), ("ADDS", ["ADDS X8,X0,#1"], True),
    ("SUB-imm", ["SUB X8,X0,#1"], True), ("SUB-reg", ["SUB X8,X10,X0"], True), ("SUBS", ["SUBS X8,X0,X10"], True),
    ("NEG", ["NEG X8,X0"], True), ("ADC", ["ADC X8,X0,XZR"], True), ("ADCS", ["ADCS X8,XZR,X0"], True),
    ("SBC", ["SBC X8,X0,XZR"], True), ("SBCS", ["SBCS X8,XZR,X0"], True),
    ("MADD-1", ["MADD X8,X0,X11,X10"], True), ("MADD-acc", ["MADD X8,X10,X11,X0"], True), ("MUL", ["MUL X8,X0,X11"], True),
    ("MSUB", ["MSUB X8,X0,X11,X10"], True), ("MNEG", ["MNEG X8,X11,X0"], True),
    ("SDIV", ["SDIV X8,X0,X11"], True), ("UDIV", ["UDIV X8,X0,X11"], True), ("SDIV-divisor", ["SDIV X8,X11,X0"], True),
    ("SMULH", ["SMULH X8,X0,X11"], True), ("UMULH", ["UMULH X8,X11,X0"], True),
    ("SMADDL", ["SMADDL X8,W0,W11,X10"], True), ("UMADDL", ["UMADDL X8,W11,W0,X10"], True),
    ("SMSUBL", ["SMSUBL X8,W0,W11,X10"], True), ("UMSUBL", ["UMSUBL X8,W11,W10,X0"], True),
    ("SMULL", ["SMULL X8,W0,W11"], True), ("UMULL", ["UMULL X8,W11,W0"], True),
    ("AND-imm", ["AND X8,X0,#1"], True), ("AND-reg", ["AND X8,X11,X0"], True), ("ANDS", ["ANDS X8,X0,#1"], True),
    ("ORR-imm", ["ORR X8,X0,#2"], True), ("ORR-reg", ["ORR X8,X10,X0"], True), ("MOV-reg", ["MOV X8,X0"], True),
    ("ORN", ["ORN X8,X10,X0"], True), ("MVN", ["MVN X8,X0"], True),
    ("EOR-imm", ["EOR X8,X0,#1"], True), ("EOR-reg", ["EOR X8,X10,X0"], True), ("EOR-self", ["EOR X8,X0,X0"], True),
    ("EON", ["EON X8,X10,X0"], True), ("BIC", ["BIC X8,X10,X0"], True), ("BICS", ["BICS X8,X0,X10"], True),
    ("BFI-src", ["BFI X8,X0,#0,#8"], True), ("BFI-dst", ["BFI X0,X10,#8,#8"], True, "X0"),
    ("BFXIL-src", ["BFXIL X8,X0,#0,#8"], True),
    ("SBFX", ["SBFX X8,X0,#0,#8"], True), ("UBFX", ["UBFX X8,X0,#0,#8"], True), ("LSL-imm", ["LSL X8,X0,#1"], True),
    ("LSR-imm", ["LSR X8,X0,#1"], True), ("ASR-imm", ["ASR X8,X0,#1"], True), ("SXTB", ["SXTB X8,W0"], True),
    ("SXTH", ["SXTH X8,W0"], True), ("SXTW", ["SXTW X8,W0"], True), ("UXTB", ["UXTB W8,W0"], True),
    ("UXTH", ["UXTH W8,W0"], True),
    ("CLZ", ["CLZ X8,X0"], True), ("CLS", ["CLS X8,X0"], True), ("RBIT", ["RBIT X8,X0"], True),
    ("REV", ["REV X8,X0"], True), ("REV16", ["REV16 X8,X0"], True), ("REV32", ["REV32 X8,X0"], True),
    ("EXTR-1", ["EXTR X8,X0,X10,#4"], True), ("EXTR-2", ["EXTR X8,X10,X0,#4"], True), ("ROR-imm", ["ROR X8,X0,#4"], True),
    ("LSLV", ["LSL X8,X0,X10"], True), ("LSLV-amount", ["LSL X8,X11,X0"], True), ("LSRV", ["LSR X8,X0,X10"], True),
    ("ASRV", ["ASR X8,X0,X10"], True), ("RORV", ["ROR X8,X11,X0"], True),
    ("MOVK-dst", ["MOVK X0,#0,LSL #16"], True, "X0"),
    ("W-ADD", ["ADD W8,W0,#1"], True), ("W-EOR", ["EOR W8,W0,W0"], True),
    ("flags-CMP-ADC", ["CMP X0,#1", "ADC X8,XZR,XZR"], True), ("flags-CMP-SBC", ["CMP X0,#1", "SBC X8,XZR,XZR"], True),
    ("flags-CMPreg-ADC", ["CMP X10,X0", "ADC X8,XZR,XZR"], True), ("flags-CMN-ADC", ["CMN X0,#1", "ADC X8,XZR,XZR"], True),
    ("flags-TST-ADC", ["TST X0,#1", "ADC X8,XZR,XZR"], True), ("flags-ADDS-ADC", ["ADDS X12,X0,#0", "ADC X8,XZR,XZR"], True),
    ("flags-CCMP-src", ["CMP X10,#0", "CCMP X0,#1,#0,EQ", "ADC X8,XZR,XZR"], True),
    ("flags-CCMP-cond", ["CMP X0,#1", "CCMP X10,#0,#0,EQ", "ADC X8,XZR,XZR"], True),
    ("flags-CCMN-src", ["CMP X10,#0", "CCMN X0,#1,#0,EQ", "ADC X8,XZR,XZR"], True),
    ("flags-CCMPreg-src", ["CMP X10,#0", "CCMP X10,X0,#0,EQ", "ADC X8,XZR,XZR"], True),
    # no edge claimed
    ("none-MOVZ", ["MOV X8,#0"], False), ("none-MOVN", ["MOVN X8,#0"], False),
    ("none-MOVZ-lsl", ["MOVZ X8,#1,LSL #16"], False), ("none-kill", ["MOV X8,X0", "MOV X8,#0"], False),
    ("none-flags-kill", ["CMP X0,#1", "CMP X10,#0", "ADC X8,XZR,XZR"], False),
]


def gen_alu():
    out = []
    for e in ALU:
        label, lines, claim = e[0], e[1], e[2]
        dst = e[3] if len(e) > 3 else "X8"
        clause = C_NONE if not claim else (C_FLAGS if label.startswith("flags") else C_ALU)
        out.append(mp(f"MP+alu-{label}", "alu" if claim else "none", " ; ".join(lines), claim, clause,
                      ["LDR X0,[X2]"] + lines + [f"EOR X7,{dst},{dst}", "LDR X5,[X6,X7]"],
                      regs={(1, "X10"): "0", (1, "X11"): "1"}))
    return out


WB_DATA = ("no edge: the STR (immediate) pseudocode computes the written-back base from the base and the offset, "
           "never from Rt (Arm ARM B2.3.2); herd makes it depend on the data")


def gen_wb():
    out = []
    # MP: written-back base of a store whose DATA is the value read (the hardware-found case)
    for mn, rt in [("STR", "X0"), ("STR", "W0"), ("STRB", "W0"), ("STRH", "W0")]:
        for mode, a in (("post", "[X3],#0"), ("pre", "[X3,#0]!")):
            out.append(mp(f"MP+wb-data-{mn}{rt[0]}-{mode}", "wb", f"{mn} {rt[0]} {mode}: data -> written-back base",
                          False, C_WB_ST, ["LDR X0,[X2]", f"{mn} {rt},{a}", "SUB X7,X3,X3", "LDR X5,[X6,X7]"], note=WB_DATA,
                          wz=width(mn, rt)))
    for r in ("X", "W"):
        for mode, a in (("post", "[X3],#0"), ("pre", "[X3,#0]!")):
            out.append(mp(f"MP+wb-data-STP{r}-{mode}", "wb", f"STP {r} {mode}: data -> written-back base", False,
                          C_WB_STP, ["LDR X0,[X2]", f"STP {r}0,{r}0,{a}", "SUB X7,X3,X3", "LDR X5,[X6,X7]"],
                          wz=width("STP", r)))
    # MP: written-back base of a load: depends on the base, not on the value loaded
    for mn, rd, a, yp in [("LDR", "X0", "[X2],#0", False), ("LDR", "X0", "[X2,#0]!", False), ("LDRB", "W0", "[X2],#0", False),
                          ("LDRSW", "X0", "[X2],#0", False), ("LDP", "X0,X4", "[X2],#0", True)]:
        mode = "post" if a.endswith("#0") and "]," in a else "pre"
        out.append(mp(f"MP+wb-ldval-{mn}{rd[0]}-{mode}", "none", f"{mn} {rd[0]} {mode}: loaded value -/-> written-back base",
                      False, C_WB_LD, [f"{mn} {rd},{a}", "SUB X7,X2,X2", "LDR X5,[X6,X7]"], y_pair=yp,
                      wy=width(mn, rd)))
    # MP: written-back base keeps the base's address dependency
    for kind, ins in [("LDR", "LDR X4,{a}"), ("STR", "STR X9,{a}"), ("LDP", "LDP X4,X11,{a}"), ("STP", "STP X9,X9,{a}")]:
        for mode, a in (("post", "[X8],#0"), ("pre", "[X8,#0]!")):
            out.append(mp(f"MP+wb-addr-{kind}-{mode}", "wb", f"{kind} {mode}: base address -> written-back base", True,
                          C_WB_LD if kind.startswith("LD") else C_WB_ST,
                          ["LDR X0,[X2]", "EOR X7,X0,X0", "ADD X8,X3,X7", ins.format(a=a), "SUB X10,X8,X8",
                           "LDR X5,[X6,X10]"]))
    # LB: data -> written-back base -> address of a write
    for mn, rt in [("STR", "X0"), ("STRB", "W0")]:
        for mode, a in (("post", "[X3],#0"), ("pre", "[X3,#0]!")):
            out.append(lb(f"LB+wb-data-{mn}{rt[0]}-{mode}", "wb", f"{mn} {rt[0]} {mode}: data -> written-back base -> write address",
                          False, C_WB_ST, ["LDR X0,[X1]", f"{mn} {rt},{a}", "SUB X7,X3,X3", "MOV X9,#1", "STR X9,[X2,X7]"],
                          note=WB_DATA, wz=width(mn, rt)))
    out.append(lb("LB+wb-data-STPX-post", "wb", "STP X post: data -> written-back base -> write address", False, C_WB_STP,
                  ["LDR X0,[X1]", "STP X0,X0,[X3],#0", "SUB X7,X3,X3", "MOV X9,#1", "STR X9,[X2,X7]"]))
    return out


DATA_PRE = ["LDR X0,[X1]", "EOR X7,X0,X0", "ADD X8,X7,#1"]


def store_mode(mode, size):
    return {"base": "[X2]", "reg": "[X2,X10]", "lsl": f"[X2,X10,LSL #{SHIFT[size]}]", "sxtw": "[X2,W10,SXTW]",
            "uxtw": "[X2,W10,UXTW]", "pre": "[X2,#0]!", "post": "[X2],#0"}[mode]


def gen_data():
    out = []
    r0 = {(0, "X10"): "0"}
    for mn, rt, size in [("STR", "X8", "X"), ("STR", "W8", "W"), ("STRB", "W8", "B"), ("STRH", "W8", "H")]:
        for mode in MODES_ALL:
            out.append(lb(f"LB+data-{mn}{rt[0]}-{mode}", "data", f"{mn} {rt[0]} {mode}", True, C_DATA,
                          DATA_PRE + [f"{mn} {rt},{store_mode(mode, size)}"], regs=r0, wy=width(mn, rt)))
    for mn, rt in [("STUR", "X8"), ("STUR", "W8"), ("STURB", "W8"), ("STURH", "W8")]:
        out.append(lb(f"LB+data-{mn}{rt[0]}", "data", f"{mn} {rt[0]}", True, C_DATA, DATA_PRE + [f"{mn} {rt},[X2,#0]"],
                      wy=width(mn, rt)))
    # STP: per-store data (herd's per-access data dependencies)
    for r in ("X", "W"):
        for mode, a in (("base", "[X2]"), ("pre", "[X2,#0]!"), ("post", "[X2],#0")):
            for dep_slot in (1, 2):
                for read_slot in (1, 2):
                    regs = f"{r}8,{r}9" if dep_slot == 1 else f"{r}9,{r}8"
                    claim = dep_slot == read_slot
                    out.append(lb(f"LB+data-STP{r}-{mode}-dep{dep_slot}-read{read_slot}", "data" if claim else "none",
                                  f"STP {r} {mode}: data of store {dep_slot}, observed store {read_slot}", claim, C_DATA,
                                  DATA_PRE + ["MOV X9,#1", f"STP {regs},{a}"], y_pair=True, read_y1=(read_slot == 2),
                                  wy=width("STP", r)))
    for mn, rs, rt in [("SWP", "X8", "X4"), ("SWP", "W8", "W4"), ("SWPB", "W8", "W4"), ("SWPH", "W8", "W4"),
                       ("LDADD", "X8", "X4"), ("LDADDB", "W8", "W4"), ("LDSET", "X8", "X4"), ("LDEOR", "X8", "X4"),
                       ("LDSMAX", "X8", "X4"), ("LDUMAX", "X8", "X4")]:
        out.append(lb(f"LB+data-{mn}{rs[0]}", "data", f"{mn} {rs[0]} Rs (written value)", True, C_DATA,
                      DATA_PRE + [f"{mn} {rs},{rt},[X2]"], wy=width(mn, rs)))
    for mn, rs, rt in [("CAS", "X10", "X8"), ("CAS", "W10", "W8"), ("CASB", "W10", "W8"), ("CASH", "W10", "W8")]:
        out.append(lb(f"LB+data-{mn}{rs[0]}", "data", f"{mn} {rs[0]} Rt (written value)", True, C_DATA,
                      DATA_PRE + [f"{mn} {rs},{rt},[X2]"], regs=r0, wy=width(mn, rt)))
    for slot in (1, 2):
        out.append(lb(f"LB+data-CASP-read{slot}", "data", f"CASP X data pair (X8 dependent), observed store {slot}", True,
                      C_DATA + " (CASP: no per-store split)", DATA_PRE + ["MOV X9,#1", "CASP X10,X11,X8,X9,[X2]"],
                      y_pair=True, read_y1=(slot == 2), regs={(0, "X10"): "0", (0, "X11"): "0"}))
    for mn, rt, ld in [("STXR", "X8", "LDXR X4,[X2]"), ("STXR", "W8", "LDXR W4,[X2]"), ("STXRB", "W8", "LDXRB W4,[X2]"),
                       ("STXRH", "W8", "LDXRH W4,[X2]")]:
        out.append(lb(f"LB+data-{mn}{rt[0]}", "none", f"{mn} {rt[0]} data", False, C_STX,
                      DATA_PRE + [ld, f"{mn} W5,{rt},[X2]"], extra_exists=" /\\ 0:X5=0", wy=width(mn, rt)))
    out.append(lb("LB+data-STXP", "none", "STXP X data (store 1 observed)", False, C_STX,
                  DATA_PRE + ["MOV X9,#1", "LDXP X4,X11,[X2]", "STXP W5,X8,X9,[X2]"], y_pair=True,
                  extra_exists=" /\\ 0:X5=0"))
    return out


def gen_addr_st():
    out = []
    pre = ["LDR X0,[X1]", "EOR X7,X0,X0", "MOV X9,#1"]
    for mn, rt, size in [("STR", "X9", "X"), ("STR", "W9", "W"), ("STRB", "W9", "B"), ("STRH", "W9", "H")]:
        for mode in MODES_ALL:
            setup, a = addr_mode(mode, size, "X2", "X7")
            out.append(lb(f"LB+addr-{mn}{rt[0]}-{mode}", "addr-st", f"{mn} {rt[0]} {mode}", True, C_ADDR_ST,
                          pre + setup + [f"{mn} {rt},{a}"], wy=width(mn, rt)))
    for mn, rt in [("STUR", "X9"), ("STUR", "W9"), ("STURB", "W9"), ("STURH", "W9")]:
        out.append(lb(f"LB+addr-{mn}{rt[0]}", "addr-st", f"{mn} {rt[0]}", True, C_ADDR_ST,
                      pre + ["ADD X8,X2,X7", f"{mn} {rt},[X8,#0]"], wy=width(mn, rt)))
    for r, regs in (("X", "X9,X9"), ("W", "W9,WZR")):
        for mode in ("base", "pre", "post"):
            setup, a = addr_mode(mode, "X", "X2", "X7")
            out.append(lb(f"LB+addr-STP{r}-{mode}", "addr-st", f"STP {r} {mode}", True, C_ADDR_ST,
                          pre + setup + [f"STP {regs},{a}"], y_pair=True, wy=width("STP", r)))
    out.append(lb("LB+addr-STXR", "addr-st", "LDXR/STXR X", True, C_ADDR_ST,
                  pre + ["ADD X8,X2,X7", "LDXR X4,[X8]", "STXR W5,X9,[X8]"], extra_exists=" /\\ 0:X5=0"))
    for mn, ops in [("SWP", "X9,X4"), ("LDADD", "X9,X4"), ("LDSET", "X9,X4"), ("CAS", "X10,X9")]:
        out.append(lb(f"LB+addr-{mn}", "addr-st", f"{mn} X (write)", True, C_ADDR_ST,
                      pre + ["ADD X8,X2,X7", f"{mn} {ops},[X8]"], regs={(0, "X10"): "0"}))
    out.append(lb("LB+addr-CASP", "addr-st", "CASP X (write)", True, C_ADDR_ST,
                  pre + ["ADD X8,X2,X7", "MOV X12,#1", "CASP X10,X11,X12,X13,[X8]"], y_pair=True,
                  regs={(0, "X10"): "0", (0, "X11"): "0", (0, "X13"): "0"}))
    return out


BRANCHES = [
    ("CBZ-X", ["CBZ X0,LC00"], True), ("CBNZ-X", ["CBNZ X0,LC00"], True), ("CBZ-W", ["CBZ W0,LC00"], True),
    ("CBNZ-W", ["CBNZ W0,LC00"], True), ("TBZ-X", ["TBZ X0,#0,LC00"], True), ("TBNZ-X", ["TBNZ X0,#0,LC00"], True),
    ("TBZ-W", ["TBZ W0,#3,LC00"], True),
    ("CMP-BEQ", ["CMP X0,#1", "B.EQ LC00"], True), ("CMP-BNE", ["CMP X0,#1", "B.NE LC00"], True),
    ("CMPreg-BNE", ["CMP X0,X10", "B.NE LC00"], True), ("CMN-BEQ", ["CMN X0,#1", "B.EQ LC00"], True),
    ("TST-BNE", ["TST X0,#1", "B.NE LC00"], True), ("SUBS-BEQ", ["SUBS X11,X0,#1", "B.EQ LC00"], True),
    ("ADDS-BEQ", ["ADDS X11,X0,#1", "B.EQ LC00"], True), ("ANDS-BEQ", ["ANDS X11,X0,#1", "B.EQ LC00"], True),
    ("CMPW-BGE", ["CMP W0,#1", "B.GE LC00"], True),
    ("CCMP-src", ["CMP X10,#0", "CCMP X0,#1,#0,EQ", "B.EQ LC00"], True),
    ("CCMP-cond", ["CMP X0,#1", "CCMP X10,#0,#0,EQ", "B.EQ LC00"], True),
    ("CCMN-src", ["CMP X10,#0", "CCMN X0,#1,#0,EQ", "B.EQ LC00"], True),
    ("CCMPreg-src", ["CMP X10,#0", "CCMP X0,X10,#0,EQ", "B.EQ LC00"], True),
    ("EOR-CBNZ", ["EOR X7,X0,X0", "CBNZ X7,LC00"], True),
    ("none-flags-kill", ["CMP X0,#1", "CMP X10,#0", "B.EQ LC00"], False),
    ("none-B", ["B LC00"], False),
]


def gen_ctrl():
    out = []
    for label, br, claim in BRANCHES:
        out.append(lb(f"LB+ctrl-{label}", "ctrl" if claim else "none", " ; ".join(br) + " -> write", claim,
                      C_CTRL if claim else C_NONE, ["LDR X0,[X1]"] + br + ["LC00:", "MOV X9,#1", "STR X9,[X2]"],
                      regs={(0, "X10"): "0"}))
    for label, br, _ in [b for b in BRANCHES if b[0] in ("CBNZ-X", "CMP-BEQ", "TBZ-X", "CCMP-src")]:
        out.append(mp(f"MP+ctrl-{label}", "none", " ; ".join(br) + " -> read", False, C_CTRL,
                      ["LDR X0,[X2]"] + br + ["LC00:", "LDR X5,[X6]"], regs={(1, "X10"): "0"}))
        out.append(mp(f"MP+ctrlisb-{label}", "ctrl", " ; ".join(br) + " ; ISB -> read", True, C_CTRL_ISB,
                      ["LDR X0,[X2]"] + br + ["LC00:", "ISB", "LDR X5,[X6]"], regs={(1, "X10"): "0"}))
    return out


def gen_pick():
    out = []
    r = {(1, "X10"): "0", (1, "X11"): "0"}
    # the selected source is the data (flags independent: CMP X10,#0 sets Z, so EQ true, NE false)
    for op in ("CSEL", "CSINC", "CSINV", "CSNEG"):
        for dep in (1, 2):
            for cond in ("EQ", "NE"):
                a, b = ("X7", "X11") if dep == 1 else ("X11", "X7")
                sel = 1 if cond == "EQ" else 2
                claim = sel == dep
                out.append(mp(f"MP+pick-{op}-src{dep}-{'sel' if claim else 'unsel'}", "pick" if claim else "none",
                              f"{op}: dependent source {dep}, {'selected' if claim else 'not selected'} -> read address",
                              claim, C_PICK, ["LDR X0,[X2]", "EOR X7,X0,X0", "CMP X10,#0", f"{op} X8,{a},{b},{cond}",
                                              "EOR X12,X8,X8", "LDR X5,[X6,X12]"], regs=r))
    for op, ins in [("CINC", "CINC X8,X7,EQ"), ("CINV", "CINV X8,X7,NE"), ("CNEG", "CNEG X8,X7,EQ")]:
        out.append(mp(f"MP+pick-{op}", "pick", f"{ins} (both sources dependent) -> read address", True, C_PICK,
                      ["LDR X0,[X2]", "EOR X7,X0,X0", "CMP X10,#0", ins, "EOR X12,X8,X8", "LDR X5,[X6,X12]"], regs=r))
    # the condition only (flags from the value read)
    for op, ins in [("CSEL", "CSEL X8,X10,X11,EQ"), ("CSINC", "CSINC X8,X10,X11,EQ"), ("CSINV", "CSINV X8,X10,X11,EQ"),
                    ("CSNEG", "CSNEG X8,X10,X11,EQ"), ("CSET", "CSET X8,EQ"), ("CSETM", "CSETM X8,EQ")]:
        out.append(mp(f"MP+pick-cond-{op}", "none", f"CMP ; {ins}: condition only -> read address", False, C_PICK,
                      ["LDR X0,[X2]", "CMP X0,#1", ins, "EOR X12,X8,X8", "LDR X5,[X6,X12]"], regs=r))
    rl = {(0, "X10"): "1", (0, "X13"): "-1", (0, "X14"): "-2"}
    for op, ins in [("CSEL", "CSEL X8,X10,X10,EQ"), ("CSINC", "CSINC X8,X10,XZR,EQ"), ("CSINV", "CSINV X8,X10,X14,EQ"),
                    ("CSNEG", "CSNEG X8,X10,X13,EQ")]:
        out.append(lb(f"LB+pick-cond-{op}-data", "pick", f"CMP ; {ins}: condition only -> write data", True, C_PICK,
                      ["LDR X0,[X1]", "CMP X0,#1", ins, "STR X8,[X2]"], regs=rl))
    out.append(lb("LB+pick-cond-CSEL-addr", "pick", "CMP ; CSEL X8,XZR,XZR,EQ: condition only -> write address", True,
                  C_PICK, ["LDR X0,[X1]", "CMP X0,#1", "CSEL X8,XZR,XZR,EQ", "MOV X9,#1", "STR X9,[X2,X8]"]))
    out.append(lb("LB+pick-cond-CSET-addr", "pick", "CMP ; CSET ; EOR: condition only -> write address", True,
                  C_PICK, ["LDR X0,[X1]", "CMP X0,#1", "CSET X8,EQ", "EOR X12,X8,X8", "MOV X9,#1", "STR X9,[X2,X12]"]))
    for dep in (1, 2):
        a, b = ("X7", "X11") if dep == 1 else ("X11", "X7")
        claim = dep == 1
        out.append(lb(f"LB+pick-CSEL-src{dep}-{'sel' if claim else 'unsel'}-data", "pick" if claim else "none",
                      f"CSEL EQ (true): dependent source {dep} -> write data", claim, C_PICK,
                      ["LDR X0,[X1]", "EOR X7,X0,X0", "ADD X7,X7,#1", "CMP X10,#0", f"CSEL X8,{a},{b},EQ", "STR X8,[X2]"],
                      regs={(0, "X10"): "0", (0, "X11"): "1"}))
    return out


def gen_cas():
    out = []
    pre = ["LDR X0,[X1]", "EOR X10,X0,X0", "MOV X9,#1"]
    for mn, rs, rt in [("CAS", "X10", "X9"), ("CAS", "W10", "W9"), ("CASB", "W10", "W9"), ("CASH", "W10", "W9"),
                       ("CASA", "X10", "X9")]:
        out.append(lb(f"LB+cas-cmp-{mn}{rs[0]}", "cas", f"{mn} {rs[0]}: comparand -> write", True, C_CAS,
                      pre + [f"{mn} {rs},{rt},[X2]"], wy=width(mn, rs)))
    for slot in (1, 2):
        dep = "X10" if slot == 1 else "X11"
        out.append(lb(f"LB+cas-cmp-CASP{slot}", "cas", f"CASP X: comparand register {slot} -> write", True, C_CAS,
                      ["LDR X0,[X1]", f"EOR {dep},X0,X0", "MOV X12,#1", "CASP X10,X11,X12,X13,[X2]"], y_pair=True,
                      regs={(0, "X10"): "0", (0, "X11"): "0", (0, "X13"): "0"}))
    out.append(mp("MP+cas-rs-ok", "none", "CAS succeeds: Rs (dependent comparand) after the CAS -> read address", False,
                  C_CAS, ["LDR X0,[X2]", "EOR X10,X0,X0", "CAS X10,X9,[X3]", "EOR X7,X10,X10", "LDR X5,[X6,X7]"],
                  note="Kraken returns both executions; in one Rs depends on the read of z only"))
    out.append(mp("MP+cas-rs-fail", "none", "CAS fails: Rs := value read -> read address", False, C_CAS,
                  ["LDR X0,[X2]", "EOR X10,X0,X0", "ADD X10,X10,#1", "CAS X10,X9,[X3]", "EOR X7,X10,X10",
                   "LDR X5,[X6,X7]"]))
    return out


EXCLUDED = [
    ("LDAR/LDAPR/LDAXR/SWPA... as the first read of an MP test", "acquire orders the later read by itself"),
    ("STLR/STLXR/CASL/CASAL/SWPL... as the write of an LB test", "release orders the write after the earlier read by itself"),
    ("BR/BLR/RET (indirect branches: condRegs = target)", "litmus7 and herd do not run computed branch targets"),
    ("MRS/MSR TPIDR_EL0", "not modelled by herd; Kraken drops the dependency (weaker only)"),
    ("LDR (literal)", "no address register"),
    ("STXR status register (statusDefs)", "the status register's view is the success view, not a register dependency"),
    ("DMB/DSB/ISB/NOP/SVC", "no register dependencies"),
    ("STP to one 16-byte location under FEAT_LSE2 (depsLSE2: no per-store data split)",
     "observing one half of a 16-byte location is a mixed-size access, which Kraken refuses; the STP tests here "
     "write two 8-byte (or 4-byte) locations, where depsLSE2 keeps the split (corpus/aarch64-pairs/lse2 covers the "
     "16-byte case)"),
]


def all_tests():
    ts = gen_addr() + gen_src() + gen_alu() + gen_wb() + gen_data() + gen_addr_st() + gen_ctrl() + gen_pick() + gen_cas()
    names = [t.name for t in ts]
    dup = {n for n in names if names.count(n) > 1}
    if dup:
        raise SystemExit(f"deps_gen.py: duplicate test names: {sorted(dup)}")
    return ts


# --------------------------------------------------------------------------
# writing the tests

def write_tests(ts):
    if OUT.exists():
        for f in OUT.glob("*.litmus"):
            f.unlink()
    OUT.mkdir(parents=True, exist_ok=True)
    edges = {"kraken_rev": KRAKEN_REV,
             "about": "one record per test: the edge class, the instruction form, the shape, the table's verdict "
                      "(forbid: the table claims the edge; allow: it claims none) and the clause it comes from",
             "excluded": [{"what": w, "why": y} for w, y in EXCLUDED], "tests": {}}
    for t in ts:
        (OUT / f"{t.name}.litmus").write_text(t.text())
        edges["tests"][f"{CORPUS}/{t.name}.litmus"] = t.record()
    (OUT / "EDGES.json").write_text(json.dumps(edges, indent=1, sort_keys=True) + "\n")
    print(f"wrote {len(ts)} tests and EDGES.json to {OUT}")


# --------------------------------------------------------------------------
# Kraken and herd

STATES_HDR = re.compile(r"^States (\d+)$")
OBS_RE = re.compile(r"^Observation (\S+) (Never|Sometimes|Always)\b")


def parse_out(text):
    """Kraken's / herd's report -> {name: (states [[entries]], verdict)}."""
    res = {}
    name = None
    lines = text.splitlines()
    i = 0
    while i < len(lines):
        l = lines[i]
        if l.startswith("Test "):
            name = l.split()[1]
        m = STATES_HDR.match(l)
        if m and name:
            n = int(m.group(1))
            sts = []
            for s in lines[i + 1:i + 1 + n]:
                sts.append(sorted(e.strip().replace(" ", "") for e in s.strip().rstrip(";").split(";") if e.strip()))
            res[name] = [sorted(sts), None]
            i += n
        m = OBS_RE.match(l)
        if m and m.group(1) in res:
            res[m.group(1)][1] = m.group(2)
        i += 1
    return res


def run_kraken(binary, files, lse2=False, fuel=64, timeout=600):
    out = {}
    for f in files:
        cmd = [binary, "-fuel", str(fuel)] + (["-lse2"] if lse2 else []) + [str(f)]
        try:
            p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
            r = parse_out(p.stdout)
            name = f.stem
            if name in r and r[name][1]:
                out[name] = {"states": r[name][0], "verdict": r[name][1]}
            else:
                msg = (p.stdout + p.stderr).strip().splitlines()
                out[name] = {"states": [], "verdict": None, "error": (msg[-1] if msg else f"exit {p.returncode}")[:300]}
        except subprocess.TimeoutExpired:
            out[f.stem] = {"states": [], "verdict": None, "error": f"timeout {timeout} s"}
    return out


def run_herd(root, herdpin, files):
    """The pinned herd (Arm ARM M.d model) through herdpin.sh's checks and herdpin_run, with
    `-variant mixed` (every test declares int64_t locations, some accessed in parts; as
    corpus/aarch64-pairs/gen.sh does)."""
    root = pathlib.Path(root).resolve()
    script = ('set -e; . "$1"; shift; herdpin_version "$HERD7"; herdpin_aarch64 "$SHARE"; '
              'herdpin_run "$HERD7" "${HERD_AARCH64[@]}" -variant mixed "$@"')
    env = dict(os.environ, HERD7=str(root / "bin" / "herd7"), SHARE=str(root / "share" / "herdtools7" / "herd"))
    out = {}
    files = [str(pathlib.Path(f).resolve()) for f in files]
    for k in range(0, len(files), 50):
        p = subprocess.run(["bash", "-c", script, "herdpin", str(pathlib.Path(herdpin).resolve())] + files[k:k + 50],
                           capture_output=True, text=True, env=env)
        if "herdpin" in p.stderr and p.returncode and not p.stdout:
            raise SystemExit("deps_gen.py: herd pin check failed:\n" + p.stderr)
        r = parse_out(p.stdout)
        errs = {}
        for l in p.stderr.splitlines():
            m = re.match(r'^(?:Warning: )?File "([^"]+)"[,:]?\s*(.*)$', l)
            if m:
                errs.setdefault(pathlib.Path(m.group(1)).stem, m.group(2)[:300])
        for f in files[k:k + 50]:
            n = pathlib.Path(f).stem
            if n in r and r[n][1]:
                out[n] = {"states": r[n][0], "verdict": r[n][1]}
            else:
                out[n] = {"states": [], "verdict": None, "error": errs.get(n, "no result from herd")}
    return out


def table_verdict(rec, lse2=False):
    t = rec.get("table_lse2", rec["table"]) if lse2 else rec["table"]
    return "Never" if t == "forbid" else "Sometimes"


def states(args):
    edges = json.loads((OUT / "EDGES.json").read_text())
    files = sorted(OUT.glob("*.litmus"))
    kr = run_kraken(args.kraken, files)
    kr2 = run_kraken(args.kraken, files, lse2=True)
    alts = {}
    for spec in args.kraken_alt or []:
        label, b = spec.split("=", 1)
        alts[label] = run_kraken(b, files)
    hd = run_herd(args.herd_root, args.herdpin, files)
    tests = {}
    for f in files:
        key = f"{CORPUS}/{f.name}"
        rec = edges["tests"][key]
        k = kr[f.stem]
        e = {"name": f.stem, "row": CORPUS, "class": rec["class"], "form": rec["form"], "table": rec["table"],
             "kraken_cmd": ["krakenlitmus_aarch64", "-fuel", "64"], "kraken_binary": args.kraken_label,
             "states": k["states"], "verdict": k["verdict"],
             "status": "match" if k["verdict"] and hd[f.stem]["verdict"] and k["states"] == hd[f.stem]["states"]
             else ("UNSUPPORTED" if not k["verdict"] else ("NO-ORACLE" if not hd[f.stem]["verdict"] else "MISMATCH")),
             "lse2": kr2[f.stem], "herd": hd[f.stem]}
        if "table_lse2" in rec:
            e["table_lse2"] = rec["table_lse2"]
        if "error" in k:
            e["kraken_error"] = k["error"]
        for label, a in alts.items():
            e.setdefault("alt", {})[label] = a[f.stem]
        tests[key] = e
    meta = {"generated_by": "runtime/board/hwval/litmus-extra/gen/deps_gen.py states", "fuel": 64,
            "kraken_rev": KRAKEN_REV, "kraken_binary": args.kraken_label,
            "alt": {l.split("=", 1)[0]: "a second Kraken binary, compared per test (\"alt\")" for l in args.kraken_alt or []},
            "herd": "herd7 7.58+1 9574394f, Arm ARM M.d model (herdpin.sh checks), -variant mixed",
            "states_format": "each state is a sorted list of 'obs=value' strings, as litmus_tests.py compares them; "
                             "\"lse2\": Kraken -lse2; \"herd\": the pinned herd; \"table\": the dependency table's verdict"}
    STATES.write_text(json.dumps({"meta": meta, "tests": tests}, indent=1, sort_keys=True) + "\n")
    print(f"wrote {len(tests)} entries to {STATES}")
    summary(tests)


def summary(tests):
    """Per edge class: tests, Kraken/herd/table verdict agreement."""
    import collections
    rows = collections.OrderedDict()
    for key, e in sorted(tests.items()):
        c = rows.setdefault(e["class"], collections.Counter())
        c["tests"] += 1
        kv, hv, tv = e["verdict"], e["herd"]["verdict"], table_verdict(e)
        c[f"kraken {kv or 'error'}"] += 1
        c[f"herd {hv or 'error'}"] += 1
        c["kraken=table" if kv == tv else "kraken!=table"] += 1
        if kv and hv:
            c["kraken=herd" if kv == hv else "kraken!=herd"] += 1
    for cls, c in rows.items():
        print(f"{cls:8} " + ", ".join(f"{k} {v}" for k, v in sorted(c.items())))


# --------------------------------------------------------------------------
# the litmus7 kit

KIT_README = """# Dependency-edge kit (AArch64 Linux user mode)

The tests of `../inputs/deps-a64/` (generated by `../gen/deps_gen.py` from Kraken's
dependency table; `EDGES.json` there says which edge each test isolates), turned into
C by litmus7 7.58 with `litmus7.cfg` (the arm64 kit's configuration). One test per
edge: MP shape (the edge is the only thing ordering two reads) or LB shape (the only
thing ordering a read before a write).

    ./preflight.sh
    ./build.sh
    ./run_kit.sh quick        # about 2 minutes: builds and runs everything once
    ./run_kit.sh full         # calibrated to TARGET_MIN minutes (default 45 for this kit)

Bring back `results/<host>-<cpu>-arm64-deps-<mode>-<date>.tar.gz`. At home:

    python3 ../gen/deps_compare.py RESULTS.tar.gz

which says, per test, agree / FINDING / information and prints a table per edge class.
Test threads are pinned as in the arm64 kit (`machine/topology.txt`).
"""


STORE_LSL_RE = re.compile(r',lsl,#(\d)\]')
LDP_POST_RE = re.compile(r'"(ldp|ldpsw) (%w?\[x\d+\]) (%w?\[x\d+\]),')


def fix_print(c_file):
    """Three misprints of litmus7 7.58's AArch64 back end: a store with a shifted
    register offset comes out as `[xn,xm,lsl,#3]` and a post-indexed LDP/LDPSW loses
    the comma between its registers (`ldp x5 x4,[x8],#0`), both rejected by the
    assembler; and EON is printed as EOR (accepted, but another instruction). Writes
    them as the test has them. -> number of rewrites."""
    text = c_file.read_text()
    new, n1 = STORE_LSL_RE.subn(r",lsl #\1]", text)
    new, n2 = LDP_POST_RE.subn(r'"\1 \2,\3,', new)
    n3 = 0
    src = INPUTS / CORPUS / (c_file.stem + ".litmus")
    for d, a, b in re.findall(r"\bEON X(\d+),X(\d+),X(\d+)", src.read_text() if src.exists() else ""):
        eor = f'"eor %[x{d}],%[x{a}],%[x{b}]\\n"'
        if eor in new:
            new = new.replace(eor, eor.replace('"eor ', '"eon '), 1)
            n3 += 1
    if n1 + n2 + n3:
        c_file.write_text(new)
    return n1 + n2 + n3


def kit(args):
    sys.path.insert(0, str(EXTRA.parent / "litmus" / "gen"))
    import gen_kits
    gen_kits.LITMUS = INPUTS
    version = subprocess.run([args.litmus7, "-version"], capture_output=True, text=True).stdout.strip()
    if KIT_DIR.exists():
        shutil.rmtree(KIT_DIR)
    (KIT_DIR / "src").mkdir(parents=True)
    cfg = EXTRA.parent / "litmus" / "gen" / "cfg" / "arm64.cfg"
    inc, ref, warn, patched = gen_kits.gen_corpus(args.litmus7, cfg, CORPUS, KIT_DIR / "src" / CORPUS)
    printfix = sorted(c.name for c in (KIT_DIR / "src" / CORPUS).glob("*.c") if fix_print(c))
    manifest = {"kit": "arm64-deps", "title": "AArch64 dependency edges (Linux user mode)", "litmus7_version": version,
                "kraken_rev": KRAKEN_REV, "cfg": cfg.read_text(),
                "corpora": {CORPUS: {"dir": CORPUS, "tests": inc, "refused": ref, "warnings": warn,
                                     "casp_or_mvn_fix": patched, "litmus7_misprint_fix": printfix}}}
    for f in sorted((EXTRA.parent / "litmus" / "gen" / "kit").iterdir()):
        shutil.copy2(f, KIT_DIR / f.name)
    rk = KIT_DIR / "run_kit.sh"
    text = rk.read_text()
    if "TARGET_MIN=${TARGET_MIN:-90}" not in text:
        raise SystemExit("deps_gen.py: run_kit.sh has no TARGET_MIN default to set")
    rk.write_text(text.replace("TARGET_MIN=${TARGET_MIN:-90}", "TARGET_MIN=${TARGET_MIN:-45}")
                  .replace("(default 90)", "(default 45 for this kit)"))
    shutil.copy2(cfg, KIT_DIR / "litmus7.cfg")
    (KIT_DIR / "README.md").write_text(KIT_README)
    (KIT_DIR / "KIT").write_text("arm64-deps\n")
    (KIT_DIR / "corpora.txt").write_text(CORPUS + "\n")
    (KIT_DIR / "REFUSED.txt").write_text(f"# tests litmus7 {version} refused (file, litmus7's message)\n"
                                         + "".join(f"{f}\t{r}\n" for f, r in sorted(ref.items())))
    (KIT_DIR / "MANIFEST.json").write_text(json.dumps(manifest, indent=1, sort_keys=True) + "\n")
    for f in KIT_DIR.glob("*.sh"):
        f.chmod(0o755)
    (KIT_DIR / ".gitignore").write_text("build/\nresults/\n*.exe\n*.o\n*.s\n*.t\n")
    print(f"arm64-deps: {len(inc)} tests, {len(ref)} refused, {len(warn)} warnings, {len(patched)} CASP/MVN fixes, {len(printfix)} misprint fixes; "
          f"written to {KIT_DIR}")


# --------------------------------------------------------------------------

def selftest():
    """The generator's invariants: unique names, every test parses back into two threads with
    the shape's fixed half unchanged, every claim has a clause, and the negative controls exist."""
    ts = all_tests()
    ok = True
    for t in ts:
        txt = t.text()
        if t.shape == "MP" and (t.p0[0] != "MOV X9,#1" or t.p0[2] != "DMB ST"):
            print(f"FAIL {t.name}: P0 is not the MP writer"); ok = False
        if t.shape == "LB" and t.p1[1:] != LB_P1[1:]:
            print(f"FAIL {t.name}: P1 is not the LB reader"); ok = False
        if not t.clause:
            print(f"FAIL {t.name}: no clause"); ok = False
        if "exists (" not in txt or txt.count("|") < 2:
            print(f"FAIL {t.name}: malformed"); ok = False
        if re.search(r"[^A-Za-z0-9.+\-]", t.name):
            print(f"FAIL {t.name}: name"); ok = False
    neg = [t for t in ts if not t.claim]
    pos = [t for t in ts if t.claim]
    print(f"SELFTEST {'PASS' if ok and neg and pos else 'FAIL'}: {len(ts)} tests, {len(pos)} with an edge claimed, "
          f"{len(neg)} negative controls")
    return 0 if ok and neg and pos else 1


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", nargs="?", choices=["tests", "states", "kit"])
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--kraken", help="krakenlitmus_aarch64 (Kraken column)")
    ap.add_argument("--kraken-label", default=f"krakenlitmus_aarch64 (Kraken {KRAKEN_REV})")
    ap.add_argument("--kraken-alt", action="append", metavar="LABEL=BIN", help="a second Kraken binary (repeatable)")
    ap.add_argument("--herd-root", help="install root of herd7 7.58+1 9574394f (bin/, share/)")
    ap.add_argument("--herdpin", help="Kraken/Litmus/herdpin.sh (the herd pin checks)")
    ap.add_argument("--litmus7", default=shutil.which("litmus7") or os.path.expanduser("~/.opam/default/bin/litmus7"))
    args = ap.parse_args()
    if args.selftest:
        return selftest()
    if args.cmd == "tests":
        write_tests(all_tests())
    elif args.cmd == "states":
        if not (args.kraken and args.herd_root and args.herdpin):
            ap.error("states needs --kraken, --herd-root and --herdpin")
        states(args)
    elif args.cmd == "kit":
        kit(args)
    else:
        ap.error("no command")
    return 0


if __name__ == "__main__":
    sys.exit(main())
