#!/usr/bin/env python3
"""Generates the x86_64-linux "extra" kit: an x86-64 hardware harness for the litmus
tests litmus7 7.58 cannot parse (lock cmpxchg, cmpxchg16b, movdqa/%xmm).

Usage:
  gen_extra.py [--litmus7 PATH] [--kraken KRAKENLITMUS_X64] [--kraken-a64 KRAKENLITMUS_AARCH64]
              [--kraken-h KRAKENLITMUS_X64 --kraken-h-a64 KRAKENLITMUS_AARCH64 --kraken-h-rev REV]

For each test, writes a C file in which every thread's code is the test's
instructions verbatim, in one asm block (`harness.h` is the runtime: pinned
threads, per-iteration TSC barrier, litmus7's output format). Locations named
in the code, `(x)`, become `off(%[blk])` (each location in its own 64-byte
line of the iteration's block); `%reg` becomes `%%reg`; nothing else changes.
The tests: every test of corpus/lowering/x64 that litmus7 refuses (asked of
litmus7 again here), litmus7-parsable controls run by both kits (inputs: the
copies in ../../litmus/inputs/), and the split-access tests in ../inputs/split/.
The observables of each test are checked against Kraken's states
(../../litmus/home/kraken_states*.json). With --kraken, Kraken's states for the
split tests are computed again (krakenlitmus_x64 of a Kraken build) and written
to ../../litmus/home/kraken_states_split.json. The kit is written to ../x86_64-linux/.

A second, small kit, ../arm64/, runs the misaligned-access tests of
../inputs/misalign-a64/ on AArch64 with the same harness (its AArch64 branch:
cntvct_el0 deadline); --kraken-a64 recomputes their Kraken states. It also runs
four positive controls in that harness (CONTROLS_A64: SB, MP, R and 2+2W of
corpus/aarch64, unchanged; hwval item (3)), so that a run whose threads did not
overlap cannot read as "never torn".

Kraken H (--kraken-h*): the rule-H verdict per row of every misaligned test, from a
rule-H Kraken build. A split/ or misalign-a64/ test names a plain location (x) and
its offset lives only in the kit (SPLIT, MISALIGN_A64), so Kraken H runs its
offset-encoded variant, ../inputs/derived-h/<test>, written by one fixed rewrite
(offset_variant: x as base register + offset, the ruleh-* inputs' form; checked
against derived_golden/). Before recording, each variant must pass two checks
(check_derived): the offset-0 rewrite gives the test's own verdict on every row, and
every ruleh-* twin of the same ISA, width and offset with the same spec verdict gets
the same verdict and fault (size, byte in the line). An unaligned access inside the
location's own bytes (x86 U4o2, U2o1) is a mixed-size access to Kraken: the variant
is unsupported and the row keeps the test as written, with "derived": the reason.

With --kraken/--kraken-a64, each rule-H record's `states` are its untorn states: Kraken's
states for the test at offset 0 (a split/misalign test as written, its x being plain; a
ruleh-* test as its offset0_variant, checked against offset0_golden/ and its refusal
cases), recorded with states_input, states_input_md5, states_binary_md5 and, with
--kraken-h-tree, states_kraken_rev/_tree (the tree is pinned as for Kraken H).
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
BASE = HERE.parent
LITGEN = BASE.parent / "litmus" / "gen"
LITMUS = BASE.parent / "litmus" / "inputs"
HOME = BASE.parent / "litmus" / "home"
sys.dont_write_bytecode = True
sys.path.insert(0, str(LITGEN))
import gen_kits  # noqa: E402
import kraken_pin  # noqa: E402  (the rule-H build's tree: rev, tree id, binaries up to date)

# misaligned-access tests (../inputs/split/, valid litmus that Kraken runs): the
# location's byte offset in its line (Split8: the access straddles two lines; U*: an
# unaligned access within one line; Page8: offset 4092 of a 4 KiB page, so it
# straddles two pages), an iteration cap (SIZE_CAP x RUNS_CAP) for the locked ones,
# and the layout: None = 128 bytes per location, 64-byte aligned; PAGE = 8192 per
# location, 4096-aligned
PAGE = (8192, 4096)
SPLIT = {
    "Split8+movs": ({"x": 60}, None, None),
    "Split8+2W": ({"x": 60}, None, None),
    "Split8+cmpxchg+mov": ({"x": 60}, (200, 5), None),
    "Split8+xchg+mov": ({"x": 60}, (200, 5), None),
    "U8o1+movs": ({"x": 1}, None, None),
    "U8o1+2W": ({"x": 1}, None, None),
    "U8o4+movs": ({"x": 4}, None, None),
    "U8o4+2W": ({"x": 4}, None, None),
    "U4o2+movs": ({"x": 2}, None, None),
    "U4o2+2W": ({"x": 2}, None, None),
    "U2o1+movs": ({"x": 1}, None, None),
    "U2o1+2W": ({"x": 1}, None, None),
    "Page8+movs": ({"x": 4092}, None, PAGE),
    "Page8+2W": ({"x": 4092}, None, PAGE),
}
# AArch64 misaligned plain accesses (../inputs/misalign-a64/): offset in a 64-byte-aligned block
MISALIGN_A64 = {
    "U8o1+str+ldr": {"x": 1}, "U8o1+2W": {"x": 1},
    "U8o4+str+ldr": {"x": 4}, "U8o4+2W": {"x": 4},
    "U8o60+str+ldr": {"x": 60}, "U8o60+2W": {"x": 60},
    "U4o2+str+ldr": {"x": 2}, "U4o2+2W": {"x": 2},
}
# rule-H separating tests (../inputs/ruleh-x86/, ../inputs/ruleh-a64/): the byte offset is in
# the instructions (x is at the start of its 64-byte-aligned line), so no location offset
RULEH_X86 = sorted(q.stem for q in (BASE / "inputs" / "ruleh-x86").glob("*.litmus"))
RULEH_A64 = sorted(q.stem for q in (BASE / "inputs" / "ruleh-a64").glob("*.litmus"))
# Kraken's verdict under rule H (single-copy atomicity shaped per ISA: x86 plain = naturally
# aligned, or size < 8 inside one 8-byte-aligned quadword; x86 locked = inside a line; AArch64
# with FEAT_LSE2 = plain accesses inside a 16-byte block; acquire/release, atomics, exclusives
# and CASP keep natural / total-size alignment until tested; AArch64 base = naturally aligned),
# for every misaligned test of this kit: "one event" (a torn value is a finding), "fault"
# (Kraken stops the program, so the hardware's outcome, torn or SIGBUS, is information) or
# STU below. Rows: x86, and lse2/base for AArch64. Natural
# alignment (the earlier proposal) faults on all of them; Kraken today (base) makes each one
# event. Written into ../../litmus/home/kraken_states_split.json ("ruleh") for compare.py.
ONE, FAULT = "one event", "fault"
# in-block unaligned acquire/release, atomics, exclusives and W-register CASP under LSE2:
# Kraken refuses them until hardware shows them single-copy atomic (the owner's decision).
# A torn value is still a finding; completing untorn is evidence for loosening, not a finding.
STU = "fault (strict until tested)"
RULEH_SPEC = [
    ("split/Split8+movs", {"x86": FAULT}, "plain 8-byte across a line"),
    ("split/Split8+2W", {"x86": FAULT}, "plain 8-byte across a line"),
    ("split/Split8+cmpxchg+mov", {"x86": FAULT}, "split lock: Kraken refuses (sound)"),
    ("split/Split8+xchg+mov", {"x86": FAULT}, "split lock: Kraken refuses (sound)"),
    ("split/Page8+", {"x86": FAULT}, "plain 8-byte across a page"),
    ("split/U8o1+", {"x86": FAULT}, "8-byte, not 8-aligned, inside a line: H (Intel+AMD rule) vs Intel-only P6 rule"),
    ("split/U8o4+", {"x86": FAULT}, "8-byte, not 8-aligned, inside a line: H (Intel+AMD rule) vs Intel-only P6 rule"),
    ("split/U4o2+", {"x86": ONE}, "inside a quadword: H vs natural"),
    ("split/U2o1+", {"x86": ONE}, "inside a quadword: H vs natural"),
    ("ruleh-x86/H-x86-U4o6+", {"x86": FAULT}, "crosses a quadword inside a line: H (Intel+AMD rule) vs Intel-only P6 rule"),
    ("ruleh-x86/H-x86-L8o4+", {"x86": ONE}, "locked inside a line: H vs natural"),
    ("ruleh-x86/H-x86-L4o2+", {"x86": ONE}, "locked inside a line: H vs natural"),
    ("ruleh-x86/H-x86-L8o60+", {"x86": FAULT}, "split lock: Kraken refuses (sound)"),
    ("misalign-a64/U8o1+", {"lse2": ONE, "base": FAULT}, "inside a 16-byte block: LSE2 vs base"),
    ("misalign-a64/U8o4+", {"lse2": ONE, "base": FAULT}, "inside a 16-byte block: LSE2 vs base"),
    ("misalign-a64/U4o2+", {"lse2": ONE, "base": FAULT}, "inside a 16-byte block: LSE2 vs base"),
    ("misalign-a64/U8o60+", {"lse2": FAULT, "base": FAULT}, "across a line"),
    ("ruleh-a64/H-a64-U8o12+", {"lse2": FAULT, "base": FAULT}, "crosses a 16-byte block inside a line: LSE2 block rule vs within a line"),
    ("ruleh-a64/H-a64-LDAR8o12+", {"lse2": FAULT, "base": FAULT}, "crosses a 16-byte block inside a line: LSE2 block rule vs within a line"),
    ("ruleh-a64/H-a64-CASAL8o12+", {"lse2": FAULT, "base": FAULT}, "crosses a 16-byte block inside a line: LSE2 block rule vs within a line"),
    ("ruleh-a64/H-a64-LDAR8o4+", {"lse2": STU, "base": FAULT}, "acquire/release inside a 16-byte block: strict until tested vs LSE2 one event"),
    ("ruleh-a64/H-a64-LDAPR8o4+", {"lse2": STU, "base": FAULT}, "RCpc acquire inside a 16-byte block: strict until tested vs LSE2 one event"),
    ("ruleh-a64/H-a64-STLR4o2+", {"lse2": STU, "base": FAULT}, "4-byte release inside a 16-byte block: strict until tested vs LSE2 one event"),
    ("ruleh-a64/H-a64-CASAL8o4+", {"lse2": STU, "base": FAULT}, "atomic inside a 16-byte block: strict until tested vs LSE2 one event"),
    ("ruleh-a64/H-a64-SWP8o4+", {"lse2": STU, "base": FAULT}, "atomic inside a 16-byte block: strict until tested vs LSE2 one event"),
    ("ruleh-a64/H-a64-LDADD8o4+", {"lse2": STU, "base": FAULT}, "atomic add inside a 16-byte block: strict until tested vs LSE2 one event"),
    ("ruleh-a64/H-a64-LDXR8o4+", {"lse2": STU, "base": FAULT}, "exclusive inside a 16-byte block: Kraken stays naturally aligned until tested"),
    ("ruleh-a64/H-a64-CASPW4+", {"lse2": STU, "base": FAULT}, "CASP of W registers: total-size alignment, strict until tested"),
    ("ruleh-a64/H-a64-CASP16o8+", {"lse2": FAULT, "base": FAULT}, "CASP of X registers: total-size alignment"),
]


def ruleh_of(f):
    """-> the "ruleh" record of a test path (or None): Kraken's verdict per machine row under rule H."""
    hits = [(h, why) for pre, h, why in RULEH_SPEC if f == pre + ".litmus" or (pre.endswith("+") and f.startswith(pre))]
    if not hits:
        return None
    assert len(hits) == 1, f
    h, why = hits[0]
    return {"h": dict(h), "natural": FAULT, "separates": why}


CONTROLS = ["corpus/x86_64/SB.litmus", "corpus/x86_64/SB+mfences.litmus", "corpus/x86_64/MP.litmus",
            "corpus/x86_64/R.litmus", "corpus/x86_64/2+2W.litmus"]
# The arm64 kit's positive controls: the main AArch64 kit's (compare.py CONTROLS["arm64"]), in
# this harness. LB is left out: allowed, but never observed on 0xd80 (0 of 111220000 in full).
CONTROLS_A64 = ["corpus/aarch64/SB.litmus", "corpus/aarch64/MP.litmus", "corpus/aarch64/R.litmus",
                "corpus/aarch64/2+2W.litmus"]

GPR = ["rax", "rbx", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"]
ALIAS = {}
for r, e, w, b in [("rax", "eax", "ax", "al"), ("rbx", "ebx", "bx", "bl"), ("rcx", "ecx", "cx", "cl"),
                   ("rdx", "edx", "dx", "dl"), ("rsi", "esi", "si", "sil"), ("rdi", "edi", "di", "dil")]:
    for a in (r, e, w, b):
        ALIAS[a] = r
for n in range(8, 16):
    for suf in ("", "d", "w", "b"):
        ALIAS[f"r{n}{suf}"] = f"r{n}"
for n in range(16):
    ALIAS[f"xmm{n}"] = f"xmm{n}"
SIZES = {"uint8_t": 1, "int8_t": 1, "uint16_t": 2, "int16_t": 2, "int": 4, "uint32_t": 4, "int32_t": 4,
         "uint64_t": 8, "int64_t": 8, "long": 8, "__int128": 16, "unsigned __int128": 16}


def canon_reg(r):
    r = r.lower().lstrip("%")
    m = re.match(r"^[xw](\d+)$", r)
    if m and r not in ALIAS:
        return f"x{int(m.group(1))}"          # AArch64
    if r not in ALIAS:
        raise ValueError(f"unknown register {r}")
    return ALIAS[r]


def parse_litmus(path):
    text = path.read_text()
    lines = text.split("\n")
    arch, name = lines[0].split()[:2]
    if arch not in ("X86_64", "AArch64"):
        raise ValueError(f"{path}: not X86_64 or AArch64")
    body = "\n".join(lines[1:])
    i0, i1 = body.index("{"), body.index("}")
    init_text = body[i0 + 1:i1]
    rest = body[i1 + 1:].strip("\n").split("\n")
    prog, tail = [], []
    for l in rest:
        (prog if "|" in l or (l.strip().endswith(";") and not tail and not l.strip().startswith(("exists", "locations", "~exists", "forall"))) else tail).append(l)
    header = [c.strip() for c in prog[0].rstrip().rstrip(";").split("|")]
    if header != [f"P{k}" for k in range(len(header))]:
        raise ValueError(f"{path}: bad thread header {header}")
    code = [[] for _ in header]
    for l in prog[1:]:
        cells = [c.strip() for c in l.rstrip().rstrip(";").split("|")]
        for k, c in enumerate(cells):
            if c:
                code[k].append(c)
    tail_text = " ".join(tail)
    m = re.search(r"locations\s*\[([^\]]*)\]", tail_text)
    locations = [x.strip() for x in m.group(1).split(";") if x.strip()] if m else []
    m = re.search(r"exists\s*(.*)$", tail_text)
    if not m or re.search(r"~exists|forall", tail_text):
        raise ValueError(f"{path}: needs an exists condition")
    cond = m.group(1).strip()
    return {"name": name, "init": init_text, "code": code, "locations": locations, "cond": cond, "text": text,
            "arch": "a64" if arch == "AArch64" else "x86"}


def parse_init(init_text):
    """-> (locs {name: (size, count, init)}, regs {(t, reg): init}) ; init is int or location name."""
    locs, regs = {}, {}
    for item in [x.strip() for x in init_text.replace("\n", " ").split(";") if x.strip()]:
        m = re.match(r"^(\d+):(\w+)\s*=\s*(\S+)$", item)
        if m:
            v = m.group(3)
            regs[(int(m.group(1)), canon_reg(m.group(2)))] = int(v, 0) if re.match(r"^-?(0x[0-9a-fA-F]+|\d+)$", v) else v
            continue
        m = re.match(r"^((?:unsigned\s+)?\w+)\s+(\w+)(?:\[(\d+)\])?(?:\s*=\s*(\S+))?$", item)
        if m and m.group(1) in SIZES:
            v = m.group(4)
            locs[m.group(2)] = (SIZES[m.group(1)], int(m.group(3) or 1),
                                (int(v, 0) if v and re.match(r"^-?(0x[0-9a-fA-F]+|\d+)$", v) else (v or 0)))
            continue
        m = re.match(r"^(\w+)\s*=\s*(\S+)$", item)
        if m:
            v = m.group(2)
            locs[m.group(1)] = (4, 1, int(v, 0) if re.match(r"^-?(0x[0-9a-fA-F]+|\d+)$", v) else v)
            continue
        raise ValueError(f"init item not understood: {item}")
    return locs, regs


def c128(v):
    v &= (1 << 128) - 1
    return f"(((u128)0x{v >> 64:x}ull << 64) | (u128)0x{v & ((1 << 64) - 1):x}ull)"


def gen_test(t):
    """-> (C source, observable names). t["arch"] == "a64" for an AArch64 test (registers
    Xn/Wn, addresses in registers: the instructions need no rewriting at all)."""
    a64 = t.get("arch") == "a64"
    locs, regs = parse_init(t["init"])
    code = t["code"]

    def obsname(k, r):
        return f"{int(k)}:X{canon_reg(r)[1:]}" if a64 else f"{int(k)}:{canon_reg(r)}"
    nthreads = len(code)
    # locations named in the code and the condition
    mem_refs = set()
    for th in code:
        for ins in th:
            for m in re.finditer(r"(?<![\w%])\((\w+)\)", ins):
                mem_refs.add(m.group(1))
    atoms = re.findall(r"(\[?[\w:]+\]?)\s*=\s*([\w]+)", t["cond"])
    for a, _ in atoms:
        if ":" not in a:
            mem_refs.add(a.strip("[]"))
    for l in t["locations"]:
        if ":" not in l:
            mem_refs.add(l.strip("[]"))
    for (_, _), v in regs.items():
        if isinstance(v, str):
            mem_refs.add(v)
    for n, (_, _, v) in list(locs.items()):
        if isinstance(v, str):
            mem_refs.add(v)
    for n in sorted(mem_refs):
        locs.setdefault(n, (4, 1, 0))
    loc_names = sorted(locs)
    li = {n: k for k, n in enumerate(loc_names)}
    for n in loc_names:
        sz, cnt, _ = locs[n]
        if sz * cnt > 64:
            raise ValueError(f"location {n} larger than a line")
    # registers per thread
    treg = [[] for _ in range(nthreads)]

    def use(k, r):
        if r not in treg[k]:
            treg[k].append(r)
    for (k, r) in regs:
        use(k, r)
    for k, th in enumerate(code):
        for ins in th:
            if a64:
                for m in re.finditer(r"\b[XWxw](\d+)\b", ins):
                    if int(m.group(1)) in (18, 29, 30) or int(m.group(1)) > 30:
                        raise ValueError(f"register {m.group(0)} is reserved in the harness")
                    use(k, f"x{int(m.group(1))}")
                continue
            for m in re.finditer(r"%(\w+)", ins):
                use(k, canon_reg(m.group(1)))
            if re.match(r"^\s*(lock\s+)?cmpxchg16b\b", ins):
                for r in ("rax", "rbx", "rcx", "rdx"):
                    use(k, r)
            elif re.match(r"^\s*(lock\s+)?cmpxchg", ins):
                use(k, "rax")
    # observables: condition atoms then locations, in order of appearance
    obs = []
    for a in [a for a, _ in atoms] + t["locations"]:
        if ":" in a:
            k, r = a.split(":")
            name = obsname(k, r)
            use(int(k), canon_reg(r))
        else:
            name = f"[{a.strip('[]')}]"
        if name not in obs:
            obs.append(name)
    for k in range(nthreads):
        treg[k].sort(key=lambda r: (int(r[1:]),) if a64 else (r.startswith("xmm"), GPR.index(r) if r in GPR else int(r[3:])))
    nregs = max(1, max(len(x) for x in treg))
    out = []
    w = out.append
    w(f"/* {t['path']}: generated by litmus-extra/gen/gen_extra.py. The asm blocks hold the")
    w("   test's instructions verbatim; (loc) is the location's line in the iteration's block. */")
    w(f"#define TEST_NAME \"{t['name']}\"")
    w(f"#define COND_TEXT \"{t['cond'].replace(chr(92), chr(92) * 2)}\"")
    w(f"#define NTHREADS {nthreads}")
    w(f"#define NLOCS {len(loc_names)}")
    stride, align = t.get("layout") or (128, 64)
    w(f"#define LOCSTRIDE {stride}")
    w(f"#define BLKALIGN {align}")
    w(f"#define BLK ({len(loc_names)} * LOCSTRIDE)")
    if t.get("cap"):
        w(f"#define SIZE_CAP {t['cap'][0]}")
        w(f"#define RUNS_CAP {t['cap'][1]}")
    w(f"#define IOSZ ({nregs} * 16)")
    w(f"#define NOBS {len(obs)}")
    w("static const char *loc_name[NLOCS] = {" + ", ".join(f'"{n}"' for n in loc_names) + "};")
    w("static const int loc_size[NLOCS] = {" + ", ".join(str(locs[n][0]) for n in loc_names) + "};")
    offs = t.get("offsets", {})
    w("static const int loc_off[NLOCS] = {" + ", ".join(str(offs.get(n, 0)) for n in loc_names) + "};")
    inits = []
    for n in loc_names:
        v = locs[n][2]
        inits.append(str(-1 - li[v]) if isinstance(v, str) else str(v))
    w("static const long long loc_init[NLOCS] = {" + ", ".join(inits) + "};")
    w("static const char *obs_name[NOBS] = {" + ", ".join(f'"{o}"' for o in obs) + "};")
    ob_bytes = []
    for o in obs:
        if o.startswith("["):
            ob_bytes.append(locs[o[1:-1]][0])
        else:
            ob_bytes.append(16 if o.split(":")[1].startswith("xmm") else 8)
    w("static const int obs_bytes[NOBS] = {" + ", ".join(map(str, ob_bytes)) + "};")
    w('#include "harness.h"')
    w("")
    w("static void run_thread(int t, unsigned char *io, unsigned char *blk) {")
    w("  switch (t) {")
    for k, th in enumerate(code):
        w(f"  case {k}:")
        w("    __asm__ __volatile__(")
        for j, r in enumerate(treg[k]):
            if a64:
                w(f'      "ldr {r}, [%[io], #{16 * j}]\\n\\t"')
            else:
                w(f'      "{"movdqu" if r.startswith("xmm") else "movq"} {16 * j}(%[io]), %%{r}\\n\\t"')
        w(f'      "#START {t["name"]} P{k}\\n\\t"')
        for ins in th:
            if a64:
                # a label (LC00:) gets %= (unique per asm instance), in case the compiler copies the block
                lab = re.sub(r"\b(LC\d+)\b", r"\1_%=", ins.replace("%", "%%"))
                w(f'      "{lab}\\n\\t"')
                continue

            def mem(m):
                return f"{stride * li[m.group(1)] + offs.get(m.group(1), 0)}(%[blk])"
            s = re.sub(r"%(\w+)", r"%%\1", ins)
            s = re.sub(r"(?<![\w%])\((\w+)\)", mem, s)
            operands = re.sub(r"^\s*(lock\s+)?\S+", "", s)
            operands = re.sub(r"%%\w+|%\[\w+\]|\$-?\w+", "", operands)
            if re.search(r"\b(" + "|".join(map(re.escape, loc_names)) + r")\b", operands):
                raise ValueError(f"bare location name in {ins!r}")
            w(f'      "{s}\\n\\t"')
        w(f'      "#END {t["name"]} P{k}\\n\\t"')
        for j, r in enumerate(treg[k]):
            if a64:
                w(f'      "str {r}, [%[io], #{16 * j}]\\n\\t"')
            else:
                w(f'      "{"movdqu" if r.startswith("xmm") else "movq"} %%{r}, {16 * j}(%[io])\\n\\t"')
        clob = ", ".join(f'"{r}"' for r in treg[k])
        w(f'      : : [io] "r"(io), [blk] "r"(blk) : {clob + ", " if clob else ""}"cc", "memory");')
        w("    break;")
    w("  }")
    w("}")
    w("")
    w("static void init_regs(int t, u128 *io, uint64_t (*addr)(ctx_t *, int, int), ctx_t *c, int i) {")
    w("  memset(io, 0, IOSZ);")
    w("  (void)addr; (void)c; (void)i;")
    for k in range(nthreads):
        for j, r in enumerate(treg[k]):
            if (k, r) in regs:
                v = regs[(k, r)]
                val = f"(u128)addr(c, i, {li[v]})" if isinstance(v, str) else c128(v)
                w(f"  if (t == {k}) io[{j}] = {val};")
    w("}")
    w("")
    w("static void read_obs(u128 *v, ctx_t *c, int i) {")
    w("  unsigned char *b = c->mem + (size_t)i * BLK;")
    w("  (void)b;")
    for oi, o in enumerate(obs):
        if o.startswith("["):
            n = o[1:-1]
            w(f"  {{ u128 x = 0; memcpy(&x, b + {stride * li[n] + offs.get(n, 0)}, {locs[n][0]}); v[{oi}] = x; }}")
        else:
            k, r = o.split(":")
            r = canon_reg(r)
            j = treg[int(k)].index(r)
            if r.startswith("xmm"):
                w(f"  memcpy(&v[{oi}], c->io[{k}] + (size_t)i * IOSZ + {16 * j}, 16);")
            else:
                w(f"  {{ uint64_t x; memcpy(&x, c->io[{k}] + (size_t)i * IOSZ + {16 * j}, 8); v[{oi}] = x; }}")
    w("}")
    w("")
    # condition -> C
    def atom(m):
        a, val = m.group(1), m.group(2)
        if ":" in a:
            k, r = a.split(":")
            name = obsname(k, r)
        else:
            name = f"[{a.strip('[]')}]"
        oi = obs.index(name)
        if re.match(r"^-?(0x[0-9a-fA-F]+|\d+)$", val):
            v = int(val, 0)
            if ob_bytes[oi] == 4:
                v &= 0xffffffff
            elif ob_bytes[oi] == 8:
                v &= (1 << 64) - 1
            rhs = c128(v)
        else:
            rhs = f"SYM({li[val]})"
        return f"(v[{oi}] == {rhs})"
    cexpr = re.sub(r"(\[?[\w:]+\]?)\s*=\s*(\w+)", atom, t["cond"])
    cexpr = cexpr.replace("/\\", "&&").replace("\\/", "||")
    cexpr = re.sub(r"\bnot\b", "!", cexpr)
    if re.search(r"[^\s()&|!v\[\]0-9a-fA-Fx=u128<SYM,.]", cexpr.replace("(u128)", "").replace("ull", "")):
        raise ValueError(f"condition not translated: {cexpr}")
    w('#pragma GCC diagnostic ignored "-Wparentheses"')
    w(f"static int cond_holds(const u128 *v) {{ return {cexpr}; }}")
    return "\n".join(out) + "\n", obs


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--litmus7", default=shutil.which("litmus7") or os.path.expanduser("~/.opam/default/bin/litmus7"))
    ap.add_argument("--kraken", help="krakenlitmus_x64 binary, to recompute the split tests' Kraken states")
    ap.add_argument("--kraken-a64", help="krakenlitmus_aarch64 binary, to recompute the AArch64 misaligned tests' states")
    ap.add_argument("--kraken-h", help="krakenlitmus_x64 of a rule-H Kraken build: its verdicts for the rule-H rows")
    ap.add_argument("--kraken-h-a64", help="krakenlitmus_aarch64 of a rule-H Kraken build (run with and without -lse2)")
    ap.add_argument("--kraken-h-tree", help="the Kraken checkout whose .lake built --kraken-h/--kraken-h-a64: its HEAD "
                    "and tree id are recorded; refused if it has changes or the binaries are not its up-to-date outputs")
    ap.add_argument("--lake", default=kraken_pin.LAKE, help="lake, for the --no-build check of --kraken-h-tree")
    args = ap.parse_args()
    h_bins = [b for b in (args.kraken_h, args.kraken_h_a64) if b]
    if h_bins and not args.kraken_h_tree:
        ap.error("--kraken-h/--kraken-h-a64 need --kraken-h-tree")
    if args.kraken_h_tree and not h_bins:
        ap.error("--kraken-h-tree without --kraken-h/--kraken-h-a64")
    h_pin = kraken_pin.tree_pin(args.kraken_h_tree, h_bins, args.lake, "gen_extra.py") if h_bins else None
    litmus7 = args.litmus7
    # the tests litmus7 refuses: ask litmus7 again (gen_kits' check), so the list is not hand-kept
    refused = {}
    import tempfile
    with tempfile.TemporaryDirectory() as td:
        inc, refused, _, _ = gen_kits.gen_corpus(litmus7, LITGEN / "cfg/x86_64-linux.cfg", "corpus/lowering/x64",
                                                 pathlib.Path(td) / "probe")
    version = subprocess.run([litmus7, "-version"], capture_output=True, text=True).stdout.strip()
    split_tests = [f"split/{n}.litmus" for n in SPLIT]
    a64_tests = [f"misalign-a64/{n}.litmus" for n in MISALIGN_A64]
    ruleh_x86 = [f"ruleh-x86/{n}.litmus" for n in RULEH_X86]
    ruleh_a64 = [f"ruleh-a64/{n}.litmus" for n in RULEH_A64]
    corpora = {"corpus_lowering_x64_extra": sorted(refused), "controls_x86_64": CONTROLS, "split_x86_64": split_tests,
               "ruleh_x86_64": ruleh_x86}
    # Kraken's states for the misaligned-access tests (Kraken runs them as written: it has
    # no cache lines or alignment), kept in ../../litmus/home/kraken_states_split.json
    split_json = HOME / "kraken_states_split.json"
    split_states = json.loads(split_json.read_text())["tests"] if split_json.exists() else {}
    for binary, tests, opts in ((args.kraken, [(f, "split_x86_64") for f in split_tests]
                                 + [(f, "ruleh_x86_64") for f in ruleh_x86], ["--isa", "x64"]),
                                (args.kraken_a64, [(f, "misalign_a64") for f in a64_tests]
                                 + [(f, "ruleh_a64") for f in ruleh_a64], ["--isa", "aarch64"])):
        if not binary:
            continue
        check_offset0_golden()
        pin = kraken_pin.tree_pin(args.kraken_h_tree, [binary], lake=args.lake, who="gen_extra.py --kraken") \
            if args.kraken_h_tree else None
        for f, row in tests:
            with tempfile.TemporaryDirectory() as td:
                src, how = ruleh_untorn_input(f, td)
                rep, r = kraken_run(binary, [], src)
                src_md5 = hashlib.md5(src.read_bytes()).hexdigest()
            if "fault" in r:
                raise SystemExit(f"gen_extra.py: {f}: Kraken faults on {how}: {r['fault']}")
            old = split_states.get(f, {})
            split_states[f] = {"name": pathlib.Path(f).stem, "verdict": r["verdict"], "states": r["states"],
                               "status": "kraken only (no herd oracle)", "row": row, "options": opts,
                               "states_input": how, "states_input_md5": src_md5,
                               "states_binary_md5": hashlib.md5(pathlib.Path(binary).read_bytes()).hexdigest()}
            if pin:
                split_states[f].update(states_kraken_rev=pin["kraken_rev"], states_kraken_tree=pin["kraken_tree"])
            if "ruleh" in old:
                split_states[f]["ruleh"] = old["ruleh"]
    # Kraken H's inputs for the split/misalign tests: one fixed rewrite (offset_variant)
    if args.kraken_h or args.kraken_h_a64:
        write_derived(split_tests + a64_tests)
    # rule H: the verdict per machine row; Kraken's own (a rule-H build) when given, else "pending H"
    for f, r in sorted(split_states.items(), key=lambda fr: offset_of(fr[0]) is not None):
        spec = ruleh_of(f)
        if spec is None:
            continue
        spec["kraken_h"] = r.get("ruleh", {}).get("kraken_h", "pending H")
        binary = args.kraken_h if "x86" in spec["h"] else args.kraken_h_a64
        if binary:
            got = {}
            # a split/misalign test names a plain location (x); its offset is the kit's
            # (SPLIT / MISALIGN_A64), so Kraken H runs its offset-encoded variant (derived/)
            src, note = BASE / "inputs" / f, None
            off = offset_of(f)
            if off is not None:
                src = BASE / "inputs" / DERIVED / f
                note = f"offset-encoded from inputs/{f} (x+{off}): inputs/{DERIVED}/{f}"
            for row in spec["h"]:
                opts = ["-lse2"] if row == "lse2" else []
                got[row] = kraken_run(binary, opts, src)[1]
                if "unsupported" in got[row] and off is not None:
                    # an unaligned access inside the location's own bytes is a mixed-size
                    # access to Kraken: the derived test is unsupported, so the row keeps the
                    # test as written (one event per access), and says so
                    got[row] = dict(kraken_run(binary, opts, BASE / "inputs" / f)[1],
                                    derived=f"unsupported: {got[row]['unsupported']}")
            if note:
                check_derived(binary, f, spec, got)
                got["input"] = note
                got["input_md5"] = hashlib.md5(src.read_bytes()).hexdigest()
            got["kraken_rev"] = h_pin["kraken_rev"]
            got["kraken_tree"] = h_pin["kraken_tree"]
            got["binary_md5"] = hashlib.md5(pathlib.Path(binary).read_bytes()).hexdigest()
            spec["kraken_h"] = got
            if off is None:
                TWIN_STATES[f] = spec
        r["ruleh"] = spec
    for line in TWINS_CHECKED:
        print("twin", line)
    missing = [f for f in split_tests + a64_tests + ruleh_x86 + ruleh_a64 if f in split_states and "ruleh" not in split_states[f]]
    if missing:
        raise SystemExit(f"gen_extra.py: no rule-H verdict for {missing} (RULEH_SPEC)")
    if args.kraken or args.kraken_a64 or args.kraken_h or args.kraken_h_a64 or split_json.exists():
        srcs = sorted({(r.get("states_kraken_rev"), r.get("states_binary_md5")) for r in split_states.values()}, key=str)
        split_json.write_text(json.dumps({"meta": {"inputs_rev": gen_kits.git_rev(), "fuel": 64,
            "states_from": [{"kraken_rev": a, "binary_md5": b} for a, b in srcs],
            "states_input": "each record's states_input: a split/ or misalign-a64/ test as written (x is plain); a "
                            "ruleh-* test as its offset0_variant (offset 0: the untorn outcomes)",
            "kraken_h_from": "each rule-H record's ruleh.kraken_h (kraken_rev, kraken_tree, binary_md5)",
            "generated_by": "litmus-extra/gen/gen_extra.py --kraken/--kraken-a64", "states_format": "as kraken_states.json"},
            "tests": dict(sorted(split_states.items()))}, indent=1, sort_keys=True) + "\n")
    states = json.loads((HOME / "kraken_states.json").read_text())["tests"]
    states.update(split_states)
    write_kit("x86_64-linux", "x86_64-linux-extra", "x86-64 Linux: harness for tests litmus7 cannot parse, and misaligned accesses",
              corpora, states, "README.kit.md", "-D_GNU_SOURCE -Wall -std=gnu99 -O2 -pthread",
              {"litmus7_version_refusing": version})
    write_kit("arm64", "arm64-extra", "AArch64 Linux: misaligned accesses (plain, acquire/release, atomics, exclusives)",
              {"misalign_a64": a64_tests, "ruleh_a64": ruleh_a64, "controls_a64": CONTROLS_A64}, states, "README.kit-a64.md",
              "-D_GNU_SOURCE -Wall -std=gnu99 -O2 -march=armv8.4-a -pthread", {})


# the corpora run_pairs.sh runs on every ordered pair of CPUs (every rule-H separating test)
PAIRS_CORPORA = ("split_", "ruleh_", "misalign_")

# test paths whose .litmus files are in ../inputs/
OWN_INPUTS = ("split/", "misalign-a64/", "ruleh-x86/", "ruleh-a64/")


# offset-encoded variants of the split/misalign tests, for Kraken H (inputs/derived-h/)
DERIVED = "derived-h"
DERIVED_GOLDEN = HERE / "derived_golden"
# offset-0 variants of the ruleh-* tests, for Kraken's untorn states (the --kraken path)
OFFSET0_GOLDEN = HERE / "offset0_golden"


def offset_of(f):
    """-> the kit's byte offset of x for a split/ or misalign-a64/ test, else None."""
    stem = pathlib.Path(f).stem
    if f.startswith("split/"):
        return SPLIT[stem][0]["x"]
    if f.startswith("misalign-a64/"):
        return MISALIGN_A64[stem]["x"]
    return None


def offset_variant(text, isa, off):
    """The one rewrite: the test's location x, at byte `off` as in the kit, as base
    register + offset (the ruleh-* inputs' form). x86-64: every thread gets r15=x and
    `(x)` becomes `off(%r15)`; AArch64 (x is in X1 in every thread): a first row
    `ADD X9,X1,#off` and `[X1]` becomes `[X9]`. Nothing else changes; the register
    must be unused."""
    head, sep, rest = text.partition("\n{\n")
    init, sep2, body = rest.partition("\n}\n")
    assert sep and sep2, "no init block"
    cut = "\nlocations" if "\nlocations" in body else "\nexists"
    code, _, tail = body.partition(cut)
    rows = code.split("\n")
    n = len(rows[0].split("|"))
    if isa == "x86":
        assert "r15" not in text, "r15 in use"
        init += "\n" + " ".join(f"{p}:r15=x;" for p in range(n))
        rows = rows[:1] + [r.replace("(x)", f"{off}(%r15)") for r in rows[1:]]
        assert not any("(x)" in r for r in rows) and any(f"{off}(%r15)" in r for r in rows)
    else:
        assert "X9" not in text, "X9 in use"
        assert all(f"{p}:X1=x;" in init.replace(" ", "") for p in range(n)), "x not in X1"
        w = max(len(c) for r in rows for c in r.split("|"))
        add = " | ".join(f" ADD X9,X1,#{off}".ljust(w) for _ in range(n)) + " ;"
        rows = [rows[0], add] + [r.replace("[X1]", "[X9]") for r in rows[1:]]
        assert any("[X9]" in r for r in rows)
    return head + "\n{\n" + init + "\n}\n" + "\n".join(rows) + cut + tail


def ruleh_offset(f):
    """-> the byte offset a ruleh-* test names (H-<isa>-<OP><width>o<off>+..., or CASPW4: 4)."""
    stem = pathlib.Path(f).stem
    m = re.match(r"H-(?:x86|a64)-[A-Z]+\d+o(\d+)\+", stem) or re.match(r"H-a64-CASPW(\d+)\+", stem)
    if not m:
        raise SystemExit(f"gen_extra.py: {f}: no offset in the name")
    return int(m.group(1))


def offset0_variant(text, isa, off):
    """The ruleh-* test with its offset set to 0, for Kraken's untorn (one event each)
    states: the same test at an aligned address, which every Kraken, rule H included,
    runs. The only change: each offset site (AArch64 `ADD Xn,X4,#off`, x86 `off(%rsi)`)
    has `off` replaced by 0. Refused unless there is at least one site per thread, every
    site carries exactly `off`, and nothing else in the code names `off` as an immediate
    or displacement."""
    head, sep, rest = text.partition("\n{\n")
    init, sep2, body = rest.partition("\n}\n")
    assert sep and sep2, "no init block"
    cut = "\nlocations" if "\nlocations" in body else "\nexists"
    code, _, tail = body.partition(cut)
    rows = code.split("\n")
    n = len(rows[0].split("|"))
    site = (re.compile(r"(ADD X\d+,X4,#)(\d+)(?=\s*(?:\||;|$))") if isa == "a64"
            else re.compile(r"(?<![\w$])(\d+)(\(%rsi\))"))
    other = re.compile(r"#(\d+)\b") if isa == "a64" else re.compile(r"(?<![\w$#])(\d+)\(")
    seen, out = [0] * n, [rows[0]]
    for r in rows[1:]:
        cells = r.split("|")
        new = []
        for i, c in enumerate(cells):
            vals = [m.group(2) if isa == "a64" else m.group(1) for m in site.finditer(c)]
            if any(int(v) != off for v in vals):
                raise SystemExit(f"offset0_variant: a site with {vals}, not {off}: {c.strip()}")
            if i < n:
                seen[i] += len(vals)
            z = site.sub((lambda m: m.group(1) + "0") if isa == "a64" else (lambda m: "0" + m.group(2)), c)
            if any(int(v) == off for v in other.findall(z) if v.isdigit()):
                raise SystemExit(f"offset0_variant: {off} in a non-offset role: {c.strip()}")
            new.append(z)
        out.append("|".join(new))
    if min(seen) < 1:
        raise SystemExit(f"offset0_variant: offset sites per thread {seen}: a thread has none")
    return head + "\n{\n" + init + "\n}\n" + "\n".join(out) + cut + tail


def ruleh_untorn_input(f, td):
    """-> (path of the input Kraken's untorn states come from, its description): a split/ or
    misalign-a64/ test as written (x is plain: offset 0; the offset is the kit's), a ruleh-*
    test as its offset0_variant (written under td)."""
    src = BASE / "inputs" / f
    if not f.startswith("ruleh-"):
        return src, f"inputs/{f} as written"
    isa = "x86" if f.startswith("ruleh-x86/") else "a64"
    out = pathlib.Path(td) / f
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(offset0_variant(src.read_text(), isa, ruleh_offset(f)))
    return out, f"offset0_variant of inputs/{f}"


def check_offset0_golden():
    """offset0_variant against the stored goldens (offset0_golden/: one x86, one AArch64) and
    its refusals (offset0_golden/neg/*.litmus: each must be refused)."""
    g = sorted(OFFSET0_GOLDEN.glob("ruleh-*/*.litmus"))
    if len(g) < 2:
        raise SystemExit(f"gen_extra.py: no goldens in {OFFSET0_GOLDEN}")
    for p in g:
        f = f"{p.parent.name}/{p.name}"
        isa = "x86" if f.startswith("ruleh-x86/") else "a64"
        if offset0_variant((BASE / "inputs" / f).read_text(), isa, ruleh_offset(f)) != p.read_text():
            raise SystemExit(f"gen_extra.py: offset0_variant({f}) differs from {p}")
    negs = sorted((OFFSET0_GOLDEN / "neg").glob("*.litmus"))
    if len(negs) < 4:
        raise SystemExit(f"gen_extra.py: fewer than 4 refusal cases in {OFFSET0_GOLDEN}/neg")
    for p in negs:
        first = p.read_text().split("\n", 1)[0]
        isa = "x86" if first.startswith("X86") else "a64"
        off = int(re.search(r"\boff=(\d+)", p.read_text()).group(1))
        try:
            offset0_variant(p.read_text(), isa, off)
        except SystemExit:
            continue
        raise SystemExit(f"gen_extra.py: offset0_variant accepted the refusal case {p.name}")


def write_derived(tests):
    """Writes inputs/derived-h/<test> for each split/misalign test; first checks the
    rewrite against the stored goldens (derived_golden/: one x86, one AArch64)."""
    check_derived_golden()
    d = BASE / "inputs" / DERIVED
    if d.exists():
        shutil.rmtree(d)
    for f in tests:
        out = d / f
        out.parent.mkdir(parents=True, exist_ok=True)
        isa = "x86" if f.startswith("split/") else "a64"
        out.write_text(offset_variant((BASE / "inputs" / f).read_text(), isa, offset_of(f)))


def check_derived(binary, f, spec, got):
    """Stops unless (a) the offset-0 rewrite of f gives Kraken H the original test's
    verdict and states on every row (the verdict comes from the offset, not the
    rewrite), and (b) every ruleh-* twin (same ISA, width and offset, same spec verdict
    on a row) gets the same verdict and fault text (address, size) on that row."""
    import tempfile
    isa = "x86" if f.startswith("split/") else "a64"
    with tempfile.TemporaryDirectory() as td:
        neg = pathlib.Path(td) / pathlib.Path(f).name
        neg.write_text(offset_variant((BASE / "inputs" / f).read_text(), isa, 0))
        for row in spec["h"]:
            opts = ["-lse2"] if row == "lse2" else []
            if kraken_run(binary, opts, neg)[1] != kraken_run(binary, opts, BASE / "inputs" / f)[1]:
                raise SystemExit(f"gen_extra.py: NEG: the offset-0 rewrite of {f} differs from the test on row {row}")
    # the access width is the first number of the name (Split8, U8o4); the offset is the kit's
    key = (isa, re.search(r"\d+", pathlib.Path(f).stem).group(0), offset_of(f))
    for t, r in TWIN_STATES.items():
        tm = re.match(r"H-(x86|a64)-[A-Z]+?(\d+)o(\d+)\+", pathlib.Path(t).stem)
        if not tm or (tm.group(1), tm.group(2), int(tm.group(3))) != key:
            continue
        for row in set(spec["h"]) & set(r["h"]):
            if spec["h"][row] != r["h"][row]:
                continue
            a, b = got[row], r["kraken_h"][row]
            same = ("fault" in a) == ("fault" in b) and ("fault" not in a or fault_key(a) == fault_key(b))
            TWINS_CHECKED.append(f"{f} ~ {t} [{row}]: {'same' if same else 'DIFFERENT'}")
            if not same:
                raise SystemExit(f"gen_extra.py: twin mismatch {f} vs {t} on row {row}: {a} / {b}")


def fault_key(r):
    """A fault's size and the address's byte in its 64-byte line (the twins' layouts put x
    in different slots: a ruleh-* test declares z first)."""
    m = re.match(r"unaligned shared access: (\d+) bytes at 0x([0-9a-f]+) ", r["fault"])
    return (m.group(1), int(m.group(2), 16) % 64) if m else r["fault"]


# the ruleh-* tests' Kraken H records (filled before the split/misalign rows), for check_derived
TWIN_STATES = {}
TWINS_CHECKED = []


def check_derived_golden():
    for g in sorted(DERIVED_GOLDEN.glob("*/*.litmus")):
        f = f"{g.parent.name}/{g.name}"
        isa = "x86" if f.startswith("split/") else "a64"
        got = offset_variant((BASE / "inputs" / f).read_text(), isa, offset_of(f))
        if got != g.read_text():
            raise SystemExit(f"gen_extra.py: offset_variant({f}) differs from {g}")
    if len(list(DERIVED_GOLDEN.glob("*/*.litmus"))) < 2:
        raise SystemExit(f"gen_extra.py: no goldens in {DERIVED_GOLDEN}")


def kraken_run(binary, opts, path):
    """-> (report text, {"states": [...], "verdict"} or {"fault": message}) of one krakenlitmus run."""
    rep = subprocess.run([binary] + opts + ["-fuel", "64", str(path)], capture_output=True, text=True, timeout=600).stdout
    faults = [l for l in rep.split("\n") if l.startswith("Fault ")]
    if faults:
        return rep, {"fault": faults[0].split(": ", 1)[-1]}
    unsup = [l for l in rep.split("\n") if l.startswith("Unsupported ")]
    if unsup:
        return rep, {"unsupported": unsup[0].split(": ", 1)[-1].removeprefix("unsupported: ")}
    lines = rep.split("\n")
    k = next(n for n, l in enumerate(lines) if l.startswith("States "))
    sts = lines[k + 1:k + 1 + int(lines[k].split()[1])]
    return rep, {"verdict": re.search(r"^Observation \S+ (\S+)", rep, re.M).group(1),
                 "states": sorted(sorted(e.strip() for e in l.strip().rstrip(";").split(";") if e.strip()) for l in sts)}


def write_kit(dirname, kitname, title, corpora, states, readme, gccopts, extra_manifest):
    kit = BASE / dirname
    if kit.exists():
        shutil.rmtree(kit)
    manifest = dict({"kit": kitname, "title": title, "kraken_rev": gen_kits.git_rev(), "corpora": {}}, **extra_manifest)
    for cid, tests in corpora.items():
        d = kit / "src" / cid
        d.mkdir(parents=True)
        shutil.copy2(HERE / "harness.h", d / "harness.h")
        run = ["#!/bin/sh", "# litmus7-style driver: ./tests.sh [options for every test]",
               'LITMUSOPTS="${@:-$LITMUSOPTS}"', "date",
               "# CPU flags a test needs (a test is skipped, and says so, if one is absent)",
               "kit_flags=\" $(awk -F: '/^flags/ {print $2; exit}' /proc/cpuinfo) \"",
               'kit_has() { case "$kit_flags" in *" $1 "*) return 0;; *) return 1;; esac; }']
        names = []
        for f in tests:
            t = parse_litmus(BASE / "inputs" / f if f.startswith(OWN_INPUTS) else LITMUS / f)
            t["path"] = f
            base = pathlib.Path(f).stem
            if f.startswith("split/"):
                t["offsets"], t["cap"], t["layout"] = SPLIT[base]
            if f.startswith("misalign-a64/"):
                t["offsets"] = MISALIGN_A64[base]
            if f.startswith(("ruleh-x86/", "ruleh-a64/")):
                t["offsets"] = {}
                if "L8o60" in base:   # a split lock: slow, as Split8+cmpxchg+mov
                    t["cap"] = (200, 5)
            src, obs = gen_test(t)
            (d / f"{base}.c").write_text(src)
            names.append(base)
            k = states.get(f)
            if k and k.get("states"):
                kobs = sorted(e.split("=")[0] for e in k["states"][0])
                if kobs != sorted(obs):
                    raise SystemExit(f"gen_extra.py: {f}: observables {sorted(obs)} differ from Kraken's {kobs}")
            elif f.startswith(OWN_INPUTS):
                raise SystemExit(f"gen_extra.py: {f}: no Kraken states (run with --kraken/--kraken-a64)")
            hdr = f"% Results for {f} %"
            cmd = f'$KIT_WRAP ./{base}.exe -q $LITMUSOPTS || echo "KIT: {base}.exe exit status $?"'
            if "cmpxchg16b" in t["text"]:
                cmd = f'if kit_has cx16; then {cmd}; else echo "KIT: {base}.exe skipped: the CPU lacks cx16 (cmpxchg16b)"; fi'
            run += ["", f"cat <<'EOF'", "%" * len(hdr), hdr, "%" * len(hdr), t["text"].rstrip(), "EOF", cmd]
        run += ["date", ""]
        # named tests.sh: a file named run.sh is in the repository's trusted filter
        (d / "tests.sh").write_text("\n".join(run))
        (d / "tests.sh").chmod(0o755)
        mk = ["GCC=gcc", f"GCCOPTS={gccopts}", "",
              "EXE=" + " ".join(f"{n}.exe" for n in names), "", "all: $(EXE)", "",
              "%.exe: %.c harness.h", "\t$(GCC) $(GCCOPTS) -o $@ $<", "",
              "%.s: %.c harness.h", "\t$(GCC) $(GCCOPTS) -S -o $@ $<", "", "clean:", "\trm -f *.exe *.s", ""]
        (d / "Makefile").write_text("\n".join(mk))
        manifest["corpora"][cid] = {"dir": cid, "tests": list(tests), "refused": {}, "warnings": []}
        print(f"{kitname}: {cid}: {len(tests)} tests")
    for f in sorted((LITGEN / "kit").iterdir()):
        s = f.read_text()
        if f.name == "run_kit.sh":
            s = s.replace("TARGET_MIN=${TARGET_MIN:-90}", "TARGET_MIN=${TARGET_MIN:-30}").replace("(default 90)", "(default 30)")
        (kit / f.name).write_text(s)
        (kit / f.name).chmod(0o755)
    shutil.copy2(HERE / readme, kit / "README.md")
    (kit / ".gitignore").write_text("build/\nresults/\n*.exe\n*.o\n*.s\n*.t\n")
    (kit / "KIT").write_text(kitname + "\n")
    (kit / "corpora.txt").write_text("".join(c + "\n" for c in corpora))
    # every ordered pair of CPUs, for the rule-H and misaligned-access tests: the pairs
    # kits' run_pairs.sh (../../litmus/stress/kit/), on the corpora of pairs_corpora.txt
    shutil.copy2(LITGEN.parent / "stress" / "kit" / "run_pairs.sh", kit / "run_pairs.sh")
    (kit / "run_pairs.sh").chmod(0o755)
    (kit / "pairs_corpora.txt").write_text("".join(c + "\n" for c in corpora if c.startswith(PAIRS_CORPORA)))
    (kit / "REFUSED.txt").write_text("# none: this harness runs the tests litmus7 refuses\n")
    (kit / "MANIFEST.json").write_text(json.dumps(manifest, indent=1, sort_keys=True) + "\n")
    print(f"{kitname}: {sum(len(v) for v in corpora.values())} tests; written to {kit}")


if __name__ == "__main__":
    sys.exit(main())
