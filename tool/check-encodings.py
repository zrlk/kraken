#!/usr/bin/env python3
"""Check the bytes `KrakenSDM/Encode.lean` produces against the GNU assembler and disassembler.

`Encode.lean` is trusted to say which bytes encode a Kraken instruction, and the soundness proofs
use the opcode, ModRM and prefix bytes only through the decode fields the encoder reports. This
script checks the bytes themselves, on random instructions whose constants may be any `ConstExpr`:
literals, labels, label plus literal, differences of labels (nested too), either end of the
instruction, and a label minus either end:

- the toolchain's encoding of the instruction's AT&T text, assembled and linked at the address the
  encoder assumed with the labels at the addresses the encoder assumed, is one of the encoder's
  encodings;
- every encoding the encoder gives disassembles to a single instruction with the same text as the
  toolchain's encoding, displacements and branch targets included;
- an instruction the encoder cannot encode is one the assembler and linker reject (reported, not an
  error: the encoder covers a subset of addressing modes); in particular a constant out of range
  for its slot is rejected, not truncated (`--fatal-warnings`: the assembler only warns when it
  shortens a constant it can compute).

Each constant is written as a symbol `C{n}` defined (`.set`) after the instruction by its expression
in the assembler's syntax, with the instruction's two ends as the labels `__b` and `__e` around it
(Kraken's printers spell both `.`, which the assembler reads as the start: GAP-8). Labels are
defined relative to `__b`, so a constant that depends on a label's address reaches the bytes through
a relocation the linker resolves and range-checks, while a difference of labels is resolved by the
assembler, as in a real program. A `rip`-relative displacement `d` is written as the target
`__e+d`, which is how the assembler reads the operand.

The linker is stricter than the assembler in one place: a 32-bit operation's immediate goes through
an `R_X86_64_32` relocation, which takes unsigned values only, where the assembler takes a literal
from -2^31 (the same bytes). Where the toolchain rejects the symbolic definitions, the line is
checked with every symbol defined as its number instead, and counted separately: the encoder
covering bytes this toolchain path does not produce is harmless (the theorems cover more), the
converse is what would make them vacuous.

Usage (from the repository root, after `lake build kraken_sdm_diff`):

    tool/check-encodings.py [seed] [count]
"""

from __future__ import annotations

import re
import subprocess
import sys
import tempfile
from pathlib import Path


def assemble(text: str, tmp: Path, pc: int, defs: str, numbers: bool = False) -> bytes | None:
    """The bytes of `text`, between the labels `__b` and `__e`, linked at `pc` with the symbol
    definitions `defs` (`name=expression;...`), or `None` if the assembler or linker rejects it.
    Symbolic definitions go after the instruction, since they may name `__e`; `numbers` go before
    it, where the assembler knows their values when it picks the encoding (and reads a known number
    in a `rip`-relative operand as the displacement, an unknown one as the target)."""
    src, obj, exe, out = tmp / "x.s", tmp / "x.o", tmp / "x", tmp / "x.bin"
    sets = "".join(f".set {n}, {v}\n" for n, v in (d.split("=", 1) for d in defs.split(";") if d))
    src.write_text(f"{sets}__b:\n{text}\n__e:\n" if numbers else f"__b:\n{text}\n__e:\n{sets}")
    if subprocess.run(["as", "--64", "--fatal-warnings", "-o", str(obj), str(src)],
                      capture_output=True).returncode != 0:
        return None
    if subprocess.run(["ld", "-o", str(exe), f"-Ttext={pc:#x}", "-e", "0", str(obj)],
                      capture_output=True).returncode != 0:
        return None
    subprocess.run(["objcopy", "-O", "binary", "-j", ".text", str(exe), str(out)], check=True)
    return out.read_bytes()


def gas_syntax(text: str) -> str:
    """`text` as GNU as wants it: an indirect `jmp` or `call` operand (a register or memory, so one
    with a `%`) takes a `*`, which Kraken's printer leaves out (GAP-10). This script checks the
    encoder, not the printer, so it adds the `*`."""
    m = re.fullmatch(r"(jmp|call) (.*%.*)", text)
    return f"{m.group(1)} *{m.group(2)}" if m else text


def disassemble(code: bytes, tmp: Path, pc: int = 0) -> list[tuple[int, str]]:
    """The instructions in `code` placed at `pc`, as (length, text)."""
    path = tmp / "y.bin"
    path.write_bytes(code)
    out = subprocess.run(["objdump", "-D", "-b", "binary", "-mi386:x86-64", f"--adjust-vma={pc:#x}", str(path)],
                         capture_output=True, text=True, check=True).stdout
    insns: list[tuple[int, str]] = []
    for line in out.splitlines():
        m = re.match(r"\s*[0-9a-f]+:\t((?:[0-9a-f]{2} )+)\s*(?:\t(.*))?$", line)
        if not m:
            continue
        n = len(m.group(1).split())
        if m.group(2) is None:  # continuation of a long instruction's bytes
            insns[-1] = (insns[-1][0] + n, insns[-1][1])
        else:
            insns.append((n, re.sub(r"\s+", " ", m.group(2)).strip()))
    return insns


def canonical(insns: list[tuple[int, str]], comment: bool = True) -> str | None:
    """The text of a single instruction, with a zero displacement spelled one way (`0x0(%rcx)` and
    `(%rcx)` are the same operand). Without `comment`, objdump's comment (the absolute target of a
    `rip`-relative operand, which depends on the instruction's length) is dropped."""
    if len(insns) != 1:
        return None
    t = insns[0][1] if comment else re.sub(r"\s*#.*$", "", insns[0][1])
    # objdump calls `REX.W B8+r` with a 64-bit immediate `movabs`, whatever the value.
    t = re.sub(r"^movabs ", "mov ", t)
    return re.sub(r"(?<![0-9a-fx])0x0\(", "(", t)


def main(argv: list[str]) -> int:
    seed, count = (argv + ["1", "500"][len(argv):])[:2]
    lines = subprocess.run(["lake", "exe", "kraken_sdm_diff", "encodings", seed, count],
                           capture_output=True, text=True, check=True).stdout.splitlines()
    failures: list[str] = []
    gaps: list[str] = []
    checked = unencoded_ok = numbers_only = 0
    # One line per (instruction, length): the definitions that give an instruction of that length
    # the chosen constant values, and the encoder's encodings of that length under them.
    groups: dict[str, tuple[str, int, list[tuple[str, str, list[bytes]]]]] = {}
    for line in lines:
        if line.count("\t") != 5:
            continue
        k, text, pc, syms, nums, encs = line.split("\t")
        text = gas_syntax(text)
        groups.setdefault(k, (text, int(pc), []))[2].append(
            (syms, nums, sorted({bytes.fromhex(e.replace(" ", "")) for e in encs.split("|") if e != "-"})))
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        for text, pc, group in groups.values():
            if not any(encs for _, _, encs in group):
                # No encoding: the toolchain must reject it too, with the labels giving the chosen
                # values.
                syms, nums, _ = group[0]
                if assemble(text, tmp, pc, syms) is None and assemble(text, tmp, pc, nums, numbers=True) is None:
                    unencoded_ok += 1
                else:
                    gaps.append(text)
                continue
            checked += 1
            # Under the definitions for a length `n`, the toolchain's bytes may have another length
            # (it picks a long form for a constant defined after the instruction), and then the
            # length-dependent constants have other values. So: some line's definitions must make
            # the toolchain pick that line's length, with bytes among the line's encodings. Every
            # encoding must mean what the toolchain's bytes mean (same text disassembled at `pc`):
            # under the same definitions where the toolchain picks the same length, and otherwise
            # with every symbol defined as the number it stands for, which fixes the values.
            matched = False
            for syms, nums, encs in group:
                if not encs:
                    continue
                n = len(encs[0])
                ref = assemble(text, tmp, pc, syms)
                exact = ref is not None and len(ref) == n
                if not exact:
                    ref = assemble(text, tmp, pc, nums, numbers=True)
                    if ref is not None and len(ref) == n:
                        numbers_only += 1
                if ref is None:
                    failures.append(f"{text} at {pc} with {syms}: encoder gives {[e.hex() for e in encs]}, "
                                    "toolchain rejects it")
                    continue
                same = len(ref) == n
                matched = matched or (same and ref in encs)
                want = canonical(disassemble(ref, tmp, pc), comment=same)
                for enc in encs:
                    got = disassemble(enc, tmp, pc)
                    if len(got) != 1 or got[0][0] != len(enc) or canonical(got, comment=same) != want:
                        failures.append(f"{text} with {syms}: {enc.hex()} disassembles to {got}, "
                                        f"toolchain's to {want}")
            if not matched:
                failures.append(f"{text}: the toolchain's encoding is not among the encoder's "
                                f"({[(s, [e.hex() for e in es]) for s, _, es in group]})")
    print(f"{checked} instructions checked against as/objdump; {unencoded_ok} unencodable and "
          f"rejected by the assembler; {len(gaps)} assemblable but not covered by the encoder; "
          f"{numbers_only} matched in length only with the symbols defined as numbers; "
          f"{len(failures)} failures")
    for f in failures[:40]:
        print("FAIL", f)
    for g in gaps[:20]:
        print("NOT COVERED", g)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
