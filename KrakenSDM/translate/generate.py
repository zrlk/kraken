"""Generate `KrakenSDM/Generated/{Types,Code}.lean` from Intel's spec.

Usage (from the repository root, after `tool/get-sdm.sh`):

    python3 KrakenSDM/translate/generate.py [--sdm tool/sdm] [--out KrakenSDM/Generated]

The output is derived from Intel's spec and must not be committed (it is in `.gitignore`).
Output is deterministic: the same spec commit and translator produce the same bytes.
"""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

import lean_emit
import sdm_data
from isa_ast import TranslateError

# Instruction files in scope, and which of their forms to translate. A form is translated if it is
# valid in 64-bit mode, has no `lock` prefix (plan, D4), and is not excluded by name here.
SPIKE_FILES = ("ADD.xml", "SUB.xml", "SHLD.xml", "MUL.xml", "PADDB-PADDW-PADDD-PADDQ.xml", "Jcc.xml",
               "ADC.xml", "SBB.xml", "AND.xml", "OR.xml", "XOR.xml", "CMP.xml",
               "INC.xml", "DEC.xml", "NEG.xml", "NOT.xml", "TEST.xml",
               "MOV.xml", "MOVSX-MOVSXD.xml", "MOVZX.xml", "LEA.xml", "CMOVcc.xml", "SETcc.xml", "BSWAP.xml",
               "CLD.xml", "STD.xml", "PUSH.xml", "POP.xml", "CALL.xml", "RET.xml", "JMP.xml")


def in_scope(f: sdm_data.Form) -> bool:
    if f.valid64 != "V" or "LOCK" in f.encoding.split():
        return False
    # Forms with a leading F2 or F3 that is not a mandatory prefix of the instruction (MOV's XRELEASE-style
    # variants). The encoder never emits them.
    if f.encoding.split()[0] in ("F2", "F3") and not f.file.startswith("PADD"):
        return False
    # Segment-register moves: Kraken has no segment registers.
    if "SEG" in f.name:
        return False
    # Far transfers, `ret imm16`, and pushes and pops of FS/GS: Kraken has no segments, and its `ret`
    # takes no operand.
    if "_FAR" in f.name or f.name in ("RET_NEAR_IMMw", "PUSH_FS", "PUSH_GS", "POP_FS", "POP_GS"):
        return False
    # MOV's absolute-offset forms (A0-A3): memory operands without a base are not in scope
    # (`AddrExpr.inScope`).
    if "Direct_Memory_Offset" in f.callees:
        return False
    # PADD*: legacy SSE forms only (no MMX, no VEX/EVEX).
    if f.file.startswith("PADD") and (f.name.startswith("V") or "MMX" in f.name):
        return False
    return True


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--sdm", type=Path, default=Path("tool/sdm"))
    ap.add_argument("--out", type=Path, default=Path("KrakenSDM/Generated"))
    ap.add_argument("--check", action="store_true",
                    help="write nothing; fail if the files in --out differ from what would be generated")
    args = ap.parse_args(argv)
    spec = sdm_data.load(args.sdm / "data", list(SPIKE_FILES))
    forms = [f for f in spec.forms if in_scope(f)]
    r = lean_emit.Resolver(lean_emit.Globals(spec))
    try:
        r.run(forms)
        types = lean_emit.emit_types(r)
        code = lean_emit.emit_code(r)
    except TranslateError as e:
        print(f"error: {e}", file=sys.stderr)
        return 1
    if args.check:
        stale = [n for n, text in (("Types.lean", types), ("Code.lean", code))
                 if not (args.out / n).exists() or (args.out / n).read_text() != text]
        if stale:
            print(f"error: stale generated files: {', '.join(stale)}; rerun without --check", file=sys.stderr)
            return 1
    else:
        args.out.mkdir(parents=True, exist_ok=True)
        (args.out / "Types.lean").write_text(types)
        (args.out / "Code.lean").write_text(code)
    print(f"{len(forms)} forms, {len(r.units) - len(forms)} definitions, {len(r.types)} types")
    print("state:", " ".join(sorted(r.state_used)))
    print("overrides:", " ".join(sorted(r.overrides_used)))
    conditions = sorted({n for f in forms for k, n, _ in f.steps if k == "check"})
    print(f"exception conditions ({len(conditions)}):", " ".join(conditions))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
