#!/usr/bin/env python3
"""Generate and build the alignment probe (`ASL_FINDINGS.md`, finding 24): one static AArch64
Linux binary per (instruction, offset) case. Each binary does one access at buf+off (buf is
page-aligned in .bss) and exits 0 if the access completed. On SIGBUS its handler prints
"B <si_code> <si_addr> <fault_address> <intended address> <ESR>" (hex; ESR 0 if the kernel gave
none) and exits 7. An alignment fault is si_code 1 (BUS_ADRALN) and an ESR with exception class
0x24 (Data Abort from a lower Exception level) and fault status 0x21 (Alignment fault).

Usage: python3 align-probe.py OUTDIR (needs aarch64-linux-gnu-as and -ld)

`python3 align-probe.py --selftest` builds the cases in a temporary directory, runs each under
`qemu-aarch64` (on PATH) with `-cpu neoverse-n1` (no FEAT_LSE2) and `-cpu max` (FEAT_LSE2), and
checks each outcome against what QEMU follows (Arm's prose): without FEAT_LSE2 the acquire and
release accesses (`ldapr`, `ldar`, `stlr`, not the byte `ldaprb`) fault at every unaligned offset;
with it they fault only across a 16-byte boundary (`x16`, `x64`); the plain loads and `ldaprb`
always complete; every fault is BUS_ADRALN at the intended address, with an alignment fault's ESR
(0x92000021 for a load, 0x92000061 for a store). Exits 0 with a one-line summary, else 1 with the
failing cases.
"""
import pathlib
import subprocess
import sys
import tempfile

# (name, instruction with the address in x1, access size in bytes)
INSNS = [
    ("ldr_x", "ldr x0, [x1]", 8),      # control: plain load, must complete if SCTLR.A = 0
    ("ldr_w", "ldr w0, [x1]", 4),      # control
    ("ldapr_x", "ldapr x0, [x1]", 8),
    ("ldapr_w", "ldapr w0, [x1]", 4),
    ("ldar_x", "ldar x0, [x1]", 8),
    ("ldar_w", "ldar w0, [x1]", 4),
    ("ldarh", "ldarh w0, [x1]", 2),
    ("ldaprh", "ldaprh w0, [x1]", 2),  # sanity: LDAPRH is FEAT_LRCPC too
    ("stlr_x", "stlr x0, [x1]", 8),
    ("stlr_w", "stlr w0, [x1]", 4),
    ("ldapr_b", "ldaprb w0, [x1]", 1),  # never faults (byte)
]

# Offsets into a 64-byte-aligned buffer: aligned, misaligned inside a 16-byte block, crossing
# a 16-byte boundary (inside one 64-byte line), and crossing a 64-byte line.
def offsets(n):
    """The probe offsets for an access of n bytes, with a label each."""
    if n == 1:
        return [(0, "aligned"), (1, "in16"), (15, "edge")]
    cases = [(16, "aligned"), (17, "in16")]          # 17: odd, inside the block 16..31
    if n >= 4:
        cases.append((16 + n // 2, "in16"))           # 20 for 8 bytes, 18 for 4
    cases += [
        (32 - n + 1, "x16"),                          # last byte at 32: crosses 16-byte boundary
        (64 - n // 2, "x64"),                         # straddles the 64-byte line at 64
    ]
    return cases

TEMPLATE = """\
    .arch armv8.3-a+rcpc
    .text
    .global _start
_start:
    // Catch SIGBUS (7) with SA_SIGINFO, so that the report has si_code, si_addr, the fault
    // address and the ESR from the signal frame, not just the signal.
    adrp x1, act
    add x1, x1, :lo12:act
    adrp x2, handler
    add x2, x2, :lo12:handler
    str x2, [x1]
    mov x0, #7
    mov x2, #0
    mov x3, #8
    mov x8, #134         // rt_sigaction
    svc #0
    cbnz x0, fail
    adrp x1, buf
    add x1, x1, :lo12:buf
    add x1, x1, #{off}
    mov x0, #0
    {insn}
    mov x0, #0
    b exit
fail:
    mov x0, #3
exit:
    mov x8, #93          // exit
    svc #0

// x1 = siginfo, x2 = ucontext. Prints "BUS code=C addr=A far=F want=W esr=E" and exits 7.
handler:
    mov x19, x1
    mov x20, x2
    adrp x9, out
    add x9, x9, :lo12:out
    adrp x21, out
    add x21, x21, :lo12:out
    mov x0, #'B'
    strb w0, [x9], #1
    ldrsw x0, [x19, #8]      // si_code
    bl hex
    ldr x0, [x19, #16]       // si_addr
    bl hex
    ldr x0, [x20, #176]      // uc_mcontext.fault_address
    bl hex
    adrp x0, buf             // the address the access was meant to use
    add x0, x0, :lo12:buf
    add x0, x0, #{off}
    bl hex
    add x3, x20, #464        // uc_mcontext.__reserved: records of (magic, size)
    mov x5, #0
    mov x6, #32              // at most 32 records
1:  ldr w4, [x3]
    cbz w4, 3f
    ldr w7, [x3, #4]
    cbz w7, 3f
    movz w8, #0x5201
    movk w8, #0x4553, lsl #16    // ESR_MAGIC
    cmp w4, w8
    b.ne 2f
    ldr x5, [x3, #8]
    b 3f
2:  add x3, x3, x7
    subs x6, x6, #1
    b.ne 1b
3:  mov x0, x5
    bl hex
    mov w0, #10
    strb w0, [x9], #1
    mov x0, #1
    mov x1, x21
    sub x2, x9, x21
    mov x8, #64          // write
    svc #0
    mov x0, #7
    mov x8, #93
    svc #0

// Appends " " and x0 as 16 hex digits at x9.
hex:
    mov w12, #' '
    strb w12, [x9], #1
    mov x10, #60
1:  lsr x11, x0, x10
    and x11, x11, #0xf
    add x12, x11, #'0'
    add x13, x11, #('a' - 10)
    cmp x11, #10
    csel x11, x12, x13, lo
    strb w11, [x9], #1
    subs x10, x10, #4
    b.ge 1b
    ret

    .data
    .balign 8
act:
    .quad 0              // sa_handler (set at run time)
    .quad 4              // sa_flags: SA_SIGINFO
    .quad 0              // sa_restorer
    .quad 0              // sa_mask
    .bss
    .balign 4096
buf:
    .skip 8192
out:
    .skip 256
"""


def build(out):
    """Generates and builds every case under `out` (`src/`, `bin/`, `cases.txt`); returns the
    case names."""
    src = out / "src"
    bins = out / "bin"
    src.mkdir(parents=True, exist_ok=True)
    bins.mkdir(parents=True, exist_ok=True)
    cases = []
    for name, insn, n in INSNS:
        for off, label in offsets(n):
            # check the label against the arithmetic, so a wrong offset is caught here
            lo, hi = off, off + n - 1
            kind = ("aligned" if off % n == 0 else
                    "x64" if lo // 64 != hi // 64 else
                    "x16" if lo // 16 != hi // 16 else "in16")
            if n > 1:
                assert kind == label, (name, off, kind, label)
            case = f"{name}_{label}_o{off}"
            s = src / f"{case}.s"
            s.write_text(TEMPLATE.format(off=off, insn=insn))
            o = src / f"{case}.o"
            e = bins / case
            subprocess.run(["aarch64-linux-gnu-as", "-o", str(o), str(s)], check=True)
            subprocess.run(["aarch64-linux-gnu-ld", "-static", "-o", str(e), str(o)], check=True)
            o.unlink()
            cases.append(case)
    (out / "cases.txt").write_text("\n".join(cases) + "\n")
    return cases


ACQREL = {"ldapr_x", "ldapr_w", "ldar_x", "ldar_w", "ldarh", "ldaprh", "stlr_x", "stlr_w"}


def check_line(line, lse2):
    """Why the result line `<case> <status> [B <code> <si_addr> <far> <want> <esr>]` is not what
    QEMU does with FEAT_LSE2 (`lse2`) or without; None if it is."""
    f = line.split()
    case, status = f[0], int(f[1])
    name, label, _ = case.rsplit("_", 2)
    faults = name in ACQREL and (label in ("x16", "x64") if lse2 else label != "aligned")
    if not faults:
        return None if status == 0 and len(f) == 2 else f"{case}: expected to complete: {line}"
    if status != 7 or len(f) != 8 or f[2] != "B":
        return f"{case}: expected an alignment fault: {line}"
    code, addr, far, want, esr = (int(x, 16) for x in f[3:8])
    if code != 1 or not addr == far == want:
        return f"{case}: expected BUS_ADRALN at the intended address: {line}"
    if esr != (0x92000061 if name.startswith("stlr") else 0x92000021):
        return f"{case}: unexpected ESR: {line}"
    return None


def selftest():
    bad = []
    runs = 0
    with tempfile.TemporaryDirectory() as tmp:
        out = pathlib.Path(tmp)
        cases = build(out)
        for cpu, lse2 in (("neoverse-n1", False), ("max", True)):
            for case in cases:
                r = subprocess.run(["qemu-aarch64", "-cpu", cpu, str(out / "bin" / case)],
                                   capture_output=True, text=True, timeout=30)
                line = f"{case} {r.returncode} {r.stdout.strip()}".strip()
                why = check_line(line, lse2)
                runs += 1
                if why:
                    bad.append(f"-cpu {cpu}: {why}")
    for b in bad:
        print(b)
    print(f"align-probe self-test: {len(cases)} cases x 2 QEMU models (neoverse-n1, max): "
          f"{runs - len(bad)} as expected, {len(bad)} not")
    return 1 if bad else 0


def main():
    if sys.argv[1:] == ["--selftest"]:
        sys.exit(selftest())
    cases = build(pathlib.Path(sys.argv[1]))
    print(len(cases), "cases")


if __name__ == "__main__":
    main()
