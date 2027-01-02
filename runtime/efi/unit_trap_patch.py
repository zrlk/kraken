#!/usr/bin/env python3
"""UNIT_TRAP_PATCH (build.sh, a test knob): a copy of runtime/efi/units/lvb/hello/raw whose wc_main,
after `call scc_rt_print` has printed the unit's line, runs one instruction sequence that raises a CPU
exception in unit code (the unit-trap tests, stub_x64.cc TrapStub and runtime_x64.cc UnitTrap). Usage:
unit_trap_patch.py KIND IN OUT.

The 25 bytes at wc_main + 0x86 (its result, epilogue and return, then the pushes and `mov edi` of
its stack-check path, which a boot of hello does not take) are overwritten in place: the sequence,
nops, then a ud2. No call instruction is touched, so every call key of the GC tables still follows
a direct call, and nothing moves. A is 0x00000f0000000000, which no x64 image maps.

ud2:   ud2                                          -> #UD (6) at the patch
pf:    mov rax, A; mov rax, [rax]                   -> #PF (14), cr2 = A
rsp:   mov rsp, A; ud2                              -> #UD (6) with rsp = A
fs:    FS base := A (wrmsr 0xC0000100), then the final ud2 -> #UD (6)
icebp: icebp                                        -> #DB (1), rip one past it
tf:    pushfq; or qword [rsp], 0x100; popfq         -> #DB (1) after the next instruction
thr:   runtime/efi/units/lvb/spawn4/raw instead: the 8 bytes at wc_worker + 0x1b (its argument's store and
       load, before `call wc_start`) become ud2 + nops, so each spawned worker raises #UD (6) there as its first act

The script refuses (exit 2) a unit whose bytes there are not the expected ones.
"""
import struct
import sys

PATCH_VA = 0x2F8
# mov rax, 0; mov rsp, rbp; pop rbp; ret; push rdi/rsi/rdx/rcx/r8/r9; mov edi, 0x50
ORIG = bytes.fromhex("48c7c000000000" "4889ec" "5d" "c3" "575652514150" "4151" "bf50000000")
N = len(ORIG)
UD2 = b"\x0f\x0b"
A = 0x00000F0000000000
NOP = b"\x90"


def seq(kind):
    if kind == "thr":
        return b""
    a = struct.pack("<Q", A)
    if kind == "ud2":
        s = b""
    elif kind == "pf":
        s = b"\x48\xb8" + a + b"\x48\x8b\x00"
    elif kind == "rsp":
        s = b"\x48\xbc" + a
    elif kind == "fs":  # mov ecx, 0xC0000100; xor eax, eax; cdq; mov dh, 0x0f; wrmsr (edx:eax = A)
        assert A == 0x0F00 << 32
        s = b"\xb9\x00\x01\x00\xc0" + b"\x31\xc0" + b"\x99" + b"\xb6\x0f" + b"\x0f\x30"
    elif kind == "icebp":
        s = b"\xf1"
    elif kind == "tf":
        s = b"\x9c" + b"\x48\x81\x0c\x24\x00\x01\x00\x00" + b"\x9d"
    else:
        sys.exit("unit_trap_patch: KIND is ud2, pf, rsp, fs, icebp, tf or thr, not %s" % kind)
    assert len(s) <= N - len(UD2)
    return s + NOP * (N - len(UD2) - len(s)) + UD2


THR_VA = 0x45B
THR_ORIG = bytes.fromhex("48897df8" "488b7df8")  # mov [rbp-8], rdi; mov rdi, [rbp-8]


def main(kind, src, dst):
    b = bytearray(open(src, "rb").read())
    if b[:4] != b"\x7fELF":
        sys.exit("unit_trap_patch: not an ELF file: %s" % src)
    phoff, = struct.unpack_from("<Q", b, 0x20)
    phentsize, phnum = struct.unpack_from("<HH", b, 0x36)
    va, orig, unit = (THR_VA, THR_ORIG, "spawn4") if kind == "thr" else (PATCH_VA, ORIG, "hello")
    s = UD2 + NOP * (len(orig) - len(UD2)) if kind == "thr" else seq(kind)
    at = None
    for i in range(phnum):
        p_type, _, p_off, p_vaddr, _, p_filesz, _, _ = struct.unpack_from("<IIQQQQQQ", b, phoff + i * phentsize)
        if p_type == 1 and p_vaddr <= va and va + len(orig) <= p_vaddr + p_filesz:
            at = p_off + va - p_vaddr
    if at is None or bytes(b[at:at + len(orig)]) != orig:
        print("unit_trap_patch: %s has not the expected bytes at %#x (units/lvb/%s/raw)" % (src, va, unit), file=sys.stderr)
        sys.exit(2)
    b[at:at + len(orig)] = s
    open(dst, "wb").write(b)
    print("unit_trap_patch: %s at %#x: %s" % (kind, va, s.hex()))


if __name__ == "__main__":
    if len(sys.argv) != 4:
        sys.exit("usage: unit_trap_patch.py KIND IN OUT")
    main(*sys.argv[1:])
