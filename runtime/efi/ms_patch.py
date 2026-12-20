#!/usr/bin/env python3
"""RAW_UNIT_MS_PATCH (build.sh, a test knob): a copy of a raw unit with one
patch that morestack's load-time rules (stub/gctab_x64.cc, MorestackRefusal)
must refuse. Usage: ms_patch.py N IN OUT, N in 1..9:

1 body:    one byte of morestack's body (the `add rbp, rax` at 15 becomes
           `sub`): refused "body".
2 callers: a grow stub's `call scc_rt_morestack` goes into a function body
           (an address past the first block entry that is no map key):
           refused "callers".
3 callees: morestack's first call goes to the slot-9 trampoline: refused
           "callees" (the first call).
4 callees: morestack's first call goes to a function's symbol (past the
           first block entry): refused "callees" (the first call).
5 callees: morestack's first call goes 1 byte into the slot-10 trampoline:
           refused "callees" (the first call).
6 bounds:  the descriptor's ms_ret one byte later: refused "bounds".
7 callers: a grow stub's `call scc_rt_morestack` opcode (E8) becomes FF
           (no longer a direct call): refused "callers" (a call key not
           after a direct call).
8 body:    morestack's first call (E8 at +10) becomes a jmp (E9) to the
           same target: refused "body".
9 callees: morestack's second call goes to the slot-10 trampoline:
           refused "callees" (the second call).

The unit is the one the stub would load (an x86-64 ELF of `scc --host raw`
with GC tables). The script prints what it patched and refuses (exit 2) a
unit without stack growth or whose morestack it does not find as expected.
"""
import struct
import sys

G = 0x10000


def main(n, src, dst):
    b = bytearray(open(src, "rb").read())
    if b[:4] != b"\x7fELF":
        sys.exit("ms_patch: not an ELF file: %s" % src)
    phoff, = struct.unpack_from("<Q", b, 0x20)
    phentsize, phnum = struct.unpack_from("<HH", b, 0x36)
    segs = []
    for i in range(phnum):
        p_type, p_flags, p_off, p_vaddr, _, p_filesz, _, _ = struct.unpack_from(
            "<IIQQQQQQ", b, phoff + i * phentsize)
        if p_type == 1:
            segs.append((p_vaddr, p_off, p_filesz, p_flags))

    def off(va, size=1):
        for v, o, fs, _ in segs:
            if v <= va and va + size <= v + fs:
                return o + va - v
        sys.exit("ms_patch: address %#x is not in the file" % va)

    def q(va):
        return struct.unpack_from("<Q", b, off(va, 8))[0]

    def sq(va):
        return struct.unpack_from("<q", b, off(va, 8))[0]

    def rel(va):
        return (va + sq(va)) & (2**64 - 1)

    def i32(va):
        return struct.unpack_from("<i", b, off(va, 4))[0]

    def set_rel32(field, target):
        struct.pack_into("<i", b, off(field, 4), target - (field + 4))

    x = [s for s in segs if s[3] & 1]
    if len(x) != 1:
        sys.exit("ms_patch: not exactly one executable segment")
    w = (x[0][0] | (G - 1)) - 7
    d = rel(w)
    if q(d) != 0x3153444347434353:
        sys.exit("ms_patch: no GC table descriptor")
    ts, te, maps, succs = rel(d + 16), rel(d + 24), rel(d + 32), rel(d + 40)
    if sq(d + 64) == 0:
        sys.exit("ms_patch: the unit has no stack growth (no morestack)")
    ms, mr = rel(d + 64), rel(d + 72)
    fb = ts + q(succs + 16)
    ents = [struct.unpack_from("<6Q", b, off(maps + 24 + 48 * i, 48)) for i in range(q(maps + 8))]
    keys = {}
    for e in ents:
        keys.setdefault(ts + e[0], []).append(e[1])
    t10 = ms + 15 + i32(ms + 11)
    t9 = ms + 32 + i32(ms + 28)
    if b[off(ms + 16)] != 0x01 or mr != ms + 33:
        sys.exit("ms_patch: morestack is not as expected")
    if n == 1:
        b[off(ms + 16)] = 0x29
        what = "morestack+16: add -> sub"
    elif n == 2:
        sites = [ts + e[0] - 5 for e in ents
                 if e[1] & 0xFF == 1 and b[off(ts + e[0] - 5)] == 0xE8 and
                 ts + e[0] + i32(ts + e[0] - 4) == ms]
        if not sites:
            sys.exit("ms_patch: no grow stub calls morestack")
        t = next(a for a in range(fb + 1, ms) if a not in keys)
        set_rel32(sites[0] + 1, t)
        what = "the grow stub call at %#x -> %#x (no map key)" % (sites[0], t)
    elif n == 3:
        set_rel32(ms + 11, t9)
        what = "morestack's first call -> the slot-9 trampoline %#x" % t9
    elif n == 4:
        t = next(k for k in sorted(keys) if k >= fb and 0x100 in keys[k])
        set_rel32(ms + 11, t)
        what = "morestack's first call -> the function symbol %#x" % t
    elif n == 5:
        set_rel32(ms + 11, t10 + 1)
        what = "morestack's first call -> %#x, 1 byte into the slot-10 trampoline" % (t10 + 1)
    elif n == 7:
        sites = [ts + e[0] - 5 for e in ents
                 if e[1] & 0xFF == 1 and b[off(ts + e[0] - 5)] == 0xE8 and
                 ts + e[0] + i32(ts + e[0] - 4) == ms]
        if not sites:
            sys.exit("ms_patch: no grow stub calls morestack")
        b[off(sites[0])] = 0xFF
        what = "the grow stub call at %#x: E8 -> FF" % sites[0]
    elif n == 8:
        b[off(ms + 10)] = 0xE9
        what = "morestack+10: call -> jmp (E8 -> E9)"
    elif n == 9:
        set_rel32(ms + 28, t10)
        what = "morestack's second call -> the slot-10 trampoline %#x" % t10
    elif n == 6:
        struct.pack_into("<q", b, off(d + 72, 8), sq(d + 72) + 1)
        what = "the descriptor's ms_ret %#x -> %#x" % (mr, mr + 1)
    else:
        sys.exit("ms_patch: N is 1 to 9")
    open(dst, "wb").write(bytes(b))
    print("ms_patch %d: %s" % (n, what))


if __name__ == "__main__":
    if len(sys.argv) != 4:
        sys.exit(__doc__)
    main(int(sys.argv[1]), sys.argv[2], sys.argv[3])
