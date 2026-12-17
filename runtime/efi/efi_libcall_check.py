#!/usr/bin/env python3
"""Refuse a UEFI link whose objects need a compiler runtime helper.

Usage: efi_libcall_check.py OBJ... ; exit 0 if clean, 1 with a message per symbol.
build.sh links stub.efi with /nodefaultlib: there is no compiler-rt/libgcc, so a helper a
compiler emits (128-bit divide, stack probe, stack protector, ...) is an
undefined symbol. This reads the COFF symbol tables directly (no nm needed),
lists every external symbol some object uses and no object defines, and names
the ones that are compiler helpers with what source construct emits them.
"""
import struct, sys

HELPERS = {
    '__udivti3': '128-bit unsigned divide (u128 / x)', '__umodti3': '128-bit unsigned modulo (u128 % x)',
    '__divti3': '128-bit signed divide', '__modti3': '128-bit signed modulo',
    '__udivmodti4': '128-bit divide+modulo', '__multi3': '128-bit multiply', '__muloti4': '128-bit multiply with overflow',
    '__ashlti3': '128-bit shift left', '__lshrti3': '128-bit logical shift right', '__ashrti3': '128-bit arithmetic shift right',
    '__fixdfti': 'double -> 128-bit int', '__fixsfti': 'float -> 128-bit int', '__fixunsdfti': 'double -> u128',
    '__fixunssfti': 'float -> u128', '__floattidf': '128-bit int -> double', '__floattisf': '128-bit int -> float',
    '__floatuntidf': 'u128 -> double', '__floatuntisf': 'u128 -> float',
    '__fixdfdi': 'double -> int64', '__fixunsdfdi': 'double -> uint64', '__floatdidf': 'int64 -> double', '__floatundidf': 'uint64 -> double',
    '__chkstk': 'stack probe (a frame over 4 KiB; -mno-stack-arg-probe missing)', '___chkstk_ms': 'stack probe (mingw)',
    '__stack_chk_fail': 'stack protector (-fno-stack-protector missing)', '__stack_chk_guard': 'stack protector',
    '__security_cookie': 'MSVC stack protector', '__security_check_cookie': 'MSVC stack protector',
    '_fltused': 'floating point used (MSVC marker)', 'memcpy': 'struct copy / memcpy', 'memset': 'zero-init / memset',
    'memmove': 'overlapping copy', 'memcmp': 'struct compare / memcmp',
}

def coff_syms(path):
    d = open(path, 'rb').read()
    if d[:2] == b'\x00\x00' and d[2:4] == b'\xff\xff':
        raise SystemExit('%s: an import or bigobj COFF file, not supported' % path)
    _mach, _nsec, _ts, symoff, nsym, _opt, _ch = struct.unpack_from('<HHIIIHH', d, 0)
    strtab = symoff + 18 * nsym
    i = 0
    while i < nsym:
        name8, _val, secnum, _typ, sclass, naux = struct.unpack_from('<8sIhHBB', d, symoff + 18 * i)
        if name8[:4] == b'\x00\x00\x00\x00':
            off = struct.unpack_from('<I', name8, 4)[0]
            name = d[strtab + off:d.index(b'\x00', strtab + off)].decode()
        else:
            name = name8.rstrip(b'\x00').decode()
        if sclass == 2:  # IMAGE_SYM_CLASS_EXTERNAL
            yield name, secnum != 0 or _val != 0  # common symbols (secnum 0, value>0) count as defined
        i += 1 + naux

# Symbols lld-link defines itself (the image's own base, for RVA arithmetic).
LINKER_DEFINED = {'__ImageBase'}

def main(objs):
    used, defined = set(), set(LINKER_DEFINED)
    for o in objs:
        for name, isdef in coff_syms(o):
            (defined if isdef else used).add(name)
    missing = sorted(used - defined)
    if not missing:
        return 0
    for s in missing:
        what = HELPERS.get(s)
        if what:
            print('libcall check: %s is a compiler runtime helper (%s); this image links with /nodefaultlib, '
                  'so rewrite the source that needs it (this compiler emits it where another may not)' % (s, what))
        else:
            print('libcall check: %s is used and not defined in any object of this image' % s)
    print('libcall check: FAILED (%d symbol(s)); the image is not linked' % len(missing))
    return 1

if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
