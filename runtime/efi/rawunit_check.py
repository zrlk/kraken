#!/usr/bin/env python3
"""Whether the x86-64 stub would load a raw unit (build.sh runs it; untrusted).

Usage: runtime/efi/rawunit_check.py FILE

The checks of the stub's loader that depend on the file alone, in the
loader's order and with its words (stub_x64.cc, LoadRawUnit and
CheckUnitKabi; runtime_x64.cc), so that build.sh refuses a unit the image
would refuse at boot, instead of building an image whose unit never runs:

* the ELF header: 64-bit, little-endian, x86-64; the program headers in
  the file;
* each PT_LOAD: page-aligned offset and address, not overlapping the one
  before, inside the file, below 4 GiB; no zero-filled bytes when
  read-only; a power-of-two alignment up to 1 GiB;
* exactly one executable segment, holding the entry point; a writable
  segment of at least one routine table (4 KiB) in the file;
* the routine table at the start of the first writable segment: magic
  SCCKABI1, the slot count this kernel accepts (exactly kSccKabiSlotCount),
  routine words zero in the file;
* the unit fits in the unit window, at an alignment the window has;
* the executable segment is whole 64 KiB granules; the first granule word
  names a GC table descriptor in read-only data, of the version this
  kernel reads (version 1 is refused by name); its text lies inside the
  executable segment and holds the entry point.

The constants are read from the stub's headers at check time (no copies).
What only the boot can see (the embedded buffer's alignment, a second unit)
is not checked. Prints "raw unit accepted" or "raw unit refused: <why>";
exit status 0 or 1 (2 on a usage or header-parse error).

AArch64: the AArch64 stub embeds no raw unit yet; its loader (EM_AARCH64,
its own slot count) gets its own mode when it does.
"""

import os
import re
import struct
import sys

STUB = os.path.join(os.path.dirname(os.path.abspath(__file__)), "stub")


def header_const(name, files):
    """The integer value of `name = <literal>` (constexpr or enum) in the stub's headers."""
    for f in files:
        src = open(os.path.join(STUB, f)).read()
        m = re.search(r"\b" + name + r"\s*=\s*(?:uint64_t\{1\}\s*<<\s*(\d+)|(0x[0-9A-Fa-f]+|\d+))",
                      src)
        if m:
            if m.group(1):
                return 1 << int(m.group(1))
            return int(m.group(2).rstrip("uUlL"), 0)
    raise LookupError(f"{name}: not found in {', '.join(files)}")


def consts():
    rt = ["runtime_x64.h"]
    gc = ["gctab_x64.h"]
    win = ["windows_x64.h"]
    return {
        "slots": header_const("kSccKabiSlotCount", rt),
        "kabi_magic": header_const("kSccUnitKabiMagic", rt),
        "kabi_align": header_const("kSccUnitKabiAlign", rt),
        "granule": header_const("kSccGcGranule", gc),
        "gc_magic": header_const("kSccGcMagic", gc),
        "gc_version": header_const("kSccGcDescVersion", gc),
        "win_base": header_const("kUnitWindowBase", win),
        "win_bytes": header_const("kUnitWindowBytes", win),
    }


DESC_BYTES = 80  # sizeof(SccGcDesc), static_assert in gctab_x64.h


class Refused(Exception):
    pass


def check(b, c):
    size = len(b)
    u16 = lambda o: struct.unpack_from("<H", b, o)[0]
    u32 = lambda o: struct.unpack_from("<I", b, o)[0]
    u64 = lambda o: struct.unpack_from("<Q", b, o)[0]
    i64 = lambda o: struct.unpack_from("<q", b, o)[0]
    page = 4096
    if size < 64 or u32(0) != 0x464C457F or b[4] != 2 or b[5] != 1 or u16(0x12) != 62:
        raise Refused("not an x86-64 ELF executable")
    entry, phoff = u64(0x18), u64(0x20)
    phentsize, phnum = u16(0x36), u16(0x38)
    if phentsize < 56 or phoff > size or phnum * phentsize > size - phoff:
        raise Refused("program headers out of the file")
    ph = lambda i: phoff + i * phentsize
    lo, hi, align = (1 << 64) - 1, 0, page
    kabi_offset, have_kabi, have_entry = 0, False, False
    code_vaddr = code_filesz = code_offset = n_code = 0
    loads = []
    for i in range(phnum):
        if u32(ph(i)) != 1:
            continue
        flags, offset, vaddr = u32(ph(i) + 4), u64(ph(i) + 8), u64(ph(i) + 16)
        filesz, memsz, p_align = u64(ph(i) + 32), u64(ph(i) + 40), u64(ph(i) + 48)
        if offset % page or vaddr % page or vaddr < hi:
            raise Refused("a PT_LOAD segment is not page aligned or overlaps another")
        if offset > size or filesz > size - offset or filesz > memsz or \
                vaddr > 1 << 32 or memsz > 1 << 32:
            raise Refused("a PT_LOAD segment is out of the file")
        if not flags & 2 and memsz != filesz:
            raise Refused("a read-only PT_LOAD segment has zero-filled bytes")
        if p_align & (p_align - 1) or p_align > 1 << 30:
            raise Refused("a PT_LOAD segment's alignment is not a power of two")
        align = max(align, p_align)
        lo = min(lo, vaddr)
        hi = (vaddr + memsz + page - 1) & ~(page - 1)
        if flags & 2 and not have_kabi:
            if filesz < c["kabi_align"]:
                raise Refused("its writable segment is shorter than a routine table")
            have_kabi, kabi_offset = True, offset
        if flags & 1 and vaddr <= entry < vaddr + filesz:
            have_entry = True
        if flags & 1:
            n_code += 1
            code_vaddr, code_filesz, code_offset = vaddr, filesz, offset
        loads.append((flags, offset, vaddr, filesz))
    if n_code != 1:
        raise Refused("it has not exactly one executable segment (the GC table reader "
                      "records one code range)")
    if not have_kabi:
        raise Refused("no writable segment, so no routine table")
    if not have_entry:
        raise Refused("its entry point is in no executable segment")
    # CheckUnitKabi (runtime_x64.cc)
    if u64(kabi_offset) != c["kabi_magic"]:
        raise Refused("no routine table (magic SCCKABI1) at the start of its writable segment")
    n = u64(kabi_offset + 8)
    if n != c["slots"]:
        raise Refused(f"its routine table uses {n:#x} slots; this kernel needs exactly "
                      f"{c['slots']:#x}: recompile the unit")
    for i in range(n):
        if u64(kabi_offset + 16 + 8 * i) != 0:
            raise Refused(f"routine word {i:#x} of its routine table is not zero in the file")
    lo &= ~(align - 1)
    if hi - lo > c["win_bytes"]:
        raise Refused("it does not fit in the unit window")
    if c["win_base"] % align:
        raise Refused("its alignment is larger than the unit window's")
    g = c["granule"]
    if code_vaddr % g or code_filesz == 0 or code_filesz % g:
        raise Refused("its executable segment is not whole 64 KiB granules "
                      "(no granule words: not scc --host raw output)")
    # Addresses below are the unit's own (vaddr); the loader's differ by its base.
    wv = code_vaddr + g - 8
    d = (wv + i64(code_offset + g - 8)) & ((1 << 64) - 1)
    desc_off = None
    for flags, offset, vaddr, filesz in loads:
        if flags & 3:
            continue
        if d % 8 == 0 and d >= vaddr and filesz >= DESC_BYTES and d - vaddr <= filesz - DESC_BYTES:
            desc_off = offset + (d - vaddr)
    if desc_off is None:
        raise Refused("its first granule word names no place in its read-only data")
    magic, version = u64(desc_off), u64(desc_off + 8)
    if magic == c["gc_magic"] and version == 1:
        raise Refused("its GC tables are from an older compiler: recompile the unit")
    if magic != c["gc_magic"] or version != c["gc_version"]:
        raise Refused(f"its first granule word names no GC table descriptor "
                      f"(SCCGCDS1, version {c['gc_version']})")
    text_start = d + 16 + i64(desc_off + 16)
    text_end = d + 24 + i64(desc_off + 24)
    if text_start < code_vaddr or text_start >= text_end or text_end > code_vaddr + code_filesz:
        raise Refused("its GC tables' text is not inside its executable segment")
    if entry < text_start or entry >= text_end:
        raise Refused("its entry point is outside its GC tables' text")
    return n


def main(argv):
    if len(argv) != 2:
        print(__doc__.split("\n\n")[1], file=sys.stderr)
        return 2
    try:
        c = consts()
    except (LookupError, OSError) as e:
        print(f"rawunit_check: {e}", file=sys.stderr)
        return 2
    try:
        b = open(argv[1], "rb").read()
    except OSError as e:
        print(f"raw unit refused: {e.strerror}: {argv[1]}")
        return 1
    try:
        n = check(b, c)
    except Refused as e:
        print(f"raw unit refused: {e}")
        return 1
    except struct.error:
        print("raw unit refused: a header or table reaches past the end of the file")
        return 1
    print(f"raw unit accepted: {n} routine slots")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
