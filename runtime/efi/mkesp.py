#!/usr/bin/env python3
"""Makes a raw FAT16 EFI system partition image holding one boot file and,
optionally, files under /EFI/KRAKEN.

Usage: runtime/efi/mkesp.py OUT.img BOOTNAME FILE [--mib N] [--add DEST SRC]...
  e.g. runtime/efi/mkesp.py esp.img BOOTX64.EFI .lake/efi/x64/stub.efi
       runtime/efi/mkesp.py esp.img BOOTX64.EFI stub.efi --add GUC.BIN guc.bin

--add DEST SRC puts the file SRC at /EFI/KRAKEN/DEST (DEST an upper-case 8.3
name), in the order given: that is the directory's order, the order in
which IMG-B's capture (runtime/efi/stub/imgb_x64.cc, IMGB=1) reads the
files. Without --add the image is the same as before (no /EFI/KRAKEN).
Test images only (IMG-B's negative rows): --add-lfn NAME SRC adds SRC under a
long name (one long-name entry set and a short alias), --add-dir NAME an
empty subdirectory NAME; both keep their place in that order.

The image is a bare FAT16 filesystem (no partition table) with
/EFI/BOOT/BOOTNAME, the removable-media default path that UEFI firmware
boots when it has no boot entries. It can be attached to QEMU as a raw drive
or written to a USB stick (most firmware accepts a partitionless FAT
"superfloppy"; if a machine does not, put it in a GPT ESP partition).

`mkfs.fat` formats the image; this script then writes the two directories and
the file directly (mtools is not needed). Only what is required for one file
is implemented: 8.3 upper-case names (long names only for --add-lfn),
contiguous clusters. The image depends
only on its inputs: mkfs.fat runs with --invariant (dosfstools 4.2 or later),
and the entries written here carry a fixed date.
"""
import os
import struct
import subprocess
import sys


def name83(n):
    base, _, ext = n.partition(".")
    assert 1 <= len(base) <= 8 and len(ext) <= 3 and n == n.upper(), n
    return (base.ljust(8) + ext.ljust(3)).encode("ascii")


def dirent(name11, attr, cluster, size):
    # name, attr, nt-res, ctime(3), cdate, adate, clus_hi, wtime, wdate, clus_lo, size
    return struct.pack("<11sBBBHHHHHHHI", name11, attr, 0, 0, 0, 0x5821, 0x5821, 0, 0,
                       0x5821, cluster, size)


def lfn_entries(name, short11):
    # VFAT long-name entries for `name`, last part first (as on disk), each
    # with the short name's checksum (Microsoft FAT spec, 7).
    s = 0
    for b in short11:
        s = (((s & 1) << 7) + (s >> 1) + b) & 0xFF
    u = name.encode("utf-16-le") + b"\x00\x00"
    u += b"\xff" * (-len(u) % 26)
    parts = [u[i:i + 26] for i in range(0, len(u), 26)]
    out = []
    for i, p in enumerate(parts):
        seq = (i + 1) | (0x40 if i == len(parts) - 1 else 0)
        out.append(struct.pack("<B10sBBB12sH4s", seq, p[0:10], 0x0F, 0, s, p[10:22], 0, p[22:26]))
    return out[::-1]


def main():
    args = sys.argv[1:]
    mib = 16
    if "--mib" in args:
        k = args.index("--mib")
        mib = int(args[k + 1])
        del args[k:k + 2]
    # (kind, name, bytes): kind "f" a file, "l" a long-named file, "d" a subdirectory.
    adds = []
    rest = []
    i = 0
    while i < len(args):
        a = args[i]
        if a in ("--add", "--add-lfn"):
            adds.append(("f" if a == "--add" else "l", args[i + 1], open(args[i + 2], "rb").read()))
            i += 3
        elif a == "--add-dir":
            adds.append(("d", args[i + 1], b""))
            i += 2
        else:
            rest.append(a)
            i += 1
    out, bootname, src = rest
    data = open(src, "rb").read()
    names = [n for _, n, _ in adds]
    assert len(set(names)) == len(names), names
    if os.path.exists(out):
        os.remove(out)
    with open(out, "wb") as f:
        f.truncate(mib << 20)
    # --invariant: a fixed volume ID and fixed timestamps instead of random
    # and time-based ones, so that the same file gives the same image.
    subprocess.run(["mkfs.fat", "--invariant", "-F", "16", "-s", "1", "-n", "KRAKENEFI", out],
                   check=True, stdout=subprocess.DEVNULL)
    img = bytearray(open(out, "rb").read())
    bps, spc, rsvd, nfats, nroot = struct.unpack_from("<HBHBH", img, 11)
    fatsz = struct.unpack_from("<H", img, 22)[0]
    assert bps == 512 and spc == 1, (bps, spc)
    fat0 = rsvd * bps
    root = fat0 + nfats * fatsz * bps
    data0 = root + nroot * 32
    csize = bps * spc

    def coff(c):
        return data0 + (c - 2) * csize

    def set_fat(c, v):
        for i in range(nfats):
            struct.pack_into("<H", img, fat0 + i * fatsz * bps + 2 * c, v)

    def chain(first, count):
        for i in range(count):
            c = first + i
            set_fat(c, 0xFFFF if i == count - 1 else c + 1)

    efi_c, boot_c, file_c = 2, 3, 4
    nfile = max(1, -(-len(data) // csize))
    set_fat(efi_c, 0xFFFF)
    set_fat(boot_c, 0xFFFF)
    chain(file_c, nfile)
    # root: volume label entry written by mkfs stays at slot 0; EFI at slot 1
    slot = root
    while img[slot] not in (0x00, 0xE5):
        slot += 32
    img[slot:slot + 32] = dirent(name83("EFI"), 0x10, efi_c, 0)
    d = coff(efi_c)
    img[d:d + 32] = dirent(b".          ", 0x10, efi_c, 0)
    img[d + 32:d + 64] = dirent(b"..         ", 0x10, 0, 0)
    img[d + 64:d + 96] = dirent(name83("BOOT"), 0x10, boot_c, 0)
    d = coff(boot_c)
    img[d:d + 32] = dirent(b".          ", 0x10, boot_c, 0)
    img[d + 32:d + 64] = dirent(b"..         ", 0x10, efi_c, 0)
    img[d + 64:d + 96] = dirent(name83(bootname), 0x20, file_c, len(data))
    o = coff(file_c)
    img[o:o + len(data)] = data
    if adds:
        # /EFI/KRAKEN: ".", "..", then each entry (a long name takes its
        # long-name entries too), in contiguous clusters after the boot file.
        ents = []
        nlfn = 0
        for kind, n, b in adds:
            if kind == "l":
                nlfn += 1
                short = ("LFN%05d" % nlfn + "BIN").encode("ascii")
                ents.append((lfn_entries(n, short), short, kind, b))
            else:
                ents.append(([], name83(n), kind, b))
        nslots = 2 + sum(len(l) + 1 for l, _, _, _ in ents)
        kr_c = file_c + nfile
        nkr = -(-nslots * 32 // csize)
        chain(kr_c, nkr)
        e = coff(efi_c) + 96  # after ".", ".." and BOOT
        img[e:e + 32] = dirent(name83("KRAKEN"), 0x10, kr_c, 0)
        k = coff(kr_c)
        img[k:k + 32] = dirent(b".          ", 0x10, kr_c, 0)
        img[k + 32:k + 64] = dirent(b"..         ", 0x10, efi_c, 0)
        k += 64
        nxt = kr_c + nkr
        for lfns, short, kind, b in ents:
            for e in lfns:
                img[k:k + 32] = e
                k += 32
            if kind == "d":
                img[k:k + 32] = dirent(short, 0x10, nxt, 0)
                o = coff(nxt)
                img[o:o + 32] = dirent(b".          ", 0x10, nxt, 0)
                img[o + 32:o + 64] = dirent(b"..         ", 0x10, kr_c, 0)
                set_fat(nxt, 0xFFFF)
                nxt += 1
            elif not b:
                img[k:k + 32] = dirent(short, 0x20, 0, 0)  # empty: no cluster
            else:
                nb = -(-len(b) // csize)
                img[k:k + 32] = dirent(short, 0x20, nxt, len(b))
                chain(nxt, nb)
                o = coff(nxt)
                img[o:o + len(b)] = b
                nxt += nb
            k += 32
        total = (len(img) - data0) // csize + 2
        assert nxt <= total, "the files do not fit: use --mib"
    open(out, "wb").write(img)


if __name__ == "__main__":
    main()
