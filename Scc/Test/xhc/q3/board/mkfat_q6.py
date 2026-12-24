#!/usr/bin/env python3
"""Makes the FAT test disks for the unit's FAT read step (fatOn), and their expected values.

Usage: mkfat_q6.py OUT.img {none|gpt} {16|32|12} [--neg chain|missing] [--efi FILE] [--vec] [--unit FILE]

none: a bare FAT filesystem from sector 0 ("superfloppy"); gpt: a GPT disk whose partition 1
(basic data, from LBA 2048) holds it. mkfs.fat formats it (--invariant, so the same arguments give
the same bytes), sgdisk writes the GPT (fixed GUIDs); this script then writes the directory KRAKEN
and its files directly (mtools is not needed), and checks the result with fsck.fat -n and the
BPB's sector count against the partition (or the file).

KRAKEN holds ".", "..", SMALL.BIN (100 bytes), a deleted entry, a long-name entry, CONTIG.BIN
(200 KiB, contiguous clusters), FRAG.BIN and PAD.BIN (64 KiB each, clusters interleaved, so
FRAG.BIN's chain jumps at every cluster), BIG.BIN (1.5 MiB), EMPTY.BIN (0 bytes, first cluster 0)
and F0.BIN..F7.BIN (1 byte each): 18 entries, more than one 512-byte cluster holds. FAT12 disks
get no files (the unit refuses FAT12 before it reads any).

OUT.img.want: "P <partition LBA>", "type <12|16|32>", "clusters <n>", "dirclus <KRAKEN's
clusters>", then "file <index> <name> <size> <msum> <runs>" for the five files the unit reads
(msum: the unit's checksum, a sum s1 of the little-endian 32-bit words, the tail zero-padded, and
a sum s2 of the running s1, both mod 2^32, as 16 hex digits; runs: the file's runs of consecutive
clusters, each cut into pieces of at most 1 MiB, as the unit reads them).

--neg chain (after the checks and the .want file): FRAG.BIN's FAT entry for its 2nd cluster
points to PAD.BIN's 3rd cluster instead, in every FAT copy, so the chain keeps the file's
length and ends where PAD.BIN's does, but its clusters 3 on hold PAD.BIN's data; OUT.img.negdiff lists the changed
bytes (offset, old, new) and its md5 is printed. The .want keeps the true values.
--neg missing (after the checks and the .want file): BIG.BIN's directory entry is marked deleted
(first byte E5h), so the unit's FAT step finds no such name ("fnof 03", result 50); its clusters
stay allocated. OUT.img.negdiff lists the changed byte; the .want keeps the true values.
--vec: the SHA-256 vector disk: SMALL.BIN holds "abc", CONTIG.BIN 55, FRAG.BIN 56 and BIG.BIN 64
pattern bytes (the padding boundaries of FIPS 180-4 5.1.1: one block, one block, two blocks, two
blocks), each in its own contiguous clusters (no interleaving with PAD.BIN, which keeps 64 KiB);
EMPTY.BIN stays empty (the hash of no bytes).
OUT.img.sha256: "file <index> <name> <sha256>" for the five files the unit reads (hashlib's
sha256 of the bytes written, for the unit's "fsha" lines; independent of the unit's code).
--efi FILE (gpt 32 only; the board kit's disk): the partition type is EFI System (EF00), the blocks
from the GPT's first usable LBA up to the partition hold a byte pattern (nothing reads them but the
unit's large reads, which then see nonzero bytes), and the
filesystem also holds \\EFI\\BOOT\\BOOTX64.EFI = FILE, allocated first (before KRAKEN), so that
the board boots from the disk the unit reads. Its clusters are printed ("efi <first> <last>
<size> <sha256>"); after --neg chain the file is read back through its FAT chain and must equal
FILE (the control disk still boots), and the changed FAT entries must be none of its clusters'.
--unit FILE (FAT16/32): KRAKEN also holds UNIT.BIN = FILE as its last (19th) entry, allocated
after every other file in three pieces of whole clusters laid out in reverse order (the chain goes
piece 0, 1, 2, each piece after the next on the disk), so the unit reads it in at least three runs;
an empty FILE gets first cluster 0. The .want and .sha256 files get its line "file 6 UNIT.BIN ..."
last. Without --unit the disk is byte-identical to one made before the option existed.
The unit reads entry 0's first LBA, not its type, and walks the root for KRAKEN, so the
.want lines are computed the same way (they follow the clusters the files actually got).
Exit status: 0 done, 1 a check failed, 2 usage or a missing tool.
"""
import hashlib
import os
import re
import shutil
import struct
import subprocess
import sys

DISK_GUID = "4B52414B-454E-5136-0000-000000000001"
PART_GUID = "4B52414B-454E-5136-0000-000000000002"
NAMES = ["SMALL.BIN", "CONTIG.BIN", "FRAG.BIN", "BIG.BIN", "EMPTY.BIN"]


def die(rc, msg):
    print(msg, file=sys.stderr)
    sys.exit(rc)


def tool(name):
    if shutil.which(name) is None:
        die(2, "refuse: %s not found; add /usr/sbin:/sbin to PATH" % name)
    return name


def name83(n):
    base, _, ext = n.partition(".")
    assert 1 <= len(base) <= 8 and len(ext) <= 3 and n == n.upper(), n
    return (base.ljust(8) + ext.ljust(3)).encode("ascii")


def dirent(name11, attr, cluster, size):
    # name, attr, nt-res, ctime-tenth, ctime, cdate, adate, clus_hi, wtime, wdate, clus_lo, size
    return struct.pack("<11sBBBHHHHHHHI", name11, attr, 0, 0, 0, 0x5821, 0x5821, cluster >> 16, 0,
                       0x5821, cluster & 0xFFFF, size)


def lfn(longname, short11):
    s = 0
    for c in short11:
        s = (((s & 1) << 7) + (s >> 1) + c) & 0xFF
    u = [ord(c) for c in longname] + [0]
    u += [0xFFFF] * (13 - len(u))
    e = bytearray(32)
    e[0] = 0x41
    struct.pack_into("<5H", e, 1, *u[0:5])
    e[11] = 0x0F
    e[13] = s
    struct.pack_into("<6H", e, 14, *u[5:11])
    struct.pack_into("<2H", e, 28, *u[11:13])
    return bytes(e)


def pattern(n, seed):
    return bytes(((i * 31) + (i >> 9) * 7 + seed) & 255 for i in range(n))


def cksum(b):
    s1 = s2 = 0
    for i in range(0, len(b), 4):
        s1 = (s1 + int.from_bytes(b[i:i + 4], "little")) & 0xFFFFFFFF
        s2 = (s2 + s1) & 0xFFFFFFFF
    return "%08x%08x" % (s1, s2)


def main():
    args = sys.argv[1:]
    neg = None
    if "--neg" in args:
        k = args.index("--neg")
        if k + 1 >= len(args) or args[k + 1] not in ("chain", "missing"):
            die(2, "usage: --neg chain|missing")
        neg = args[k + 1]
        del args[k:k + 2]
    vec = "--vec" in args
    if vec:
        args.remove("--vec")
    unit = None
    if "--unit" in args:
        k = args.index("--unit")
        if k + 1 >= len(args):
            die(2, "usage: --unit FILE")
        unit = open(args[k + 1], "rb").read()
        del args[k:k + 2]
    efi = None
    if "--efi" in args:
        k = args.index("--efi")
        if k + 1 >= len(args):
            die(2, "usage: --efi FILE")
        efi = open(args[k + 1], "rb").read()
        del args[k:k + 2]
    if len(args) != 3 or args[1] not in ("none", "gpt") or args[2] not in ("12", "16", "32"):
        die(2, "usage: mkfat_q6.py OUT.img {none|gpt} {16|32|12} [--neg chain|missing] [--efi FILE] [--vec] [--unit FILE]")
    if efi is not None and (args[1], args[2]) != ("gpt", "32"):
        die(2, "usage: --efi needs gpt 32")
    out, layout, ftype = args[0], args[1], int(args[2])
    mkfs, fsck = tool("mkfs.fat"), tool("fsck.fat")
    sgdisk = tool("sgdisk") if layout == "gpt" else None
    mib, spc = {12: (32, 32), 16: (32, 4), 32: (48, 1)}[ftype]
    if os.path.exists(out):
        os.remove(out)
    with open(out, "wb") as f:
        f.truncate(mib << 20)
    p = 0
    blocks = (mib << 20) // 1024
    if layout == "gpt":
        subprocess.run(stdin=subprocess.DEVNULL, args=[sgdisk, "-o", "-U", DISK_GUID, "-n", "1:2048:0", "-t", "1:" + ("EF00" if efi is not None else "0700"), "-u",
                        "1:" + PART_GUID, out], check=True, stdout=subprocess.DEVNULL)
        v = subprocess.run(stdin=subprocess.DEVNULL, args=[sgdisk, "-v", out], capture_output=True, text=True)
        if "No problems found" not in v.stdout:
            die(1, "FAIL: sgdisk -v: " + v.stdout)
        info = subprocess.run(stdin=subprocess.DEVNULL, args=[sgdisk, "-i", "1", out], capture_output=True, text=True, check=True).stdout
        first = int(re.search(r"First sector: (\d+)", info).group(1))
        last = int(re.search(r"Last sector: (\d+)", info).group(1))
        p = first
        blocks = (last - first + 1) // 2
    cmd = [mkfs, "--invariant", "-F", str(ftype), "-s", str(spc), "-n", "KRAKENQ6"]
    if p:
        cmd.append("--offset=%d" % p)
    subprocess.run(stdin=subprocess.DEVNULL, args=cmd + [out, str(blocks)], check=True, stdout=subprocess.DEVNULL)
    img = bytearray(open(out, "rb").read())
    b0 = p * 512
    if efi is not None:
        # The gap between the GPT's first usable LBA and the partition holds a byte pattern, so that
        # the unit's large reads (from blocks 16 and 160, before the partition) read nonzero bytes.
        first = struct.unpack_from("<Q", img, 512 + 40)[0]
        if not 34 <= first <= 144 or first >= p:
            die(1, "FAIL: GPT first usable LBA %d" % first)
        img[first * 512:b0] = pattern(b0 - first * 512, 101)
    bps, bspc, rsvd, nfats, nroot, tot16 = struct.unpack_from("<HBHBHH", img, b0 + 11)
    fatsz = struct.unpack_from("<H", img, b0 + 22)[0] or struct.unpack_from("<I", img, b0 + 36)[0]
    tot = tot16 or struct.unpack_from("<I", img, b0 + 32)[0]
    if bps != 512 or bspc != spc:
        die(1, "FAIL: BPB bps %d spc %d" % (bps, bspc))
    if tot > blocks * 2:
        die(1, "FAIL: BPB total sectors %d > the partition's %d" % (tot, blocks * 2))
    fat0 = b0 + rsvd * 512
    rootsecs = (nroot * 32 + 511) // 512
    data0s = rsvd + nfats * fatsz + rootsecs
    nclus = (tot - data0s) // spc
    kind = 12 if nclus < 4085 else (16 if nclus < 65525 else 32)
    if kind != ftype:
        die(1, "FAIL: %d clusters make FAT%d, not FAT%d" % (nclus, kind, ftype))
    csz = 512 * spc

    def coff(c):
        return b0 + (data0s + (c - 2) * spc) * 512

    def set_fat(c, v):
        for i in range(nfats):
            o = fat0 + i * fatsz * 512
            if ftype == 16:
                struct.pack_into("<H", img, o + 2 * c, v & 0xFFFF)
            else:
                struct.pack_into("<I", img, o + 4 * c, v & 0x0FFFFFFF)

    eoc = 0xFFFF if ftype == 16 else 0x0FFFFFFF
    want = ["P %d" % p, "type %d" % ftype, "clusters %d" % nclus]
    negdiff = []
    if ftype != 12:
        rootclus = struct.unpack_from("<I", img, b0 + 44)[0] if ftype == 32 else 0
        nxt = [3 if ftype == 32 else 2]

        def alloc(n):
            c = nxt[0]
            nxt[0] += n
            return list(range(c, c + n))

        def chain(cs):
            for i, c in enumerate(cs):
                set_fat(c, cs[i + 1] if i + 1 < len(cs) else eoc)

        def put(cs, data):
            for i, c in enumerate(cs):
                piece = data[i * csz:(i + 1) * csz]
                img[coff(c):coff(c) + len(piece)] = piece

        ecl = []
        if efi is not None:
            # \EFI, \EFI\BOOT and BOOTX64.EFI first; their root entry goes before KRAKEN's.
            edir, bdir = alloc(1), alloc(1)
            ecl = alloc(-(-len(efi) // csz))
            for cs in (edir, bdir, ecl):
                chain(cs)
            put(ecl, efi)
            put(edir, dirent(b".          ", 0x10, edir[0], 0) + dirent(b"..         ", 0x10, 0, 0)
                + dirent(name83("BOOT"), 0x10, bdir[0], 0))
            put(bdir, dirent(b".          ", 0x10, bdir[0], 0) + dirent(b"..         ", 0x10, edir[0], 0)
                + dirent(name83("BOOTX64.EFI"), 0x20, ecl[0], len(efi)))
        nent = 18 if unit is None else 19
        kdir = alloc(-(-nent * 32 // csz))
        chain(kdir)
        files = {}
        seeds = {"SMALL.BIN": 17, "CONTIG.BIN": 29, "FRAG.BIN": 43, "PAD.BIN": 59, "BIG.BIN": 71}
        sizes = {"SMALL.BIN": 100, "CONTIG.BIN": 200 << 10, "FRAG.BIN": 64 << 10, "PAD.BIN": 64 << 10,
                 "BIG.BIN": 3 << 19}
        if vec:
            sizes.update({"SMALL.BIN": 3, "CONTIG.BIN": 55, "FRAG.BIN": 56, "BIG.BIN": 64})
            for n in ("SMALL.BIN", "CONTIG.BIN", "FRAG.BIN", "PAD.BIN", "BIG.BIN"):
                files[n] = alloc(-(-sizes[n] // csz))
        else:
            for n in ("SMALL.BIN", "CONTIG.BIN"):
                files[n] = alloc(-(-sizes[n] // csz))
            k = (64 << 10) // csz
            inter = alloc(2 * k)
            files["FRAG.BIN"], files["PAD.BIN"] = inter[0::2], inter[1::2]
            files["BIG.BIN"] = alloc(-(-sizes["BIG.BIN"] // csz))
        data = {}
        for n, cs in files.items():
            data[n] = b"abc" if (vec and n == "SMALL.BIN") else pattern(sizes[n], seeds[n])
            chain(cs)
            put(cs, data[n])
        fill = []
        for i in range(8):
            c = alloc(1)
            chain(c)
            put(c, bytes([0x30 + i]))
            fill.append(dirent(name83("F%d.BIN" % i), 0x20, c[0], 1))
        files["EMPTY.BIN"], data["EMPTY.BIN"] = [], b""
        names = list(NAMES)
        if unit is not None:
            # UNIT.BIN last: three pieces of whole clusters, piece 2 first on the disk, piece 0 last.
            nu = -(-len(unit) // csz)
            cut = [0, nu // 3, 2 * nu // 3, nu]
            pcs = [None, None, None]
            for i in (2, 1, 0):
                pcs[i] = alloc(cut[i + 1] - cut[i])
            ucl = pcs[0] + pcs[1] + pcs[2]
            chain(ucl)
            put(ucl, unit)
            files["UNIT.BIN"], data["UNIT.BIN"] = ucl, unit
            fill.append(dirent(name83("UNIT.BIN"), 0x20, ucl[0] if ucl else 0, len(unit)))
            names.append("UNIT.BIN")
        ents = [dirent(b".          ", 0x10, kdir[0], 0), dirent(b"..         ", 0x10, 0, 0),
                dirent(name83("SMALL.BIN"), 0x20, files["SMALL.BIN"][0], sizes["SMALL.BIN"]),
                b"\xe5" + dirent(name83("GONE.BIN"), 0x20, 0, 0)[1:],
                lfn("contig.bin", name83("CONTIG.BIN")),
                dirent(name83("CONTIG.BIN"), 0x20, files["CONTIG.BIN"][0], sizes["CONTIG.BIN"]),
                dirent(name83("FRAG.BIN"), 0x20, files["FRAG.BIN"][0], sizes["FRAG.BIN"]),
                dirent(name83("PAD.BIN"), 0x20, files["PAD.BIN"][0], sizes["PAD.BIN"]),
                dirent(name83("BIG.BIN"), 0x20, files["BIG.BIN"][0], sizes["BIG.BIN"]),
                dirent(name83("EMPTY.BIN"), 0x20, 0, 0)] + fill
        assert len(ents) == nent
        put(kdir, b"".join(ents))
        # KRAKEN's entry in the root: after the volume label mkfs.fat wrote.
        root = coff(rootclus) if ftype == 32 else fat0 + nfats * fatsz * 512
        for ent in ([dirent(name83("EFI"), 0x10, edir[0], 0)] if efi is not None else []) + \
                [dirent(name83("KRAKEN"), 0x10, kdir[0], 0)]:
            slot = root
            while img[slot] not in (0x00, 0xE5):
                slot += 32
            img[slot:slot + 32] = ent
        if ftype == 32:
            fsinfo = b0 + struct.unpack_from("<H", img, b0 + 48)[0] * 512
            used = nxt[0] - 2
            struct.pack_into("<II", img, fsinfo + 488, nclus - used, nxt[0])
        if ftype == 32 and len(kdir) < 2:
            die(1, "FAIL: KRAKEN has %d cluster(s) on FAT32" % len(kdir))
        want.append("dirclus %d" % len(kdir))
        per = (1 << 20) // csz
        for i, n in enumerate(names):
            i = 6 if n == "UNIT.BIN" else i
            cs, runs, j = files[n], 0, 0
            while j < len(cs):
                e = j + 1
                while e < len(cs) and cs[e] == cs[e - 1] + 1 and e - j < per:
                    e += 1
                runs += 1
                j = e
            want.append("file %d %s %d %s %d" % (i, n, len(data[n]), cksum(data[n]), runs))
    open(out, "wb").write(img)
    # fsck.fat on the filesystem alone (for gpt, a copy of the partition, next to OUT).
    fs = out
    if p:
        fs = out + ".part"
        open(fs, "wb").write(bytes(img[b0:b0 + tot * 512]))
    r = subprocess.run(stdin=subprocess.DEVNULL, args=[fsck, "-n", fs], capture_output=True, text=True, timeout=300)
    if fs != out:
        os.remove(fs)
    if r.returncode != 0:
        die(1, "FAIL: fsck.fat -n rc %d: %s" % (r.returncode, r.stdout + r.stderr))
    open(out + ".want", "w").write("\n".join(want) + "\n")
    if ftype != 12:
        open(out + ".sha256", "w").write("".join("file %d %s %s\n" % (i, n, hashlib.sha256(data[n]).hexdigest())
                                                 for i, n in enumerate(NAMES))
                                         + ("file 6 UNIT.BIN %s\n" % hashlib.sha256(unit).hexdigest() if unit is not None else ""))
    if neg == "chain":
        f, pd = files["FRAG.BIN"], files["PAD.BIN"]
        w = 2 if ftype == 16 else 4
        offs = [fat0 + i * fatsz * 512 + w * f[1] for i in range(nfats)]
        olds = [bytes(img[o:o + w]) for o in offs]
        set_fat(f[1], pd[2])
        for o, old in zip(offs, olds):
            negdiff.append("%d %s %s" % (o, old.hex(), bytes(img[o:o + w]).hex()))
        open(out, "wb").write(img)
        t = "\n".join(negdiff) + "\n"
        open(out + ".negdiff", "w").write(t)
        print("negdiff md5 " + hashlib.md5(t.encode()).hexdigest())
        if efi is not None:
            bad = set(f[1:2]) & set(ecl)
            if bad:
                die(1, "FAIL: --neg chain changes the FAT entry of BOOTX64.EFI's cluster(s) %s" % sorted(bad))
    if neg == "missing":
        # BIG.BIN's entry is the 9th of KRAKEN's (index 8; ents above), in KRAKEN's first cluster.
        o = coff(kdir[0]) + 8 * 32
        if bytes(img[o:o + 11]) != name83("BIG.BIN"):
            die(1, "FAIL: --neg missing: BIG.BIN's entry not at KRAKEN entry 8")
        negdiff.append("%d %02x e5" % (o, img[o]))
        img[o] = 0xE5
        open(out, "wb").write(img)
        t = "\n".join(negdiff) + "\n"
        open(out + ".negdiff", "w").write(t)
        print("negdiff md5 " + hashlib.md5(t.encode()).hexdigest())
    if efi is not None:
        # BOOTX64.EFI read back through the FAT (copy 0) from its first cluster: must equal FILE.
        c, got, seen = ecl[0], bytearray(), 0
        while 2 <= c < 0x0FFFFFF8:
            got += img[coff(c):coff(c) + csz]
            c = struct.unpack_from("<I", img, fat0 + 4 * c)[0] & 0x0FFFFFFF
            seen += 1
            if seen > len(ecl):
                die(1, "FAIL: BOOTX64.EFI's chain is longer than its %d clusters" % len(ecl))
        if bytes(got[:len(efi)]) != efi:
            die(1, "FAIL: BOOTX64.EFI read back through its chain differs from the file")
        print("efi %d %d %d %s" % (ecl[0], ecl[-1], len(efi), hashlib.sha256(efi).hexdigest()))


if __name__ == "__main__":
    main()
