#!/usr/bin/env python3
"""Makes the FAT test disks for the xHCI unit's FAT read step (fatOn: xhc_q3_fat, README.md), and their
expected values. Ported from the compiler repository's xHCI test tree (commit ab5c9145), with this
volume label, plus exFAT disks and the fsinfo and fewclus negatives (the unit's refusals).

Usage: mkfat.py OUT.img {none|gpt|mbr} {16|32|12|exfat} [--neg chain|fewclus|<a FAT32 BPB/FSInfo negative>]

none: a bare FAT filesystem from sector 0 ("superfloppy"); gpt: a GPT disk whose partition 1
(basic data, from LBA 2048) holds it; mbr: an MBR partition table (no GPT) whose partition 1 (from LBA
2048 to the end, type 0Ch "FAT32 LBA", or 0Eh for FAT16, as a stock USB stick ships) holds it, the rest of
sector 0 zero but a fixed disk signature. --neg mbr_eb (mbr 32 only): sector 0's first bytes become EBh 63h
90h, the start of common MBR boot code (a jump), so sector 0 starts like a boot sector; OUT.img.negdiff. mkfs.fat formats it (--invariant, so the same arguments give
the same bytes), sgdisk writes the GPT (fixed GUIDs); this script then writes the directory KRAKEN
and its files directly (mtools is not needed), and checks the result with fsck.fat -n and the
BPB's sector count against the partition (or the file).

KRAKEN holds ".", "..", SMALL.BIN (100 bytes), a deleted entry, a long-name entry, CONTIG.BIN
(200 KiB, contiguous clusters), FRAG.BIN and PAD.BIN (64 KiB each, clusters interleaved, so
FRAG.BIN's chain jumps at every cluster), BIG.BIN (1.5 MiB), EMPTY.BIN (0 bytes, first cluster 0)
and F0.BIN..F7.BIN (1 byte each): 18 entries, more than one 512-byte cluster holds. FAT12 disks
get no files; FAT16 disks get them, but the unit refuses FAT12 and FAT16 at the type line ("fbad 09")
before it reads any.

exfat: mkfs.exfat (exfatprogs) formats the partition (or the whole file for none) with this label and
a fixed volume GUID; mkfs.exfat has no flag for the volume serial number (boot sector offset 100), which
it takes from the clock, so this script writes a fixed serial into the main and the backup boot sector
and recomputes both boot regions' checksum sectors (exFAT boot checksum over sectors 0-10, skipping
VolumeFlags and PercentInUse; sector 11, and sector 23 for the backup), then checks the result with
fsck.exfat -n. No KRAKEN directory: the unit refuses exFAT by its OEM name ("fbad 0a").

OUT.img.want: "P <partition LBA>", "type <12|16|32|exfat>" (for FAT, the cluster count's type), "clusters <n>", "dirclus <KRAKEN's
clusters>", then "file <index> <name> <size> <msum> <runs>" for the five files the unit reads
(msum: the unit's checksum, a sum s1 of the little-endian 32-bit words, the tail zero-padded, and
a sum s2 of the running s1, both mod 2^32, as 16 hex digits; runs: the file's runs of consecutive
clusters, each cut into pieces of at most 1 MiB, as the unit reads them).

--neg chain (after the checks and the .want file): FRAG.BIN's FAT entry for its 2nd cluster
points to PAD.BIN's 3rd cluster instead, in every FAT copy, so the chain keeps the file's
length and ends where PAD.BIN's does, but its clusters 3 on hold PAD.BIN's data; OUT.img.negdiff lists the changed
bytes (offset, old, new) and its md5 is printed. The .want keeps the true values.
The FAT32 BPB/FSInfo negatives (32 only; after the checks and the .want file; each changes one field,
listed with its old and new bytes in OUT.img.negdiff as for chain), each of which the unit must refuse
("fbad 0b"): fsinfo, fsinfo_struct and fsinfo_trail clear FSInfo's lead (41615252h at 0), struct
(61417272h at 484) or trail (AA550000h at 508) signature; fsinfo_none sets the BPB's FSInfo sector
(BPB 48) to 0, "none"; bpb16 sets the BPB's root entry count (BPB 17), which FAT32 keeps 0, to 16.
Only the primary boot sector and FSInfo are changed; the backups (sectors 6 and 7) stay valid, and the unit
never reads them.
--neg fewclus (32 only): a 16 MiB disk formatted with mkfs.fat -F 32 -s 1, so the BPB is FAT32's but
there are fewer than 65525 clusters: by the cluster count it is FAT16 (the .want says "type 16"), it gets
no files, and the unit must refuse it at its type line ("fbad 09").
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
EXFAT_GUID = "4B52414B-454E-5136-0000-000000000003"
EXFAT_SERIAL = 0x4B52414B
# The FAT32 BPB/FSInfo negatives: (in FSInfo, else in the BPB; offset; the value wanted there; new bytes).
BPB_NEG = {"fsinfo": (True, 0, struct.pack("<I", 0x41615252), bytes(4)),
           "fsinfo_struct": (True, 484, struct.pack("<I", 0x61417272), bytes(4)),
           "fsinfo_trail": (True, 508, struct.pack("<I", 0xAA550000), bytes(4)),
           "fsinfo_none": (False, 48, struct.pack("<H", 1), bytes(2)),
           "bpb16": (False, 17, bytes(2), struct.pack("<H", 16))}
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


def exfat_sum(region):
    """The exFAT boot checksum over a boot region's sectors 0-10, skipping VolumeFlags (106-107) and
    PercentInUse (112)."""
    s = 0
    for i, b in enumerate(region):
        if i in (106, 107, 112):
            continue
        s = ((((s & 1) << 31) | (s >> 1)) + b) & 0xFFFFFFFF
    return s


def exfat(out, p, blocks):
    """exFAT in the partition from LBA p (blocks KiB), with the fixed serial and recomputed checksums."""
    mk, ck = tool("mkfs.exfat"), tool("fsck.exfat")
    part = out + ".part"
    with open(part, "wb") as f:
        f.truncate(blocks * 1024)
    subprocess.run(stdin=subprocess.DEVNULL, args=[mk, "-q", "-L", "KRAKENXHC", "-U", EXFAT_GUID, part], check=True,
                   stdout=subprocess.DEVNULL)
    fs = bytearray(open(part, "rb").read())
    for base in (0, 12 * 512):
        if fs[base + 3:base + 11] != b"EXFAT   " or fs[base + 510:base + 512] != b"\x55\xaa":
            die(1, "FAIL: no exFAT boot sector at %d" % base)
        struct.pack_into("<I", fs, base + 100, EXFAT_SERIAL)
        fs[base + 11 * 512:base + 12 * 512] = struct.pack("<I", exfat_sum(fs[base:base + 11 * 512])) * 128
    open(part, "wb").write(fs)
    r = subprocess.run(stdin=subprocess.DEVNULL, args=[ck, "-n", part], capture_output=True, text=True, timeout=300)
    os.remove(part)
    if r.returncode != 0:
        die(1, "FAIL: fsck.exfat -n rc %d: %s" % (r.returncode, r.stdout + r.stderr))
    img = bytearray(open(out, "rb").read())
    img[p * 512:p * 512 + len(fs)] = fs
    open(out, "wb").write(img)
    open(out + ".want", "w").write("P %d\ntype exfat\n" % p)


def main():
    args = sys.argv[1:]
    neg = None
    if "--neg" in args:
        k = args.index("--neg")
        if k + 1 >= len(args) or args[k + 1] not in ("chain", "fewclus", "mbr_eb") + tuple(BPB_NEG):
            die(2, "usage: --neg chain|fewclus|mbr_eb|" + "|".join(BPB_NEG))
        neg = args[k + 1]
        del args[k:k + 2]
    if len(args) != 3 or args[1] not in ("none", "gpt", "mbr") or args[2] not in ("12", "16", "32", "exfat"):
        die(2, "usage: mkfat.py OUT.img {none|gpt|mbr} {16|32|12|exfat} [--neg chain|fewclus|<BPB/FSInfo negative>]")
    out, layout, ftype = args[0], args[1], (args[2] if args[2] == "exfat" else int(args[2]))
    if (neg == "chain" and ftype in (12, "exfat")) or (neg not in (None, "chain") and ftype != 32):
        die(2, "usage: --neg chain is for 16 and 32, the others for 32")
    if neg == "mbr_eb" and layout != "mbr":
        die(2, "usage: --neg mbr_eb is for mbr")
    if ftype != "exfat":
        mkfs, fsck = tool("mkfs.fat"), tool("fsck.fat")
    sgdisk = tool("sgdisk") if layout == "gpt" else None
    mib, spc = (16, 1) if neg == "fewclus" else {12: (32, 32), 16: (32, 4), 32: (48, 1), "exfat": (32, 0)}[ftype]
    if os.path.exists(out):
        os.remove(out)
    with open(out, "wb") as f:
        f.truncate(mib << 20)
    p = 0
    blocks = (mib << 20) // 1024
    if layout == "gpt":
        subprocess.run(stdin=subprocess.DEVNULL, args=[sgdisk, "-o", "-U", DISK_GUID, "-n", "1:2048:0", "-t", "1:0700", "-u",
                        "1:" + PART_GUID, out], check=True, stdout=subprocess.DEVNULL)
        v = subprocess.run(stdin=subprocess.DEVNULL, args=[sgdisk, "-v", out], capture_output=True, text=True)
        if "No problems found" not in v.stdout:
            die(1, "FAIL: sgdisk -v: " + v.stdout)
        info = subprocess.run(stdin=subprocess.DEVNULL, args=[sgdisk, "-i", "1", out], capture_output=True, text=True, check=True).stdout
        first = int(re.search(r"First sector: (\d+)", info).group(1))
        last = int(re.search(r"Last sector: (\d+)", info).group(1))
        p = first
        blocks = (last - first + 1) // 2
    elif layout == "mbr":
        p, nsec = 2048, (mib << 20) // 512 - 2048
        mbr = bytearray(512)
        struct.pack_into("<I", mbr, 440, 0x4B52414B)  # disk signature
        mbr[446:462] = struct.pack("<B3sB3sII", 0, b"\xfe\xff\xff", 0x0C if ftype == 32 else 0x0E, b"\xfe\xff\xff", p, nsec)
        mbr[510:512] = b"\x55\xaa"
        with open(out, "r+b") as f:
            f.write(mbr)
        blocks = nsec // 2
    if ftype == "exfat":
        if layout == "mbr":
            die(2, "usage: exfat on mbr is not made")
        exfat(out, p, blocks)
        return
    cmd = [mkfs, "--invariant", "-F", str(ftype), "-s", str(spc), "-n", "KRAKENXHC"]
    if p:
        cmd.append("--offset=%d" % p)
    subprocess.run(stdin=subprocess.DEVNULL, args=cmd + [out, str(blocks)], check=True, stdout=subprocess.DEVNULL)
    img = bytearray(open(out, "rb").read())
    b0 = p * 512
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
    if kind != (16 if neg == "fewclus" else ftype):
        die(1, "FAIL: %d clusters make FAT%d (FAT%d formatted%s)" % (nclus, kind, ftype, ", fewclus" if neg else ""))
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
    want = ["P %d" % p, "type %d" % kind, "clusters %d" % nclus]
    negdiff = []
    if ftype != 12 and neg != "fewclus":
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

        nent = 18
        kdir = alloc(-(-nent * 32 // csz))
        chain(kdir)
        files = {}
        seeds = {"SMALL.BIN": 17, "CONTIG.BIN": 29, "FRAG.BIN": 43, "PAD.BIN": 59, "BIG.BIN": 71}
        sizes = {"SMALL.BIN": 100, "CONTIG.BIN": 200 << 10, "FRAG.BIN": 64 << 10, "PAD.BIN": 64 << 10,
                 "BIG.BIN": 3 << 19}
        for n in ("SMALL.BIN", "CONTIG.BIN"):
            files[n] = alloc(-(-sizes[n] // csz))
        k = (64 << 10) // csz
        inter = alloc(2 * k)
        files["FRAG.BIN"], files["PAD.BIN"] = inter[0::2], inter[1::2]
        files["BIG.BIN"] = alloc(-(-sizes["BIG.BIN"] // csz))
        data = {}
        for n, cs in files.items():
            data[n] = pattern(sizes[n], seeds[n])
            chain(cs)
            put(cs, data[n])
        fill = []
        for i in range(8):
            c = alloc(1)
            chain(c)
            put(c, bytes([0x30 + i]))
            fill.append(dirent(name83("F%d.BIN" % i), 0x20, c[0], 1))
        files["EMPTY.BIN"], data["EMPTY.BIN"] = [], b""
        ents = [dirent(b".          ", 0x10, kdir[0], 0), dirent(b"..         ", 0x10, 0, 0),
                dirent(name83("SMALL.BIN"), 0x20, files["SMALL.BIN"][0], 100),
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
        slot = root
        while img[slot] not in (0x00, 0xE5):
            slot += 32
        img[slot:slot + 32] = dirent(name83("KRAKEN"), 0x10, kdir[0], 0)
        if ftype == 32:
            fsinfo = b0 + struct.unpack_from("<H", img, b0 + 48)[0] * 512
            used = nxt[0] - 2
            struct.pack_into("<II", img, fsinfo + 488, nclus - used, nxt[0])
        if ftype == 32 and len(kdir) < 2:
            die(1, "FAIL: KRAKEN has %d cluster(s) on FAT32" % len(kdir))
        want.append("dirclus %d" % len(kdir))
        per = (1 << 20) // csz
        for i, n in enumerate(NAMES):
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
    if neg == "mbr_eb":
        old = bytes(img[0:3])
        if old != bytes(3):
            die(1, "FAIL: mbr_eb: sector 0 starts %s, not zero" % old.hex())
        img[0:3] = b"\xeb\x63\x90"
        open(out, "wb").write(img)
        t = "0 %s %s\n" % (old.hex(), bytes(img[0:3]).hex())
        open(out + ".negdiff", "w").write(t)
        print("negdiff md5 " + hashlib.md5(t.encode()).hexdigest())
    if neg in BPB_NEG:
        in_fsinfo, off, was, new = BPB_NEG[neg]
        o = (b0 + struct.unpack_from("<H", img, b0 + 48)[0] * 512 if in_fsinfo else b0) + off
        old = bytes(img[o:o + len(new)])
        if was is not None and old != was:
            die(1, "FAIL: %s: bytes %s at %d, not %s" % (neg, old.hex(), o, was.hex()))
        img[o:o + len(new)] = new
        open(out, "wb").write(img)
        t = "%d %s %s\n" % (o, old.hex(), new.hex())
        open(out + ".negdiff", "w").write(t)
        print("negdiff md5 " + hashlib.md5(t.encode()).hexdigest())


if __name__ == "__main__":
    main()
