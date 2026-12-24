#!/usr/bin/env bash
# Makes the two gadget disks of the USB storage runs from the board image E (stub.efi of
# the bu6 build, see build_units.sh): D+ = $OUT/bu56_dplus.img and D- = $OUT/bu56_dminus.img, each a
# 48 MiB GPT disk whose partition 1 (EFI System, from LBA 2048) holds one FAT32 filesystem with
# \EFI\BOOT\BOOTX64.EFI = E (allocated first) and the KRAKEN test files (mkfat_q6.py gpt 32 --efi E).
# D- is D+ with --neg chain: FRAG.BIN's chain goes on in PAD.BIN's clusters (both FAT copies), so
# the board must report a checksum mismatch on file 2 only; BOOTX64.EFI is untouched (mkfat checks
# it), so D- boots as D+ does.
# Each disk is made twice in separate directories and the two must be byte-identical (mkfs.fat
# --invariant, fixed GUIDs, fixed timestamps). Writes $OUT/SHA256SUMS (E, D+, D-), $OUT/bu56.want (the
# five files' expected "ffil"/"msum" lines' data, from mkfat), $OUT/bu56_expect.txt (the board's
# expected lines for the two large reads and the FAT walk as the board prints them, "usb: " first,
# computed from D+'s bytes), and checks
# that D+ and D- differ only in the bytes of $OUT/bu56_dminus.img.negdiff.
# Usage: OUT=DIR mkdisk_bu56.sh E   (needs mkfs.fat, fsck.fat, sgdisk: PATH with /usr/sbin:/sbin)
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
E=${1:?usage: OUT=DIR $0 STUB.EFI}
: "${OUT:?set OUT to the output directory}"
export PATH=$PATH:/usr/sbin:/sbin
mkdir -p "$OUT"; OUT=$(cd "$OUT" && pwd)
for t in mkfs.fat fsck.fat sgdisk; do command -v $t > /dev/null || { echo "refuse: $t not found" >&2; exit 2; }; done
echo "tools: dosfstools $(dpkg-query -W -f='${Version}' dosfstools 2>/dev/null || echo '(version unknown)') | $(sgdisk --version 2>&1 | head -n 1)" | tee "$OUT/tools.txt"
for r in a b; do
  rm -rf "$OUT/$r"; mkdir -p "$OUT/$r"
  python3 "$HERE/mkfat_q6.py" "$OUT/$r/bu56_dplus.img" gpt 32 --efi "$E" > "$OUT/$r/dplus.log"
  python3 "$HERE/mkfat_q6.py" "$OUT/$r/bu56_dminus.img" gpt 32 --efi "$E" --neg chain > "$OUT/$r/dminus.log"
done
for f in bu56_dplus.img bu56_dminus.img bu56_dplus.img.want bu56_dminus.img.negdiff; do
  cmp -s "$OUT/a/$f" "$OUT/b/$f" || { echo "FAIL: $f differs between two runs" >&2; exit 1; }
done
cmp -s "$OUT/a/bu56_dplus.img.want" "$OUT/a/bu56_dminus.img.want" || { echo "FAIL: D- .want differs from D+'s" >&2; exit 1; }
cp "$OUT/a/bu56_dplus.img" "$OUT/a/bu56_dminus.img" "$OUT/a/bu56_dminus.img.negdiff" "$OUT/"
cp "$OUT/a/bu56_dplus.img.want" "$OUT/bu56.want"
cp "$OUT/a/bu56_dplus.img.sha256" "$OUT/bu56.sha256"  # the five files' sha256 (the bu7 rows); not in SHA256SUMS
cat "$OUT/a/dplus.log" "$OUT/a/dminus.log"
sgdisk -i 1 "$OUT/bu56_dplus.img" | awk '/Partition GUID code|First sector|Last sector/' | tee "$OUT/part1.txt"
python3 - "$OUT" <<'PY'
import struct, sys
o = sys.argv[1]
a = open(o + "/bu56_dplus.img", "rb").read(); b = open(o + "/bu56_dminus.img", "rb").read()
assert len(a) == len(b)
diff = {i for i in range(len(a)) if a[i] != b[i]} if a != b else set()
nd = set()
for l in open(o + "/bu56_dminus.img.negdiff"):
    off, old, new = l.split()
    for k in range(len(old) // 2):
        if old[2 * k:2 * k + 2] != new[2 * k:2 * k + 2]:
            nd.add(int(off) + k)
if diff != nd or not diff:
    sys.exit("FAIL: D+/D- differ at %d bytes, negdiff names %d" % (len(diff), len(nd)))
print("dplus/dminus differ at %d bytes = negdiff's" % len(diff))
def cksum(x):
    s1 = s2 = 0
    for i in range(0, len(x), 4):
        s1 = (s1 + int.from_bytes(x[i:i + 4], "little")) & 0xFFFFFFFF
        s2 = (s2 + s1) & 0xFFFFFFFF
    return "%08x%08x" % (s1, s2)
L = ["# Large reads on D+ (on D- a read that covers the changed FAT bytes has another msum, given below)"]
fat = []
for lba, cnt in ((16, 128), (160, 2049)):
    L += ["mbig %04x%04x%06x" % (lba, cnt, cnt * 512), "msum %s" % cksum(a[lba * 512:(lba + cnt) * 512]), "mpat 00000000"]
    if any(lba * 512 <= i < (lba + cnt) * 512 for i in diff):
        fat.append(lba)
        L.append("# D-: this read covers the changed FAT bytes: its msum on D- is %s" % cksum(b[lba * 512:(lba + cnt) * 512]))
W = {}; files = []
for l in open(o + "/bu56.want"):
    f = l.split()
    if f[0] == "file": files.append((int(f[1]), f[2], int(f[3]), f[4], int(f[5])))
    else: W[f[0]] = int(f[1])
L += ["# FAT walk on D+ (on D- every line is the same except file 2's msum)",
      "fpt g %08x" % W["P"], "ftyp %02x%06x" % (W["type"], W["clusters"]), "fdir %02x" % W["dirclus"]]
for i, name, size, msum, runs in files:
    L += ["ffil %02x%06x%02x   (%s)" % (i, size, runs, name), "msum %s" % msum]
L = [l if l.startswith("#") else "usb: " + l for l in L]
open(o + "/bu56_expect.txt", "w").write("\n".join(L) + "\n")
print("\n".join(L))
PY
(cd "$OUT" && sha256sum "$(basename "$E")" bu56_dplus.img bu56_dminus.img 2>/dev/null || true) > /dev/null
{ echo "$(sha256sum < "$E" | cut -c1-64)  E=$(basename "$E")"; (cd "$OUT" && sha256sum bu56_dplus.img bu56_dminus.img bu56.want bu56_dminus.img.negdiff bu56_expect.txt); } | tee "$OUT/SHA256SUMS"
rm -rf "$OUT/a" "$OUT/b"
