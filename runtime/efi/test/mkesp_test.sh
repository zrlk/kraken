#!/usr/bin/env bash
# Host test of mkesp.py's --add (IMG-B's /EFI/KRAKEN): an image with the boot
# file and 17 files (two directory clusters), a long-named file, an empty
# subdirectory and an empty file must pass fsck.fat -n, list the entries in
# the order given, read back byte-equal (a FAT16 walk below, following the
# cluster chains), and come out byte-identical when made twice; an image
# without --add must have no /EFI/KRAKEN. Needs mkfs.fat and fsck.fat
# (dosfstools 4.2 or later). Exit status 0 when all checks pass.
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
MKESP="$HERE/../mkesp.py"
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
rc=0
check() { if [ "$1" = 0 ]; then echo "ok $2"; else echo "FAIL $2"; rc=1; fi; }
head -c 70000 /dev/urandom >"$T/stub.efi"
args=()
for i in $(seq 1 17); do
  head -c $((i * 1000 + i)) /dev/urandom >"$T/f$i"
  args+=(--add "F$i.BIN" "$T/f$i")
done
head -c 600 /dev/urandom >"$T/lfn"
: >"$T/empty"
args+=(--add-lfn longname.bin "$T/lfn" --add-dir SUB --add EMPTY.BIN "$T/empty")
python3 "$MKESP" "$T/a.img" BOOTX64.EFI "$T/stub.efi" "${args[@]}"
python3 "$MKESP" "$T/b.img" BOOTX64.EFI "$T/stub.efi" "${args[@]}"
cmp -s "$T/a.img" "$T/b.img"; check $? "deterministic: the same inputs give the same image"
fsck.fat -n "$T/a.img" >"$T/fsck.out" 2>&1; check $? "fsck.fat -n clean"
fsck.fat -n -l "$T/a.img" 2>/dev/null | awk '/^Checking file \/EFI\/KRAKEN\//{sub(/^Checking file \/EFI\/KRAKEN\//, ""); print}' >"$T/list"
{ for i in $(seq 1 17); do echo "F$i.BIN"; done; echo "longname.bin (LFN00001.BIN)"; echo SUB; echo EMPTY.BIN; } >"$T/want"
cmp -s "$T/list" "$T/want"; check $? "fsck.fat lists /EFI/KRAKEN in the order given (20 entries)"
python3 - "$T" <<'PY'
import struct, sys
t = sys.argv[1]
img = open(t + "/a.img", "rb").read()
bps, spc, rsvd, nfats, nroot = struct.unpack_from("<HBHBH", img, 11)
fatsz = struct.unpack_from("<H", img, 22)[0]
fat0 = rsvd * bps
root = fat0 + nfats * fatsz * bps
data0 = root + nroot * 32
cs = bps * spc
def fat(c): return struct.unpack_from("<H", img, fat0 + 2 * c)[0]
def chain(c):
    out = []
    while 2 <= c < 0xFFF8:
        out.append(c); c = fat(c)
    return out
def read(c, n): return b"".join(img[data0 + (x - 2) * cs:data0 + (x - 1) * cs] for x in chain(c))[:n]
def ents(blob):
    for o in range(0, len(blob), 32):
        e = blob[o:o + 32]
        if e[0] == 0: return
        if e[0] == 0xE5 or e[11] == 0x0F: continue
        yield e[:11].decode(), e[11], struct.unpack_from("<H", e, 26)[0], struct.unpack_from("<I", e, 28)[0]
def find(blob, name):
    for n, a, c, s in ents(blob):
        if n == name: return a, c, s
    raise SystemExit("FAIL missing " + name)
efi = find(img[root:data0], "EFI        ")
efid = read(efi[1], 1 << 20)
kr = find(efid, "KRAKEN     ")
krd = read(kr[1], 1 << 20)
bad = 0
for i in range(1, 18):
    a, c, s = find(krd, ("F%d" % i).ljust(8) + "BIN")
    if read(c, s) != open("%s/f%d" % (t, i), "rb").read(): bad += 1
a, c, s = find(krd, "LFN00001BIN")
if read(c, s) != open(t + "/lfn", "rb").read(): bad += 1
a, c, s = find(krd, "EMPTY   BIN")
if (c, s) != (0, 0): bad += 1
a, c, s = find(krd, "SUB        ")
if a != 0x10: bad += 1
print(("ok" if bad == 0 else "FAIL") + " the 18 files read back byte-equal; EMPTY.BIN has no cluster; SUB is a directory (bad %d)" % bad)
sys.exit(1 if bad else 0)
PY
check $? "read-back walk"
python3 "$MKESP" "$T/c.img" BOOTX64.EFI "$T/stub.efi"
fsck.fat -n -l "$T/c.img" 2>/dev/null | awk '/\/EFI\/KRAKEN/' | wc -l | { read n; [ "$n" = 0 ]; }; check $? "without --add: no /EFI/KRAKEN"
echo "mkesp_test.sh: $( [ $rc = 0 ] && echo PASS || echo FAIL )"
exit $rc
