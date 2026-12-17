#!/usr/bin/env bash
# The device-memory test under QEMU (untrusted, manual): devmem_qemu.w, a device start that creates
# one record cell of device memory (`devNew`, kernel routine slot 14), writes its four fields at
# their exact widths, reads them back and prints "devmem ok", compiled by
# `scc --host raw --start virtio-net`, embedded in the EFI stub as its raw unit with the carved
# virtio-net package as its start argument, and run under QEMU (run_qemu.py).
#
# Usage: RT_REV=<rev> EFI_ASSETS=<dir> KRAKEN_QEMU_DIR=<dir> Scc/Test/devmem/run_qemu.sh [--negative]
#
#   UNIT        devmem (default: devmem_qemu.w, one record cell) or devarr (devarr_qemu.w: a U16
#               array created at a run-time length, written and read back through b[i], mapped
#               and unmapped, kernel routine slots 14-16; it prints "devarr ok").
#
#   RT_REV      the revision whose runtime/ and third_party/gnu-efi/ build the stub; it must have
#               the carved start (RAW_UNIT_START=virtio-net) and the device-memory routines
#               (kernel routine slots 14-16). Taken with `git archive`, so no checkout is touched.
#   EFI_ASSETS  a tree that holds the untracked inputs of runtime/efi/build.sh and qemu_smoke.py:
#               .lake/efi/fw/, .lake/efi/font/ and runtime/efi/stub/unifont_all-17.0.05.hex.gz.
#   KRAKEN_QEMU_DIR  as for runtime/efi/qemu_smoke.py.
#   SCC         the compiler (default .lake/build/bin/scc of this repository; not built here).
#   WAIT        seconds before QEMU is sampled (default 20).
#   --negative  the negative control: the unit expects a wrong value (devmem: 166 for the U8 field;
#               devarr: 4097 + i in every slot), so it exits 1 without its line, and this script
#               must report FAIL.
#
# Steps: scc --host raw --start virtio-net --arch x64; as and ld with Scc/Test/elf/raw.ld;
# Scc/Test/rawcheck.py (no Linux twin; 17 routine slots); build.sh x64 with RAW_UNIT and
# RAW_UNIT_START=virtio-net; run_qemu.py. Work directory: .lake/scc-test/devmem. Not part of the
# Lean build or the merge gates.
set -u

HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../../.." && pwd)
SCC=${SCC:-$ROOT/.lake/build/bin/scc}
WAIT=${WAIT:-20}
NEG=0; [ "${1:-}" = --negative ] && NEG=1
UNIT=${UNIT:-devmem}
case "$UNIT" in
  devmem) NEGSED='s/^    if x0 = 165 then$/    if x0 = 166 then/' ;;
  devarr) NEGSED='s/^    let e = i + 4096$/    let e = i + 4097/' ;;
  *) echo "run_qemu.sh: UNIT is devmem or devarr" >&2; exit 2 ;;
esac
WORK="$ROOT/.lake/scc-test/$UNIT$([ $NEG = 1 ] && echo -neg)"
for v in RT_REV EFI_ASSETS KRAKEN_QEMU_DIR; do
  if [ -z "${!v:-}" ]; then echo "run_qemu.sh: set $v (see the header)" >&2; exit 2; fi
done
export KRAKEN_QEMU_DIR
[ -x "$SCC" ] || { echo "run_qemu.sh: no compiler at $SCC" >&2; exit 2; }
for f in .lake/efi/fw .lake/efi/font runtime/efi/stub/unifont_all-17.0.05.hex.gz; do
  [ -e "$EFI_ASSETS/$f" ] || { echo "run_qemu.sh: EFI_ASSETS has no $f" >&2; exit 2; }
done

rm -rf "$WORK"; mkdir -p "$WORK/unit" "$WORK/rt/.lake/efi" || exit 1
step() { echo "== $1"; }
die() { echo "FAIL $1"; exit 1; }

U="$WORK/unit/${UNIT}_qemu"
if [ $NEG = 1 ]; then
  sed "$NEGSED" "$HERE/${UNIT}_qemu.w" > "$U.w"
  cmp -s "$U.w" "$HERE/${UNIT}_qemu.w" && die "--negative: the expected value was not changed"
else
  cp "$HERE/${UNIT}_qemu.w" "$U.w"
fi
step "scc --host raw --start virtio-net"
"$SCC" --host raw --start virtio-net --arch x64 -o "$U.s" "$U.w" 2> "$WORK/unit/scc.err" ||
  die "scc: $(head -c 300 "$WORK/unit/scc.err")"
step "link with raw.ld"
{ as -o "$U.o" "$U.s" &&
  ld -static -T "$ROOT/Scc/Test/elf/raw.ld" -z max-page-size=65536 -z noexecstack -o "$U" "$U.o"; } \
  > "$WORK/unit/link.log" 2>&1 || die "link (see $WORK/unit/link.log)"
step "rawcheck"
python3 "$ROOT/Scc/Test/rawcheck.py" x64 "$U" - "$U.s" "$ROOT/Scc/Test/elf/raw.ld" \
  > "$WORK/unit/rawcheck.txt" 2>&1 || die "rawcheck (see $WORK/unit/rawcheck.txt)"

step "runtime tree from $RT_REV"
git -C "$ROOT" archive "$RT_REV" runtime third_party/gnu-efi | tar -x -C "$WORK/rt" ||
  die "git archive $RT_REV"
cp -r "$EFI_ASSETS/.lake/efi/fw" "$EFI_ASSETS/.lake/efi/font" "$WORK/rt/.lake/efi/" &&
  cp "$EFI_ASSETS/runtime/efi/stub/unifont_all-17.0.05.hex.gz" "$WORK/rt/runtime/efi/stub/" ||
  die "copying EFI_ASSETS"
step "build.sh x64 (RAW_UNIT_START=virtio-net)"
RAW_UNIT="$U" RAW_UNIT_START=virtio-net bash "$WORK/rt/runtime/efi/build.sh" x64 \
  > "$WORK/build.log" 2>&1 || die "build.sh (see $WORK/build.log)"

step "QEMU"
python3 "$HERE/run_qemu.py" "$WORK/rt/runtime/efi/qemu_smoke.py" --wait "$WAIT" --line "$UNIT ok"
