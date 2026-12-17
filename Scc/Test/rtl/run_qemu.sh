#!/usr/bin/env bash
# The RTL8168 raw unit under QEMU (untrusted, manual): rtl_a.u (stage R-a: reset, XID, MAC,
# PHY id, link; polled, no DMA), rtl_b.u (stage R-b: R-a, then one frame sent by DMA,
# polled; UNIT=rtl_b) or rtl_c.u (stage R-c: R-b's send ten times, with the tally counters
# dumped before and after; UNIT=rtl_c) or rtl_d.u (stage R-d: R-c with the start state,
# numbered frames, counted waits, two link waits and an optional reset at the start;
# UNIT=rtl_dw, rtl_d0, rtl_ds or rtl_dws, the images of rtl_d.u with its constants set as
# the Makefile does), compiled by `scc --host raw --start rtl8168` with -I Scc/Test/ping
# (Out.u) and -I Scc/Test/rtl (RtlDec.u), or taken from the committed board/<unit>_x64.s,
# embedded in the EFI stub as its raw unit with the carved RTL8168 package as its start
# argument (runtime/efi/build.sh RAW_UNIT_START=rtl8168), and run with tools/rtldev as the
# NIC behind vfio-user-pci (run_qemu.py: both unmask-edge modes, --flag-busy-reads 3,
# --no-partner, a negative control with a wrong expected MAC; for rtl_b and rtl_c also --tx-sync,
# and rtldev on QEMU's hub with the traffic captured).  The unit's output is read from the
# runtime's serial frames when it sends them (run_qemu.py --smoke, the runtime tree's
# qemu_smoke.py).
#
# Usage: EFI_ASSETS=<dir> KRAKEN_QEMU_DIR=<dir> [SCC=<scc>|none] [RT_REV=<rev>] \
#          Scc/Test/rtl/run_qemu.sh [CASE...]
#
#   RT_REV      the revision whose runtime/ and third_party/gnu-efi/ build the stub; it must
#               have RAW_UNIT_START=rtl8168 (default a7dcc820a9fbf5115a48517df6858b20b1e3b13c,
#               the runtime with the RTL8168 start and 17 routine slots). Taken with
#               `git archive` into the work directory.
#   EFI_ASSETS  a tree with .lake/efi/fw/, .lake/efi/font/ and
#               runtime/efi/stub/unifont_all-17.0.05.hex.gz.
#   KRAKEN_QEMU_DIR  a QEMU 11.0.5 build with vfio-user-pci (qemu-system-x86_64, fw/).
#   SCC         the compiler, with --start (default .lake/build/bin/scc of this repository;
#               not built here); none: the committed text board/$UNIT_x64.s.
#   WAIT        seconds a case may take (default 120; 300 for rtl_c, whose ten pauses of
#               100000 IntrStatus reads take about 72 s under QEMU).
#   NOPARTNER_WAIT  seconds the nopartner case may take (default 3600: 30 M polls of
#               IntrStatus, each a vfio-user round trip of about 72 us, take about
#               2200 s).
#   UNIT        rtl_a (default), rtl_b, rtl_c, rtl_dw, rtl_d0, rtl_ds, rtl_dws, rtl_rx, rtl_echo
#               or rtl_echo2.
#   CASE        edge-off edge-on busy3 nopartner negative, and txsync for rtl_b, rtl_c, rtl_d*
#               (default: all of the unit's).
#
# Steps: scc (or the committed text); as and ld with Scc/Test/elf/raw.ld; Scc/Test/rawcheck.py
# (17 routine slots, as the runtime of RT_REV must have); build.sh x64 with
# RAW_UNIT and RAW_UNIT_START=rtl8168; make -C tools/rtldev; run_qemu.py.
# Work directory: .lake/scc-test/rtl. Not part of the Lean build or the merge gates.
set -u

HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../../.." && pwd)
SCC=${SCC:-$ROOT/.lake/build/bin/scc}
RT_REV=${RT_REV:-a7dcc820a9fbf5115a48517df6858b20b1e3b13c}
UNIT=${UNIT:-rtl_a}
case "$UNIT" in rtl_a|rtl_b|rtl_c|rtl_dw|rtl_d0|rtl_ds|rtl_dws|rtl_rx|rtl_echo|rtl_echo2) ;;
  *) echo "run_qemu.sh: UNIT is rtl_a, rtl_b, rtl_c, rtl_dw, rtl_d0, rtl_ds, rtl_dws, rtl_rx, rtl_echo or rtl_echo2" >&2; exit 2 ;; esac
case "$UNIT" in rtl_c) WAIT=${WAIT:-300} ;; rtl_d*) WAIT=${WAIT:-900} ;; *) WAIT=${WAIT:-120} ;; esac
NOPARTNER_WAIT=${NOPARTNER_WAIT:-3600}
WORK="$ROOT/.lake/scc-test/rtl/$UNIT"
for v in EFI_ASSETS KRAKEN_QEMU_DIR; do
  if [ -z "${!v:-}" ]; then echo "run_qemu.sh: set $v (see the header)" >&2; exit 2; fi
done
[ "$SCC" = none ] || [ -x "$SCC" ] || { echo "run_qemu.sh: no compiler at $SCC" >&2; exit 2; }
for f in .lake/efi/fw .lake/efi/font runtime/efi/stub/unifont_all-17.0.05.hex.gz; do
  [ -e "$EFI_ASSETS/$f" ] || { echo "run_qemu.sh: EFI_ASSETS has no $f" >&2; exit 2; }
done

rm -rf "$WORK"; mkdir -p "$WORK/unit" "$WORK/rt/.lake/efi" "$WORK/runs" || exit 1
step() { echo "== $1"; }
die() { echo "FAIL $1"; exit 1; }

U="$WORK/unit/$UNIT"
SRC="$HERE/$UNIT.u"
case "$UNIT" in
  rtl_d*)
    SRC="$WORK/unit/$UNIT.u"
    make -s -C "$HERE" UNIT="$UNIT" OUT="$WORK/unit" "$SRC" > /dev/null || die "the $UNIT source" ;;
esac
if [ "$SCC" = none ]; then
  step "the committed text board/${UNIT}_x64.s"
  cp "$HERE/board/${UNIT}_x64.s" "$U.s" || die "no board/${UNIT}_x64.s"
else
  step "scc --host raw"
  "$SCC" --host raw --start rtl8168 --arch x64 -I "$ROOT/Scc/Test/ping" -I "$HERE" -o "$U.s" "$SRC" \
    2> "$WORK/unit/scc.err" || die "scc: $(head -c 300 "$WORK/unit/scc.err")"
  cmp -s "$U.s" "$HERE/board/${UNIT}_x64.s" || echo "note: scc gives a text other than board/${UNIT}_x64.s; using it"
fi
step "link with raw.ld"
{ as -o "$U.o" "$U.s" &&
  ld -static -T "$ROOT/Scc/Test/elf/raw.ld" -z max-page-size=65536 -z noexecstack \
    -o "$U" "$U.o"; } > "$WORK/unit/link.log" 2>&1 ||
  die "link (see $WORK/unit/link.log)"
step "rawcheck"
python3 "$ROOT/Scc/Test/rawcheck.py" x64 "$U" - "$U.s" \
  "$ROOT/Scc/Test/elf/raw.ld" > "$WORK/unit/rawcheck.txt" 2>&1 ||
  die "rawcheck (see $WORK/unit/rawcheck.txt)"

step "runtime tree from $RT_REV"
git -C "$ROOT" archive "$RT_REV" runtime third_party/gnu-efi | tar -x -C "$WORK/rt" ||
  die "git archive $RT_REV"
cp -r "$EFI_ASSETS/.lake/efi/fw" "$EFI_ASSETS/.lake/efi/font" "$WORK/rt/.lake/efi/" &&
  cp "$EFI_ASSETS/runtime/efi/stub/unifont_all-17.0.05.hex.gz" "$WORK/rt/runtime/efi/stub/" ||
  die "copying EFI_ASSETS"
step "build.sh x64 (RAW_UNIT_START=rtl8168)"
RAW_UNIT="$U" RAW_UNIT_START=rtl8168 bash "$WORK/rt/runtime/efi/build.sh" x64 \
  > "$WORK/build.log" 2>&1 || die "build.sh (see $WORK/build.log)"

step "rtldev"
make -s -C "$ROOT/tools/rtldev" build/rtldev > "$WORK/rtldev-make.log" 2>&1 ||
  die "make tools/rtldev (see $WORK/rtldev-make.log)"

step "QEMU with rtldev"
python3 "$HERE/run_qemu.py" "$ROOT/tools/rtldev/build/rtldev" "$KRAKEN_QEMU_DIR" \
  "$WORK/rt/.lake/efi" "$WORK/runs" --unit "$UNIT" --smoke "$WORK/rt/runtime/efi/qemu_smoke.py" \
  --wait "$WAIT" --nopartner-wait "$NOPARTNER_WAIT" "$@"
