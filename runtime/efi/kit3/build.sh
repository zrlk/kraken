#!/usr/bin/env bash
# Board kit (the 2 MiB frame allocator, x64 board without a serial port): builds both images from this checkout
# alone. Run at the repository root: `MY_IP=<board> PEER_IP=<peer> bash runtime/efi/kit3/build.sh`.
# Both addresses are required (they go into the rtl_pi unit). Untrusted, manual.
#   3a .lake/kit3/stub4_frame.efi       FRAME_SELFTEST=1 FRAME_SCREEN=1 with the hello1 unit f24:
#      the frame allocator's self-test, then one static screen (15 hex rows with a check value
#      mod 97, "table check NNNN" = sum mod 9973, PASS or "FAIL <line>"); halts, f24 never runs.
#   3b .lake/kit3/stub4_frame_unit.efi  the rtl_pi unit (as an earlier board run used it) as the
#      RTL8168 start: 02:00.0, MSI-X, lines, enforced lending; boot row "frames: blocks ...".
# Inputs, all in this directory (nothing prebuilt):
#   hello1raw24_x64.s  scc's raw x64 text of Scc/Test/hello1.w with 24 routine slots
#                      (scc's output, blob dd2f84a5); the x64 kernel
#                      runs FRAME_SELFTEST only on a unit's start path and refuses the 14-slot
#                      Scc/Test/elf/hello1rawx64/hello1 of this tree.
#   rtl_pi_x64.s       scc's text of zc/rtl_pi.w (rt-b3gap f5145f50 Scc/Test/rtl/board/), with
#                      the default addresses; setaddr.py (same commit) sets the board's.
#   raw.ld             the raw-unit link script (rt-b3gap Scc/Test/rtl/board/raw.ld).
# The font runtime/efi/stub/unifont_all-17.0.05.hex.gz (gitignored) must be present.
# The objects are named f24.o and rtl_pi.o: the assembler's FILE symbol is part of the ELF.
set -eu
: "${MY_IP:?MY_IP: the board's address is required}" "${PEER_IP:?PEER_IP: the peer's address is required}"
R=$(git rev-parse --show-toplevel); cd "$R"
K=runtime/efi/kit3 O=.lake/kit3
[ -f runtime/efi/stub/unifont_all-17.0.05.hex.gz ] || { echo "STOP: font missing: runtime/efi/stub/unifont_all-17.0.05.hex.gz" >&2; exit 2; }
echo "commit $(git rev-parse --short=9 HEAD) tree $(git rev-parse --short=8 'HEAD^{tree}') dirty=$(git status --short -uno | wc -l)"
rm -rf "$O"; mkdir -p "$O/u"
cp "$K/hello1raw24_x64.s" "$O/u/f24.s"
python3 "$K/setaddr.py" "$K/rtl_pi_x64.s" "$O/u/rtl_pi.s" "$MY_IP" "$PEER_IP"
for u in f24 rtl_pi; do
  (cd "$O/u" && as -o $u.o $u.s && ld -static -T "$R/$K/raw.ld" -z max-page-size=65536 -z noexecstack -o $u $u.o)
done
E="env -i HOME=$HOME PATH=$PATH LANG=C TMPDIR=${TMPDIR:-/tmp}"
$E RAW_UNIT="$R/$O/u/f24" FRAME_SELFTEST=1 FRAME_SCREEN=1 bash runtime/efi/build.sh x64 | tail -1
cp .lake/efi/x64-frametest-screen/stub.efi "$O/stub4_frame.efi"
$E RAW_UNIT="$R/$O/u/rtl_pi" RAW_UNIT_START=rtl8168 RTL_FUNCTION=02:00.0 RTL_CHIP=8168 RTL_IRQ=msix \
   RAW_UNIT_LINES=1 LEND_MODE=enforced IR_SELFTEST=0 DMAR_ALL_UNITS=0 TSC=0 bash runtime/efi/build.sh x64 | tail -1
cp .lake/efi/x64/stub.efi "$O/stub4_frame_unit.efi"
(cd "$O" && sha256sum u/f24 u/rtl_pi stub4_frame.efi stub4_frame_unit.efi > SHA256SUMS && cut -c1-8,65- SHA256SUMS)
echo "addresses $MY_IP $PEER_IP; compare the sums with the ones published for these addresses"
echo KIT3_OK
