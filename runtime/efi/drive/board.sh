#!/usr/bin/env bash
# The drive's board image (x64): spin2.w (two threads computing without
# routine calls, exit status 7) or spin2l.w (the same with 1 000 000 000
# iterations per thread instead of 50 000 000, so that on a real CPU the
# threads run long enough to be preempted many times), on an image built
# with DRIVE_POLICY (default in-cycle) and DRIVE_SCREEN=7: after the unit's
# exit line the screen shows the drive's counts with check values and PASS
# or FAIL (thread_x64.cc, DriveScreen), for a board without a serial port.
#
# spin2_x64.s and spin2l_x64.s are `scc --host raw --arch x64 -o <unit>_x64.s
# <unit>.w`; they differ only in the two iteration counts. Linked here as
# park/run.sh links park5. Needs as and ld, and what build.sh needs.
#
# Usage: runtime/efi/drive/board.sh [spin2|spin2l] [in-cycle|always]
#        (defaults spin2l, in-cycle); the image is .lake/efi/x64-drive...-screen/.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../../.." && pwd)
U=${1:-spin2l}
P=${2:-in-cycle}
case "$U" in spin2|spin2l) ;; *) echo "board.sh: spin2 or spin2l, not $U" >&2; exit 2 ;; esac
case "$P" in in-cycle|always) ;; *) echo "board.sh: in-cycle or always, not $P" >&2; exit 2 ;; esac
OUT=$ROOT/.lake/drive
mkdir -p "$OUT"
as -o "$OUT/$U.o" "$HERE/${U}_x64.s"
ld -static -T "$ROOT/Scc/Test/elf/raw.ld" -z max-page-size=65536 -z noexecstack \
  -o "$OUT/$U" "$OUT/$U.o"
RAW_UNIT=$OUT/$U DRIVE_POLICY=$P DRIVE_SCREEN=7 bash "$ROOT/runtime/efi/build.sh" x64
