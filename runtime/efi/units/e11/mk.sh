#!/usr/bin/env bash
# The E11 bridge's test unit f24h from its committed text f24h.s (README.md). Usage, from the repository root:
#   runtime/efi/units/e11/mk.sh            assembles and links f24h.s into f24h (raw.ld) and prints its sha256;
#   runtime/efi/units/e11/mk.sh --check    relinks f24h.s and compares the result with the committed f24h, byte
#                                          for byte (no compiler: f24h.s is a hand-edited text).
# The object is always named f24h.o: ld records the object's name in the symbol table, so another name gives
# other bytes (the same .text).
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd); LD_SCRIPT=$D/../../../../Scc/Test/rtl/board/raw.ld
echo "40b9cd3c8dae028936045b94bd8f8a19  $LD_SCRIPT" | md5sum -c --quiet - ||
  { echo "$0: $LD_SCRIPT is not the pinned link script" >&2; exit 1; }  # .scc_kabi first in the writable segment
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
(cd "$T" && as --64 -o f24h.o "$D/f24h.s" && ld -static -T "$LD_SCRIPT" -z max-page-size=65536 -z noexecstack -o f24h f24h.o)
if [ "${1:-}" = --check ]; then
  cmp -s "$T/f24h" "$D/f24h" && { echo "same     f24h (relinked)"; echo "mk.sh: check ok"; exit 0; }
  echo "differs  f24h (relinked; toolchain drift?)"; echo "mk.sh: check FAILED"; exit 1
fi
cp "$T/f24h" "$D/f24h"
sha256sum "$D/f24h" | sed "s#$D/##"
