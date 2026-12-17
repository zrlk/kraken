#!/bin/bash
# Untrusted tooling: regenerate the W-copies (Spike/Lib/R2W/{X64,A64}) with
# tools/r2/wgen.py and compare them with the checked-in ones. With --cone, first
# recompute the cone lists with tools/r2/Deps{X64,A64}.lean (needs the closed3
# modules built; LAKE defaults to lake) and compare them with tools/r2/cone_*.txt.
set -euo pipefail
cd "$(dirname "$0")/../.."
T=.lake/r2check
rm -rf "$T"; mkdir -p "$T"
if [ "${1:-}" = --cone ]; then
  for I in X64 A64; do
    R2_OUT="$T/cone_$I.raw" "${LAKE:-lake}" env lean "tools/r2/Deps$I.lean" >/dev/null 2>&1
    sort "$T/cone_$I.raw" | sed '/^$/d' > "$T/cone_$I.txt"
    diff "$T/cone_$I.txt" "tools/r2/cone_$I.txt"
  done
fi
for I in X64 A64; do
  python3 tools/r2/wgen.py "$I" "$T/$I" >/dev/null
  diff -r "$T/$I" "Spike/Lib/R2W/$I"
done
echo "r2 check: OK"
