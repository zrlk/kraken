#!/bin/bash
# Freeze the herd7 litmus corpora and cache the oracle's output.
#
# Copies the test files from a herdtools7 checkout into this directory and
# runs herd7 on each, storing the output next to the test as `<name>.herd`
# (with the `Time` and `Hash` lines dropped, so the files are stable).
#
# Usage: refresh.sh <herdtools7-checkout> <herd7-binary>
#
# The oracle revision is recorded in ORACLE.txt.
set -euo pipefail

SRC=${1:?herdtools7 checkout}
SRC=$(cd "$SRC" && pwd)
HERD=${2:?herd7 binary}
DST=$(cd "$(dirname "$0")" && pwd)
# The models are pinned by content (`../herdpin.sh`: AArch64 is Arm ARM
# M.d, `aarch64fences.cat` md5 192516e3... and a digest over all its `.cat`
# files; X86_64 is `x86tso-mixed.cat` and X86 is
# `x86tso.cat`, every `.cat` file it reads by md5;
# herd gets `-I` and `-model`); the script stops if a digest differs.
. "$DST/../herdpin.sh"
herdpin_version "$HERD"
herdpin_aarch64 "$(dirname "$HERD")/../share/herdtools7/herd"
herdpin_x64 "$(dirname "$HERD")/../share/herdtools7/herd"
herdpin_x86 "$(dirname "$HERD")/../share/herdtools7/herd"

copy_suite() {  # <suite dir under SRC> <dest subdir> <herd flags...>
  local src="$SRC/$1" dst="$DST/$2" name="$2"; shift 2
  # file arguments by absolute path: herd runs in an empty directory (herdpin_run)
  local args=() a
  for a in "$@"; do
    case "$a" in kinds.txt|ci.cfg) args+=("$src/$a") ;; *) args+=("$a") ;; esac
  done
  mkdir -p "$dst"
  local list
  if [ -f "$src/@all" ]; then
    list=$(grep -v '^#' "$src/@all" | sed '/^$/d')
  else
    list=$(cd "$src" && ls *.litmus)
  fi
  for t in $list; do
    cp "$src/$t" "$dst/$t"
    if [ -f "$src/$t.expected" ]; then cp "$src/$t.expected" "$dst/$t.expected"; fi
    ( herdpin_run "$HERD" "${args[@]}" "$src/$t" 2>/dev/null || true ) \
      | grep -v '^Time \|^Hash=' > "$dst/$t.herd" || true
  done
  if [ -f "$src/kinds.txt" ]; then cp "$src/kinds.txt" "$dst/kinds.txt"; fi
  if [ -f "$src/ci.cfg" ]; then cp "$src/ci.cfg" "$dst/ci.cfg"; fi
  echo "$name: $(echo "$list" | wc -w) tests"
}

copy_suite catalogue/aarch64/tests aarch64 "${HERD_AARCH64[@]}" -kinds kinds.txt
copy_suite catalogue/x86_64/tests x86_64 "${HERD_X64[@]}" -kinds kinds.txt
copy_suite catalogue/x86/tests x86 "${HERD_X86[@]}"
copy_suite herd/tests/instructions/AArch64 aarch64-instructions "${HERD_AARCH64[@]}" -conf ci.cfg
copy_suite herd/tests/instructions/X86_64 x86_64-instructions "${HERD_X64[@]}"

{
  echo "herd7: $("$HERD" -version)"
  herdpin_oracle_aarch64
  herdpin_oracle_x64
  herdpin_oracle_x86
  echo "herdtools7 revision: $(cd "$SRC" && git rev-parse HEAD) ($(cd "$SRC" && git log -1 --format=%ad --date=short))"
  echo "frozen: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
} > "$DST/ORACLE.txt"
cat "$DST/ORACLE.txt"
