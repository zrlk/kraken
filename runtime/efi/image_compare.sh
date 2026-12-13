#!/usr/bin/env bash
# image_compare.sh REV_A REV_B [build.sh variables ...]: are the two commits'
# images the same apart from the identity line's commit? Builds each commit
# (git worktree under .lake/imgcmp, removed after) with IMAGE_ID_COMPARE=1 and
# the given variables (RAW_UNIT=... for x64; ISA=x64|a64, default x64), then
# compares stub.efi byte for byte. Exit 0 same, 1 different, 2 a build failed.
set -u
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
A=$1 B=$2; shift 2
ISA=x64; VARS=()
for v in "$@"; do case "$v" in ISA=*) ISA=${v#ISA=} ;; *) VARS+=("$v") ;; esac; done
W=$ROOT/.lake/imgcmp; mkdir -p "$W"
sums=()
for r in "$A" "$B"; do
  d=$W/$(git -C "$ROOT" rev-parse --short=8 "$r") || exit 2
  git -C "$ROOT" worktree add -q --detach "$d" "$r" || exit 2
  cp "$ROOT/runtime/efi/stub/"unifont_all-*.hex.gz "$d/runtime/efi/stub/" 2>/dev/null
  mkdir -p "$d/.lake/efi"; cp -r "$ROOT/.lake/efi/fw" "$d/.lake/efi/" 2>/dev/null
  if ! (cd "$d" && env IMAGE_ID_COMPARE=1 ${VARS[@]+"${VARS[@]}"} bash runtime/efi/build.sh "$ISA" > "$W/$r.log" 2>&1); then
    echo "image_compare: build of $r failed ($W/$r.log)"; git -C "$ROOT" worktree remove --force "$d"; exit 2
  fi
  sums+=("$(sha256sum < "$(ls -d "$d"/.lake/efi/"$ISA"*/stub.efi | head -1)" | cut -c1-16)")
  git -C "$ROOT" worktree remove --force "$d"
done
echo "image_compare: $A ${sums[0]}  $B ${sums[1]}"
[ "${sums[0]}" = "${sums[1]}" ]
