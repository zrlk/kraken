# herd model pin by content, sourced by every script that runs herd7 for a
# checked-in oracle (corpus/*/gen.sh, corpus/refresh.sh, generated/gen.sh).
# `litmus_tests.py --herd` reads the digests below from this file and makes
# the same checks.
#
#   . "<path>/herdpin.sh"
#   herdpin_version "$BIN/herd7"
#   herdpin_aarch64 "$SHARE"   # SHARE = <install>/share/herdtools7/herd
#   herdpin_x64 "$SHARE"       # where X86_64 oracles are made
#   herdpin_x86 "$SHARE"       # where X86 (32-bit) oracles are made
#   ... herdpin_run "$BIN/herd7" "${HERD_AARCH64[@]}" /abs/t.litmus
#       (likewise "${HERD_X64[@]}" / "${HERD_X86[@]}")
#   herdpin_oracle_aarch64 >> ORACLE.txt (likewise _x64, _x86)
#
# Every herd call for a checked-in oracle uses one of these models, never the
# binary's compiled-in default (which for X86/X86_64 is the same file name
# in the libdir, but its content differs between installs: opam 7.58's
# x86tso.cat, x86tso-mixed.cat, cos.cat and stdlib.cat differ from 9574394's).
#
# AArch64: the Arm ARM M.d model, `<SHARE>/aarch64/ArmARM-M.d`. Its
# `aarch64fences.cat` must have md5 HERDPIN_MD_FENCES, and the manifest digest
# of the directory (md5 of `md5sum *.cat`, sorted by file name in the C
# locale) must be HERDPIN_MD_MANIFEST, so no other `.cat` file of the model
# can change either.
# X86_64 (`herdpin_x64`): `<SHARE>/x86tso-mixed.cat`, herd's default for
# arch X86_64 (herd 7.58+1 rev 9574394's file; it has `amo` in its
# `internal` axiom, which opam 7.58's lacked) and every file it reads, each
# with the md5 in HERDPIN_X64_CATS: its `include`s (`x86fences.cat`,
# `cos.cat`, which includes `cos-ok-opt.cat` or `cos-no-opt.cat`, which
# include `cross.cat`) and `stdlib.cat`, which herd loads for every model.
# X86 (`herdpin_x86`): `<SHARE>/x86tso.cat`, herd's default for arch X86
# (32-bit), with the md5s in HERDPIN_X86_CATS: the same files as for X86_64
# except that the model includes `filters.cat` as well.
# (herd's defaults were read off the files a 9574394 herd7 opens, under
# strace, on an X86 and an X86_64 test with no `-model`.)
# herd runs with `-I <model dir>`: without it, herd resolves a model's
# `include`s and `stdlib.cat` in its compiled-in libdir, not next to the
# `-model` file, and the checked files would not be the ones read.
# herd looks for a model's `include`s and `stdlib.cat` in its CURRENT
# DIRECTORY before the `-I` directory (seen under strace: `./stdlib.cat`
# first), so a `.cat` file in the directory herd runs in would replace a
# pinned file silently. Every herd call therefore goes through `herdpin_run`,
# which runs it in a fresh empty directory (the test and every file argument
# given by absolute path) and stops if that directory holds a `.cat` or
# `.bell` file.
# The binary is pinned too: `herdpin_version <herd7>` stops unless its
# `-version` is exactly HERDPIN_VERSION.
# On a failed check the sourcing script stops (exit 1) with a message.

HERDPIN_VERSION="7.58+1, Rev: 9574394fc4b2bcb1a7ba23dd7877f46bb28ebb34"
HERDPIN_MD_FENCES=192516e3
HERDPIN_MD_MANIFEST=4d3e572c
HERDPIN_X64_CATS="x86tso-mixed.cat:79d9937d x86fences.cat:fc2198ba cos.cat:3921bb8f cos-ok-opt.cat:51731797 cos-no-opt.cat:3f9a573e cross.cat:9bed30e1 stdlib.cat:c696fe0f"
HERDPIN_X86_CATS="x86tso.cat:34b82820 x86fences.cat:fc2198ba filters.cat:97365f44 cos.cat:3921bb8f cos-ok-opt.cat:51731797 cos-no-opt.cat:3f9a573e cross.cat:9bed30e1 stdlib.cat:c696fe0f"

herdpin_md5() {  # <file> -> first 8 hex digits of its md5, or nothing
  { md5sum < "$1"; } 2>/dev/null | cut -c1-8 || true
}

# the caller's stderr when this file is sourced: a herd call's stderr is
# usually discarded (`2>/dev/null`), the pin's message must still be seen
exec {HERDPIN_ERR}>&2

herdpin_fail() {
  echo "$(basename "$0"): herd model pin: $*" >&"$HERDPIN_ERR"
  # inside a subshell (a herd call in `( ... ) | ...`), stop the script too
  if [ "${BASHPID:-$$}" != "$$" ]; then kill -TERM "$$" 2>/dev/null; fi
  exit 1
}

herdpin_version() {  # <herd7 binary>; stops unless its version is HERDPIN_VERSION
  local v
  v=$("$1" -version 2>/dev/null || true)
  [ "$v" = "$HERDPIN_VERSION" ] \
    || herdpin_fail "$1 -version is '${v:-none}', want '$HERDPIN_VERSION'"
}

herdpin_noshadow() {  # <dir>; stops if it holds a .cat or .bell file
  local f
  for f in "$1"/*.cat "$1"/*.bell; do
    [ -e "$f" ] && herdpin_fail "$f would shadow a pinned model file (herd reads its current directory first)"
  done
  return 0
}

herdpin_run() {  # <command...>: runs it in a fresh empty directory, its status
  # (files are given by absolute path: an argument naming an existing file or
  # directory by a relative path stops the script, rather than being guessed at)
  local d s a
  for a in "$@"; do
    case "$a" in
      /*|-*) ;;
      *) [ -e "$a" ] && herdpin_fail "herdpin_run: '$a' is a relative path; give files by absolute path" ;;
    esac
  done
  d=$(mktemp -d) || herdpin_fail "mktemp -d failed"
  herdpin_noshadow "$d"
  ( cd "$d" && "$@" )
  s=$?
  rm -rf "$d"
  return $s
}

herdpin_aarch64() {  # <share/herdtools7/herd dir>; sets MD, HERD_AARCH64
  MD=$1/aarch64/ArmARM-M.d
  local s
  s=$(herdpin_md5 "$MD/aarch64fences.cat")
  [ "$s" = "$HERDPIN_MD_FENCES" ] \
    || herdpin_fail "$MD/aarch64fences.cat missing or not Arm ARM M.d (md5 ${s:-none}, want $HERDPIN_MD_FENCES...)"
  s=$( (cd "$MD" && md5sum -- *.cat | LC_ALL=C sort -k2 | md5sum | cut -c1-8) 2>/dev/null || true)
  [ "$s" = "$HERDPIN_MD_MANIFEST" ] \
    || herdpin_fail "$MD/*.cat manifest md5 ${s:-none}, want $HERDPIN_MD_MANIFEST..."
  HERD_AARCH64=(-I "$MD" -model "$MD/aarch64.cat")
}

herdpin_cats() {  # <dir> <list of name:md5>; stops unless every file matches
  local e s
  for e in $2; do
    s=$(herdpin_md5 "$1/${e%%:*}")
    [ "$s" = "${e##*:}" ] \
      || herdpin_fail "$1/${e%%:*} missing or changed (md5 ${s:-none}, want ${e##*:}...)"
  done
}

herdpin_x64() {  # <share/herdtools7/herd dir>; sets X64DIR, HERD_X64
  X64DIR=$1
  herdpin_cats "$X64DIR" "$HERDPIN_X64_CATS"
  HERD_X64=(-I "$X64DIR" -model "$X64DIR/x86tso-mixed.cat")
}

herdpin_x86() {  # <share/herdtools7/herd dir>; sets X86DIR, HERD_X86
  X86DIR=$1
  herdpin_cats "$X86DIR" "$HERDPIN_X86_CATS"
  HERD_X86=(-I "$X86DIR" -model "$X86DIR/x86tso.cat")
}

herdpin_oracle_aarch64() {
  echo "model (aarch64): aarch64/ArmARM-M.d (aarch64fences.cat md5 $HERDPIN_MD_FENCES..., *.cat manifest md5 $HERDPIN_MD_MANIFEST...)"
}

herdpin_oracle_x64() {
  echo "model (x64): x86tso-mixed.cat (md5s $HERDPIN_X64_CATS)"
}

herdpin_oracle_x86() {
  echo "model (x86): x86tso.cat (md5s $HERDPIN_X86_CATS)"
}
