#!/usr/bin/env bash
# Host test of mkimgb.py (IMG-B's build-time check), in a scratch root with
# its own manifest and unit sources: good rows pass and write the files and
# mkesp.args in manifest order; a wrong digest, a wrong size, a cite that
# no longer states the constant, an external path inside the root, an empty
# pin in a board build and an euasm row without --euasm are each refused
# (exit 1, one "refused" line), and so are a row citing another constant's
# size, a size only outside the definition, an identifier defined twice and
# an external path inside the real repository; a board build ships only
# board rows.
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
MK="$HERE/mkimgb.py"
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
rc=0
R="$T/root"
mkdir -p "$R/u" "$R/d" "$T/ext"
printf 'kernel one\n' >"$R/d/k1.bin"
head -c 5000 /dev/zero | tr '\0' 'b' >"$R/d/k2.bin"
head -c 777 /dev/zero | tr '\0' 'g' >"$T/ext/guc.bin"
cp "$T/ext/guc.bin" "$R/d/guc_in_repo.bin"
h() { sha256sum "$1" | cut -d' ' -f1; }
n() { wc -c <"$1" | tr -d ' '; }
H1=$(h "$R/d/k1.bin"); N1=$(n "$R/d/k1.bin")
H2=$(h "$R/d/k2.bin"); N2=$(n "$R/d/k2.bin")
HG=$(h "$T/ext/guc.bin"); NG=$(n "$T/ext/guc.bin")
# A unit stating its constants: K1 as a hex string, K2 as 0xNN bytes.
K2B=$(echo "$H2" | sed 's/../0x&, /g; s/, $//')
cat >"$R/u/unit.cc" <<CC
constexpr char kK1Hash[] = "$H1"; constexpr uint64_t kK1Bytes = $N1;
constexpr uint8_t kK2Hash[32] = {$K2B}; constexpr uint64_t kK2Bytes = $N2;
constexpr char kGucHash[] = "$HG"; constexpr uint64_t kGucBytes = $NG;
CC
tab=$'\t'
row() { echo "$1$tab$2$tab$3$tab$4$tab$5$tab$6"; }
good() {
  row K2.BIN "$H2" "$N2" file:d/k2.bin test u/unit.cc:kK2Hash:kK2Bytes
  row K1.BIN "$H1" "$N1" file:d/k1.bin test u/unit.cc:kK1Hash:kK1Bytes
  row GUC.BIN "$HG" "$NG" user:GUC test u/unit.cc:kGucHash:kGucBytes
  row GUCB.BIN - "$NG" user:GUC board u/unit.cc:kGucHash:kGucBytes
}
expect() {  # expect WANT_RC WHAT MANIFEST_FILE [args...]
  local want=$1 what=$2 m=$3; shift 3
  rm -rf "$T/out"
  python3 "$MK" --root "$R" --manifest "$m" "$@" "$T/out" >"$T/o" 2>&1; local got=$?
  if [ "$got" = "$want" ]; then echo "ok $what (exit $got): $(tail -1 "$T/o")"; else echo "FAIL $what: exit $got, want $want"; cat "$T/o"; rc=1; fi
}
good >"$T/m_good"
expect 0 "good test rows" "$T/m_good" --user GUC="$T/ext/guc.bin"
printf -- '--add\nK2.BIN\n%s\n--add\nK1.BIN\n%s\n--add\nGUC.BIN\n%s\n' "$T/out/K2.BIN" "$T/out/K1.BIN" "$T/out/GUC.BIN" >"$T/want_args"
python3 "$MK" --root "$R" --manifest "$T/m_good" --user GUC="$T/ext/guc.bin" "$T/out" >/dev/null 2>&1
if cmp -s "$T/want_args" "$T/out/mkesp.args" && cmp -s "$T/out/K2.BIN" "$R/d/k2.bin" && cmp -s "$T/out/GUC.BIN" "$T/ext/guc.bin"; then
  echo "ok mkesp.args in manifest order, files byte-equal"; else echo "FAIL mkesp.args or files"; rc=1; fi
# flip the first digit of K1's digest (0 <-> 1) in both manifest and unit stays: the file no longer matches
H1X=$(echo "$H1" | awk '{c=substr($0,1,1); print (c=="0"?"1":"0") substr($0,2)}')
good | sed "s/$H1/$H1X/" >"$T/m_hash"
sed "s/$H1/$H1X/" "$R/u/unit.cc" >"$T/unit_x.cc"; cp "$R/u/unit.cc" "$T/unit_ok.cc"; cp "$T/unit_x.cc" "$R/u/unit.cc"
expect 1 "wrong digest (manifest and unit agree, the file differs)" "$T/m_hash" --user GUC="$T/ext/guc.bin"
cp "$T/unit_ok.cc" "$R/u/unit.cc"
good | sed "s/${tab}$N1${tab}/${tab}$((N1 + 1))${tab}/" >"$T/m_size"
sed -i "s/kK1Bytes = $N1/kK1Bytes = $((N1 + 1))/" "$R/u/unit.cc"
expect 1 "wrong size" "$T/m_size" --user GUC="$T/ext/guc.bin"
cp "$T/unit_ok.cc" "$R/u/unit.cc"
good | sed "s/$H1/$H1X/" >"$T/m_drift"
expect 1 "cite drift (the unit states another digest)" "$T/m_drift" --user GUC="$T/ext/guc.bin"
expect 1 "external path inside the repository" "$T/m_good" --user GUC="$R/d/guc_in_repo.bin"
expect 1 "board build with an empty pin" "$T/m_good" --board --user GUC="$T/ext/guc.bin"
good | sed "s/^GUCB.BIN$tab-/GUCB.BIN$tab$HG/" >"$T/m_board"
expect 0 "board build ships the board row only" "$T/m_board" --board --user GUC="$T/ext/guc.bin"
python3 "$MK" --root "$R" --manifest "$T/m_board" --board --user GUC="$T/ext/guc.bin" "$T/out" >/dev/null 2>&1
if [ "$(awk 'NR % 3 == 2' "$T/out/mkesp.args")" = GUCB.BIN ]; then echo "ok board mkesp.args: GUCB.BIN only"; else echo "FAIL board args"; rc=1; fi
{ good; row EU.BIN "$H1" "$N1" euasm:d/k1.eus test u/unit.cc:kK1Hash:kK1Bytes; } >"$T/m_eu"
expect 1 "euasm row without --euasm" "$T/m_eu" --user GUC="$T/ext/guc.bin"
{ good; row "long.bin" "$H1" "$N1" file:d/k1.bin test u/unit.cc:kK1Hash:kK1Bytes; } >"$T/m_name"
# K1's row citing K2's size constant: the size is K1's, but K2's definition does not hold it.
good | sed "s/kK1Hash:kK1Bytes/kK1Hash:kK2Bytes/" >"$T/m_borrow"
expect 1 "a row citing another constant's size" "$T/m_borrow" --user GUC="$T/ext/guc.bin"
# The size only elsewhere in the file (a comment), not in the definition.
cp "$R/u/unit.cc" "$T/unit_ok2.cc"
sed -i "s/kK1Bytes = $N1;/kK1Bytes = 999999; \/\/ was $N1/" "$R/u/unit.cc"
expect 1 "the size only in a comment, not in the definition" "$T/m_good" --user GUC="$T/ext/guc.bin"
cp "$T/unit_ok2.cc" "$R/u/unit.cc"
# Two definitions of one identifier.
echo "constexpr uint64_t kK1Bytes = $N1;" >>"$R/u/unit.cc"
expect 1 "an identifier defined twice" "$T/m_good" --user GUC="$T/ext/guc.bin"
cp "$T/unit_ok2.cc" "$R/u/unit.cc"
# A CITE path outside the root (../) is refused.
mkdir -p "$T/outside"; cp "$R/u/unit.cc" "$T/outside/unit.cc"
good | sed "s#u/unit.cc:kK1Hash#../outside/unit.cc:kK1Hash#" >"$T/m_escape"
expect 1 "a CITE path outside the root" "$T/m_escape" --user GUC="$T/ext/guc.bin"
# A file: source outside the root (../) is refused, even with matching pins.
cp "$R/d/k1.bin" "$T/outside/k1.bin"
good | sed "s#file:d/k1.bin#file:../outside/k1.bin#" >"$T/m_src_escape"
expect 1 "a file: source outside the root" "$T/m_src_escape" --user GUC="$T/ext/guc.bin"
# A 2-part CITE for a 32-byte file: the array bound [32] is not the size.
head -c 32 /dev/zero | tr '\0' 'z' >"$R/d/k32.bin"
H32=$(h "$R/d/k32.bin")
echo "constexpr uint8_t kK32Hash[32] = {$(echo "$H32" | sed 's/../0x&, /g; s/, $//')};" >>"$R/u/unit.cc"
{ good; row K32.BIN "$H32" 32 file:d/k32.bin test u/unit.cc:kK32Hash; } >"$T/m_bound"
expect 1 "a 2-part CITE whose only 32 is the array bound" "$T/m_bound" --user GUC="$T/ext/guc.bin"
cp "$T/unit_ok2.cc" "$R/u/unit.cc"
# An external path inside the real repository, with --root elsewhere.
expect 1 "external path inside the real repository (--root elsewhere)" "$T/m_good" --user GUC="$HERE/README.md"
expect 1 "a name that is not plain 8.3 upper case" "$T/m_name" --user GUC="$T/ext/guc.bin"
python3 "$MK" "$T/out_default" >"$T/o" 2>&1; d=$?
if [ $d = 0 ]; then echo "ok the repository's manifest: $(tail -1 "$T/o")"; else echo "FAIL the repository's manifest"; cat "$T/o"; rc=1; fi
echo "mkimgb_test.sh: $( [ $rc = 0 ] && echo PASS || echo FAIL )"
exit $rc
