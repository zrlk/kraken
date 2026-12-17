#!/usr/bin/env bash
# Negative test of the allocator counter's alignment check (A8, `ctrAlOk`):
# ret0's assembler text with `scc_rt_heap_use` moved off its 16-byte boundary,
# linked as run.sh links it, given to certify.sh with --elf.
#
# Usage: Scc/Test/ctr_align_neg.sh [x64|arm ...]   (default: both ISAs)
#
# Per ISA, two executables from `scc -o ret0.s Scc/Test/ret0.w`, each with one
# line inserted just before the `scc_rt_heap_use:` label (after its `.balign
# 16`; every later item is `.balign`ed again, so nothing else moves off its
# alignment):
#   `.zero 4`  the counter at 16k + 4: certify.sh must refuse it, exit 3, with
#              the A8 component named;
#   `.zero 8`  the counter at 16k + 8, 8-aligned: the control, certified
#              with --instantiate (exit 0), so that the refusal above is the
#              counter's alignment and not the shift or the relink.
# Prints one line per case; exits 1 when a case differs. Untrusted (it only
# drives certify.sh). `lake` from `$LAKE`, default `lake`.
set -u
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
cd "$ROOT" || exit 2
. Scc/Test/a64link.sh
LAKE=${LAKE:-lake}
"$LAKE" build scc scc_x64 scc_arm >/dev/null || { echo "FAIL: lake build scc"; exit 1; }
SCC="$ROOT/.lake/build/bin/scc"
N="$ROOT/.lake/certify/ctral"
A8="not certifiable: placeOKAt fails at the executable's layout (component A8;"
fails=0
for a in ${@:-x64 arm}; do
  D="$N/$a"; rm -rf "$D"; mkdir -p "$D"
  if ! "$SCC" --arch "$a" -o "$D/ret0.s" Scc/Test/ret0.w 2>"$D/scc.err"; then
    echo "FAIL $a: scc: $(head -c 500 "$D/scc.err")"; fails=$((fails + 1)); continue
  fi
  for z in 4 8; do
    s="$D/ret0_z$z.s"; e="$D/ret0_z$z"
    awk -v z="$z" '$0 == "scc_rt_heap_use:" { print "\t.zero " z; n++ } { print } END { exit n != 1 }' \
      "$D/ret0.s" >"$s" || { echo "FAIL $a .zero $z: no single scc_rt_heap_use label"; fails=$((fails + 1)); continue; }
    if [ "$a" = x64 ]; then as -o "$e.o" "$s" && ld -static -o "$e" "$e.o"
    else $A64_CC -o "$e" "$s"; fi 2>"$e.link.err" \
      || { echo "FAIL $a .zero $z: link: $(head -c 500 "$e.link.err")"; fails=$((fails + 1)); continue; }
    u=$(nm "$e" | awk '$3 == "scc_rt_heap_use" { print $1 }')
    m=$(( 0x$u % 16 ))
    [ "$m" = "$z" ] || { echo "FAIL $a .zero $z: scc_rt_heap_use at 0x$u (mod 16 = $m)"; fails=$((fails + 1)); continue; }
    inst=""; [ $z = 8 ] && inst=--instantiate
    out=$(LAKE="$LAKE" Scc/Test/certify.sh --arch "$a" $inst --elf "$e" Scc/Test/ret0.w 2>&1); rc=$?
    if [ $z = 4 ]; then
      if [ $rc = 3 ] && printf '%s\n' "$out" | grep -qF -- "$A8"; then
        echo "ok   $a counter at 16k+4 (0x$u): refused at A8"
      else echo "FAIL $a counter at 16k+4 (0x$u): exit $rc, want 3 and \"$A8\": $(printf '%s' "$out" | tail -c 800)"; fails=$((fails + 1)); fi
    else
      if [ $rc = 0 ]; then echo "ok   $a counter at 16k+8 (0x$u): certified"
      else echo "FAIL $a counter at 16k+8 (0x$u): exit $rc, want 0: $(printf '%s' "$out" | tail -c 800)"; fails=$((fails + 1)); fi
    fi
  done
done
[ $fails = 0 ]
