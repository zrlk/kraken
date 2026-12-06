#!/usr/bin/env bash
# The "BAR page" run test (Scc/Test/BarPage.lean): device accesses and the window bounds check on
# an ordinary anonymous page standing in for a device BAR, on both ISAs.
#
# Usage: Scc/Test/barpage/barpage.sh [--arch x64|arm|both] [--arm-run qemu|native|auto] [--update]
#
# For each ISA: builds the generator, writes the program's assembler text, compares it with the
# golden Scc/Test/barpage/barpage_<isa>.s (--update rewrites the golden instead), assembles it
# with the page-mapping stub (stub_<isa>.s), links it statically, runs it (x64 on the host, arm
# under qemu-aarch64 or natively, Scc/Test/armrun.sh), and compares its standard output with the
# generator's expected output and its exit status with 0.
#
# Not certified and not part of Scc/Test/run.sh: the programs have device registers.
# Environment: LAKE (default `lake`) is the lake command.
set -u

ARCHES="x64 arm"
UPDATE=0
while [ $# -gt 0 ]; do
  case "$1" in
    --arch) case "$2" in both) ARCHES="x64 arm" ;; *) ARCHES="$2" ;; esac; shift 2 ;;
    --arm-run) ARM_RUN="$2"; shift 2 ;;
    --update) UPDATE=1; shift ;;
    *) echo "usage: $0 [--arch x64|arm|both] [--arm-run qemu|native|auto] [--update]" >&2; exit 2 ;;
  esac
done
for a in $ARCHES; do
  case "$a" in x64|arm) ;; *) echo "unknown arch $a" >&2; exit 2 ;; esac
done

HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../../.." && pwd)
. "$ROOT/Scc/Test/armrun.sh"
. "$ROOT/Scc/Test/a64link.sh"
LAKE=${LAKE:-lake}
WORK="$ROOT/.lake/scc-test/barpage"
rm -rf "$WORK"; mkdir -p "$WORK" || exit 1

pass=0; fail=0
ok() { pass=$((pass + 1)); echo "ok   $1"; }
bad() { fail=$((fail + 1)); echo "FAIL $1: $2"; }

for a in $ARCHES; do
  case "$a" in
    x64) mod=Scc.Test.BarPageGenX64; gen=Scc/Test/BarPageGenX64.lean; isa=x64 ;;
    arm) mod=Scc.Test.BarPageGenA64; gen=Scc/Test/BarPageGenA64.lean; isa=a64; arm_run_resolve ;;
  esac
  d="$WORK/$a"; mkdir -p "$d"
  (cd "$ROOT" && $LAKE build "$mod") > "$d/build.log" 2>&1 || { bad "$a build" "see $d/build.log"; continue; }
  (cd "$ROOT" && $LAKE env lean --run "$gen" "$d") || { bad "$a generate" "generator failed"; continue; }
  s="$d/barpage_$isa.s"; golden="$HERE/barpage_$isa.s"
  if [ "$UPDATE" = 1 ]; then
    cp "$s" "$golden"; echo "updated $golden"
  elif diff -u "$golden" "$s" > "$d/golden.diff"; then
    ok "$a assembler text = golden"
  else
    bad "$a assembler text" "differs from the golden (see $d/golden.diff)"
  fi
  if [ "$a" = x64 ]; then
    as -o "$d/barpage.o" "$s" && as -o "$d/stub.o" "$HERE/stub_x64.s" &&
      ld -static -o "$d/barpage" "$d/barpage.o" "$d/stub.o" || { bad "$a link" "as/ld failed"; continue; }
    timeout 20 "$d/barpage" > "$d/out" 2> "$d/err"; st=$?
  else
    $A64_CC -o "$d/barpage" "$s" "$HERE/stub_a64.s" || { bad "$a link" "clang/lld failed"; continue; }
    arm_exec "$d/barpage" > "$d/out" 2> "$d/err"; st=$?
  fi
  if [ "$st" = 0 ]; then ok "$a exit status 0"; else bad "$a exit status" "$st, expected 0"; fi
  if cmp -s "$d/out" "$d/barpage.expected"; then ok "$a output"
  else bad "$a output" "got '$(tr '\n' '|' < "$d/out")', expected '$(tr '\n' '|' < "$d/barpage.expected")'"; fi
done

echo "barpage: $pass passed, $fail failed"
[ "$fail" = 0 ]
