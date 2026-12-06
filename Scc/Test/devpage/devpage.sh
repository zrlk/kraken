#!/usr/bin/env bash
# The device page run test (Scc/Test/DevPage.lean): WeakCore's device-indexed registers
# (Scc/Test/devpage/devpage.w) on an ordinary anonymous page standing in for a device's registers,
# on both ISAs.
#
# Usage: Scc/Test/devpage/devpage.sh [--arch x64|arm|both] [--arm-run qemu|native|auto] [--update]
#
# For each ISA:
#   * builds the generator, writes the program's assembler text (scc's lowering and emission, with
#     `main` calling `drv` on the board's handle words, Scc.Test.DevPage), and compares it with the
#     golden Scc/Test/devpage/devpage_<isa>.s (--update rewrites the golden instead);
#   * assembles it, links it statically, runs it (x64 on the host, arm under qemu-aarch64 or
#     natively, Scc/Test/armrun.sh), and compares its standard output with "devpage" and its exit
#     status with 0 (the number of values read back wrong);
#   * runs scc itself on devpage.w: it compiles (status 0), and refuses --cert and --granule
#     (status 2: device accesses are not certified);
#   * runs scc on device_decl.w (a `device` declaration, accepted and not compiled): status 0, the
#     warning on standard error, the binary exits 0; --cert refuses it (status 2).
#   * runs scc --cert on board_start.w (a device start): refused (status 2: a device declaration).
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
WORK="$ROOT/.lake/scc-test/devpage"
SCC="$ROOT/.lake/build/bin/scc"
rm -rf "$WORK"; mkdir -p "$WORK" || exit 1
(cd "$ROOT" && $LAKE build scc scc_x64 scc_arm) > "$WORK/scc_build.log" 2>&1 || { echo "FAIL: lake build scc"; exit 1; }

pass=0; fail=0
ok() { pass=$((pass + 1)); echo "ok   $1"; }
bad() { fail=$((fail + 1)); echo "FAIL $1: $2"; }

# link_run ISA S BIN STUB: assemble S with STUB, link BIN, run it; sets st (the exit status).
link_run() {
  if [ "$1" = x64 ]; then
    if [ -n "$4" ]; then
      as -o "$3.o" "$2" && as -o "$3.stub.o" "$4" && ld -static -o "$3" "$3.o" "$3.stub.o" || return 1
    else
      as -o "$3.o" "$2" && ld -static -o "$3" "$3.o" || return 1
    fi
    timeout 20 "$3" > "$3.out" 2> "$3.err"; st=$?
  else
    $A64_CC -o "$3" "$2" ${4:+"$4"} || return 1
    arm_exec "$3" > "$3.out" 2> "$3.err"; st=$?
  fi
}

for a in $ARCHES; do
  case "$a" in
    x64) mod=Scc.Test.DevPageGenX64; gen=Scc/Test/DevPageGenX64.lean; isa=x64 ;;
    arm) mod=Scc.Test.DevPageGenA64; gen=Scc/Test/DevPageGenA64.lean; isa=a64; arm_run_resolve ;;
  esac
  d="$WORK/$a"; mkdir -p "$d"
  # 1. the generated program
  (cd "$ROOT" && $LAKE build "$mod") > "$d/build.log" 2>&1 || { bad "$a build" "see $d/build.log"; continue; }
  (cd "$ROOT" && $LAKE env lean --run "$gen" "$d" "$HERE/devpage.w") || { bad "$a generate" "generator failed"; continue; }
  s="$d/devpage_$isa.s"; golden="$HERE/devpage_$isa.s"
  if [ "$UPDATE" = 1 ]; then
    cp "$s" "$golden"; echo "updated $golden"
  elif diff -u "$golden" "$s" > "$d/golden.diff"; then
    ok "$a assembler text = golden"
  else
    bad "$a assembler text" "differs from the golden (see $d/golden.diff)"
  fi
  if link_run "$a" "$s" "$d/devpage" ""; then
    if [ "$st" = 0 ]; then ok "$a exit status 0"; else bad "$a exit status" "$st, expected 0"; fi
    if [ "$(cat "$d/devpage.out")" = devpage ]; then ok "$a output"
    else bad "$a output" "got '$(tr '\n' '|' < "$d/devpage.out")', expected 'devpage'"; fi
  else
    bad "$a link" "as/ld or clang/lld failed"
  fi
  # 2. scc itself on devpage.w: compiles, refuses the certification options
  if "$SCC" --arch "$a" -o "$d/scc_devpage.s" "$HERE/devpage.w" 2> "$d/scc_devpage.err"; then
    ok "$a scc compiles devpage.w"
  else
    bad "$a scc devpage.w" "status $? ($(head -c 300 "$d/scc_devpage.err"))"
  fi
  for opt in --cert --granule; do
    case $opt in --cert) args="--cert $d/devpage.cert.lean" ;; *) args=--granule ;; esac
    "$SCC" --arch "$a" $args -o "$d/scc_devpage_o.s" "$HERE/devpage.w" 2> "$d/scc_opt.err"; rc=$?
    if [ "$rc" = 2 ] && [ "$(cat "$d/scc_opt.err")" = "scc: a program with device accesses is not certified yet (--cert, --cert-fails, --blocks, --code and --granule are not available)" ]; then
      ok "$a scc $opt refuses devpage.w"
    else
      bad "$a scc $opt devpage.w" "status $rc ($(head -c 300 "$d/scc_opt.err"))"
    fi
  done
  # 3. a device declaration: accepted with a warning, not compiled; not certified
  (cd "$HERE" && "$SCC" --arch "$a" -o "$d/device_decl.s" device_decl.w) 2> "$d/device_decl.err"; rc=$?
  if [ "$rc" = 0 ] && diff -u "$HERE/device_decl.err" "$d/device_decl.err" > "$d/device_decl.diff"; then
    ok "$a device_decl.w accepted with the warning"
  else
    bad "$a device_decl.w" "status $rc (see $d/device_decl.err, $d/device_decl.diff)"
  fi
  if link_run "$a" "$d/device_decl.s" "$d/device_decl" ""; then
    if [ "$st" = 0 ]; then ok "$a device_decl exit status 0"; else bad "$a device_decl exit status" "$st, expected 0"; fi
  else
    bad "$a device_decl link" "as/ld or clang/lld failed"
  fi
  "$SCC" --arch "$a" --cert "$d/device_decl.cert.lean" -o "$d/device_decl_c.s" "$HERE/device_decl.w" 2> "$d/dd_cert.err"; rc=$?
  if [ "$rc" = 2 ] && [ "$(cat "$d/dd_cert.err")" = "scc: a program with a device declaration is not certified yet (--cert, --cert-fails, --blocks, --code and --granule are not available)" ]; then
    ok "$a scc --cert refuses device_decl.w"
  else
    bad "$a scc --cert device_decl.w" "status $rc ($(head -c 300 "$d/dd_cert.err"))"
  fi
  # 4. a device start: refused by --cert (a device declaration), before any lowering
  "$SCC" --arch "$a" --cert "$d/board_start.cert.lean" -o "$d/board_start_c.s" "$HERE/board_start.w" 2> "$d/bs_cert.err"; rc=$?
  if [ "$rc" = 2 ] && [ "$(cat "$d/bs_cert.err")" = "scc: a program with a device declaration is not certified yet (--cert, --cert-fails, --blocks, --code and --granule are not available)" ]; then
    ok "$a scc --cert refuses board_start.w"
  else
    bad "$a scc --cert board_start.w" "status $rc ($(head -c 300 "$d/bs_cert.err"))"
  fi
done

echo "devpage: $pass passed, $fail failed"
[ "$fail" = 0 ]
