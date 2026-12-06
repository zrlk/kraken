#!/usr/bin/env bash
# The device start test (untrusted): scc's lowering of a device start (Scc/Lower/Raw.lean,
# `lowerBoard`; Scc/Lower/Runtime.lean, `boardMainF`) on board_start.w (a 3-word start argument)
# and board_virtio.w (the carved 9-word virtio-net package), for --host raw on both ISAs.
#
# Usage: Scc/Test/devpage/board.sh [--update]
#
# For each program and ISA:
#   * `scc --host raw` writes the assembler text, compared with the golden
#     Scc/Test/devpage/<program>_<isa>.s (--update rewrites the golden instead);
#   * the text is linked with Scc/Test/elf/raw.ld (the commands of Scc/Test/elf.sh) and checked
#     by Scc/Test/rawcheck.py with no Linux twin (`-`: a device start has none);
#   * `scc --host linux` refuses the program (status 1, "needs --host raw").
# The IR shape (the start block checks, the stop by scc_rt_abort(6), the calls) and the refusals
# of a `main` that uses its device thread id are Scc/Test/BoardLowerTest.lean. Nothing here runs
# the unit: a start block per stop needs the raw runtime (or a Linux-side runner, not written).
# Environment: LAKE (default `lake`) is the lake command.
set -u

UPDATE=0
case "${1:-}" in
  --update) UPDATE=1 ;;
  "") ;;
  *) echo "usage: $0 [--update]" >&2; exit 2 ;;
esac

HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../../.." && pwd)
LAKE=${LAKE:-lake}
WORK="$ROOT/.lake/scc-test/board"
SCC="$ROOT/.lake/build/bin/scc"
RAWLD="$ROOT/Scc/Test/elf/raw.ld"
rm -rf "$WORK"; mkdir -p "$WORK" || exit 1
(cd "$ROOT" && $LAKE build scc scc_x64 scc_arm) > "$WORK/scc_build.log" 2>&1 || { echo "FAIL: lake build scc"; exit 1; }

pass=0; fail=0
ok() { pass=$((pass + 1)); echo "ok   $1"; }
bad() { fail=$((fail + 1)); echo "FAIL $1: $2"; }

# link_raw ISA S OUT: link the raw unit S with raw.ld (Scc/Test/elf.sh's commands).
link_raw() {
  if [ "$1" = x64 ]; then
    as -o "$3.o" "$2" &&
      ld -static -T "$RAWLD" -z max-page-size=65536 -z noexecstack -o "$3" "$3.o"
  else
    clang --target=aarch64-linux-gnu -march=armv8.4-a -nostdlib -static -fuse-ld=lld \
      -Wl,-T,"$RAWLD",-z,max-page-size=65536,--build-id=none -o "$3" "$2"
  fi
}

LINUX_ERR="needs --host raw: it reads the kernel's start block, and --host linux has no start block and no device"
for prog in board_start board_virtio; do
  for a in x64 arm; do
    case "$a" in x64) isa=x64 ;; arm) isa=a64 ;; esac
    d="$WORK/$prog/$a"; mkdir -p "$d"
    s="$d/$prog.s"; golden="$HERE/${prog}_$isa.s"
    if ! "$SCC" --host raw --arch "$a" -o "$s" "$HERE/$prog.w" 2> "$d/scc.err"; then
      bad "$prog $a scc --host raw" "status $? ($(head -c 300 "$d/scc.err"))"; continue
    fi
    ok "$prog $a scc --host raw compiles"
    if [ "$UPDATE" = 1 ]; then
      cp "$s" "$golden"; echo "updated $golden"
    elif diff -u "$golden" "$s" > "$d/golden.diff"; then
      ok "$prog $a assembler text = golden"
    else
      bad "$prog $a assembler text" "differs from the golden (see $d/golden.diff)"
    fi
    if link_raw "$a" "$s" "$d/$prog" > "$d/link.log" 2>&1; then
      if python3 "$ROOT/Scc/Test/rawcheck.py" "$a" "$d/$prog" - "$s" "$RAWLD" > "$d/rawcheck.txt" 2>&1; then
        ok "$prog $a rawcheck"
      else
        bad "$prog $a rawcheck" "see $d/rawcheck.txt"
      fi
    else
      bad "$prog $a link" "see $d/link.log"
    fi
    "$SCC" --host linux --arch "$a" -o "$d/linux.s" "$HERE/$prog.w" 2> "$d/linux.err"; rc=$?
    if [ "$rc" = 1 ] && [ -n "$(awk -v m="$LINUX_ERR" 'index($0, m)' "$d/linux.err")" ]; then
      ok "$prog $a scc --host linux refuses"
    else
      bad "$prog $a scc --host linux" "status $rc ($(head -c 300 "$d/linux.err"))"
    fi
  done
done

echo "board: $pass passed, $fail failed"
[ "$fail" = 0 ]
