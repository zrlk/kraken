#!/usr/bin/env bash
# Elaborate, compile, link and run the ping frame tests (untrusted test script).
#
# Usage: Scc/Test/ping/run_tests.sh [--arch x64|arm]... (default: both)
#
# Each t_*.u is elaborated with sce's front half (UElab.lean, run with the lake
# environment of SCC_ROOT; sce's core text goes to WORK/t.w), compiled with SCC_ROOT's
# scc, assembled and linked as Scc/Test/run.sh does (x64: GNU as and ld -static; arm:
# clang and lld, unpinned, run under qemu-aarch64 -cpu max), and run; standard output
# must equal t.out (written by ref.py, the independent reference) and the exit status
# must be 0.  Nothing is built: SCC_ROOT must be a built worktree (default
# this repository, used read-only).  This directory is not under Scc/Test/*.w, so
# Scc/Test/run.sh does not pick these tests up.
#
# With SCCU set to an scc that reads `.u` (`scc prog.u`), each test is also compiled
# from its `.u` directly (run from this directory, so imports resolve next to the file);
# its assembler text must equal the one from the elaborated `.w`, and it is run too.
#
# Environment: SCC_ROOT (default this repository), SCC (default SCC_ROOT's scc),
# SCCU (default unset), WORK (default /tmp/kraken-ping-test-$USER).
set -u

HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../../.." && pwd)
SCC_ROOT=${SCC_ROOT:-$ROOT}
SCC=${SCC:-$SCC_ROOT/.lake/build/bin/scc}
SCCU=${SCCU:-}
WORK=${WORK:-/tmp/kraken-ping-test-$USER}
A64_CC="clang --target=aarch64-linux-gnu -march=armv8.4-a -nostdlib -static -fuse-ld=lld"

ARCHES=""
while [ $# -gt 0 ]; do
  case "$1" in
    --arch) ARCHES="$ARCHES $2"; shift 2 ;;
    *) echo "usage: $0 [--arch x64|arm]..." >&2; exit 2 ;;
  esac
done
[ -z "$ARCHES" ] && ARCHES="x64 arm"

python3 "$HERE/ref.py" --check || { echo "FAIL: ref.py self-check (RFC 1071 example)"; exit 1; }
mkdir -p "$WORK"
pass=0; fail=0
for src in "$HERE"/t_*.u; do
  t=$(basename "$src" .u)
  # sce's elaborator; run from this worktree so that lake picks its lean-toolchain
  if ! (cd "$ROOT" && lake -d "$SCC_ROOT" env lean --run "$HERE/UElab.lean" "$src") >"$WORK/$t.w" 2>"$WORK/$t.elab.err"; then
    echo "FAIL $t: elaboration: $(cat "$WORK/$t.elab.err")"; fail=$((fail + 1)); continue
  fi
  for arch in $ARCHES; do
    b="$WORK/$t.$arch"
    if ! "$SCC" --arch "$arch" -o "$b.s" "$WORK/$t.w" 2>"$b.scc.err"; then
      echo "FAIL $t ($arch): scc: $(cat "$b.scc.err")"; fail=$((fail + 1)); continue
    fi
    variants="w"; [ -n "$SCCU" ] && variants="w u"
    for v in $variants; do
      bv="$b.$v"
      if [ "$v" = u ]; then
        if ! (cd "$HERE" && "$SCCU" --arch "$arch" -o "$bv.s" "$t.u") 2>"$bv.scc.err"; then
          echo "FAIL $t ($arch, scc .u): $(cat "$bv.scc.err")"; fail=$((fail + 1)); continue
        fi
        if ! cmp -s "$bv.s" "$b.s"; then
          echo "FAIL $t ($arch, scc .u): assembler text differs from the .w path"; fail=$((fail + 1)); continue
        fi
      else
        cp "$b.s" "$bv.s"
      fi
      if [ "$arch" = x64 ]; then
        as -o "$bv.o" "$bv.s" && ld -static -o "$bv" "$bv.o"
      else
        $A64_CC -o "$bv" "$bv.s"
      fi 2>"$bv.link.err" || { echo "FAIL $t ($arch, $v): link: $(cat "$bv.link.err")"; fail=$((fail + 1)); continue; }
      if [ "$arch" = x64 ]; then timeout 20 "$bv" >"$bv.out"; else timeout 60 qemu-aarch64 -cpu max "$bv" >"$bv.out"; fi
      rc=$?
      if [ $rc -ne 0 ]; then echo "FAIL $t ($arch, $v): exit $rc"; fail=$((fail + 1)); continue; fi
      if ! cmp -s "$bv.out" "$HERE/$t.out"; then
        echo "FAIL $t ($arch, $v): stdout differs from $t.out"; diff "$bv.out" "$HERE/$t.out" | head -5
        fail=$((fail + 1)); continue
      fi
      echo "ok   $t ($arch, .$v): $(wc -l <"$bv.out") lines"; pass=$((pass + 1))
    done
  done
done
echo "$pass passed, $fail failed"
[ $fail -eq 0 ]
