#!/usr/bin/env bash
# The loaded-value barrier (`scc --gc lvb`, `Scc/Lower/Lvb.lean`; uncertified, temporary
# IR form) on the fixtures, for one architecture.
#
# Usage: Scc/Test/lvb.sh [--arch x64|arm] [--arm-run qemu|native|auto] [--ref DIR]
#
# Needs the scc executables (`lake build scc scc_x64 scc_arm`). For every accepted fixture,
# Scc/Test/*.w and Scc/Test/restricted/*.w (reject_* left out):
#   1. with `--ref DIR` (a directory holding another build's scc-x64 and scc-arm, e.g. the
#      parent commit's): the default compile (`scc -S`, `--gc none`) is byte-identical to DIR's;
#   2. the program is compiled with `--gc none`, `--gc lvb` and `--gc lvb --lvb-force` (scc
#      checks the tables of every text it writes, so each compile also passes the tables
#      check), assembled, linked and run as Scc/Test/run.sh does (T.code, T.out, T.runs);
#      the three modes must give the expected exit status and standard output;
#   3. one line per fixture: the barriers (calls of `scc_lvb_heal` in the text), the `.text`
#      bytes with `--gc none` and `--gc lvb` and the growth, and the compile times.
set -u

ARCH=x64
REF=
while [ $# -gt 0 ]; do
  case "$1" in
    --arch) ARCH="$2"; shift 2 ;;
    --arm-run) ARM_RUN="$2"; shift 2 ;;
    --ref) REF="$2"; shift 2 ;;
    *) echo "usage: $0 [--arch x64|arm] [--arm-run qemu|native|auto] [--ref DIR]" >&2; exit 2 ;;
  esac
done
case "$ARCH" in x64) EXE=scc-x64 ;; arm) EXE=scc-arm ;; *) echo "unknown arch $ARCH" >&2; exit 2 ;; esac
. "$(dirname "$0")/armrun.sh"
. "$(dirname "$0")/a64link.sh"
[ "$ARCH" = arm ] && arm_run_resolve

ROOT=$(cd "$(dirname "$0")/../.." && pwd)
TESTS="$ROOT/Scc/Test"
SCC="${SCC:-$ROOT/.lake/build/bin/scc}"
WORK="$ROOT/.lake/scc-test/lvb-$ARCH"
rm -rf "$WORK"; mkdir -p "$WORK"; cd "$WORK" || exit 1

pass=0; fail=0
bad() { fail=$((fail + 1)); echo "FAIL $1: $2"; }

link() {
  if [ "$ARCH" = x64 ]; then as -o "$1.o" "$1.s" && ld -static -o "$1" "$1.o"
  else $A64_CC -o "$1" "$1.s"; fi
}

runbin() {
  if [ "$ARCH" = x64 ]; then timeout 20 "./$1" >"$2" 2>/dev/null
  else arm_exec "./$1" >"$2" 2>/dev/null; fi
  echo $?
}

# The size of the `.text` section of ELF file $1.
textbytes() {
  python3 - "$1" << 'PY'
import struct, sys
d = open(sys.argv[1], 'rb').read()
shoff, = struct.unpack_from('<Q', d, 0x28)
shentsize, shnum, shstrndx = struct.unpack_from('<HHH', d, 0x3a)
def sh(i): return struct.unpack_from('<IIQQQQIIQQ', d, shoff + i * shentsize)
stroff = sh(shstrndx)[4]
for i in range(shnum):
    s = sh(i)
    name = d[stroff + s[0]:d.index(b'\0', stroff + s[0])]
    if name == b'.text': print(s[5])
PY
}

# Calls of the heal routine in assembler text $1.
barriers() {
  python3 - "$1" << 'PY'
import re, sys
print(sum(1 for l in open(sys.argv[1]) if re.match(r'\s*(call|bl)\s+scc_lvb_heal\s*$', l)))
PY
}

now() { date +%s.%N; }
secs() { python3 -c "import sys; print(f'{float(sys.argv[2]) - float(sys.argv[1]):.2f}')" "$1" "$2"; }

printf '%-22s %8s %8s %8s %7s %7s %7s\n' fixture barriers text0 textL growth t0 tL
for src in "$TESTS"/*.w "$TESTS"/restricted/*.w; do
  t=$(basename "$src" .w)
  [[ "$t" == reject_* ]] && continue
  dir=$(dirname "$src")
  code=0; [ -f "$dir/$t.code" ] && code=$(cat "$dir/$t.code")
  runs=1; [ -f "$dir/$t.runs" ] && runs=$(cat "$dir/$t.runs")
  if [ -f "$dir/$t.out" ]; then cp "$dir/$t.out" "$t.out.expected"; else : >"$t.out.expected"; fi
  cp "$src" .
  if [ -n "$REF" ]; then
    "$REF/$EXE" "$t.w" -o "$t.ref.s" 2>/dev/null
    "$SCC" --arch "$ARCH" "$t.w" -o "$t.def.s" 2>/dev/null
    if cmp -s "$t.ref.s" "$t.def.s"; then pass=$((pass + 1)); echo "ok   $t: default output identical to the reference"
    else bad "$t" "default output differs from the reference"; fi
  fi
  ok=1
  for mode in none lvb force; do
    case $mode in none) flags="" ;; lvb) flags="--gc lvb" ;; force) flags="--gc lvb --lvb-force" ;; esac
    b="$t.$mode"
    t1=$(now)
    "$SCC" --arch "$ARCH" $flags "$t.w" -o "$b.s" 2>"$b.scc.err"; rc=$?
    t2=$(now)
    eval "time_$mode=$(secs "$t1" "$t2")"
    if [ $rc -ne 0 ]; then bad "$t" "$mode: scc exit $rc: $(head -c 300 "$b.scc.err")"; ok=0; continue; fi
    if ! link "$b" 2>"$b.link.err"; then bad "$t" "$mode: link failed: $(head -c 300 "$b.link.err")"; ok=0; continue; fi
    for i in $(seq 1 "$runs"); do
      r=$(runbin "$b" "$b.out.actual")
      if [ "$r" != "$code" ]; then bad "$t" "$mode run $i: exit $r, expected $code"; ok=0; break; fi
      if ! cmp -s "$b.out.actual" "$t.out.expected"; then bad "$t" "$mode run $i: stdout differs"; ok=0; break; fi
    done
  done
  [ $ok = 1 ] || continue
  pass=$((pass + 1))
  n=$(barriers "$t.lvb.s"); x0=$(textbytes "$t.none"); xl=$(textbytes "$t.lvb")
  g=$(python3 -c "import sys; print(f'{100 * (int(sys.argv[2]) / int(sys.argv[1]) - 1):.1f}%')" "$x0" "$xl")
  printf '%-22s %8s %8s %8s %7s %7s %7s\n' "$t" "$n" "$x0" "$xl" "$g" "$time_none" "$time_lvb"
done
echo "lvb $ARCH: $pass passed, $fail failed"
[ $fail = 0 ]
