#!/usr/bin/env bash
# Raw-unit test of scc-be-x64 (x86-64; untrusted test script).
#
# Usage: tools/be_raw.sh
#
# For every accepted program of tools/be_diff.sh's Scc/Test and Scc/Be/test sets that scc
# compiles for `--host raw`: scc-be-x64 --host raw writes the text, which is linked with
# Scc/Test/elf/raw.ld (Scc/Test/elf.sh's commands) and checked by Scc/Test/rawcheck.py
# against scc-be-x64's own `--host linux --granule` binary of the program (the same allocation
# and selection: `--granule` turns off the fall-through layout as `--host raw` does), and its
# stack-map tables must list the same slots per function as scc's raw text (tools/be_maps.py).
# The twin comparison applies only where scc's own raw unit equals scc's own `--host linux
# --granule` binary (rawcheck.py's user-code check): a spawning function is a `clone` on Linux and
# a routine call in a raw unit, and scc refuses `--granule` for a restricted program. For the
# other programs the unit is checked with no Linux twin (`-`) and counted as "no twin".
# Raw units do not run on Linux; this checks the unit's form and tables only.
#
# Environment: SCC, BE, BE_ARGS, WORK (default /tmp/kraken-be-raw-$USER) as for be_diff.sh.
set -u
ROOT=$(cd "$(dirname "$0")/.." && pwd)
cd "$ROOT" || exit 2
SCC=${SCC:-$ROOT/.lake/build/bin/scc}
BE=${BE:-$ROOT/.lake/build/bin/scc-be-x64}
WORK=${WORK:-/tmp/kraken-be-raw-$USER}
RAWLD="$ROOT/Scc/Test/elf/raw.ld"
mkdir -p "$WORK"
# level 5 keeps references in registers: their slots leave the maps (tools/be_maps.py --refs)
MAPS_FLAGS=
case " ${BE_ARGS:-} " in *" --be-level 5 "*) MAPS_FLAGS=--refs ;; esac
pass=0; fail=0; skip=0; notwin=0
one() {
  local name=$1 dir=$2 src=$3 w="$WORK/$1"
  if ! (cd "$dir" && "$SCC" --arch x64 --host raw -o "$w.ref.s" "$src") >"$w.ref.log" 2>&1; then
    skip=$((skip + 1)); return
  fi
  if ! (cd "$dir" && "$BE" ${BE_ARGS:-} --arch x64 --host raw -o "$w.be.s" "$src") >"$w.be.log" 2>&1; then
    echo "FAIL $name: scc-be-x64 --host raw: $(head -3 "$w.be.log" | tr '\n' ' ')"; fail=$((fail + 1)); return
  fi
  if ! python3 "$ROOT/tools/be_maps.py" $MAPS_FLAGS "$w.ref.s" "$w.be.s" >"$w.maps.log" 2>&1; then
    echo "FAIL $name: stack maps: $(head -2 "$w.maps.log" | tr '\n' ' ')"; fail=$((fail + 1)); return
  fi
  as -o "$w.be.o" "$w.be.s" && ld -static -T "$RAWLD" -z max-page-size=65536 -z noexecstack -o "$w.be" "$w.be.o" \
    || { echo "FAIL $name: raw link"; fail=$((fail + 1)); return; }
  # scc's own twin: does scc's raw unit equal scc's --granule binary?
  local twin=- tag=""
  if (cd "$dir" && "$SCC" --arch x64 --granule -o "$w.reflin.s" "$src") >"$w.reflin.log" 2>&1 &&
     as -o "$w.ref.o" "$w.ref.s" && ld -static -T "$RAWLD" -z max-page-size=65536 -z noexecstack -o "$w.ref" "$w.ref.o" &&
     as -o "$w.reflin.o" "$w.reflin.s" && ld -static -o "$w.reflin" "$w.reflin.o" &&
     python3 "$ROOT/Scc/Test/rawcheck.py" x64 "$w.ref" "$w.reflin" >"$w.refrc.log" 2>&1; then
    if ! (cd "$dir" && "$BE" ${BE_ARGS:-} --arch x64 --granule -o "$w.lin.s" "$src") >"$w.lin.log" 2>&1; then
      echo "FAIL $name: scc-be-x64 --granule: $(head -3 "$w.lin.log" | tr '\n' ' ')"; fail=$((fail + 1)); return
    fi
    as -o "$w.lin.o" "$w.lin.s" && ld -static -o "$w.lin" "$w.lin.o" \
      || { echo "FAIL $name: linux link"; fail=$((fail + 1)); return; }
    twin="$w.lin"
  else
    tag=" (no twin)"; notwin=$((notwin + 1))
  fi
  if python3 "$ROOT/Scc/Test/rawcheck.py" x64 "$w.be" "$twin" "$w.be.s" "$RAWLD" >"$w.rc.log" 2>&1; then
    pass=$((pass + 1)); echo "ok   $name$tag"
  else
    echo "FAIL $name: rawcheck: $(awk '/FAIL/' "$w.rc.log" | head -2 | tr '\n' ' ')"; fail=$((fail + 1))
  fi
}
for t in Scc/Test/*.w Scc/Test/restricted/*.w; do
  b=$(basename "$t" .w); case "$b" in reject_*) continue ;; esac
  one "$b" "$ROOT/$(dirname "$t")" "$b.w"
done
for t in Scc/Be/test/*.w; do
  b=$(basename "$t" .w); one "be_$b" "$ROOT/Scc/Be/test" "$b.w"
done
echo "be_raw: $pass passed ($notwin with no Linux twin), $fail failed, $skip skipped (scc refuses --host raw)"
[ $fail -eq 0 ]
