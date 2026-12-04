#!/bin/sh
# Self-test of the per-part runs, the breadth runs, the machine record and the
# flag-mask audit (at home, on an x86-64 Linux host):
#   KRAKEN_BIN=<kraken>/.lake/build/bin sh selftest.sh
# Without KRAKEN_BIN the Kraken comparisons are skipped (and say so). With
# qemu-aarch64 and aarch64-linux-gnu-as/ld the AArch64 breadth runs are checked
# under emulation too. Prints PASS/FAIL per check; exit status 1 on any FAIL.
# About 1-2 minutes. Writes only to a temporary directory.
cd "$(dirname "$0")" || exit 1
here=$(pwd)
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
fails=0
pass() { echo "PASS  $*"; }
fail() { echo "FAIL  $*"; fails=$((fails + 1)); }
check() { # check DESCRIPTION COMMAND...: PASS if the command exits 0
  d=$1; shift
  if "$@" > "$t/out" 2>&1; then pass "$d"; else fail "$d"; tail -5 "$t/out" | sed 's/^/      /'; fi
}
expect_exit() { # expect_exit CODE DESCRIPTION COMMAND...
  want=$1; d=$2; shift 2
  "$@" > "$t/out" 2>&1; got=$?
  if [ "$got" = "$want" ]; then pass "$d (exit $got)"; else fail "$d (exit $got, want $want)"; tail -5 "$t/out" | sed 's/^/      /'; fi
}

# 1. the kits' copies of the shared scripts are identical to kit_src/ and ../sysinfo/
same=1
for k in x86_64-linux aarch64-linux; do
  for f in record.py breadth.py breadth_inputs.py kit_cpus.py run_all.sh sysinfo.sh sysinfo_collect.sh; do
    src=kit_src/$f; [ $f = sysinfo_collect.sh ] && src=../sysinfo/collect.sh
    cmp -s "$src" "$k/$f" || { echo "      $k/$f differs from $src"; same=0; }
  done
done
cmp -s ../sysinfo/collect.sh kit_src/sysinfo_collect.sh || { echo "      kit_src/sysinfo_collect.sh differs"; same=0; }
for d in ../litmus/gen/kit ../litmus/arm64 ../litmus/x86_64-linux ../litmus-extra/arm64 ../litmus-extra/x86_64-linux; do
  cmp -s ../sysinfo/collect.sh "$d/sysinfo_collect.sh" || { echo "      $d/sysinfo_collect.sh differs"; same=0; }
  cmp -s ../litmus/gen/kit/machine_info.sh "$d/machine_info.sh" || { echo "      $d/machine_info.sh differs"; same=0; }
done
[ $same = 1 ] && pass "kit copies of the shared scripts are identical" || fail "kit copies of the shared scripts"

# 2. CPU part grouping (fake frame SoC, fake x86 hybrid, cpuinfo fallback)
check "kit_cpus.py --selftest" python3 kit_src/kit_cpus.py --selftest

# 3. machine record
sh ../sysinfo/collect.sh "$t/si" > /dev/null 2>&1
miss=""
for f in uname.txt cpuinfo.txt vulnerabilities.txt microcode.txt hwcaps.txt dmesg_errata.txt SUMMARY.txt; do
  [ -s "$t/si/$f" ] || miss="$miss $f"
done
case "$(uname -m)" in x86_64) for f in cpuid.txt split_lock.txt; do [ -s "$t/si/$f" ] || miss="$miss $f"; done
  grep -q '^== cpu0' "$t/si/cpuid.txt" 2>/dev/null || miss="$miss cpuid-per-cpu";; esac
[ -z "$miss" ] && pass "sysinfo collect.sh wrote every file ($(grep -c '^ok' "$t/si/SUMMARY.txt") ok)" || fail "sysinfo collect.sh missing:$miss"
sh ../litmus/x86_64-linux/machine_info.sh "$t/mi" > /dev/null 2>&1
[ -s "$t/mi/sysinfo/SUMMARY.txt" ] && pass "litmus machine_info.sh runs the collector" || fail "litmus machine_info.sh did not write sysinfo/"

# 4. the fsbase twin rewrite leaves no %fs: or syscall
check "fsbase twin rewrite" python3 -c "
import importlib.util, sys
s = importlib.util.spec_from_file_location('cb', 'compare_breadth.py'); m = importlib.util.module_from_spec(s); s.loader.exec_module(m)
t = m.fsbase_twin(open('x86_64-linux/tests/breadth/bx_fsbase.S').read())
code = [l for l in t.splitlines() if not l.lstrip().startswith('#')]
sys.exit(1 if any('%fs:' in l or 'syscall' in l for l in code) or '-8(%r12,%r13,1)' not in t or '0(%r12)' not in t else 0)"

# 5. flag-mask audit is reproducible
python3 flag_audit.py --md "$t/audit.md" > /dev/null 2>&1
cmp -s "$t/audit.md" FLAG_MASK_AUDIT.md && pass "FLAG_MASK_AUDIT.md is what flag_audit.py writes" || fail "FLAG_MASK_AUDIT.md is stale (rerun flag_audit.py --md FLAG_MASK_AUDIT.md)"

# 6. per-part record + breadth on two fake parts (CPUs 0 and 1), x86-64 natively
if [ "$(uname -m)" = x86_64 ]; then
  k=x86_64-linux
  cp -r $k "$t/kit"; rm -rf "$t/kit/build" "$t/kit/results"
  mkdir -p "$t/r/results"
  KIT_PART_CPUS=0,1 python3 "$t/kit/record.py" --all-parts --only test_xchg.S --out "$t/r/results/results.json" > "$t/rec.log" 2>&1
  [ -s "$t/r/results/results.json" ] && [ -s "$t/r/results/cpu1/results.json" ] \
    && pass "record.py --all-parts wrote one results.json per part" || { fail "record.py --all-parts"; tail -5 "$t/rec.log"; }
  KIT_PART_CPUS=0,1 python3 "$t/kit/breadth.py" --n 40 --only lock --outdir "$t/r/results/breadth" > "$t/br.log" 2>&1
  [ -s "$t/r/results/breadth/cpu0.json" ] && [ -s "$t/r/results/breadth/cpu1.json" ] \
    && pass "breadth.py wrote one file per part" || { fail "breadth.py per part"; tail -5 "$t/br.log"; }
  grep -q "template patched per input" "$t/br.log" && pass "breadth.py patched the x86-64 template (full-assembly checks equal)" \
    || fail "breadth.py fell back to per-input assembly"
  (cd "$t/r" && tar czf "$t/res.tar.gz" results)
  if [ -n "$KRAKEN_BIN" ]; then
    expect_exit 0 "compare.py: both parts agree" python3 compare.py "$t/res.tar.gz" --kit "$t/kit" --kraken-bin "$KRAKEN_BIN"
    grep -q "2 CPU part(s) compared" "$t/out" && pass "compare.py compared 2 parts" || fail "compare.py did not see 2 parts"
    expect_exit 1 "compare.py --inject is a FINDING" python3 compare.py "$t/res.tar.gz" --kit "$t/kit" --kraken-bin "$KRAKEN_BIN" --inject
    expect_exit 0 "compare_breadth.py: 2 parts x 2 forms x 40 inputs agree" python3 compare_breadth.py "$t/res.tar.gz" --kit "$t/kit" --kraken-bin "$KRAKEN_BIN"
    expect_exit 1 "compare_breadth.py --inject is a FINDING" python3 compare_breadth.py "$t/res.tar.gz" --kit "$t/kit" --kraken-bin "$KRAKEN_BIN" --inject
    grep -qE "^Summary.* finding 1(,|$)" "$t/out" && pass "the injected input is the one finding" || fail "injected finding not reported as exactly one"
    # traps: divide errors on both sides must classify as both_trap, the non-zero %fs base as agree
    KIT_PART_CPUS=0 python3 "$t/kit/breadth.py" --n 60 --only base_nonzero --outdir "$t/r2/results/breadth" > /dev/null 2>&1
    KIT_PART_CPUS=0 python3 "$t/kit/breadth.py" --n 60 --only divb_traps --outdir "$t/r2/results/breadth2" > /dev/null 2>&1
    expect_exit 0 "compare_breadth.py: non-zero %fs base agrees with the twin" python3 compare_breadth.py "$t/r2/results/breadth" --kit "$t/kit" --kraken-bin "$KRAKEN_BIN"
    expect_exit 0 "compare_breadth.py: divb divide errors" python3 compare_breadth.py "$t/r2/results/breadth2" --kit "$t/kit" --kraken-bin "$KRAKEN_BIN"
    grep -q "both_trap" "$t/out" && pass "divide errors classified both_trap" || fail "no both_trap for divb_traps"
  else
    echo "SKIP  Kraken comparisons (set KRAKEN_BIN)"
  fi
fi

# 7. AArch64 breadth under qemu (if available)
if command -v qemu-aarch64 > /dev/null 2>&1 && command -v aarch64-linux-gnu-as > /dev/null 2>&1; then
  cp -r aarch64-linux "$t/akit"; rm -rf "$t/akit/build" "$t/akit/results"
  AS=aarch64-linux-gnu-as LD=aarch64-linux-gnu-ld KIT_PART_CPUS=0 python3 "$t/akit/breadth.py" --n 20 \
    --runner 'qemu-aarch64 -cpu max' --outdir "$t/a/results/breadth" > "$t/abr.log" 2>&1
  [ -s "$t/a/results/breadth/cpu0.json" ] && pass "AArch64 breadth.py under qemu" || { fail "AArch64 breadth.py under qemu"; tail -5 "$t/abr.log"; }
  if [ -n "$KRAKEN_BIN" ]; then
    expect_exit 0 "AArch64 compare_breadth.py agrees (qemu)" python3 compare_breadth.py "$t/a/results/breadth" --kit "$t/akit" --kraken-bin "$KRAKEN_BIN"
    expect_exit 1 "AArch64 compare_breadth.py --inject is a FINDING" python3 compare_breadth.py "$t/a/results/breadth" --kit "$t/akit" --kraken-bin "$KRAKEN_BIN" --inject
  fi
else
  echo "SKIP  AArch64 breadth under qemu (qemu-aarch64 or aarch64-linux-gnu-as missing)"
fi

echo
if [ $fails = 0 ]; then echo "selftest: PASS"; else echo "selftest: $fails FAIL"; fi
[ $fails = 0 ]
