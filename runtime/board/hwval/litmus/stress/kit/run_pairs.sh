#!/bin/sh
# Runs every test of the kit on every ordered pair of CPUs: ./run_pairs.sh quick|full [litmus options...]
#   quick   a few minutes: every test on every pair at -s 1000 -r 1
#   full    the measurement: -s 5000 and the number of runs (-r) calibrated on this machine
#           so that the litmus part takes about TARGET_MIN minutes (default: 47 for AArch64,
#           15 for x86-64). Explicit litmus options (e.g. -s 5000 -r 20) skip the calibration.
# Then the CAS-counter stress (casstress.c, built here): on every ordered pair, modes contend
# and linefill, and on every CPU, mode self, for each CAS variant of the ISA, in about CAS_MIN
# minutes (default: 8 for AArch64, 3 for x86-64; quick: 1); KIT_CAS=0 skips it. Its lines go
# to logs/cas.log, each followed by the parts of its two CPUs.
# CPUs: the first SMT sibling of every physical core (machine/topology.txt); KIT_SMT=1 uses
# every logical CPU (so SMT sibling pairs are run too). PAIRS="0,1 2,7" runs only those
# ordered pairs. For a pair (I,J), every test runs as ONE instance (-n 1) with thread P0 on
# CPU I and thread P1 on CPU J (-p I,J, and +fix: litmus7 otherwise permutes which thread
# function runs on which CPU at every run), under `taskset -c I,J` when taskset exists.
# Corpora: those of pairs_corpora.txt if the kit has one (the extra kits: their rule-H and
# misaligned-access tests), else corpora.txt; KIT_CORPORA="probe_dsbst probe_wb" runs only
# those (src/<corpus>/). The extra kits (../../litmus-extra/*) default to TARGET_MIN 50
# (AArch64) / 40 (x86-64) and no CAS stress.
# Results: results/<host>-<cpu model>-<kit>-<mode>-<date>/logs/pair-I-J.log (litmus7's output
# for every test, after a `KIT-PAIR I J` line and the two CPUs' identity), machine/cpus.txt
# (MIDR_EL1 and part of every AArch64 CPU; core type of every x86 CPU), and the same name .tar.gz.
cd "$(dirname "$0")" || exit 1
KIT=$(cat KIT)
MODE=${1:-quick}; [ $# -gt 0 ] && shift
SIZE=5000; QUICK="-s 1000 -r 1"
case "$KIT" in
arm64-extra) TARGET_MIN=${TARGET_MIN:-50}; KIT_CAS=${KIT_CAS:-0}; CAS_MIN=${CAS_MIN:-8}; CASV="casal cas caspal casp"; CASCC="-march=armv8.4-a" ;;
x86_64-linux-extra) TARGET_MIN=${TARGET_MIN:-40}; KIT_CAS=${KIT_CAS:-0}; CAS_MIN=${CAS_MIN:-3}; CASV="cmpxchg cmpxchg16b"; CASCC="" ;;
arm64*) TARGET_MIN=${TARGET_MIN:-47}; CAS_MIN=${CAS_MIN:-8}; CASV="casal cas caspal casp"; CASCC="-march=armv8.4-a" ;;
*)      TARGET_MIN=${TARGET_MIN:-15}; CAS_MIN=${CAS_MIN:-3}; CASV="cmpxchg cmpxchg16b"; CASCC="" ;;
esac
host=$(uname -n 2>/dev/null || echo host)
model=$(awk -F: '/^model name/ {print $2; exit}' /proc/cpuinfo 2>/dev/null)
[ -n "$model" ] || model=$(awk -F: '/^CPU part/ {print "part" $2; exit}' /proc/cpuinfo 2>/dev/null)
model=$(echo "${model:-cpu}" | sed 's/[^A-Za-z0-9][^A-Za-z0-9]*/-/g; s/^-//; s/-$//' | cut -c1-40)
stamp=$(date -u +%Y%m%dT%H%M%SZ)
case "$KIT" in *-pairs) RUN=$MODE ;; *) RUN=pairs-$MODE ;; esac
out=results/$host-$model-$KIT-$RUN-$stamp
if [ -n "${KIT_CORPORA:-}" ]; then CORPORA=$KIT_CORPORA
elif [ -f pairs_corpora.txt ]; then CORPORA=$(cat pairs_corpora.txt)
else CORPORA=$(cat corpora.txt); fi
mkdir -p "$out/logs"
[ -f build/FAILED.txt ] || { echo "run ./build.sh first"; exit 1; }
./machine_info.sh "$out/machine" > /dev/null
. ./topology.sh
kit_topology "$out/machine/topology.txt"
if [ "${KIT_SMT:-0}" = 1 ]; then CPUS=$(echo "$KIT_ORDER" | tr ',' ' ')
else CPUS=$(echo "$KIT_ORDER" | tr ',' '\n' | head -n "$KIT_NPHYS" | tr '\n' ' '); fi

# identity of one CPU: AArch64 MIDR_EL1 (sysfs, else /proc/cpuinfo's part of that processor);
# x86 core type (hybrid: cpu_core / cpu_atom), else the model name
cpu_id() {
  _m=/sys/devices/system/cpu/cpu$1/regs/identification/midr_el1
  if [ -r "$_m" ]; then _v=$(cat "$_m"); echo "midr $_v part 0x$(printf '%s' "$_v" | sed 's/^0x//' | rev | cut -c2-4 | rev)"; return; fi
  _p=$(awk -v c="$1" -F: '/^processor/ {p = $2 + 0} /^CPU part/ && p == c {gsub(/ /, "", $2); print $2; exit}' /proc/cpuinfo 2>/dev/null)
  if [ -n "$_p" ]; then echo "midr unknown part $_p"; return; fi
  for _t in core atom; do
    _l=$(cat /sys/devices/cpu_$_t/cpus 2>/dev/null) || continue
    if echo "$_l" | awk -v c="$1" -F, '{for (i = 1; i <= NF; i++) { n = split($i, r, "-"); if ((n == 2 && c >= r[1] && c <= r[2]) || (n == 1 && c == r[1])) f = 1 }} END {exit !f}'; then
      echo "type $_t"; return; fi
  done
  echo "type $(awk -F: '/^model name/ {gsub(/^ +/, "", $2); print $2; exit}' /proc/cpuinfo 2>/dev/null | tr ' ' '_')"
}
for c in $CPUS; do echo "cpu $c $(cpu_id "$c")"; done > "$out/machine/cpus.txt"
if [ -n "${PAIRS:-}" ]; then PL=$PAIRS
else PL=$(for i in $CPUS; do for j in $CPUS; do [ "$i" != "$j" ] && printf '%s,%s ' "$i" "$j"; done; done); fi
np=$(echo $PL | wc -w)
[ "$np" -gt 0 ] || { echo "no CPU pairs (one CPU usable?)"; exit 1; }
TS=""; command -v taskset > /dev/null 2>&1 && TS=yes
cp KIT MANIFEST.json REFUSED.txt litmus7.cfg "$out/" 2>/dev/null
echo "$CORPORA" | tr ' ' '\n' | awk 'NF' > "$out/corpora_run.txt"
cp build/FAILED.txt "$out/build_FAILED.txt" 2>/dev/null
exes=$(for id in $CORPORA; do ls src/"$id"/*.exe 2>/dev/null; done)
n=$(echo "$exes" | awk 'NF' | wc -l)
first=$(echo $PL | cut -d' ' -f1)
case "$MODE" in
quick) OPTS="$QUICK $*"; PERTEST=60; CAS_MIN=1 ;;
full)
  if [ $# -gt 0 ]; then OPTS="$*"; PERTEST=600
  else
    # calibration: about 12 tests spread over the kit, on the first pair, at -r 4
    r0=4; step=$(( n / 12 )); [ "$step" -lt 1 ] && step=1
    samples=$(echo "$exes" | awk -v s="$step" 'NF && (NR - 1) % s == 0')
    : > "$out/calibration.txt"
    for e in $samples; do
      t0=$(date +%s%N 2>/dev/null)
      "$e" -q -n 1 -p "$first" +fix -s $SIZE -r $r0 > /dev/null 2>&1
      echo "$e $(( ($(date +%s%N) - t0) / 1000 ))" >> "$out/calibration.txt"
    done
    # wall time per test run = a + b * r; estimate b from r0 runs (the fixed cost a is small)
    r=$(awk -v n="$n" -v np="$np" -v r0="$r0" -v tgt="$TARGET_MIN" '{t += $2 / 1e6; k++}
      END { if (k == 0 || t <= 0) { print 4; exit }
            per = t / k / r0; r = int(tgt * 60 / (n * np * per)); if (r < 1) r = 1; if (r > 10000) r = 10000; print r }' "$out/calibration.txt")
    OPTS="-s $SIZE -r $r"
    PERTEST=$(awk -v n="$n" -v np="$np" -v tgt="$TARGET_MIN" 'BEGIN { p = int(tgt * 60 / (n * np) * 30); if (p < 60) p = 60; print p }')
    echo "calibration: $(wc -l < "$out/calibration.txt") tests at -r $r0 on pair $first -> $OPTS (target $TARGET_MIN min for $n tests x $np pairs)" | tee -a "$out/calibration.txt"
  fi ;;
*) echo "usage: ./run_pairs.sh quick|full [litmus options]"; exit 2 ;;
esac
WRAP=""
command -v timeout > /dev/null 2>&1 && WRAP="timeout $PERTEST"
{ echo "kit: $KIT"; echo "mode: $MODE"; echo "host: $host"; echo "cpu model: $model"
  echo "cpus: $CPUS (KIT_SMT=${KIT_SMT:-0})"; echo "pairs: $np ordered pairs"
  echo "litmus options per pair: -n 1 -p I,J +fix $OPTS"; echo "taskset: ${TS:-absent (litmus7's own affinity only)}"
  echo "per-test watchdog: ${WRAP:-none}"; echo "corpora: $(echo $CORPORA)"; echo "tests: $n"; echo "start: $(date -u)"; } > "$out/run_info.txt"
cat "$out/run_info.txt"
t0=$(date +%s); k=0
for p in $PL; do
  i=${p%,*}; j=${p#*,}; k=$((k + 1))
  log="$out/logs/pair-$i-$j.log"
  { echo "KIT-PAIR $i $j"; echo "KIT-CPU P0 cpu $i $(cpu_id "$i")"; echo "KIT-CPU P1 cpu $j $(cpu_id "$j")"; } > "$log"
  for id in $CORPORA; do
    if [ -n "$TS" ]; then KIT_WRAP="taskset -c $i,$j $WRAP"; else KIT_WRAP="$WRAP"; fi
    export KIT_WRAP
    (cd "src/$id" && sh ./tests.sh -n 1 -p "$i,$j" +fix $OPTS) >> "$log" 2>> "$out/logs/pair-$i-$j.err"
  done
  echo "pair $i,$j ($k/$np): $(( $(date +%s) - t0 )) s elapsed" | tee -a "$out/run_info.txt"
done
# CAS-counter stress
part() { cpu_id "$1" | awk '{for (i = 1; i < NF; i++) if ($i == "part" || $i == "type") {print $(i + 1); exit}}'; }
if [ "${KIT_CAS:-1}" != 0 ] && [ -f casstress.c ]; then
  if gcc -O2 -Wall -pthread $CASCC -o casstress casstress.c > "$out/casstress_build.txt" 2>&1; then
    nv=$(echo $CASV | wc -w); nc=$(echo $CPUS | wc -w)
    runs=$(( (np * 2 + nc) * nv ))
    sec=$(awk -v m="$CAS_MIN" -v r="$runs" 'BEGIN { s = m * 60 / r; if (s < 0.2) s = 0.2; if (s > 5) s = 5; printf "%.2f", s }')
    echo "CAS stress: $runs runs of $sec s (variants: $CASV)" | tee -a "$out/run_info.txt"
    tc=$(date +%s)
    for v in $CASV; do
      for p in $PL; do
        i=${p%,*}; j=${p#*,}
        for mo in contend linefill; do
          echo "$(${TS:+taskset -c $i,$j} ./casstress $mo $v "$i" "$j" "$sec" 2>&1) parts=$(part "$i")>$(part "$j")"
        done
      done
      for c in $CPUS; do echo "$(${TS:+taskset -c $c} ./casstress self $v "$c" "$c" "$sec" 2>&1) parts=$(part "$c")>$(part "$c")"; done
    done > "$out/logs/cas.log"
    echo "CAS stress: $(( $(date +%s) - tc )) s; $(awk '/result=LOST/' "$out/logs/cas.log" | wc -l) runs with a lost write" | tee -a "$out/run_info.txt"
  else echo "CAS stress: casstress.c did not build (casstress_build.txt)" | tee -a "$out/run_info.txt"; fi
fi
echo "end: $(date -u); total $(( $(date +%s) - t0 )) s" | tee -a "$out/run_info.txt"
tar -czf "$out.tar.gz" -C results "$(basename "$out")"
echo "BRING BACK: $PWD/$out.tar.gz"
