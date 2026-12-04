#!/bin/sh
# Second pass over the corpus, under harder conditions: ./run_second.sh quick|full [litmus options...]
#   quick   about QUICK_MIN minutes (default 10)
#   full    about TARGET_MIN minutes (default 110)
# Both calibrate the number of runs (-r, at -s 5000) on this machine; explicit litmus options
# (e.g. -s 5000 -r 100) skip the calibration.
# What differs from the first pass (../../arm64/, ../../x86_64-linux/ run_kit.sh):
#   - memory = indirect (litmus7.cfg): the test locations are reached through pointers, and
#     litmus7 shuffles which memory cells each iteration uses (+rm);
#   - a larger stride between the cells of successive iterations: -st KIT_STRIDE (default 31);
#   - random affinity (+ra): litmus7 gives the threads of each instance a random permutation
#     of the CPUs at every run, instead of the fixed incr1 order (KIT_AFFINITY=fixed keeps it);
#   - a memory-interference process (stressor.c) on KIT_STRESS CPUs taken from the end of the
#     CPU order and left out of the tests (default 1 if there are at least 4 physical cores,
#     else 0; KIT_STRESS=0 disables it).
# CPUs: as run_kit.sh (distinct physical cores; KIT_SMT=1 also the SMT siblings).
# Results: results/<host>-<cpu model>-<kit>-<mode>-<date>/ (logs/<corpus>.log, as the first
# pass) and the same name .tar.gz.
cd "$(dirname "$0")" || exit 1
KIT=$(cat KIT)
MODE=${1:-quick}; [ $# -gt 0 ] && shift
SIZE=5000
case "$MODE" in quick) TGT=${QUICK_MIN:-10} ;; *) TGT=${TARGET_MIN:-110} ;; esac
STRIDE=${KIT_STRIDE:-31}
host=$(uname -n 2>/dev/null || echo host)
model=$(awk -F: '/^model name/ {print $2; exit}' /proc/cpuinfo 2>/dev/null)
[ -n "$model" ] || model=$(awk -F: '/^CPU part/ {print "part" $2; exit}' /proc/cpuinfo 2>/dev/null)
model=$(echo "${model:-cpu}" | sed 's/[^A-Za-z0-9][^A-Za-z0-9]*/-/g; s/^-//; s/-$//' | cut -c1-40)
stamp=$(date -u +%Y%m%dT%H%M%SZ)
out=results/$host-$model-$KIT-$MODE-$stamp
mkdir -p "$out/logs"
[ -f build/FAILED.txt ] || { echo "run ./build.sh first"; exit 1; }
./machine_info.sh "$out/machine" > /dev/null
. ./topology.sh
kit_topology "$out/machine/topology.txt"
if [ "${KIT_SMT:-0}" = 1 ]; then LIST=$KIT_ORDER; else LIST=$(echo "$KIT_ORDER" | tr ',' '\n' | head -n "$KIT_NPHYS" | paste -sd, -); fi
NL=$(echo "$LIST" | tr ',' '\n' | awk 'NF' | wc -l)
NSTRESS=${KIT_STRESS:-}
[ -n "$NSTRESS" ] || { if [ "$KIT_NPHYS" -ge 4 ]; then NSTRESS=1; else NSTRESS=0; fi; }
[ "$NSTRESS" -ge "$NL" ] && NSTRESS=$((NL - 2))
[ "$NSTRESS" -lt 0 ] && NSTRESS=0
TESTCPUS=$(echo "$LIST" | tr ',' '\n' | awk 'NF' | head -n $((NL - NSTRESS)) | paste -sd, -)
STRESSCPUS=$(echo "$LIST" | tr ',' '\n' | awk 'NF' | tail -n "$NSTRESS" | paste -sd, -)
[ "$NSTRESS" = 0 ] && STRESSCPUS=""
AVAIL=$(echo "$TESTCPUS" | tr ',' '\n' | awk 'NF' | wc -l)
AFF="+ra"; [ "${KIT_AFFINITY:-random}" = fixed ] && AFF=""
TOPO="-a $AVAIL -p $TESTCPUS"
HARD="$AFF +rm -st $STRIDE"
{ echo "test CPUs: $TESTCPUS"; echo "stressor CPUs: ${STRESSCPUS:-none}"; } >> "$out/machine/topology.txt"
cp KIT MANIFEST.json REFUSED.txt litmus7.cfg "$out/" 2>/dev/null
cp build/FAILED.txt "$out/build_FAILED.txt" 2>/dev/null
exes=$(for id in $(cat corpora.txt); do ls src/"$id"/*.exe 2>/dev/null; done)
n=$(echo "$exes" | awk 'NF' | wc -l)
# the stressor: one process per stress CPU, pinned with taskset where it exists
STRESS_PIDS=""
start_stress() {
  [ -n "$STRESSCPUS" ] || return 0
  [ -x ./stressor ] || gcc -O2 -o stressor stressor.c 2> "$out/stressor_build.txt" || { echo "stressor did not build: none"; STRESSCPUS=""; return 0; }
  for c in $(echo "$STRESSCPUS" | tr ',' ' '); do
    if command -v taskset > /dev/null 2>&1; then taskset -c "$c" ./stressor "$1" >> "$out/stressor.txt" 2>&1 &
    else ./stressor "$1" >> "$out/stressor.txt" 2>&1 & fi
    STRESS_PIDS="$STRESS_PIDS $!"
  done
}
stop_stress() { for p in $STRESS_PIDS; do kill "$p" 2> /dev/null; done; wait 2> /dev/null; STRESS_PIDS=""; }
trap 'stop_stress' EXIT INT TERM
if [ $# -gt 0 ]; then OPTS="$TOPO $HARD $*"; PERTEST=1800
else
  # calibration: about 16 tests spread over the corpora, at -r 10, under the same conditions
  r0=10; step=$(( n / 16 )); [ "$step" -lt 1 ] && step=1
  samples=$(echo "$exes" | awk -v s="$step" 'NF && (NR - 1) % s == 0')
  : > "$out/calibration.txt"
  start_stress 3600
  for e in $samples; do
    t0=$(date +%s%N 2>/dev/null)
    "$e" -q $TOPO $HARD -s $SIZE -r $r0 > /dev/null 2>&1
    echo "$e $(( ($(date +%s%N) - t0) / 1000 ))" >> "$out/calibration.txt"
  done
  stop_stress
  r=$(awk -v n="$n" -v r0="$r0" -v tgt="$TGT" '{t += $2 / 1e6; k++}
    END { if (k == 0 || t <= 0) { print 20; exit }
          per = t / k / r0; r = int(tgt * 60 / (n * per)); if (r < 2) r = 2; if (r > 100000) r = 100000; print r }' "$out/calibration.txt")
  OPTS="$TOPO $HARD -s $SIZE -r $r"
  PERTEST=$(awk -v n="$n" -v tgt="$TGT" 'BEGIN { p = int(tgt * 60 / n * 30); if (p < 300) p = 300; print p }')
  echo "calibration: $(wc -l < "$out/calibration.txt") tests at -r $r0 -> -s $SIZE -r $r (target $TGT min for $n tests)" | tee -a "$out/calibration.txt"
fi
WRAP=""
command -v timeout > /dev/null 2>&1 && WRAP="timeout $PERTEST"
export KIT_WRAP="$WRAP"
{ echo "kit: $KIT"; echo "mode: $MODE"; echo "host: $host"; echo "cpu model: $model"
  echo "cpus: $KIT_NLOG logical, $KIT_NPHYS physical; tests on $TESTCPUS; stressor on ${STRESSCPUS:-none}"
  echo "litmus options: $OPTS"; echo "per-test watchdog: ${WRAP:-none}"
  echo "tests: $n"; echo "start: $(date -u)"; } > "$out/run_info.txt"
cat "$out/run_info.txt"
start_stress $((TGT * 60 * 3 + 600))
t0=$(date +%s)
for id in $(cat corpora.txt); do
  s=$(date +%s)
  (cd "src/$id" && sh ./tests.sh $OPTS) > "$out/logs/$id.log" 2> "$out/logs/$id.err"
  echo "$id: exit $?, $(( $(date +%s) - s )) s, elapsed $(( ($(date +%s) - t0) / 60 )) min" | tee -a "$out/run_info.txt"
done
stop_stress
echo "end: $(date -u); total $(( $(date +%s) - t0 )) s" | tee -a "$out/run_info.txt"
tar -czf "$out.tar.gz" -C results "$(basename "$out")"
echo "BRING BACK: $PWD/$out.tar.gz"
