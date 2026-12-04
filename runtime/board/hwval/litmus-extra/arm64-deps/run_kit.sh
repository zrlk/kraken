#!/bin/sh
# Runs the kit: ./run_kit.sh quick|full [litmus options...]
#   quick   a few minutes at most: checks that everything builds and runs
#   full    the measurement; the number of runs per test (-r) is calibrated on
#           this machine so that the whole run takes about TARGET_MIN minutes
#           (default 45 for this kit). Explicit litmus options (e.g. -r 500) skip the calibration.
# CPUs: test threads are pinned to distinct physical cores (the first SMT sibling of
# each core; machine/topology.txt). KIT_SMT=1 also uses the other siblings.
# KIT_PART=<MIDR part, e.g. 0xd81> uses only the cores of that CPU part (AArch64).
# Results: results/<host>-<cpu model>-<kit>-<mode>-<date>/ and the same name .tar.gz
cd "$(dirname "$0")" || exit 1
KIT=$(cat KIT)
MODE=${1:-quick}; [ $# -gt 0 ] && shift
case "$KIT" in
arm64*) SIZE=5000; QUICK="-s 1000 -r 20" ;;
*)      SIZE=5000; QUICK="-s 2000 -r 50" ;;
esac
TARGET_MIN=${TARGET_MIN:-45}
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
if [ "${KIT_SMT:-0}" = 1 ]; then AVAIL=$KIT_NLOG; POLICY="all logical CPUs (KIT_SMT=1): test threads may share a core when more instances run than there are cores"
else AVAIL=$KIT_NPHYS; POLICY="physical cores only: no two test threads share a core"; fi
# litmus7's executables take -a (CPUs to fill with concurrent instances) and -p (the
# CPUs, in the order threads are given them, one per thread: affinity incr1)
TOPO="-a $AVAIL -p $KIT_ORDER"
{ echo "policy: $POLICY"; echo "litmus options for the CPUs: $TOPO"
  if [ "${KIT_SMT:-0}" = 1 ]; then
    echo "SMT sibling groups among the CPUs used (threads given CPUs of one group shared a core):"
    awk '{for (i = 1; i <= NF; i++) if ($i == "siblings") print "  " $(i + 1)}' "$out/machine/topology.txt" | sort -u
  else echo "threads that shared a core: none"; fi
} >> "$out/machine/topology.txt"
cp KIT MANIFEST.json REFUSED.txt "$out/" 2>/dev/null
[ -f litmus7.cfg ] && cp litmus7.cfg "$out/"
cp build/FAILED.txt "$out/build_FAILED.txt" 2>/dev/null
cp build/FAILED_errors.txt "$out/build_FAILED_errors.txt" 2>/dev/null
exes=$(for id in $(cat corpora.txt); do ls src/"$id"/*.exe 2>/dev/null; done)
n=$(echo "$exes" | awk 'NF' | wc -l)
case "$MODE" in
quick) OPTS="$TOPO $QUICK $*"; PERTEST=120 ;;
full)
  if [ $# -gt 0 ]; then OPTS="$TOPO $*"; PERTEST=1800
  else
    # calibration: about 16 tests spread over the corpora, 20 runs each
    r0=20
    step=$(( n / 16 )); [ "$step" -lt 1 ] && step=1
    samples=$(echo "$exes" | awk -v s="$step" 'NF && (NR - 1) % s == 0')
    : > "$out/calibration.txt"
    for e in $samples; do
      "$e" -q $TOPO -s $SIZE -r $r0 2>&1 | awk -v e="$e" '/^Time /{print e, $3}' >> "$out/calibration.txt"
    done
    r=$(awk -v n="$n" -v r0="$r0" -v tgt="$TARGET_MIN" '{t += $2; k++}
      END { if (k == 0 || t <= 0) { print 200; exit }
            per = t / k / r0; r = int(tgt * 60 / (n * per)); if (r < 50) r = 50; if (r > 100000) r = 100000; print r }' "$out/calibration.txt")
    OPTS="$TOPO -s $SIZE -r $r"
    PERTEST=$(awk -v n="$n" -v tgt="$TARGET_MIN" 'BEGIN { p = int(tgt * 60 / n * 30); if (p < 600) p = 600; print p }')
    echo "calibration: $(wc -l < "$out/calibration.txt") tests at -r $r0 -> -s $SIZE -r $r (target $TARGET_MIN min for $n tests)" | tee -a "$out/calibration.txt"
  fi ;;
*) echo "usage: ./run_kit.sh quick|full [litmus options]"; exit 2 ;;
esac
WRAP=""
command -v timeout > /dev/null 2>&1 && WRAP="timeout $PERTEST"
export KIT_WRAP="$WRAP"
{ echo "kit: $KIT"; echo "mode: $MODE"; echo "host: $host"; echo "cpu model: $model"
  echo "cpus: $KIT_NLOG logical, $KIT_NPHYS physical cores; $POLICY"
  [ -n "${KIT_PART:-}" ] && echo "cpu part: $KIT_PART (KIT_PART)"
  echo "litmus options: $OPTS"; echo "per-test watchdog: ${WRAP:-none}"
  echo "tests: $n"; echo "start: $(date -u)"; } > "$out/run_info.txt"
cat "$out/run_info.txt"
t0=$(date +%s)
for id in $(cat corpora.txt); do
  s=$(date +%s)
  (cd "src/$id" && sh ./tests.sh $OPTS) > "$out/logs/$id.log" 2> "$out/logs/$id.err"
  echo "$id: exit $?, $(( $(date +%s) - s )) s, elapsed $(( ($(date +%s) - t0) / 60 )) min" | tee -a "$out/run_info.txt"
done
echo "end: $(date -u); total $(( $(date +%s) - t0 )) s" | tee -a "$out/run_info.txt"
tar -czf "$out.tar.gz" -C results "$(basename "$out")"
echo "BRING BACK: $PWD/$out.tar.gz"
