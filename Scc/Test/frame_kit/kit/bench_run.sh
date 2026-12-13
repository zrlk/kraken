#!/usr/bin/env bash
# Dispatch bench, frame part. Runs bench/bench_fence rows 0-4 on
# one CPU of each core group (a520, a720, x4), RUNS times each, interleaved, and writes one log.
# Usage: ./bench_run.sh [--runs N] [--iters N]   (defaults 5 and 20000000)
# Test hooks: KIT_CPUINFO, KIT_EXEC (as frame_run.sh).
set -u
RUNS=5; ITERS=20000000
while [ $# -gt 0 ]; do
  case "$1" in --runs) RUNS="$2"; shift 2 ;; --iters) ITERS="$2"; shift 2 ;;
    *) echo "usage: $0 [--runs N] [--iters N]" >&2; exit 2 ;; esac
done
for c in taskset awk sha256sum date; do command -v "$c" >/dev/null || { echo "missing tool: $c" >&2; exit 2; }; done
KIT=$(cd "$(dirname "$0")" && pwd); cd "$KIT" || exit 2
CPUINFO=${KIT_CPUINFO:-/proc/cpuinfo}; EXEC=${KIT_EXEC:-}
STAMP=$(date -u +%Y%m%dT%H%M%SZ); LOG="$KIT/bench_fence_$(uname -n | tr -cd 'A-Za-z0-9_.-')_$STAMP.log"; : > "$LOG"
say() { echo "$*" | tee -a "$LOG"; }
say "dispatch bench frame M-c run $STAMP runs $RUNS iters $ITERS"
say "bench_fence sha256 $(sha256sum < bench/bench_fence | cut -c1-64)"
say "uname: $(uname -a)"
say "perf_event_paranoid: $(cat /proc/sys/kernel/perf_event_paranoid 2>/dev/null || echo unknown)"
MAP=$(awk -F: '/^processor/{p=$2+0} /^CPU part/{t[p]=$2} END{for(i in t){gsub(/ /,"",t[i]); print i, t[i]}}' "$CPUINFO" | sort -n)
first_of() { echo "$MAP" | awk -v p="$1" '$2==p{print $1; exit}'; }
declare -A CPU=([a520]="$(first_of 0xd80)" [a720]="$(first_of 0xd81)" [x4]="$(first_of 0xd82)")
for g in a520 a720 x4; do
  c=${CPU[$g]}; [ -n "$c" ] || { say "group $g: none"; continue; }
  say "group $g: cpu $c governor $(cat /sys/devices/system/cpu/cpu$c/cpufreq/scaling_governor 2>/dev/null || echo -) cur_khz $(cat /sys/devices/system/cpu/cpu$c/cpufreq/scaling_cur_freq 2>/dev/null || echo -)"
  for r in $(seq 1 "$RUNS"); do
    for row in 0 1 2 3 4; do
      l=$(taskset -c "$c" $EXEC ./bench/bench_fence "$row" "$ITERS" 2>&1); rc=$?
      say "bm: $g run=$r rc=$rc $l"
    done
  done
  say "group $g: after cur_khz $(cat /sys/devices/system/cpu/cpu$c/cpufreq/scaling_cur_freq 2>/dev/null || echo -)"
done
# Summary: median per_milli per group and row, and the deltas the plan decides on (section 3).
say "== summary (median per_milli over runs; units as src)"
grep '^bm: ' "$LOG" | awk '
  { g=$2; for (i=3;i<=NF;i++){ split($i,kv,"="); v[kv[1]]=kv[2] } k=g" "v["row"]; n[k]++; x[k,n[k]]=v["per_milli"]; s[g]=v["src"]; if (v["rc"]!=0) bad++ }
  END { for (k in n) { m=n[k]; for(i=1;i<=m;i++) a[i]=x[k,i]; for(i=1;i<=m;i++) for(j=i+1;j<=m;j++) if(a[j]<a[i]){t=a[i];a[i]=a[j];a[j]=t}
          med[k]=a[int((m+1)/2)]; lo[k]=a[1]; hi[k]=a[m] }
        split("a520 a720 x4", G, " ")
        for (gi=1; gi<=3; gi++) { g=G[gi]; if (!((g" 0") in med)) continue
          printf "sum: %s src=%s", g, s[g]; for (r=0;r<=4;r++) printf " r%d=%d[%d-%d]", r, med[g" "r], lo[g" "r], hi[g" "r]; printf "\n"
          printf "sum: %s delta_milli i-ii=%d iii-ii=%d iv-ii=%d ii-floor=%d\n", g, med[g" 1"]-med[g" 2"], med[g" 3"]-med[g" 2"], med[g" 4"]-med[g" 2"], med[g" 2"]-med[g" 0"] }
        print "sum: failed runs " bad+0 }' | tee -a "$LOG"
echo "LOGSHA256 $(sha256sum < "$LOG" | cut -c1-64)" >> "$LOG"
echo "log: $LOG"
