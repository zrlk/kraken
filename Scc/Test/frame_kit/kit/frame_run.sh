#!/usr/bin/env bash
# Frame G1 kit v2: runs the G1 suite, the cas stress, the g1 storm programs, the storm programs V1-V4
# (Scc/Test/storm, with an sr: recorder summary per case) and the mutants
# natively on an AArch64 Linux machine, per core type, and writes one log to send back.
# Usage: ./frame_run.sh [--quick|--full] [--groups g1,g2,...] [--scale F]
# Test hooks (not for the user): KIT_CPUINFO (a cpuinfo file to read instead of /proc/cpuinfo),
# KIT_EXEC (a runner prefix, e.g. "qemu-aarch64 -cpu max"), KIT_TIMEOUT (seconds, default 120),
# KIT_MUT_TIMEOUT (seconds for a storm mutant or baseline, default 60),
# KIT_FAKE (a file of "group-cpu-regex<TAB>binary<TAB>status" lines that replace real outcomes).
set -u
MODE=quick; ONLYG=; SCALE=1
while [ $# -gt 0 ]; do
  case "$1" in
    --quick) MODE=quick; shift ;; --full) MODE=full; shift ;;
    --groups) ONLYG="$2"; shift 2 ;; --scale) SCALE="$2"; shift 2 ;;
    *) echo "usage: $0 [--quick|--full] [--groups a520,a720,...] [--scale F]" >&2; exit 2 ;;
  esac
done
for c in taskset timeout awk sha256sum date sort; do
  command -v "$c" >/dev/null || { echo "missing tool: $c (install util-linux/coreutils)" >&2; exit 2; }
done
KIT=$(cd "$(dirname "$0")" && pwd); cd "$KIT" || exit 2
CPUINFO=${KIT_CPUINFO:-/proc/cpuinfo}; EXEC=${KIT_EXEC:-}; TMO=${KIT_TIMEOUT:-120}
HOST=$(uname -n | tr -cd 'A-Za-z0-9_.-'); HOST=${HOST:-host}; STAMP=$(date -u +%Y%m%dT%H%M%SZ)
LOG="$KIT/frame_g1_${HOST}_${STAMP}.log"; WRK="$KIT/work_$STAMP"; FAILD="$WRK/fail"
mkdir -p "$FAILD"; : > "$LOG"
say() { echo "$*" | tee -a "$LOG"; }
logq() { echo "$*" >> "$LOG"; }

say "frame G1 kit v2 run $STAMP mode $MODE scale $SCALE"
say "kit: $(head -1 MANIFEST.sha256)"
say "uname: $(uname -a)"
say "cmdline: $(cat /proc/cmdline 2>/dev/null)"
say "load: $(cut -d' ' -f1-3 /proc/loadavg 2>/dev/null)  mem: $(awk '/MemAvailable/{print $2" kB"}' /proc/meminfo 2>/dev/null)"
[ "$(uname -m)" = aarch64 ] || [ -n "$EXEC" ] || { say "STOP: not an aarch64 host"; exit 2; }
feats=$(awk -F: '/^Features/{print $2; exit}' "$CPUINFO")
for f in atomics uscat lrcpc; do
  case " $feats " in *" $f "*) ;; *) say "STOP: CPU feature $f missing (Features:$feats)"; exit 2 ;; esac
done
say "features ok: atomics uscat lrcpc"
# F4: any sign of a kernel CAS workaround (none is expected: Linux has none for A520 3685825).
if dmesg >/dev/null 2>&1; then
  say "dmesg errata lines: $(dmesg 2>/dev/null | awk 'tolower($0) ~ /errat|3685825|workaround/' | tr '\n' '|' | cut -c1-600)"
else say "dmesg not readable without sudo (fine)"; fi
for v in /sys/devices/system/cpu/vulnerabilities/*; do [ -r "$v" ] && logq "vuln $(basename "$v"): $(cat "$v")"; done
for g in /sys/devices/system/cpu/cpu*/cpufreq/scaling_governor; do [ -r "$g" ] && logq "governor ${g#/sys/devices/system/cpu/}: $(cat "$g")"; done

# Core map from "processor" / "CPU part" / "CPU variant" / "CPU revision".
MAP=$(awk -F: '/^processor/{p=$2+0} /^CPU variant/{v[p]=$2} /^CPU part/{t[p]=$2} /^CPU revision/{r[p]=$2}
  END{for(i in t){gsub(/ /,"",t[i]);gsub(/ /,"",v[i]);gsub(/ /,"",r[i]); print i, t[i], v[i], r[i]}}' "$CPUINFO" | sort -n)
say "core map (cpu part variant revision):"; echo "$MAP" | sed 's/^/  /' | tee -a "$LOG"
cpus_of() { echo "$MAP" | awk -v p="$1" '$2==p{printf "%s%s", s, $1; s=","}'; }
A520=$(cpus_of 0xd80); A720=$(cpus_of 0xd81); X4=$(cpus_of 0xd82)
ALL=$(echo "$MAP" | awk '{printf "%s%s", s, $1; s=","}')
first() { echo "${1%%,*}"; }
declare -A GRP=([a520]="$A520" [a720]="$A720" [x4]="$X4" [all]="$ALL")
[ -n "$A520" ] && [ -n "$A720" ] && GRP[a520+a720]="$(first "$A520"),$(first "$A720")" && GRP[a520+a720all]="$A520,$A720"
[ -n "$A520" ] && [ -n "$X4" ] && GRP[a520+x4]="$(first "$A520"),$(first "$X4")"
ORDER="a520 a720 x4 a520+a720 a520+x4 a520+a720all all"
GROUPS_RUN=
for g in $ORDER; do
  if [ -z "${GRP[$g]:-}" ]; then say "group $g: empty, skipped"; continue; fi
  if [ -n "$ONLYG" ] && ! echo ",$ONLYG," | awk -v g="$g" 'index($0, ","g",")==0{exit 1}'; then continue; fi
  GROUPS_RUN="$GROUPS_RUN $g"; say "group $g: cpus ${GRP[$g]}"
done
hasA520() { local c; for c in ${1//,/ }; do case ",$A520," in *",$c,"*) return 0 ;; esac; done; return 1; }

scale() { awk -v n="$1" -v s="$SCALE" 'BEGIN{x=int(n*s+0.5); if(x<1)x=1; print x}'; }
REC="$WRK/records.tsv"; : > "$REC"   # group cpus kind bin status expected cas dataset
fake_status() { # group-cpus bin -> status or empty
  [ -n "${KIT_FAKE:-}" ] || return 0
  awk -F'\t' -v c=",$1," -v b="$2" '$2==b && c ~ ","$1"," {print $3; exit}' "$KIT_FAKE"; }
# runbin GROUP BIN EXPECT STDERR -> sets RC, and prints "" if the run matched, else a reason.
runbin() {
  local g=$1 b=$2 exp=$3 se=$4 cpus=${GRP[$1]} out="$WRK/o.$$" err="$WRK/e.$$" fk
  fk=$(fake_status "$cpus" "$b")
  if [ -n "$fk" ]; then RC=$fk; : > "$out"; : > "$err"
  else taskset -c "$cpus" timeout "$TMO" $EXEC "./bin/$b" > "$out" 2> "$err"; RC=$?; fi
  local why=
  case ",$exp," in *",$RC,"*) ;; *) why="status $RC, expected $exp" ;; esac
  if [ -z "$why" ] && [ "$se" != - ] && ! cmp -s "expect/$se" "$err"; then why="stderr differs"; fi
  if [ -n "$why" ]; then
    local k; k=$(ls "$FAILD" | wc -l); cp "$out" "$FAILD/$k.${b//\//_}.$g.out" 2>/dev/null; cp "$err" "$FAILD/$k.${b//\//_}.$g.err" 2>/dev/null
  fi
  rm -f "$out" "$err"; WHY=$why
}

# Section 1: the G1 suite per group.
REP=1; [ "$MODE" = full ] && REP=3
say "== G1 suite (runs = T.runs x $REP x scale)"
while IFS=$'\t' read -r kind b exp se runs cas ds _ _; do
  [ "$kind" = g1 ] || continue
  n=$(scale $((runs * REP)))
  for g in $GROUPS_RUN; do
    pass=0; seen=; i=0
    while [ $i -lt "$n" ]; do i=$((i+1)); runbin "$g" "$b" "$exp" "$se"
      if [ -z "$WHY" ]; then pass=$((pass+1)); else
        seen="$seen $RC"; printf '%s\t%s\tg1\t%s\t%s\t%s\t%s\t%s\n' "$g" "${GRP[$g]}" "$b" "$RC" "$exp" "$cas" "$ds" >> "$REC"
        logq "  fail g1 $g $b run $i: $WHY"; fi
    done
    say "g1 $g $b pass $pass/$n${seen:+ statuses$seen}"
  done
done < expect.tsv

# Section 2: cas stress (plain casidx and ring, many runs, per core type and the cross groups).
CN=200; [ "$MODE" = full ] && CN=2000; CN=$(scale $CN)
say "== cas stress: g1_casidx, g1_ring plain, $CN runs per group"
for b in g1/g1_casidx.plain g1/g1_ring.plain; do
  line=$(awk -F'\t' -v b="$b" '$2==b' expect.tsv); IFS=$'\t' read -r _ _ exp se _ cas ds _ _ <<< "$line"
  for g in $GROUPS_RUN; do
    [ "$g" = all ] && continue
    pass=0; seen=; i=0
    while [ $i -lt "$CN" ]; do i=$((i+1)); runbin "$g" "$b" "$exp" "$se"
      if [ -z "$WHY" ]; then pass=$((pass+1)); else
        seen="$seen $RC"; printf '%s\t%s\tstress\t%s\t%s\t%s\t%s\t%s\n' "$g" "${GRP[$g]}" "$b" "$RC" "$exp" "$cas" "$ds" >> "$REC"
        logq "  fail stress $g $b run $i: $WHY"; fi
    done
    say "stress $g $b pass $pass/$CN${seen:+ statuses$seen}"
  done
done

# Section 3: storm per group (T = the group's CPU count where built; rates are information only).
say "== storm (rates are information only: frequency is not controlled)"
declare -A BASEMIN
for g in $GROUPS_RUN; do
  case "$g" in a520|a720|x4|all) ;; *) continue ;; esac
  nc=$(echo "${GRP[$g]}" | tr ',' '\n' | wc -l)
  for lab in base garbage live10 live30 live50 large base4x over30; do
    t=$nc; case $lab in base4x|over30) t=$((4*nc)) ;; esac
    for mode in plain lvb; do
      b="storm/${lab}_t${t}_$mode"; [ -x "bin/$b" ] || { logq "storm $g $b: not built for $nc CPUs, skipped"; continue; }
      line=$(awk -F'\t' -v b="$b" '$2==b' expect.tsv); IFS=$'\t' read -r _ _ exp se runs _ _ th bytes <<< "$line"
      n=$(scale "$runs"); times=; bad=
      for i in $(seq 1 "$n"); do t0=$(date +%s%N); runbin "$g" "$b" "$exp" "$se"; t1=$(date +%s%N)
        if [ -n "$WHY" ]; then bad="run $i: $WHY"; printf '%s\t%s\tstorm\t%s\t%s\t%s\t0\t-\n' "$g" "${GRP[$g]}" "$b" "$RC" "$exp" >> "$REC"; break; fi
        times="$times $((t1 - t0))"; done
      if [ -n "$bad" ]; then say "storm $g $b FAIL $bad"; continue; fi
      mn=$(echo $times | tr ' ' '\n' | sort -n | head -1); md=$(echo $times | tr ' ' '\n' | sort -n | awk '{a[NR]=$1} END{print a[int((NR+1)/2)]}')
      case $lab in base*) BASEMIN["$t.$mode"]=$mn; say "storm $g $b pass $n/$n min $((mn/1000)) us"; continue ;; esac
      bs=${BASEMIN["$t.$mode"]:-0}
      say "storm $g $b pass $n/$n $(awk -v mn="$mn" -v md="$md" -v b="$bs" -v by="$bytes" 'BEGIN{a=mn-b; r=(a>0)?by/a*1e9/1048576:0; printf "min %.1f ms med %.1f ms base %.1f ms: %.0f MiB/s counter (info)", mn/1e6, md/1e6, b/1e6, r}')"
    done
  done
done
g=all; [ -n "${GRP[all]:-}" ] && case " $GROUPS_RUN " in *" all "*)
  for mode in plain lvb; do b="storm/controlA_t4_$mode"; runbin all "$b" 101 heap.stderr
    if [ -z "$WHY" ]; then say "storm controlA $mode: heap abort as required"; else say "storm controlA $mode FAIL: $WHY"
      printf 'all\t%s\tstorm\t%s\t%s\t101\t0\t-\n' "${GRP[all]}" "$b" "$RC" >> "$REC"; fi; done ;; esac

# Section 3b: the storm programs V1-V4 of Scc/Test/storm per group. Each run self-checks its live data and
# its unit total; each case also writes an sr: recorder summary (hdr, ctl, rate, exit) into the log, in the
# format of Scc/Test/storm/README.md, so the returned log can be read by storm_rec.py.
say "== storm2: V1, V2 30% geo, V2x, V3 per group$([ "$MODE" = full ] && echo "; V2 combinations and V4 on all") (rates are information only)"
srblock() { awk 'BEGIN{ for (i = 1; i < ARGC; i++) { b = ARGV[i]; s = 0; t = b
    while (match(t, /[0-9]+/)) { s += substr(t, RSTART, RLENGTH) + 0; t = substr(t, RSTART + RLENGTH) }
    ck = s % 9973; tot += ck; print "sr: " b " ck=" ck }
  print "sr: end lines " (ARGC - 1) " ck sum " tot }' "$@" >> "$LOG"; }
declare -A BASE2
s2case() { # GROUP BIN
  local g=$1 b=$2 line exp se runs th bytes meta lab epw ctl at n i t0 t1 times='' bad='' nc mode
  line=$(awk -F'\t' -v b="$b" '$1=="storm2" && $2==b' expect.tsv)
  [ -n "$line" ] || { logq "storm2 $g $b: not built for this CPU count, skipped"; return; }
  IFS=$'\t' read -r _ _ exp se runs _ _ th bytes meta <<< "$line"; IFS=: read -r lab epw ctl at <<< "$meta"
  nc=$(echo "${GRP[$g]}" | tr ',' '\n' | wc -l); mode=${b##*_}; n=$(scale $((runs * REP)))
  for i in $(seq 1 "$n"); do t0=$(date +%s%N); runbin "$g" "$b" "$exp" "$se"; t1=$(date +%s%N)
    if [ -n "$WHY" ]; then bad="run $i: $WHY"
      printf '%s\t%s\tstorm2\t%s\t%s\t%s\t0\t-\n' "$g" "${GRP[$g]}" "$b" "$RC" "$exp" >> "$REC"; break; fi
    times="$times $((t1 - t0))"; done
  local st=$RC abort=0 flt=0 mn=0 md=0 d=0 bs
  if [ "$RC" = 101 ] && [ "$exp" = 101 ] && [ -z "$bad" ]; then abort=2; st=0
  elif [ "$RC" -ge 128 ] && [ "$RC" != 124 ]; then flt=1; fi
  if [ -z "$bad" ]; then mn=$(echo $times | tr ' ' '\n' | sort -n | head -1)
    md=$(echo $times | tr ' ' '\n' | sort -n | awk '{a[NR]=$1} END{print a[int((NR+1)/2)]}'); fi
  [ "$lab" = base ] && [ -z "$bad" ] && BASE2["$g.$th.$mode"]=$mn
  bs=${BASE2["$g.$th.$mode"]:-0}; d=$(( mn - bs )); [ "$d" -lt 0 ] && d=0
  srblock "hdr isa a64 clk 1000000000 variant $lab-$mode threads $th cpus $nc pin none heap 67108864 region 0 rsv 0 epoch $epw" \
          "ctl $ctl" "rate tid 0 bytes $bytes objs 0 ticks $d" "exit status $st abort $abort fault $flt at_bytes $at"
  if [ -n "$bad" ]; then say "storm2 $g $b FAIL $bad"; return; fi
  if [ "$exp" != 0 ] || [ "$lab" = base ]; then say "storm2 $g $b pass $n/$n (status $exp) min $((mn/1000)) us"; return; fi
  say "storm2 $g $b pass $n/$n $(awk -v mn="$mn" -v md="$md" -v b="$bs" -v by="$bytes" 'BEGIN{a=mn-b; r=(a>0)?by/a*1e9/1048576:0; printf "min %.1f ms med %.1f ms base %.1f ms: %.0f MiB/s counter (info)", mn/1e6, md/1e6, b/1e6, r}')"
}
for g in $GROUPS_RUN; do
  case "$g" in a520|a720|x4|all) ;; *) continue ;; esac
  nc=$(echo "${GRP[$g]}" | tr ',' '\n' | wc -l)
  for lab in base v1 v2-30-geo-rnd v2x-30 v3; do for mode in plain lvb; do s2case "$g" "storm2/${lab}_t${nc}_$mode"; done; done
done
case " $GROUPS_RUN " in *" all "*)
  nc=$(echo "${GRP[all]}" | tr ',' '\n' | wc -l)
  if [ "$MODE" = full ]; then
    for b in $(awk -F'\t' -v t="$nc" '$1=="storm2" && $8==t && $2 ~ /^storm2\/v2-[0-9]+-(one|forever|geo)-(rnd|clu)_/ && $2 !~ /v2-30-geo-rnd_/ {print $2}' expect.tsv); do
      s2case all "$b"; done
    for t in $((2 * nc)) $((8 * nc)) $((32 * nc)); do [ "$t" -gt 256 ] && t=256
      for lab in base v4-v1 v4-v2-30; do for mode in plain lvb; do s2case all "storm2/${lab}_t${t}_$mode"; done; done; done
  fi
  for b in ctlA-fit_t1 ctlA-over_t1 ctlA-fit_t4 ctlA-over_t4; do for mode in plain lvb; do s2case all "storm2/${b}_$mode"; done; done ;;
esac

# Section 4: mutants of the cas programs (each must fail with its named status: the checks fire here).
say "== mutants (each must FAIL its own check; 124 = a hang, where named), after the storm baselines they need"
mk=0; mbad=0; nbase=0
while IFS=$'\t' read -r kind b exp se _ cas _ _ _; do
  case "$kind" in mut|mutbase) ;; *) continue ;; esac
  g=all; [ -z "${GRP[all]:-}" ] && g=${GROUPS_RUN%% *}; g=${g# }
  TMO0=$TMO; TMO=20; [ "$cas" = 0 ] && TMO=${KIT_MUT_TIMEOUT:-60}; runbin "$g" "$b" "$exp" "$se"; TMO=$TMO0
  if [ "$kind" = mutbase ]; then
    if [ -z "$WHY" ]; then nbase=$((nbase+1)); logq "mutbase $b: as required (status $RC)"
    else say "mutbase $b FAIL: $WHY (an unmutated storm program)"
      printf '%s\t%s\tmutbase\t%s\t%s\t%s\t0\t-\n' "$g" "${GRP[$g]}" "$b" "$RC" "$exp" >> "$REC"; fi
    continue; fi
  if [ -z "$WHY" ]; then mk=$((mk+1)); say "mut $b: killed (status $RC)"; else mbad=$((mbad+1)); say "mut $b: NOT killed ($WHY)"; fi
done < expect.tsv
say "storm baselines: $nbase as required"
say "mutants: $mk killed, $mbad not killed"

# Verdict.
say "== verdict"
say "matrix (failing runs per program and group; groups with an A520 CPU are marked *):"
while IFS=$'\t' read -r g cpus _ b _ _ _ _; do m=; hasA520 "$cpus" && m='*'; echo "$b $g$m"; done < "$REC" |
  sort | uniq -c | awk '{print "  "$2" "$3": "$1}' | tee -a "$LOG"
V=$(while IFS=$'\t' read -r g cpus kind b rc exp cas ds; do
  a=0; hasA520 "$cpus" && a=1
  inset=0; case ",$ds," in *",$rc,"*) inset=1 ;; esac
  echo "$a $cas $inset $rc $g ${b%.*}"
done < "$REC" | awk '
  # A program that also fails in a group with no A520 CPU cannot be blamed on the A520 erratum:
  # all of its failures then count as ours (the a720 and x4 groups must be clean for HE-4).
  { n++; A[n]=$1; C[n]=$2; I[n]=$3; R[n]=$4; P[n]=$6; if ($1==0) tainted[$6]=1 }
  END { for (i=1; i<=n; i++) {
          if (C[i]==1 && A[i]==1 && !(P[i] in tainted) && (I[i]==1 || R[i]==124)) { he++; if (R[i]==124) to++ }
          else ours++ }
        if (he+ours==0) print "CLEAN"; else if (ours==0 && to==0) print "HE4-PATTERN";
        else if (ours==0) print "HE4-POSSIBLE"; else if (he==0) print "OURS-OR-MODEL"; else print "MIXED" }')
[ "$mbad" -gt 0 ] && say "note: $mbad mutant(s) not killed: the checks did not fire as expected (report this)"
case $V in
  CLEAN) say "every run passed. A clean A520 run does NOT show that A520 erratum 3685825 is absent: it needs a rare linefill race." ;;
  HE4-PATTERN) say "all failures are data-check failures of cas programs, only in groups containing an A520 CPU: consistent with A520 erratum 3685825 (hardware), not scc." ;;
  HE4-POSSIBLE) say "all failures are in cas programs on A520-containing groups, but some are hangs: possibly erratum 3685825 (a lost write can strand a waiter). Please rerun once." ;;
  OURS-OR-MODEL) say "failures outside the A520 cas pattern: a finding against scc or its model. Please send the log and the fail archive." ;;
  MIXED) say "both kinds of failure: send the log and the fail archive." ;;
esac
if [ "$(ls "$FAILD" | wc -l)" -gt 0 ]; then
  tar czf "$KIT/frame_g1_fail_$STAMP.tar.gz" -C "$WRK" fail records.tsv && say "fail archive: frame_g1_fail_$STAMP.tar.gz"
fi
[ "$mbad" -gt 0 ] && V="$V (CHECKS-NOT-FIRING $mbad)"
say "RESULT $V"
echo "LOGSHA256 $(sha256sum < "$LOG" | cut -c1-64)" >> "$LOG"
echo "log: $LOG"
