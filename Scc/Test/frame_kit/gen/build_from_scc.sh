#!/usr/bin/env bash
# Builds the frame G1 kit v2 from Scc/Test at 01f48f30 with the already-built scc (how s/ was made).
# Usage: build.sh OUTDIR
set -eu
OUT=$1; WT=${WT:?set WT to a checkout of commit 01f48f30 with .lake/build/bin/scc built}; G=$WT/Scc/Test/g1; SCC=$WT/.lake/build/bin/scc
SRC=$(cd "$(dirname "$0")" && pwd)
. "$WT/Scc/Test/a64link.sh"
COMMIT=${COMMIT:-01f48f30}   # WT: Scc/Test of 01f48f30 plus the built scc (md5 9da60517, unchanged since 54220081)
rm -rf "$OUT"; mkdir -p "$OUT"/{bin/g1,bin/storm,bin/storm2,bin/mut,expect}; cd "$OUT"
W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
ASM=${ASM:-}   # if set, every generated .s is kept there (for the HE-4/HF scan)
keep() { [ -z "$ASM" ] || { mkdir -p "$ASM"; cp "$1" "$ASM/"; }; }
# shellcheck disable=SC2046  # a64_flags and srcs2 print word lists on purpose
link() { keep "$1"; $A64_CC $(a64_flags 0) -Wl,--build-id=none -o "$2" "$1"; }
sccb() { "$SCC" --arch arm $2 -o "$3" "$1"; }
declare -A SET=([g1_casidx]="2 3 4" [g1_ring]="3 4 5" [g1_mbox]="2 3 4 5" [g1_rewire]="3 4 5")
printf '# kind\tbin\texpect\tstderr\truns\tcas\tdataset\tthreads\tbytes\n' > expect.tsv
# G1 suite
for src in "$G"/*.w; do
  t=$(basename "$src" .w); code=0; runs=1; se=-
  [ -f "$G/$t.code" ] && code=$(cat "$G/$t.code"); [ -f "$G/$t.runs" ] && runs=$(cat "$G/$t.runs")
  [ -f "$G/$t.stderr" ] && { cp "$G/$t.stderr" "expect/$t.stderr"; se=$t.stderr; }
  cas=0; ds=-; [ -n "${SET[$t]:-}" ] && { cas=1; ds=$(echo ${SET[$t]} | tr ' ' ,); }
  for mode in plain lvb; do
    f=; [ $mode = lvb ] && f="--gc lvb --lvb-force"
    sccb "$src" "$f" "$W/$t.$mode.s"; link "$W/$t.$mode.s" "bin/g1/$t.$mode"
    printf 'g1\t%s\t%s\t%s\t%s\t%s\t%s\t-\t-\n' "g1/$t.$mode" "$code" "$se" "$runs" "$cas" "$ds" >> expect.tsv
  done
done
# Storm (as storm.sh: config + common.w + variant)
MIB=48
cfg() { local total=$(( $1 * $2 ))
  printf 'def cfgThreads(u : Unit) : U64 =\n  let x = cvt U64 %s\n  ret x\n\n' "$1"
  printf 'def cfgUnits(u : Unit) : U64 =\n  let x = cvt U64 %s\n  ret x\n\n' "$2"
  printf 'def cfgTotal(u : Unit) : U64 =\n  let x = cvt U64 %s\n  ret x\n\n' "$total"
  printf 'def cfgLive(u : Unit) : U64 =\n  let x = cvt U64 %s\n  ret x\n\n' "$3"; }
storm() { # label variant T live expect [units]
  local units=${6:-$(( MIB * 1048576 / 16 / $3 ))}
  cp "$G/storm/storm_garbage.w" /dev/null
  for mode in plain lvb; do
    local f=; [ $mode = lvb ] && f="--gc lvb --lvb-force"
    local n="$1_t$3_$mode"
    { cfg "$3" "$units" "$4"; cat "$G/storm/common.w" "$G/storm/$2.w"; } > "$W/$n.w"
    sccb "$W/$n.w" "$f" "$W/$n.s"; link "$W/$n.s" "bin/storm/$n"
    local se=-; [ "$5" = 101 ] && se=heap.stderr
    printf 'storm\t%s\t%s\t%s\t10\t0\t-\t%s\t%s\n' "storm/$n" "$5" "$se" "$3" "$(( units * $3 * 16 ))" >> expect.tsv
  done; }
echo 'scc: abort: out of heap or threads' > expect/heap.stderr
for t in 1 2 5 8; do
  storm base storm_garbage $t 0 0 0
  storm garbage storm_garbage $t 0 0
  for l in 10 30 50; do storm live$l storm_live $t $l 0; done
  storm large storm_large $t 0 0
  storm base4x storm_garbage $((4*t)) 0 0 0
  storm over30 storm_live $((4*t)) 30 0
done
storm controlA storm_garbage 4 0 101 $(( 77 * 1048576 / 16 / 4 ))
# Storm programs V1-V4 of Scc/Test/storm (as its storm.sh: 10 cfg defs + common.w [+ live.w] + variant).
# expect.tsv column 10 is the sr: metadata label:epoch:ctl:at_bytes for the log's recorder summary.
cfg2() { local nv
  for nv in "cfgThreads $1" "cfgUnits $2" "cfgTotal $(( $1 * $2 ))" "cfgLive $3" "cfgLife $4" \
            "cfgShape $5" "cfgEpochs $6" "cfgWalkEvery 4096" "cfgWalkLen 64" "cfgLargeMax $7"; do
    set -- $nv; printf 'def %s(u : Unit) : U64 =\n  let x = cvt U64 %s\n  ret x\n\n' "$1" "$2"; done; }
S2=$WT/Scc/Test/storm
srcs2() { case "$1" in v2_live|v2x_shared) echo "$S2/common.w $S2/live.w $S2/$1.w" ;; *) echo "$S2/common.w $S2/$1.w" ;; esac; }
per2() { echo $(( 48 * 1048576 / 16 / $1 )); }
storm2() { # label variant T expect units live life shape [ctl [at]]
  local label=$1 var=$2 t=$3 exp=$4 units=$5 live=$6 life=$7 shape=$8 ctl=${9:-none} at=${10:-0} mode
  local lmax=$(( units / 16 )); [ "$lmax" -gt 1048576 ] && lmax=1048576
  local epw=0; [ "$live" -gt 0 ] && epw=$(( (units - units * live / 100) / 8 ))
  for mode in plain lvb; do
    local f=; [ $mode = lvb ] && f="--gc lvb --lvb-force"
    local n="${label}_t${t}_$mode"
    # shellcheck disable=SC2046
    { cfg2 "$t" "$units" "$live" "$life" "$shape" 8 "$lmax"; cat $(srcs2 "$var"); } > "$W/s2_$n.w"
    sccb "$W/s2_$n.w" "$f" "$W/s2_$n.s"; link "$W/s2_$n.s" "bin/storm2/$n"
    local se=-; [ "$exp" = 101 ] && se=heap.stderr
    printf 'storm2\t%s\t%s\t%s\t3\t0\t-\t%s\t%s\t%s\n' "storm2/$n" "$exp" "$se" "$t" "$(( units * t * 16 ))" "$label:$epw:$ctl:$at" >> expect.tsv
  done; }
for t in 1 2 5 8; do   # the core groups of the 12-04 map: x4 1, a520 2, a720 5, all 8
  u=$(per2 $t)
  storm2 base v1_garbage $t 0 0 0 0 0
  storm2 v1 v1_garbage $t 0 "$u" 0 0 0
  storm2 v2-30-geo-rnd v2_live $t 0 "$u" 30 2 0
  storm2 v2x-30 v2x_shared $t 0 "$u" 30 2 0
  storm2 v3 v3_large $t 0 "$u" 0 0 0
done
# --full only: V2's 17 other combinations at T = 8, and V4 (2x, 8x, 32x threads on the 8 CPUs).
u=$(per2 8); ln=(one forever geo); sn=(rnd clu)
for live in 10 30 50; do for life in 0 1 2; do for shape in 0 1; do
  [ "$live$life$shape" = 3020 ] && continue
  storm2 "v2-$live-${ln[$life]}-${sn[$shape]}" v2_live 8 0 "$u" "$live" "$life" "$shape"
done; done; done
for t in 16 64 256; do u=$(per2 $t)
  storm2 base v1_garbage $t 0 0 0 0 0
  storm2 v4-v1 v1_garbage $t 0 "$u" 0 0 0
  storm2 v4-v2-30 v2_live $t 0 "$u" 30 2 0
done
# Control A: exactly heapBytes/16 units fit (0); one small object more aborts (101 + the heap message).
cells=$(( 67108864 / 16 ))
storm2 ctlA-fit v1_garbage 1 0 $(( cells - 9 )) 0 0 0 Afit
storm2 ctlA-over v1_garbage 1 101 $(( cells - 9 + 3 )) 0 0 0 A 67108864
storm2 ctlA-fit v1_garbage 4 0 $(( (cells - 48) / 4 )) 0 0 0 Afit
storm2 ctlA-over v1_garbage 4 101 $(( (cells - 48) / 4 + 1 )) 0 0 0 A 67108864
# Mutants of the cas programs and of Scc/Test/storm (from mutants.py), with the storm baselines.
python3 "$SRC/mkmut2.py" "$G/mutants.py" "$W" > "$W/mut.list"
while IFS=$'\t' read -r kind name exp; do
  sccb "$W/$name.w" "" "$W/$name.s"; link "$W/$name.s" "bin/mut/$name"
  se=-; [ "$exp" = 101 ] && [ "$kind" = mutbase ] && se=heap.stderr
  cas=1; case $name in sbase_*|m*_S_*) cas=0 ;; esac
  printf '%s\t%s\t%s\t%s\t1\t%s\t-\t-\t-\n' "$kind" "mut/$name" "$exp" "$se" "$cas" >> expect.tsv
done < "$W/mut.list"
# Dropped write: the program's chosen casal becomes ldar (reports success when old==expected, stores nothing)
declare -A DSITE=([g1_casidx]=1 [g1_mbox]=1 [g1_rewire]=1 [g1_ring]=1)
for p in g1_casidx g1_mbox g1_rewire g1_ring; do
  sccb "$G/$p.w" "" "$W/$p.dw.s"
  awk -v k="${DSITE[$p]}" '$1=="casal"{n++; if(n==k){sub(/casal[ \t]+x9, x11, \[x10\]/,"ldar x9, [x10]"); hit=1}} {print} END{if(!hit) exit 3}' "$W/$p.dw.s" > "$W/${p}_dropw.s"
  link "$W/${p}_dropw.s" "bin/mut/${p}_dropw"
  printf 'mut\t%s\t%s\t-\t1\t1\t-\t-\t-\n' "mut/${p}_dropw" "$(echo ${SET[$p]} | tr ' ' ,),124" >> expect.tsv
done
cp "$SRC/frame_run.sh" "$SRC/README.txt" .; chmod +x frame_run.sh
{ echo "# source sy-g1 $COMMIT; scc md5 $(md5sum < "$SCC" | cut -c1-32); clang $(clang --version | head -1 | awk '{print $4}')"
  for s in "$G"/*.w "$G"/storm/*.w "$S2"/*.w; do echo "# src $(md5sum "$s" | cut -c1-32) ${s#$WT/}"; done
  find . -type f ! -name MANIFEST.sha256 | sort | xargs sha256sum; } > MANIFEST.sha256
echo "built $(awk '!/^#/' expect.tsv | wc -l) binaries into $OUT"
