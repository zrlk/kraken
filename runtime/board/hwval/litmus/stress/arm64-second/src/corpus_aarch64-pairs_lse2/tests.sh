#!/bin/sh

date
LITMUSOPTS="${@:-$LITMUSOPTS}"
SLEEP=0
if [ ! -f CoRR+stp-i128.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/lse2/CoRR+stp-i128.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CoRR+stp-i128
"FEAT_LSE2: two aligned 16-byte STPs to one location: the reader's two LDPs see whole values in coherence order"

{
 __int128 x=0;
 0:X5=x;
 1:X5=x; uint64_t 1:X2=0; uint64_t 1:X3=0; uint64_t 1:X6=0; uint64_t 1:X7=0;
}
 P0             | P1             ;
 MOV X0,#1      | LDP X2,X3,[X5] ;
 MOV X1,#1      | LDP X6,X7,[X5] ;
 STP X0,X1,[X5] |                ;
 MOV X0,#2      |                ;
 MOV X1,#2      |                ;
 STP X0,X1,[X5] |                ;

exists (1:X2=2 /\ 1:X6=1)
Generated assembler
EOF
cat CoRR+stp-i128.t
$KIT_WRAP ./CoRR+stp-i128.exe -q $LITMUSOPTS || echo "KIT: CoRR+stp-i128.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+stp+ldp-arr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/lse2/MP+stp+ldp-arr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+stp+ldp-arr
"FEAT_LSE2 control: on two 8-byte array elements (no 16-byte location) STP and LDP stay two accesses, so torn reads remain"

{
 uint64_t t[2]={0,0};
 0:X5=t;
 1:X5=t; uint64_t 1:X2=0; uint64_t 1:X3=0;
}
 P0             | P1             ;
 MOV X0,#1      | LDP X2,X3,[X5] ;
 MOV X1,#2      |                ;
 STP X0,X1,[X5] |                ;

exists (1:X2=1 /\ 1:X3=0 \/ 1:X2=0 /\ 1:X3=2)
Generated assembler
EOF
cat MP+stp+ldp-arr.t
$KIT_WRAP ./MP+stp+ldp-arr.exe -q $LITMUSOPTS || echo "KIT: MP+stp+ldp-arr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+stp+ldp-i128.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/lse2/MP+stp+ldp-i128.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+stp+ldp-i128
"FEAT_LSE2: an aligned 16-byte STP and LDP of a 16-byte location are single-copy atomic, so the reader sees both halves or neither"

{
 __int128 x=0;
 0:X5=x;
 1:X5=x; uint64_t 1:X2=0; uint64_t 1:X3=0;
}
 P0             | P1             ;
 MOV X0,#1      | LDP X2,X3,[X5] ;
 MOV X1,#2      |                ;
 STP X0,X1,[X5] |                ;

exists (1:X2=1 /\ 1:X3=0 \/ 1:X2=0 /\ 1:X3=2)
Generated assembler
EOF
cat MP+stp+ldp-i128.t
$KIT_WRAP ./MP+stp+ldp-i128.exe -q $LITMUSOPTS || echo "KIT: MP+stp+ldp-i128.exe exit status $?"
fi
sleep $SLEEP

cat <<'EOF'
Revision exported, version 7.58
Command line: litmus7 -mach ../stress/cfg/arm64-second.cfg -o ../stress/arm64-second/src/corpus_aarch64-pairs_lse2 corpus/aarch64-pairs/lse2/CoRR+stp-i128.litmus corpus/aarch64-pairs/lse2/MP+stp+ldp-arr.litmus corpus/aarch64-pairs/lse2/MP+stp+ldp-i128.litmus
Parameters
#define SIZE_OF_TEST 5000
#define NUMBER_OF_RUN 200
#define AVAIL 0
#define STRIDE 1
#define MAX_LOOP 0
/* gcc options: -D_GNU_SOURCE -Wall -std=gnu99 -O2 -march=armv8.4-a -Wno-error=int-conversion -Wno-error=incompatible-pointer-types -pthread */
/* barrier: userfence */
/* launch: changing */
/* affinity: incr1 */
/* memory: indirect */
/* stride: 1 */
/* safer: write */
/* preload: random */
/* speedcheck: no */
/* alloc: dynamic */
/* proc used: 0 */
EOF
sed '2q;d' comp.sh
echo "LITMUSOPTS=$LITMUSOPTS"
date
