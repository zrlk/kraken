#!/bin/sh

date
LITMUSOPTS="${@:-$LITMUSOPTS}"
SLEEP=0
if [ ! -f MP+caspal-arr+caspal-rd.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/lse2/open/MP+caspal-arr+caspal-rd.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+caspal-arr+caspal-rd
"CASPAL (0,0)->(1,2) on two 8-byte array elements vs a failing CASPAL (comparand (5,5)) used as a pair read: CASP is single-copy atomic at 128 bits, so the read is never torn"

{
 uint64_t t[2]={0,0};
 0:X4=t; uint64_t 0:X0=0; uint64_t 0:X1=0;
 1:X4=t; uint64_t 1:X6=0; uint64_t 1:X7=0;
}
 P0                      | P1                      ;
 MOV X0,#0               | MOV X6,#5               ;
 MOV X1,#0               | MOV X7,#5               ;
 MOV X2,#1               | MOV X8,#6               ;
 MOV X3,#2               | MOV X9,#6               ;
 CASPAL X0,X1,X2,X3,[X4] | CASPAL X6,X7,X8,X9,[X4] ;

exists (1:X6=1 /\ 1:X7=0 \/ 1:X6=0 /\ 1:X7=2)
Generated assembler
EOF
cat MP+caspal-arr+caspal-rd.t
$KIT_WRAP ./MP+caspal-arr+caspal-rd.exe -q $LITMUSOPTS || echo "KIT: MP+caspal-arr+caspal-rd.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+caspal-arr+ldp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/lse2/open/MP+caspal-arr+ldp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+caspal-arr+ldp
"CASPAL (0,0)->(1,2) on two 8-byte array elements vs LDP: on FEAT_LSE2 hardware both are 16-byte single-copy atomic (aligned), so no torn read"

{
 uint64_t t[2]={0,0};
 0:X4=t; uint64_t 0:X0=0; uint64_t 0:X1=0;
 1:X4=t; uint64_t 1:X7=0; uint64_t 1:X8=0;
}
 P0                      | P1             ;
 MOV X0,#0               | LDP X7,X8,[X4] ;
 MOV X1,#0               |                ;
 MOV X2,#1               |                ;
 MOV X3,#2               |                ;
 CASPAL X0,X1,X2,X3,[X4] |                ;

exists (1:X7=1 /\ 1:X8=0 \/ 1:X7=0 /\ 1:X8=2)
Generated assembler
EOF
cat MP+caspal-arr+ldp.t
$KIT_WRAP ./MP+caspal-arr+ldp.exe -q $LITMUSOPTS || echo "KIT: MP+caspal-arr+ldp.exe exit status $?"
fi
sleep $SLEEP

cat <<'EOF'
Revision exported, version 7.58
Command line: litmus7 -mach ../stress/cfg/arm64-second.cfg -o ../stress/arm64-second/src/corpus_lowering_aarch64_lse2_open corpus/lowering/aarch64/lse2/open/MP+caspal-arr+caspal-rd.litmus corpus/lowering/aarch64/lse2/open/MP+caspal-arr+ldp.litmus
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
