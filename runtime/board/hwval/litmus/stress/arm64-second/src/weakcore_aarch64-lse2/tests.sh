#!/bin/sh

date
LITMUSOPTS="${@:-$LITMUSOPTS}"
SLEEP=0
if [ ! -f I-ldp-stp-swapped.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64-lse2/I-ldp-stp-swapped.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 I-ldp-stp-swapped

{
 uint64_t x[2]={0,0};
 0:X14=x;
 1:X14=x;
}
 P0              | P1              ;
 MOV X2,#1       | LDP X4,X5,[X14] ;
 MOV X3,#1       |                 ;
 STP X2,X3,[X14] |                 ;

exists (1:X4=0 /\ 1:X5=1)
Generated assembler
EOF
cat I-ldp-stp-swapped.t
$KIT_WRAP ./I-ldp-stp-swapped.exe -q $LITMUSOPTS || echo "KIT: I-ldp-stp-swapped.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f I-ldp-stp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64-lse2/I-ldp-stp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 I-ldp-stp

{
 uint64_t x[2]={0,0};
 0:X14=x;
 1:X14=x;
}
 P0              | P1              ;
 MOV X2,#1       | LDP X4,X5,[X14] ;
 MOV X3,#1       |                 ;
 STP X2,X3,[X14] |                 ;

exists (1:X4=1 /\ 1:X5=0)
Generated assembler
EOF
cat I-ldp-stp.t
$KIT_WRAP ./I-ldp-stp.exe -q $LITMUSOPTS || echo "KIT: I-ldp-stp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f J-plain-str-tear.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64-lse2/J-plain-str-tear.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 J-plain-str-tear

{
 uint64_t x[2]={0,0};
 0:X14=x;
 1:X14=x;
}
 P0              | P1              ;
 MOV X2,#1       | LDP X4,X5,[X14] ;
 MOV X3,#1       |                 ;
 STR X2,[X14]    |                 ;
 STR X3,[X14,#8] |                 ;

exists (1:X4=0 /\ 1:X5=1)
Generated assembler
EOF
cat J-plain-str-tear.t
$KIT_WRAP ./J-plain-str-tear.exe -q $LITMUSOPTS || echo "KIT: J-plain-str-tear.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f K-ldp-stp-sep.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64-lse2/K-ldp-stp-sep.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 K-ldp-stp-sep

{
 uint64_t x[2]={0,0};
 0:X14=x;
 1:X14=x;
}
 P0              | P1              ;
 MOV X2,#1       | LDR X4,[X14,#8] ;
 MOV X3,#1       | DMB SY          ;
 STP X2,X3,[X14] | LDR X5,[X14]    ;

exists (1:X4=1 /\ 1:X5=0)
Generated assembler
EOF
cat K-ldp-stp-sep.t
$KIT_WRAP ./K-ldp-stp-sep.exe -q $LITMUSOPTS || echo "KIT: K-ldp-stp-sep.exe exit status $?"
fi
sleep $SLEEP

cat <<'EOF'
Revision exported, version 7.58
Command line: litmus7 -mach ../stress/cfg/arm64-second.cfg -o ../stress/arm64-second/src/weakcore_aarch64-lse2 weakcore/aarch64-lse2/I-ldp-stp-swapped.litmus weakcore/aarch64-lse2/I-ldp-stp.litmus weakcore/aarch64-lse2/J-plain-str-tear.litmus weakcore/aarch64-lse2/K-ldp-stp-sep.litmus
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
