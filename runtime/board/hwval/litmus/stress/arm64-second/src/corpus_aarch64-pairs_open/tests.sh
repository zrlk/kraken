#!/bin/sh

date
LITMUSOPTS="${@:-$LITMUSOPTS}"
SLEEP=0
if [ ! -f LB+data-stxp-arr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/open/LB+data-stxp-arr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-stxp-arr
"STXP of a value read from x, on two array elements (a true data dependency): herd reads the data register with read_reg_ord and allows LB, which needs the stored value before the load that produces it; Kraken's Promising machine certifies promises without value speculation and forbids it (open issue)"

{
 uint64_t t[2]={0,0};
 uint64_t x=0;
 0:X5=t; 0:X1=x; uint64_t 0:X0=0;
 1:X5=t; 1:X1=x; uint64_t 1:X2=0;
}
 P0                 | P1          ;
 LDR X0,[X1]        | LDR X2,[X5] ;
 LDXP X6,X7,[X5]    | DMB SY      ;
 STXP W8,X0,X0,[X5] | MOV X4,#1   ;
                    | STR X4,[X1] ;

exists (0:X0=1 /\ 1:X2=1)
Generated assembler
EOF
cat LB+data-stxp-arr.t
$KIT_WRAP ./LB+data-stxp-arr.exe -q $LITMUSOPTS || echo "KIT: LB+data-stxp-arr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-stxp-i128.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/open/LB+data-stxp-i128.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-stxp-i128
"STXP of a value read from x, on one 16-byte location (a true data dependency): herd reads the data register with read_reg_ord and allows LB, which needs the stored value before the load that produces it; Kraken's Promising machine certifies promises without value speculation and forbids it (open issue)"

{
 __int128 f=0;
 uint64_t x=0;
 0:X5=f; 0:X1=x; uint64_t 0:X0=0;
 1:X5=f; 1:X1=x; uint64_t 1:X2=0; uint64_t 1:X3=0;
}
 P0                 | P1              ;
 LDR X0,[X1]        | LDXP X2,X3,[X5] ;
 LDXP X6,X7,[X5]    | DMB SY          ;
 STXP W8,X0,X0,[X5] | MOV X4,#1       ;
                    | STR X4,[X1]     ;

exists (0:X0=1 /\ 1:X2=1)
Generated assembler
EOF
cat LB+data-stxp-i128.t
$KIT_WRAP ./LB+data-stxp-i128.exe -q $LITMUSOPTS || echo "KIT: LB+data-stxp-i128.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-stxpw-i64.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/open/LB+data-stxpw-i64.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-stxpw-i64
"STXP of two W registers read from x, on one 8-byte location (a true data dependency): herd reads the data register with read_reg_ord and allows LB, which needs the stored value before the load that produces it; Kraken's Promising machine certifies promises without value speculation and forbids it (open issue)"

{
 uint64_t f=0;
 int x=0;
 0:X5=f; 0:X1=x; int 0:X0=0;
 1:X5=f; 1:X1=x; uint64_t 1:X2=0;
}
 P0                 | P1          ;
 LDR W0,[X1]        | LDR X2,[X5] ;
 LDXP W6,W7,[X5]    | DMB SY      ;
 STXP W8,W0,W0,[X5] | MOV W4,#1   ;
                    | STR W4,[X1] ;

exists (0:X0=1 /\ 1:X2=4294967297)
Generated assembler
EOF
cat LB+data-stxpw-i64.t
$KIT_WRAP ./LB+data-stxpw-i64.exe -q $LITMUSOPTS || echo "KIT: LB+data-stxpw-i64.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-stxr-ok.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/open/LB+data-stxr-ok.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-stxr-ok
"STXR of a value read from x, the STXR succeeding (a true data dependency): herd reads the data register with read_reg_ord and allows LB, which needs the stored value before the load that produces it; Kraken's Promising machine certifies promises without value speculation and forbids it (open issue)"

{
 uint64_t f=0;
 uint64_t x=0;
 0:X5=f; 0:X1=x; uint64_t 0:X0=0;
 1:X5=f; 1:X1=x; uint64_t 1:X2=0;
}
 P0              | P1          ;
 LDR X0,[X1]     | LDR X2,[X5] ;
 LDXR X6,[X5]    | DMB SY      ;
 STXR W8,X0,[X5] | MOV X4,#1   ;
                 | STR X4,[X1] ;

exists (0:X0=1 /\ 1:X2=1 /\ 0:X8=0)
Generated assembler
EOF
cat LB+data-stxr-ok.t
$KIT_WRAP ./LB+data-stxr-ok.exe -q $LITMUSOPTS || echo "KIT: LB+data-stxr-ok.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data-stxr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64-pairs/open/LB+data-stxr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data-stxr
"STXR of a value read from x (a true data dependency): herd reads the data register with read_reg_ord and allows LB, which needs the stored value before the load that produces it; Kraken's Promising machine certifies promises without value speculation and forbids it (open issue)"

{
 uint64_t f=0;
 uint64_t x=0;
 0:X5=f; 0:X1=x; uint64_t 0:X0=0;
 1:X5=f; 1:X1=x; uint64_t 1:X2=0;
}
 P0              | P1           ;
 LDR X0,[X1]     | LDXR X2,[X5] ;
 LDXR X6,[X5]    | DMB SY       ;
 STXR W8,X0,[X5] | MOV X4,#1    ;
                 | STR X4,[X1]  ;

exists (0:X0=1 /\ 1:X2=1)
Generated assembler
EOF
cat LB+data-stxr.t
$KIT_WRAP ./LB+data-stxr.exe -q $LITMUSOPTS || echo "KIT: LB+data-stxr.exe exit status $?"
fi
sleep $SLEEP

cat <<'EOF'
Revision exported, version 7.58
Command line: litmus7 -mach ../stress/cfg/arm64-second.cfg -o ../stress/arm64-second/src/corpus_aarch64-pairs_open corpus/aarch64-pairs/open/LB+data-stxp-arr.litmus corpus/aarch64-pairs/open/LB+data-stxp-i128.litmus corpus/aarch64-pairs/open/LB+data-stxpw-i64.litmus corpus/aarch64-pairs/open/LB+data-stxr-ok.litmus corpus/aarch64-pairs/open/LB+data-stxr.litmus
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
