#!/bin/sh

date
LITMUSOPTS="${@:-$LITMUSOPTS}"
SLEEP=0
if [ ! -f MP+dmb.st+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for probe/wb/MP+dmb.st+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.st+addr

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1                  ;
 MOV W0,#1   | LDR W0,[X3]         ;
 STR W0,[X1] | EOR W2,W0,W0        ;
 DMB ST      | LDR W4,[X1,W2,SXTW] ;
 MOV W2,#1   |                     ;
 STR W2,[X3] |                     ;

exists (1:X0=1 /\ 1:X4=0)
Generated assembler
EOF
cat MP+dmb.st+addr.t
$KIT_WRAP ./MP+dmb.st+addr.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.st+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.st+ldr-wb.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for probe/wb/MP+dmb.st+ldr-wb.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.st+ldr-wb
"the write-back of the reader's load base (LDR X0,[X2],#0), then an address computed from that base"

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y; 1:X3=z; 1:X6=x;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2],#0 ;
 STR X9,[X1] | SUB X7,X2,X2   ;
 DMB ST      | LDR X5,[X6,X7] ;
 STR X9,[X2] |                ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+dmb.st+ldr-wb.t
$KIT_WRAP ./MP+dmb.st+ldr-wb.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.st+ldr-wb.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.st+str-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for probe/wb/MP+dmb.st+str-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.st+str-po
"Control for MP+dmb.st+wb: the same store without write-back (no dependency: allowed)"

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y; 1:X3=z; 1:X6=x;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | STR X0,[X3]    ;
 DMB ST      | SUB X7,X3,X3   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+dmb.st+str-po.t
$KIT_WRAP ./MP+dmb.st+str-po.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.st+str-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.st+wb.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for probe/wb/MP+dmb.st+wb.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.st+wb

{
 int64_t x=0;
 int64_t y=0;
 int64_t z=0;
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y; 1:X3=z; 1:X6=x;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | STR X0,[X3],#0 ;
 DMB ST      | SUB X7,X3,X3   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+dmb.st+wb.t
$KIT_WRAP ./MP+dmb.st+wb.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.st+wb.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.st+wb8.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for probe/wb/MP+dmb.st+wb8.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.st+wb8
"MP+dmb.st+wb with a non-zero post-index (STR X0,[X3],#8)"

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y; 1:X3=z; 1:X6=x;
}
 P0          | P1             ;
 MOV X9,#1   | LDR X0,[X2]    ;
 STR X9,[X1] | STR X0,[X3],#8 ;
 DMB ST      | SUB X7,X3,X3   ;
 STR X9,[X2] | LDR X5,[X6,X7] ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+dmb.st+wb8.t
$KIT_WRAP ./MP+dmb.st+wb8.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.st+wb8.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.st+wbpre.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for probe/wb/MP+dmb.st+wbpre.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.st+wbpre
"MP+dmb.st+wb with a pre-index write-back (STR X0,[X3,#0]!)"

{
 int64_t x=0;
 int64_t y=0;
 int64_t z[2]={0,0};
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y; 1:X3=z; 1:X6=x;
}
 P0          | P1              ;
 MOV X9,#1   | LDR X0,[X2]     ;
 STR X9,[X1] | STR X0,[X3,#0]! ;
 DMB ST      | SUB X7,X3,X3    ;
 STR X9,[X2] | LDR X5,[X6,X7]  ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+dmb.st+wbpre.t
$KIT_WRAP ./MP+dmb.st+wbpre.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.st+wbpre.exe exit status $?"
fi
sleep $SLEEP

cat <<'EOF'
Revision exported, version 7.58
Command line: litmus7 -mach ../stress/cfg/arm64-second.cfg -o ../stress/arm64-second/src/probe_wb probe/wb/MP+dmb.st+addr.litmus probe/wb/MP+dmb.st+ldr-wb.litmus probe/wb/MP+dmb.st+str-po.litmus probe/wb/MP+dmb.st+wb.litmus probe/wb/MP+dmb.st+wb8.litmus probe/wb/MP+dmb.st+wbpre.litmus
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
