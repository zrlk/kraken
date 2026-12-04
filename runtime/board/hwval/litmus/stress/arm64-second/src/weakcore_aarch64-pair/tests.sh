#!/bin/sh

date
LITMUSOPTS="${@:-$LITMUSOPTS}"
SLEEP=0
if [ ! -f CASPAtomic.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64-pair/CASPAtomic.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CASPAtomic

{
 uint64_t x[2]={0,0};
 0:X14=x;
 1:X14=x;
}
 P0                       | P1                       ;
 MOV X2,#0                | MOV X2,#0                ;
 MOV X3,#0                | MOV X3,#0                ;
 MOV X12,#1               | MOV X12,#2               ;
 MOV X13,#1               | MOV X13,#2               ;
 CASP X2,X3,X12,X13,[X14] | CASP X2,X3,X12,X13,[X14] ;

exists (0:X2=0 /\ 0:X3=0 /\ 1:X2=0 /\ 1:X3=0)
Generated assembler
EOF
cat CASPAtomic.t
$KIT_WRAP ./CASPAtomic.exe -q $LITMUSOPTS || echo "KIT: CASPAtomic.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CASPFulfilSingles.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64-pair/CASPFulfilSingles.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CASPFulfilSingles

{
 uint64_t x[2]={0,0};
 0:X14=x; 0:X15=x;
 1:X14=x; 1:X15=x;
}
 P0                       | P1              ;
 MOV X2,#0                | LDR W6,[X14]    ;
 MOV X3,#0                | DMB SY          ;
 MOV X12,#1               | LDR W7,[X15,#8] ;
 MOV X13,#1               |                 ;
 CASP X2,X3,X12,X13,[X14] |                 ;
 DMB SY                   |                 ;
 MOV W8,#1                |                 ;
 STR W8,[X14]             |                 ;
 MOV W8,#1                |                 ;
 STR W8,[X15,#8]          |                 ;

exists (0:X2=0 /\ 0:X3=0 /\ 1:X6=1 /\ 1:X7=0)
Generated assembler
EOF
cat CASPFulfilSingles.t
$KIT_WRAP ./CASPFulfilSingles.exe -q $LITMUSOPTS || echo "KIT: CASPFulfilSingles.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CASPOrderedRead.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64-pair/CASPOrderedRead.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CASPOrderedRead

{
 uint64_t x[2]={0,0};
 0:X14=x;
 1:X14=x; 1:X15=x;
}
 P0                       | P1              ;
 MOV X2,#0                | LDR W6,[X14,#8] ;
 MOV X3,#0                | DMB SY          ;
 MOV X12,#1               | LDR W7,[X15]    ;
 MOV X13,#1               |                 ;
 CASP X2,X3,X12,X13,[X14] |                 ;

exists (1:X6=1 /\ 1:X7=0)
Generated assembler
EOF
cat CASPOrderedRead.t
$KIT_WRAP ./CASPOrderedRead.exe -q $LITMUSOPTS || echo "KIT: CASPOrderedRead.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CASPOrderedReadSwapped.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64-pair/CASPOrderedReadSwapped.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CASPOrderedReadSwapped

{
 uint64_t x[2]={0,0};
 0:X14=x;
 1:X14=x; 1:X15=x;
}
 P0                       | P1              ;
 MOV X2,#0                | LDR W6,[X14]    ;
 MOV X3,#0                | DMB SY          ;
 MOV X12,#1               | LDR W7,[X15,#8] ;
 MOV X13,#1               |                 ;
 CASP X2,X3,X12,X13,[X14] |                 ;

exists (1:X6=1 /\ 1:X7=0)
Generated assembler
EOF
cat CASPOrderedReadSwapped.t
$KIT_WRAP ./CASPOrderedReadSwapped.exe -q $LITMUSOPTS || echo "KIT: CASPOrderedReadSwapped.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CASPReadTear.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64-pair/CASPReadTear.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CASPReadTear

{
 uint64_t x[2]={0,0};
 0:X14=x;
 1:X14=x;
}
 P0                       | P1                       ;
 MOV X2,#0                | MOV X2,#0                ;
 MOV X3,#0                | MOV X3,#0                ;
 MOV X12,#1               | MOV X12,#2               ;
 MOV X13,#1               | MOV X13,#2               ;
 CASP X2,X3,X12,X13,[X14] | CASP X2,X3,X12,X13,[X14] ;

exists (0:X2=0 /\ 0:X3=2)
Generated assembler
EOF
cat CASPReadTear.t
$KIT_WRAP ./CASPReadTear.exe -q $LITMUSOPTS || echo "KIT: CASPReadTear.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CASPSolo.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64-pair/CASPSolo.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CASPSolo

{
 uint64_t x[2]={0,0};
 0:X14=x;
}
 P0                       ;
 MOV X2,#0                ;
 MOV X3,#0                ;
 MOV X12,#1               ;
 MOV X13,#1               ;
 CASP X2,X3,X12,X13,[X14] ;

exists (0:X2=0 /\ 0:X3=0)
Generated assembler
EOF
cat CASPSolo.t
$KIT_WRAP ./CASPSolo.exe -q $LITMUSOPTS || echo "KIT: CASPSolo.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CASPWritePartial.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64-pair/CASPWritePartial.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CASPWritePartial

{
 uint64_t x[2]={0,0};
 0:X14=x;
 1:X14=x;
}
 P0                       | P1                       ;
 MOV X2,#0                | MOV X2,#0                ;
 MOV X3,#0                | MOV X3,#0                ;
 MOV X12,#1               | MOV X12,#2               ;
 MOV X13,#1               | MOV X13,#2               ;
 CASP X2,X3,X12,X13,[X14] | CASP X2,X3,X12,X13,[X14] ;

exists (x[0]=1 /\ x[1]=0)
Generated assembler
EOF
cat CASPWritePartial.t
$KIT_WRAP ./CASPWritePartial.exe -q $LITMUSOPTS || echo "KIT: CASPWritePartial.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CASPWriteSolo.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64-pair/CASPWriteSolo.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CASPWriteSolo

{
 uint64_t x[2]={0,0};
 0:X14=x;
}
 P0                       ;
 MOV X2,#0                ;
 MOV X3,#0                ;
 MOV X12,#1               ;
 MOV X13,#1               ;
 CASP X2,X3,X12,X13,[X14] ;

exists (x[0]=1 /\ x[1]=1)
Generated assembler
EOF
cat CASPWriteSolo.t
$KIT_WRAP ./CASPWriteSolo.exe -q $LITMUSOPTS || echo "KIT: CASPWriteSolo.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CASPWriteTear.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64-pair/CASPWriteTear.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CASPWriteTear

{
 uint64_t x[2]={0,0};
 0:X14=x;
 1:X14=x;
}
 P0                       | P1                       ;
 MOV X2,#0                | MOV X2,#0                ;
 MOV X3,#0                | MOV X3,#0                ;
 MOV X12,#1               | MOV X12,#2               ;
 MOV X13,#1               | MOV X13,#2               ;
 CASP X2,X3,X12,X13,[X14] | CASP X2,X3,X12,X13,[X14] ;

exists (x[0]=1 /\ x[1]=2)
Generated assembler
EOF
cat CASPWriteTear.t
$KIT_WRAP ./CASPWriteTear.exe -q $LITMUSOPTS || echo "KIT: CASPWriteTear.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+casp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64-pair/LB+casp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+casp

{
 uint64_t y[2]={0,0};
 uint64_t x[2]={0,0};
 0:X14=x; 0:X15=y;
 1:X14=y; 1:X15=x;
}
 P0                       | P1                       ;
 LDR W6,[X14]             | LDR W7,[X14]             ;
 MOV X2,#0                | MOV X2,#0                ;
 MOV X3,#0                | MOV X3,#0                ;
 MOV X12,#1               | MOV X12,#1               ;
 MOV X13,#1               | MOV X13,#1               ;
 CASP X2,X3,X12,X13,[X15] | CASP X2,X3,X12,X13,[X15] ;

exists (0:X6=1 /\ 1:X7=1)
Generated assembler
EOF
cat LB+casp.t
$KIT_WRAP ./LB+casp.exe -q $LITMUSOPTS || echo "KIT: LB+casp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+caspdata+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64-pair/WRC+caspdata+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+caspdata+addr

{
 uint64_t y[2]={0,0};
 0:X14=x;
 1:X14=x; 1:X15=y;
 2:X14=y; 2:X15=x;
}
 P0           | P1                       | P2                  ;
 MOV W8,#1    | LDR W4,[X14]             | LDR W0,[X14]        ;
 STR W8,[X14] | MOV X2,#0                | EOR W8,W0,W0        ;
              | MOV X3,#0                | ADD X10,X15,W8,SXTW ;
              | MOV X12,X4               | LDR W1,[X10]        ;
              | MOV X13,X4               |                     ;
              | CASP X2,X3,X12,X13,[X15] |                     ;

exists (1:X4=1 /\ 2:X0=1 /\ 2:X1=0)
Generated assembler
EOF
cat WRC+caspdata+addr.t
$KIT_WRAP ./WRC+caspdata+addr.exe -q $LITMUSOPTS || echo "KIT: WRC+caspdata+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+caspdata+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64-pair/WRC+caspdata+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+caspdata+po

{
 uint64_t y[2]={0,0};
 0:X14=x;
 1:X14=x; 1:X15=y;
 2:X14=y; 2:X15=x;
}
 P0           | P1                       | P2           ;
 MOV W8,#1    | LDR W4,[X14]             | LDR W0,[X14] ;
 STR W8,[X14] | MOV X2,#0                | LDR W1,[X15] ;
              | MOV X3,#0                |              ;
              | MOV X12,X4               |              ;
              | MOV X13,X4               |              ;
              | CASP X2,X3,X12,X13,[X15] |              ;

exists (1:X4=1 /\ 2:X0=1 /\ 2:X1=0)
Generated assembler
EOF
cat WRC+caspdata+po.t
$KIT_WRAP ./WRC+caspdata+po.exe -q $LITMUSOPTS || echo "KIT: WRC+caspdata+po.exe exit status $?"
fi
sleep $SLEEP

cat <<'EOF'
Revision exported, version 7.58
Command line: litmus7 -mach ../stress/cfg/arm64-second.cfg -o ../stress/arm64-second/src/weakcore_aarch64-pair weakcore/aarch64-pair/CASPAtomic.litmus weakcore/aarch64-pair/CASPFulfilSingles.litmus weakcore/aarch64-pair/CASPOrderedRead.litmus weakcore/aarch64-pair/CASPOrderedReadSwapped.litmus weakcore/aarch64-pair/CASPReadTear.litmus weakcore/aarch64-pair/CASPSolo.litmus weakcore/aarch64-pair/CASPWritePartial.litmus weakcore/aarch64-pair/CASPWriteSolo.litmus weakcore/aarch64-pair/CASPWriteTear.litmus weakcore/aarch64-pair/LB+casp.litmus weakcore/aarch64-pair/WRC+caspdata+addr.litmus weakcore/aarch64-pair/WRC+caspdata+po.litmus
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
