#!/bin/sh

date
LITMUSOPTS="${@:-$LITMUSOPTS}"
SLEEP=0
if [ ! -f MP+dmb+rfi-acq.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64-acq/MP+dmb+rfi-acq.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb+rfi-acq

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#1   | MOV W0,#2    ;
 STR W0,[X1] | STR W0,[X3]  ;
 DMB SY      | LDAR W4,[X3] ;
 MOV W2,#1   | LDR W2,[X1]  ;
 STR W2,[X3] |              ;

exists ([y]=2 /\ 1:X4=2 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb+rfi-acq.t
$KIT_WRAP ./MP+dmb+rfi-acq.exe -q $LITMUSOPTS || echo "KIT: MP+dmb+rfi-acq.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+rfi-acq+dmb.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64-acq/SB+rfi-acq+dmb.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+rfi-acq+dmb

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0           | P1          ;
 MOV W0,#1    | MOV W0,#1   ;
 STR W0,[X1]  | STR W0,[X3] ;
 LDAR W4,[X1] | DMB SY      ;
 LDR W2,[X3]  | LDR W2,[X1] ;

exists (0:X4=1 /\ 0:X2=0 /\ 1:X2=0)
Generated assembler
EOF
cat SB+rfi-acq+dmb.t
$KIT_WRAP ./SB+rfi-acq+dmb.exe -q $LITMUSOPTS || echo "KIT: SB+rfi-acq+dmb.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+rel+cas+acq.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64-acq/WRC+rel+cas+acq.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+rel+cas+acq

{
 0:X1=x; 0:X3=w;
 1:X3=w;
 2:X1=x; 2:X3=w;
}
 P0           | P1             | P2           ;
 MOV W0,#2    | MOV W4,#1      | LDAR W0,[X3] ;
 STR W0,[X1]  | MOV W5,#2      | LDR W2,[X1]  ;
 MOV W2,#1    | CAS W4,W5,[X3] |              ;
 STLR W2,[X3] |                |              ;

exists (1:X4=1 /\ 2:X0=2 /\ 2:X2=0)
Generated assembler
EOF
cat WRC+rel+cas+acq.t
$KIT_WRAP ./WRC+rel+cas+acq.exe -q $LITMUSOPTS || echo "KIT: WRC+rel+cas+acq.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+rel+casa+acq.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64-acq/WRC+rel+casa+acq.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+rel+casa+acq

{
 0:X1=x; 0:X3=w;
 1:X3=w;
 2:X1=x; 2:X3=w;
}
 P0           | P1              | P2           ;
 MOV W0,#2    | MOV W4,#1       | LDAR W0,[X3] ;
 STR W0,[X1]  | MOV W5,#2       | LDR W2,[X1]  ;
 MOV W2,#1    | CASA W4,W5,[X3] |              ;
 STLR W2,[X3] |                 |              ;

exists (1:X4=1 /\ 2:X0=2 /\ 2:X2=0)
Generated assembler
EOF
cat WRC+rel+casa+acq.t
$KIT_WRAP ./WRC+rel+casa+acq.exe -q $LITMUSOPTS || echo "KIT: WRC+rel+casa+acq.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+rel+casal+acq.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64-acq/WRC+rel+casal+acq.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+rel+casal+acq

{
 0:X1=x; 0:X3=w;
 1:X3=w;
 2:X1=x; 2:X3=w;
}
 P0           | P1               | P2           ;
 MOV W0,#2    | MOV W4,#1        | LDAR W0,[X3] ;
 STR W0,[X1]  | MOV W5,#2        | LDR W2,[X1]  ;
 MOV W2,#1    | CASAL W4,W5,[X3] |              ;
 STLR W2,[X3] |                  |              ;

exists (1:X4=1 /\ 2:X0=2 /\ 2:X2=0)
Generated assembler
EOF
cat WRC+rel+casal+acq.t
$KIT_WRAP ./WRC+rel+casal+acq.exe -q $LITMUSOPTS || echo "KIT: WRC+rel+casal+acq.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+rel+ldst+acq.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64-acq/WRC+rel+ldst+acq.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+rel+ldst+acq

{
 0:X1=x; 0:X3=w;
 1:X3=w;
 2:X1=x; 2:X3=w;
}
 P0           | P1          | P2           ;
 MOV W0,#2    | LDR W4,[X3] | LDAR W0,[X3] ;
 STR W0,[X1]  | MOV W5,#2   | LDR W2,[X1]  ;
 MOV W2,#1    | STR W5,[X3] |              ;
 STLR W2,[X3] |             |              ;

exists (1:X4=1 /\ 2:X0=2 /\ 2:X2=0)
Generated assembler
EOF
cat WRC+rel+ldst+acq.t
$KIT_WRAP ./WRC+rel+ldst+acq.exe -q $LITMUSOPTS || echo "KIT: WRC+rel+ldst+acq.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+rel+st+acq.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64-acq/WRC+rel+st+acq.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+rel+st+acq

{
 0:X1=x; 0:X3=w;
 1:X3=w;
 2:X1=x; 2:X3=w;
}
 P0           | P1          | P2           ;
 MOV W0,#2    | MOV W5,#2   | LDAR W0,[X3] ;
 STR W0,[X1]  | STR W5,[X3] | LDR W2,[X1]  ;
 MOV W2,#1    |             |              ;
 STLR W2,[X3] |             |              ;

exists ([w]=2 /\ 2:X0=2 /\ 2:X2=0)
Generated assembler
EOF
cat WRC+rel+st+acq.t
$KIT_WRAP ./WRC+rel+st+acq.exe -q $LITMUSOPTS || echo "KIT: WRC+rel+st+acq.exe exit status $?"
fi
sleep $SLEEP

cat <<'EOF'
Revision exported, version 7.58
Command line: litmus7 -mach ../stress/cfg/arm64-second.cfg -o ../stress/arm64-second/src/weakcore_aarch64-acq weakcore/aarch64-acq/MP+dmb+rfi-acq.litmus weakcore/aarch64-acq/SB+rfi-acq+dmb.litmus weakcore/aarch64-acq/WRC+rel+cas+acq.litmus weakcore/aarch64-acq/WRC+rel+casa+acq.litmus weakcore/aarch64-acq/WRC+rel+casal+acq.litmus weakcore/aarch64-acq/WRC+rel+ldst+acq.litmus weakcore/aarch64-acq/WRC+rel+st+acq.litmus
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
