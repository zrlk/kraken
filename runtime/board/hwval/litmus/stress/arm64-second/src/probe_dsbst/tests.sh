#!/bin/sh

date
LITMUSOPTS="${@:-$LITMUSOPTS}"
SLEEP=0
if [ ! -f MP+dmb.st+dsb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for probe/dsbst/MP+dmb.st+dsb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.st+dsb.ld

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X3] ;
 STR W0,[X1] | DSB LD      ;
 DMB ST      | LDR W2,[X1] ;
 MOV W2,#1   |             ;
 STR W2,[X3] |             ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.st+dsb.ld.t
$KIT_WRAP ./MP+dmb.st+dsb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.st+dsb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.st+wb.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for probe/dsbst/MP+dmb.st+wb.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f R+dmb.st+dsb.st.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for probe/dsbst/R+dmb.st+dsb.st.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.st+dsb.st

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X3] ;
 DMB ST      | DSB ST      ;
 MOV W2,#1   | LDR W2,[X1] ;
 STR W2,[X3] |             ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+dmb.st+dsb.st.t
$KIT_WRAP ./R+dmb.st+dsb.st.exe -q $LITMUSOPTS || echo "KIT: R+dmb.st+dsb.st.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dsb.sts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for probe/dsbst/R+dsb.sts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dsb.sts

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X3] ;
 DSB ST      | DSB ST      ;
 MOV W2,#1   | LDR W2,[X1] ;
 STR W2,[X3] |             ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+dsb.sts.t
$KIT_WRAP ./R+dsb.sts.exe -q $LITMUSOPTS || echo "KIT: R+dsb.sts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dsb.lds.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for probe/dsbst/SB+dsb.lds.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dsb.lds

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X2] ;
 DSB LD      | DSB LD      ;
 LDR W3,[X2] | LDR W3,[X1] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dsb.lds.t
$KIT_WRAP ./SB+dsb.lds.exe -q $LITMUSOPTS || echo "KIT: SB+dsb.lds.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dsb.st+dsb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for probe/dsbst/SB+dsb.st+dsb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dsb.st+dsb.sy

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X2] ;
 DSB ST      | DSB SY      ;
 LDR W3,[X2] | LDR W3,[X1] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dsb.st+dsb.sy.t
$KIT_WRAP ./SB+dsb.st+dsb.sy.exe -q $LITMUSOPTS || echo "KIT: SB+dsb.st+dsb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dsb.sts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for probe/dsbst/SB+dsb.sts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dsb.sts

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X2] ;
 DSB ST      | DSB ST      ;
 LDR W3,[X2] | LDR W3,[X1] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dsb.sts.t
$KIT_WRAP ./SB+dsb.sts.exe -q $LITMUSOPTS || echo "KIT: SB+dsb.sts.exe exit status $?"
fi
sleep $SLEEP

cat <<'EOF'
Revision exported, version 7.58
Command line: litmus7 -mach ../stress/cfg/arm64-second.cfg -o ../stress/arm64-second/src/probe_dsbst probe/dsbst/MP+dmb.st+dsb.ld.litmus probe/dsbst/MP+dmb.st+wb.litmus probe/dsbst/R+dmb.st+dsb.st.litmus probe/dsbst/R+dsb.sts.litmus probe/dsbst/SB+dsb.lds.litmus probe/dsbst/SB+dsb.st+dsb.sy.litmus probe/dsbst/SB+dsb.sts.litmus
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
