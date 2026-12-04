#!/bin/sh

date
LITMUSOPTS="${@:-$LITMUSOPTS}"
SLEEP=0
if [ ! -f GOneCaspSingle.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64-wide/GOneCaspSingle.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 GOneCaspSingle

{
 uint64_t x[2]={0,0};
 0:X14=y; 0:X15=x;
 1:X14=x; 1:X15=y;
}
 P0                       | P1              ;
 LDR W6,[X14]             | LDP X6,X7,[X14] ;
 MOV W8,#1                | MOV W8,#1       ;
 STR W8,[X15]             | STR W8,[X15]    ;
 MOV X2,#0                |                 ;
 MOV X3,#0                |                 ;
 MOV X12,#1               |                 ;
 MOV X13,#1               |                 ;
 CASP X2,X3,X12,X13,[X15] |                 ;

exists (0:X6=1 /\ 1:X6=1 /\ 1:X7=0)
Generated assembler
EOF
cat GOneCaspSingle.t
$KIT_WRAP ./GOneCaspSingle.exe -q $LITMUSOPTS || echo "KIT: GOneCaspSingle.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LBdmbldstp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64-wide/LBdmbldstp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LBdmbldstp

{
 uint64_t x[2]={0,0};
 uint64_t y[2]={0,0};
 0:X14=x; 0:X15=y;
 1:X14=y; 1:X15=x;
}
 P0                | P1                ;
 LDP X6,X7,[X14]   | LDP X6,X7,[X14]   ;
 DMB LD            | DMB LD            ;
 MOV X12,#1        | MOV X12,#1        ;
 MOV X13,#1        | MOV X13,#1        ;
 STP X12,X13,[X15] | STP X12,X13,[X15] ;

exists (0:X6=1 /\ 1:X6=1)
Generated assembler
EOF
cat LBdmbldstp.t
$KIT_WRAP ./LBdmbldstp.exe -q $LITMUSOPTS || echo "KIT: LBdmbldstp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LBdmbldstpone.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64-wide/LBdmbldstpone.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LBdmbldstpone

{
 uint64_t x[2]={0,0};
 uint64_t y[2]={0,0};
 0:X14=x; 0:X15=y;
 1:X14=y; 1:X15=x;
}
 P0                | P1                ;
 LDP X6,X7,[X14]   | LDP X6,X7,[X14]   ;
 DMB LD            | MOV X12,#1        ;
 MOV X12,#1        | MOV X13,#1        ;
 MOV X13,#1        | STP X12,X13,[X15] ;
 STP X12,X13,[X15] |                   ;

exists (0:X6=1 /\ 1:X6=1)
Generated assembler
EOF
cat LBdmbldstpone.t
$KIT_WRAP ./LBdmbldstpone.exe -q $LITMUSOPTS || echo "KIT: LBdmbldstpone.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LBdmbldstpstr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64-wide/LBdmbldstpstr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LBdmbldstpstr

{
 uint64_t x[2]={0,0};
 uint64_t y[2]={0,0};
 0:X14=x; 0:X15=y;
 1:X14=y; 1:X15=x;
}
 P0                | P1           ;
 LDP X6,X7,[X14]   | LDR W7,[X14] ;
 DMB LD            | MOV W8,#1    ;
 MOV X12,#1        | STR W8,[X15] ;
 MOV X13,#1        |              ;
 STP X12,X13,[X15] |              ;

exists (0:X6=1 /\ 1:X7=1)
Generated assembler
EOF
cat LBdmbldstpstr.t
$KIT_WRAP ./LBdmbldstpstr.exe -q $LITMUSOPTS || echo "KIT: LBdmbldstpstr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LBldpstp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64-wide/LBldpstp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LBldpstp

{
 uint64_t x[2]={0,0};
 uint64_t y[2]={0,0};
 0:X14=x; 0:X15=y;
 1:X14=y; 1:X15=x;
}
 P0                | P1                ;
 LDP X6,X7,[X14]   | LDP X6,X7,[X14]   ;
 MOV X12,#1        | MOV X12,#1        ;
 MOV X13,#1        | MOV X13,#1        ;
 STP X12,X13,[X15] | STP X12,X13,[X15] ;

exists (0:X6=1 /\ 1:X6=1)
Generated assembler
EOF
cat LBldpstp.t
$KIT_WRAP ./LBldpstp.exe -q $LITMUSOPTS || echo "KIT: LBldpstp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LBldrstp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64-wide/LBldrstp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LBldrstp

{
 uint64_t y[2]={0,0};
 uint64_t x[2]={0,0};
 0:X14=x; 0:X15=y;
 1:X14=y; 1:X15=x;
}
 P0                | P1                ;
 LDR W6,[X14]      | LDR W7,[X14]      ;
 MOV X12,#1        | MOV X12,#1        ;
 MOV X13,#1        | MOV X13,#1        ;
 STP X12,X13,[X15] | STP X12,X13,[X15] ;

exists (0:X6=1 /\ 1:X7=1)
Generated assembler
EOF
cat LBldrstp.t
$KIT_WRAP ./LBldrstp.exe -q $LITMUSOPTS || echo "KIT: LBldrstp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LBldrstpstr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64-wide/LBldrstpstr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LBldrstpstr

{
 uint64_t z[2]={0,0};
 0:X14=x; 0:X15=z;
 1:X14=z; 1:X15=x;
}
 P0                | P1           ;
 LDR W6,[X14]      | LDR W7,[X14] ;
 MOV X12,#1        | MOV W8,#1    ;
 MOV X13,#1        | STR W8,[X15] ;
 STP X12,X13,[X15] |              ;

exists (0:X6=1 /\ 1:X7=1)
Generated assembler
EOF
cat LBldrstpstr.t
$KIT_WRAP ./LBldrstpstr.exe -q $LITMUSOPTS || echo "KIT: LBldrstpstr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MPcaspdmbldstp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64-wide/MPcaspdmbldstp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MPcaspdmbldstp

{
 uint64_t x[2]={0,0};
 uint64_t y[2]={0,0};
 0:X14=x; 0:X15=y;
 1:X14=y; 1:X15=x;
}
 P0                       | P1              ;
 MOV X2,#0                | LDP X6,X7,[X14] ;
 MOV X3,#0                | DMB SY          ;
 MOV X12,#1               | LDR W5,[X15]    ;
 MOV X13,#1               |                 ;
 CASP X2,X3,X12,X13,[X14] |                 ;
 DMB LD                   |                 ;
 MOV X12,#1               |                 ;
 MOV X13,#1               |                 ;
 STP X12,X13,[X15]        |                 ;

exists (1:X6=1 /\ 1:X5=0)
Generated assembler
EOF
cat MPcaspdmbldstp.t
$KIT_WRAP ./MPcaspdmbldstp.exe -q $LITMUSOPTS || echo "KIT: MPcaspdmbldstp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MPstrdmbldstp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64-wide/MPstrdmbldstp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MPstrdmbldstp

{
 uint64_t z[2]={0,0};
 0:X14=x; 0:X15=z;
 1:X14=z; 1:X15=x;
}
 P0                | P1              ;
 MOV W8,#1         | LDP X6,X7,[X14] ;
 STR W8,[X14]      | DMB SY          ;
 DMB LD            | LDR W5,[X15]    ;
 MOV X12,#1        |                 ;
 MOV X13,#1        |                 ;
 STP X12,X13,[X15] |                 ;

exists (1:X6=1 /\ 1:X5=0)
Generated assembler
EOF
cat MPstrdmbldstp.t
$KIT_WRAP ./MPstrdmbldstp.exe -q $LITMUSOPTS || echo "KIT: MPstrdmbldstp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MPstrdmbldstr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64-wide/MPstrdmbldstr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MPstrdmbldstr

{
 0:X14=x; 0:X15=z;
 1:X14=z; 1:X15=x;
}
 P0           | P1           ;
 MOV W8,#1    | LDR W6,[X14] ;
 STR W8,[X14] | DMB SY       ;
 DMB LD       | LDR W5,[X15] ;
 MOV W8,#1    |              ;
 STR W8,[X15] |              ;

exists (1:X6=1 /\ 1:X5=0)
Generated assembler
EOF
cat MPstrdmbldstr.t
$KIT_WRAP ./MPstrdmbldstr.exe -q $LITMUSOPTS || echo "KIT: MPstrdmbldstr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MPstrisbstr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64-wide/MPstrisbstr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MPstrisbstr

{
 0:X14=x; 0:X15=z;
 1:X14=z; 1:X15=x;
}
 P0           | P1           ;
 MOV W8,#1    | LDR W6,[X14] ;
 STR W8,[X14] | DMB SY       ;
 ISB          | LDR W5,[X15] ;
 MOV W8,#1    |              ;
 STR W8,[X15] |              ;

exists (1:X6=1 /\ 1:X5=0)
Generated assembler
EOF
cat MPstrisbstr.t
$KIT_WRAP ./MPstrisbstr.exe -q $LITMUSOPTS || echo "KIT: MPstrisbstr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MPstrstp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64-wide/MPstrstp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MPstrstp

{
 uint64_t z[2]={0,0};
 0:X14=x; 0:X15=z;
 1:X14=z; 1:X15=x;
}
 P0                | P1              ;
 MOV W8,#1         | LDP X6,X7,[X14] ;
 STR W8,[X14]      | DMB SY          ;
 MOV X12,#1        | LDR W5,[X15]    ;
 MOV X13,#1        |                 ;
 STP X12,X13,[X15] |                 ;

exists (1:X6=1 /\ 1:X5=0)
Generated assembler
EOF
cat MPstrstp.t
$KIT_WRAP ./MPstrstp.exe -q $LITMUSOPTS || echo "KIT: MPstrstp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MPswpdmbldstr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64-wide/MPswpdmbldstr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MPswpdmbldstr

{
 0:X14=x; 0:X15=z;
 1:X14=z; 1:X15=x;
}
 P0               | P1           ;
 MOV W11,#1       | LDR W6,[X14] ;
 SWP W11,W2,[X14] | DMB SY       ;
 DMB LD           | LDR W5,[X15] ;
 MOV W8,#1        |              ;
 STR W8,[X15]     |              ;

exists (1:X6=1 /\ 1:X5=0)
Generated assembler
EOF
cat MPswpdmbldstr.t
$KIT_WRAP ./MPswpdmbldstr.exe -q $LITMUSOPTS || echo "KIT: MPswpdmbldstr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WideOrderedRead.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64-wide/WideOrderedRead.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WideOrderedRead

{
 uint64_t x[2]={0,0};
 0:X14=x;
 1:X14=x; 1:X15=x;
}
 P0                | P1              ;
 MOV X12,#1        | LDR W6,[X14,#8] ;
 MOV X13,#1        | DMB SY          ;
 STP X12,X13,[X14] | LDR W7,[X15]    ;

exists (1:X6=1 /\ 1:X7=0)
Generated assembler
EOF
cat WideOrderedRead.t
$KIT_WRAP ./WideOrderedRead.exe -q $LITMUSOPTS || echo "KIT: WideOrderedRead.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WideOrderedReadSwapped.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64-wide/WideOrderedReadSwapped.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WideOrderedReadSwapped

{
 uint64_t x[2]={0,0};
 0:X14=x;
 1:X14=x; 1:X15=x;
}
 P0                | P1              ;
 MOV X12,#1        | LDR W6,[X14]    ;
 MOV X13,#1        | DMB SY          ;
 STP X12,X13,[X14] | LDR W7,[X15,#8] ;

exists (1:X6=1 /\ 1:X7=0)
Generated assembler
EOF
cat WideOrderedReadSwapped.t
$KIT_WRAP ./WideOrderedReadSwapped.exe -q $LITMUSOPTS || echo "KIT: WideOrderedReadSwapped.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WidePairRead.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64-wide/WidePairRead.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WidePairRead

{
 uint64_t x[2]={0,0};
 0:X14=x;
 1:X14=x;
}
 P0                | P1              ;
 MOV X12,#1        | LDP X4,X5,[X14] ;
 MOV X13,#1        |                 ;
 STP X12,X13,[X14] |                 ;

exists (1:X4=1 /\ 1:X5=0)
Generated assembler
EOF
cat WidePairRead.t
$KIT_WRAP ./WidePairRead.exe -q $LITMUSOPTS || echo "KIT: WidePairRead.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WidePairReadSwapped.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64-wide/WidePairReadSwapped.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WidePairReadSwapped

{
 uint64_t x[2]={0,0};
 0:X14=x;
 1:X14=x;
}
 P0                | P1              ;
 MOV X12,#1        | LDP X4,X5,[X14] ;
 MOV X13,#1        |                 ;
 STP X12,X13,[X14] |                 ;

exists (1:X4=0 /\ 1:X5=1)
Generated assembler
EOF
cat WidePairReadSwapped.t
$KIT_WRAP ./WidePairReadSwapped.exe -q $LITMUSOPTS || echo "KIT: WidePairReadSwapped.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WidePlainPairRead.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64-wide/WidePlainPairRead.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WidePlainPairRead

{
 uint64_t x[2]={0,0};
 0:X14=x; 0:X15=x;
 1:X14=x;
}
 P0              | P1              ;
 MOV W8,#1       | LDP X4,X5,[X14] ;
 STR W8,[X14]    |                 ;
 MOV W8,#1       |                 ;
 STR W8,[X15,#8] |                 ;

exists (1:X4=0 /\ 1:X5=1)
Generated assembler
EOF
cat WidePlainPairRead.t
$KIT_WRAP ./WidePlainPairRead.exe -q $LITMUSOPTS || echo "KIT: WidePlainPairRead.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WideStoreSolo.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64-wide/WideStoreSolo.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WideStoreSolo

{
 uint64_t x[2]={0,0};
 0:X14=x;
}
 P0                ;
 MOV X12,#1        ;
 MOV X13,#1        ;
 STP X12,X13,[X14] ;

exists (x[0]=1 /\ x[1]=1)
Generated assembler
EOF
cat WideStoreSolo.t
$KIT_WRAP ./WideStoreSolo.exe -q $LITMUSOPTS || echo "KIT: WideStoreSolo.exe exit status $?"
fi
sleep $SLEEP

cat <<'EOF'
Revision exported, version 7.58
Command line: litmus7 -mach ../stress/cfg/arm64-second.cfg -o ../stress/arm64-second/src/weakcore_aarch64-wide weakcore/aarch64-wide/GOneCaspSingle.litmus weakcore/aarch64-wide/LBdmbldstp.litmus weakcore/aarch64-wide/LBdmbldstpone.litmus weakcore/aarch64-wide/LBdmbldstpstr.litmus weakcore/aarch64-wide/LBldpstp.litmus weakcore/aarch64-wide/LBldrstp.litmus weakcore/aarch64-wide/LBldrstpstr.litmus weakcore/aarch64-wide/MPcaspdmbldstp.litmus weakcore/aarch64-wide/MPstrdmbldstp.litmus weakcore/aarch64-wide/MPstrdmbldstr.litmus weakcore/aarch64-wide/MPstrisbstr.litmus weakcore/aarch64-wide/MPstrstp.litmus weakcore/aarch64-wide/MPswpdmbldstr.litmus weakcore/aarch64-wide/WideOrderedRead.litmus weakcore/aarch64-wide/WideOrderedReadSwapped.litmus weakcore/aarch64-wide/WidePairRead.litmus weakcore/aarch64-wide/WidePairReadSwapped.litmus weakcore/aarch64-wide/WidePlainPairRead.litmus weakcore/aarch64-wide/WideStoreSolo.litmus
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
