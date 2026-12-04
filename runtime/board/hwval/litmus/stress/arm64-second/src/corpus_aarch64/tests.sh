#!/bin/sh

date
LITMUSOPTS="${@:-$LITMUSOPTS}"
SLEEP=0
if [ ! -f 2+2W+dmb.sy+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/2+2W+dmb.sy+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.sy+po
"DMB.SYdWW Wse PodWW Wse"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1          ;
 MOV W0,#2   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB SY      | MOV W2,#1   ;
 MOV W2,#1   | STR W2,[X3] ;
 STR W2,[X3] |             ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+dmb.sy+po.t
$KIT_WRAP ./2+2W+dmb.sy+po.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.sy+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dmb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/2+2W+dmb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.sys
"DMB.SYdWW Wse DMB.SYdWW Wse"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1          ;
 MOV W0,#2   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB SY      | DMB SY      ;
 MOV W2,#1   | MOV W2,#1   ;
 STR W2,[X3] | STR W2,[X3] ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+dmb.sys.t
$KIT_WRAP ./2+2W+dmb.sys.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.sys.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/2+2W.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W
"PodWW Wse PodWW Wse"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1          ;
 MOV W0,#2   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 MOV W2,#1   | MOV W2,#1   ;
 STR W2,[X3] | STR W2,[X3] ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W.t
$KIT_WRAP ./2+2W.exe -q $LITMUSOPTS || echo "KIT: 2+2W.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CAS+data1.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/CAS+data1.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CAS+data1

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0           | P1             ;
 NOP          | LDR W0,[X1]    ;
 NOP          | MOV W5,W0      ;
 NOP          | MOV W6,#1      ;
 MOV W0,#1    | CAS W0,W6,[X1] ;
 STR W0,[X3]  | STR W4,[X3]    ;
 STLR W0,[X1] | NOP            ;

exists (1:X5=1 /\ [y]=1)
Generated assembler
EOF
cat CAS+data1.t
$KIT_WRAP ./CAS+data1.exe -q $LITMUSOPTS || echo "KIT: CAS+data1.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CAS+data2.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/CAS+data2.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CAS+data2

{
 [z]=1;
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y; 1:X8=z;
}
 P0           | P1                  ;
 NOP          | LDR W0,[X1]         ;
 NOP          | MOV W5,W0           ;
 MOV W0,#1    | CAS W0,W6,[X8]      ;
 STR W0,[X3]  | LDR W0,[X8]         ;
 STLR W0,[X1] | EOR W0,W0,W0        ;
 NOP          | LDR W4,[X3,W0,SXTW] ;

exists (1:X5=1 /\ 1:X4=0)
Generated assembler
EOF
cat CAS+data2.t
$KIT_WRAP ./CAS+data2.exe -q $LITMUSOPTS || echo "KIT: CAS+data2.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+BEQ4.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/LB+BEQ4.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+BEQ4

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0           | P1          ;
 LDR W0,[X3]  | LDR W0,[X1] ;
 MOV W2,#1    | CMP W0,#0   ;
 STLR W2,[X1] | B.EQ over   ;
              | over:       ;
              | MOV W4,#1   ;
              | STR W4,[X3] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+BEQ4.t
$KIT_WRAP ./LB+BEQ4.exe -q $LITMUSOPTS || echo "KIT: LB+BEQ4.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+CAS-rfi-ctrl+DMBSY.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/LB+CAS-rfi-ctrl+DMBSY.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+CAS-rfi-ctrl+DMBSY

{
 0:X0=x; 0:X5=y;
 1:X1=y; 1:X3=x;
}
 P0             | P1          ;
 MOV W1,#1      | LDR W0,[X1] ;
 MOV W2,#2      | DMB SY      ;
 CAS W1,W2,[X0] | MOV W2,#1   ;
 LDR W3,[X0]    | STR W2,[X3] ;
 CBNZ W3,LC00   |             ;
 LC00:          |             ;
 MOV W4,#1      |             ;
 STR W4,[X5]    |             ;

exists ([x]=2 /\ 0:X1=1 /\ 0:X3=2 /\ 1:X0=1)
Generated assembler
EOF
cat LB+CAS-rfi-ctrl+DMBSY.t
$KIT_WRAP ./LB+CAS-rfi-ctrl+DMBSY.exe -q $LITMUSOPTS || echo "KIT: LB+CAS-rfi-ctrl+DMBSY.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+CSEL4.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/LB+CSEL4.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+CSEL4

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0           | P1               ;
 LDR W0,[X3]  | LDR W0,[X1]      ;
 MOV W2,#1    | CMP W0,#0        ;
 STLR W2,[X1] | CSEL W0,W0,W0,EQ ;
              | MOV W4,#1        ;
              | STR W4,[X3]      ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+CSEL4.t
$KIT_WRAP ./LB+CSEL4.exe -q $LITMUSOPTS || echo "KIT: LB+CSEL4.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.sy+data-amo.swp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/LB+dmb.sy+data-amo.swp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.sy+data-amo.swp

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0             | P1          ;
 LDR W1,[X0]    | LDR W1,[X3] ;
 EOR W2,W1,W1   | DMB SY      ;
 ADD W4,W2,#1   | MOV W2,#1   ;
 SWP W4,W5,[X3] | STR W2,[X0] ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+dmb.sy+data-amo.swp.t
$KIT_WRAP ./LB+dmb.sy+data-amo.swp.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.sy+data-amo.swp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.sy+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/LB+dmb.sy+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.sy+po
"DMB.SYdRW Rfe PodRW Rfe"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1          ;
 LDR W0,[X1] | LDR W0,[X1] ;
 DMB SY      | MOV W2,#1   ;
 MOV W2,#1   | STR W2,[X3] ;
 STR W2,[X3] |             ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+dmb.sy+po.t
$KIT_WRAP ./LB+dmb.sy+po.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.sy+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/LB+dmb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.sys
"DMB.SYdRW Rfe DMB.SYdRW Rfe"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1          ;
 LDR W0,[X1] | LDR W0,[X1] ;
 DMB SY      | DMB SY      ;
 MOV W2,#1   | MOV W2,#1   ;
 STR W2,[X3] | STR W2,[X3] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+dmb.sys.t
$KIT_WRAP ./LB+dmb.sys.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.sys.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+rel+BEQ.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/LB+rel+BEQ.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+rel+BEQ

{
 0:X5=x; 0:X4=y;
 1:X4=y; 1:X5=x;
}
 P0           | P1          ;
 LDR W0,[X5]  | LDR W3,[X4] ;
 MOV W2,#1    | CMP W0,#1   ;
 STLR W2,[X4] | MOV W1,W1   ;
              | B.EQ over   ;
              | MOV W1,W3   ;
              | over:       ;
              | MOV W8,#7   ;
              | STR W8,[X5] ;

exists (0:X0=7 /\ 1:X3=1)
Generated assembler
EOF
cat LB+rel+BEQ.t
$KIT_WRAP ./LB+rel+BEQ.exe -q $LITMUSOPTS || echo "KIT: LB+rel+BEQ.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+rel+BEQ2.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/LB+rel+BEQ2.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+rel+BEQ2

{
 0:X5=x; 0:X4=y;
 1:X4=y; 1:X5=x;
}
 P0           | P1          ;
 LDR W0,[X5]  | LDR W3,[X4] ;
 MOV W2,#1    | CMP W0,#1   ;
 STLR W2,[X4] | MOV W1,#7   ;
              | B.EQ over   ;
              | MOV W1,W3   ;
              | over:       ;
              | MOV W8,#7   ;
              | STR W1,[X5] ;

exists (0:X0=1 /\ 1:X3=1)
Generated assembler
EOF
cat LB+rel+BEQ2.t
$KIT_WRAP ./LB+rel+BEQ2.exe -q $LITMUSOPTS || echo "KIT: LB+rel+BEQ2.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+rel+BEQ3.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/LB+rel+BEQ3.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+rel+BEQ3

{
 0:X5=x; 0:X4=y;
 1:X4=y; 1:X5=x;
}
 P0           | P1          ;
 LDR W0,[X5]  | LDR W3,[X4] ;
 MOV W2,#1    | CMP W0,#0   ;
 STLR W2,[X4] | MOV W1,#7   ;
              | B.EQ over   ;
              | MOV W1,W3   ;
              | over:       ;
              | MOV W8,#7   ;
              | STR W1,[X5] ;

exists (0:X0=7 /\ 1:X3=1)
Generated assembler
EOF
cat LB+rel+BEQ3.t
$KIT_WRAP ./LB+rel+BEQ3.exe -q $LITMUSOPTS || echo "KIT: LB+rel+BEQ3.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+rel+CAS.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/LB+rel+CAS.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+rel+CAS

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0           | P1              ;
 MOV W9,#1    | MOV W4,#1       ;
 LDR W0,[X3]  | LDR W5,[X1]     ;
 STLR W9,[X1] | AND W10,W5,#2   ;
              | CAS W10,W4,[X3] ;

exists (1:X5=1 /\ 0:X0=1)
Generated assembler
EOF
cat LB+rel+CAS.t
$KIT_WRAP ./LB+rel+CAS.exe -q $LITMUSOPTS || echo "KIT: LB+rel+CAS.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+rel+CSEL.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/LB+rel+CSEL.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+rel+CSEL

{
 0:X5=x; 0:X4=y;
 1:X4=y; 1:X5=x;
}
 P0           | P1               ;
 LDR W0,[X5]  | LDR W3,[X4]      ;
 MOV W2,#1    | CMP W0,#0        ;
 STLR W2,[X4] | MOV W1,#7        ;
              | CSEL W1,W1,W3,EQ ;
              | STR W1,[X5]      ;

exists (0:X0=7 /\ 1:X3=1)
Generated assembler
EOF
cat LB+rel+CSEL.t
$KIT_WRAP ./LB+rel+CSEL.exe -q $LITMUSOPTS || echo "KIT: LB+rel+CSEL.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+rel+CSEL2.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/LB+rel+CSEL2.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+rel+CSEL2

{
 0:X5=x; 0:X4=y;
 1:X4=y; 1:X5=x;
}
 P0           | P1               ;
 LDR W0,[X5]  | LDR W3,[X4]      ;
 MOV W2,#1    | CMP W0,#1        ;
 STLR W2,[X4] | CSEL W1,W1,W3,EQ ;
              | MOV W8,#7        ;
              | STR W8,[X5]      ;

exists (0:X0=7 /\ 1:X3=1)
Generated assembler
EOF
cat LB+rel+CSEL2.t
$KIT_WRAP ./LB+rel+CSEL2.exe -q $LITMUSOPTS || echo "KIT: LB+rel+CSEL2.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+rel+CSEL3.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/LB+rel+CSEL3.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+rel+CSEL3

{
 0:X5=x; 0:X4=y;
 1:X4=y; 1:X5=x;
}
 P0           | P1               ;
 LDR W0,[X5]  | LDR W3,[X4]      ;
 MOV W2,#1    | CMP W0,#0        ;
 STLR W2,[X4] | CSEL W1,W1,W3,EQ ;
              | MOV W8,#7        ;
              | STR W8,[X5]      ;

exists (0:X0=7 /\ 1:X3=1)
Generated assembler
EOF
cat LB+rel+CSEL3.t
$KIT_WRAP ./LB+rel+CSEL3.exe -q $LITMUSOPTS || echo "KIT: LB+rel+CSEL3.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/LB.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB
"PodRW Rfe PodRW Rfe"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1          ;
 LDR W0,[X1] | LDR W0,[X1] ;
 MOV W2,#1   | MOV W2,#1   ;
 STR W2,[X3] | STR W2,[X3] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB.t
$KIT_WRAP ./LB.exe -q $LITMUSOPTS || echo "KIT: LB.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+CAS-rfi-ctrl+acq.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/MP+CAS-rfi-ctrl+acq.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+CAS-rfi-ctrl+acq

{
 0:X0=x; 0:X4=y;
 1:X1=y; 1:X3=x;
}
 P0             | P1           ;
 MOV W1,#0      | LDAR W0,[X1] ;
 MOV W2,#1      | LDR W2,[X3]  ;
 CAS W1,W2,[X0] |              ;
 CBNZ W1,out    |              ;
 MOV W3,#1      |              ;
 STR W3,[X4]    |              ;
 out:           |              ;

exists ([x]=1 /\ 1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+CAS-rfi-ctrl+acq.t
$KIT_WRAP ./MP+CAS-rfi-ctrl+acq.exe -q $LITMUSOPTS || echo "KIT: MP+CAS-rfi-ctrl+acq.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/MP+dmb.sy+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+po
"DMB.SYdWW Rfe PodRR Fre"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | LDR W2,[X3] ;
 DMB SY      |             ;
 MOV W2,#1   |             ;
 STR W2,[X3] |             ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.sy+po.t
$KIT_WRAP ./MP+dmb.sy+po.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/MP+dmb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sys
"DMB.SYdWW Rfe DMB.SYdRR Fre"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB SY      ;
 DMB SY      | LDR W2,[X3] ;
 MOV W2,#1   |             ;
 STR W2,[X3] |             ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.sys.t
$KIT_WRAP ./MP+dmb.sys.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sys.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/MP+po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+po+dmb.sy
"PodWW Rfe DMB.SYdRR Fre"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | DMB SY      ;
 MOV W2,#1   | LDR W2,[X3] ;
 STR W2,[X3] |             ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+po+dmb.sy.t
$KIT_WRAP ./MP+po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+rel+CAS-addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/MP+rel+CAS-addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+rel+CAS-addr

{
 [z]=1;
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y; 1:X8=z;
}
 P0           | P1                  ;
 MOV W0,#1    | LDR W0,[X1]         ;
 STR W0,[X3]  | MOV W5,W0           ;
 STLR W0,[X1] | CAS W0,W6,[X8]      ;
              | LDR W0,[X8]         ;
              | EOR W0,W0,W0        ;
              | LDR W4,[X3,W0,SXTW] ;

exists (1:X5=1 /\ 1:X4=0)
Generated assembler
EOF
cat MP+rel+CAS-addr.t
$KIT_WRAP ./MP+rel+CAS-addr.exe -q $LITMUSOPTS || echo "KIT: MP+rel+CAS-addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+rel+CAS-ok-MRs-addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/MP+rel+CAS-ok-MRs-addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+rel+CAS-ok-MRs-addr

{
 0:X0=x; 0:X1=y;
 1:X0=x; 1:X1=y;
}
 P0           | P1                  ;
 MOV W2,#1    | MOV W2,#1           ;
 STR W2,[X1]  | CAS W2,WZR,[X0]     ;
 STLR W2,[X0] | EOR W3,W2,W2        ;
              | LDR W4,[X1,W3,SXTW] ;

exists (1:X2=1 /\ 1:X4=0)
Generated assembler
EOF
cat MP+rel+CAS-ok-MRs-addr.t
$KIT_WRAP ./MP+rel+CAS-ok-MRs-addr.exe -q $LITMUSOPTS || echo "KIT: MP+rel+CAS-ok-MRs-addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+rel+CAS-ok-RsRs-addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/MP+rel+CAS-ok-RsRs-addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+rel+CAS-ok-RsRs-addr

{
 int z=1;
 0:X0=x; 0:X2=y;
 1:X0=x; 1:X2=y; 1:X4=z;
}
 P0           | P1                  ;
 MOV W1,#1    | LDR W1,[X2]         ;
              | MOV W9,W1           ;
 STR W1,[X0]  | CAS W1,W3,[X4]      ;
 MOV W3,#1    | AND W5,W1,#2        ;
 STLR W3,[X2] | LDR W7,[X0,W5,SXTW] ;

exists (1:X9=1 /\ 1:X7=0)
Generated assembler
EOF
cat MP+rel+CAS-ok-RsRs-addr.t
$KIT_WRAP ./MP+rel+CAS-ok-RsRs-addr.exe -q $LITMUSOPTS || echo "KIT: MP+rel+CAS-ok-RsRs-addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+rel+CAS-ok-bothRs-addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/MP+rel+CAS-ok-bothRs-addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+rel+CAS-ok-bothRs-addr

{
 int z=3;
 0:X0=x; 0:X2=y; 0:X4=z;
 1:X0=x; 1:X2=y; 1:X4=z; 1:X3=5;
}
 P0           | P1                  ;
 MOV W1,#1    | LDR W1,[X2]         ;
              | MOV W9,W1           ;
 STR W1,[X0]  | CAS W1,W3,[X4]      ;
 MOV W3,#1    | EOR W5,W1,W1        ;
 STLR W3,[X4] | LDR W7,[X0,W5,SXTW] ;
 STLR W3,[X2] |                     ;

exists (1:X9=1 /\ 1:X7=0 /\ 1:X1=1 /\ [z]=5)
Generated assembler
EOF
cat MP+rel+CAS-ok-bothRs-addr.t
$KIT_WRAP ./MP+rel+CAS-ok-bothRs-addr.exe -q $LITMUSOPTS || echo "KIT: MP+rel+CAS-ok-bothRs-addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+rel+acq.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/MP+rel+acq.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+rel+acq

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0           | P1           ;
 MOV W0,#1    | LDAR W2,[X3] ;
 STR W0,[X1]  | LDR W0,[X1]  ;
 MOV W2,#1    |              ;
 STLR W2,[X3] |              ;

exists (1:X2=1 /\ 1:X0=0)
Generated assembler
EOF
cat MP+rel+acq.t
$KIT_WRAP ./MP+rel+acq.exe -q $LITMUSOPTS || echo "KIT: MP+rel+acq.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+rel+addr-lrs-acq.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/MP+rel+addr-lrs-acq.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+rel+addr-lrs-acq

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y; 1:X5=z;
}
 P0           | P1                  ;
 MOV W0,#1    | LDR W2,[X3]         ;
 STR W0,[X1]  | EOR W4,W2,W2        ;
 MOV W2,#1    | MOV W6,#1           ;
 STLR W2,[X3] | STR W6,[X5,W4,SXTW] ;
              | LDAR W7,[X5]        ;
              | EOR W8,W7,W7        ;
              | LDR W0,[X1]         ;

exists (1:X2=1 /\ 1:X0=0)
Generated assembler
EOF
cat MP+rel+addr-lrs-acq.t
$KIT_WRAP ./MP+rel+addr-lrs-acq.exe -q $LITMUSOPTS || echo "KIT: MP+rel+addr-lrs-acq.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+rel+addr-po-loc-addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/MP+rel+addr-po-loc-addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+rel+addr-po-loc-addr

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y; 1:X5=z;
}
 P0           | P1                  ;
 MOV W0,#1    | LDR W2,[X3]         ;
 STR W0,[X1]  | EOR W4,W2,W2        ;
 MOV W2,#1    | LDR W6,[X5,W4,SXTW] ;
 STLR W2,[X3] | LDR W7,[X5]         ;
              | EOR W8,W7,W7        ;
              | LDR W0,[X1,W8,SXTW] ;

exists (1:X2=1 /\ 1:X0=0)
Generated assembler
EOF
cat MP+rel+addr-po-loc-addr.t
$KIT_WRAP ./MP+rel+addr-po-loc-addr.exe -q $LITMUSOPTS || echo "KIT: MP+rel+addr-po-loc-addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+rel+ctrl-lrs-acq.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/MP+rel+ctrl-lrs-acq.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+rel+ctrl-lrs-acq

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y; 1:X5=z;
}
 P0           | P1           ;
 MOV W0,#1    | LDR W2,[X3]  ;
 STR W0,[X1]  | CMP W2,#1    ;
 MOV W2,#1    | B.EQ L0      ;
 STLR W2,[X3] | L0:          ;
              | MOV W6,#1    ;
              | STR W6,[X5]  ;
              | LDAR W7,[X5] ;
              | LDR W0,[X1]  ;

exists (1:X2=1 /\ 1:X0=0)
Generated assembler
EOF
cat MP+rel+ctrl-lrs-acq.t
$KIT_WRAP ./MP+rel+ctrl-lrs-acq.exe -q $LITMUSOPTS || echo "KIT: MP+rel+ctrl-lrs-acq.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+rel+data-lrs-acq.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/MP+rel+data-lrs-acq.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+rel+data-lrs-acq

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y; 1:X5=z;
}
 P0           | P1           ;
 MOV W0,#1    | LDR W2,[X3]  ;
 STR W0,[X1]  | EOR W4,W2,W2 ;
 MOV W2,#1    | ADD W6,W4,#1 ;
 STLR W2,[X3] | STR W6,[X5]  ;
              | LDAR W7,[X5] ;
              | LDR W0,[X1]  ;

exists (1:X2=1 /\ 1:X0=0)
Generated assembler
EOF
cat MP+rel+data-lrs-acq.t
$KIT_WRAP ./MP+rel+data-lrs-acq.exe -q $LITMUSOPTS || echo "KIT: MP+rel+data-lrs-acq.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+rel+rmw-lrs-acq.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/MP+rel+rmw-lrs-acq.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+rel+rmw-lrs-acq

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0           | P1             ;
 MOV W0,#1    | MOV W6,#2      ;
 STR W0,[X1]  | SWP W6,W2,[X3] ;
 MOV W2,#1    | LDAR W7,[X3]   ;
 STLR W2,[X3] | EOR W8,W7,W7   ;
              | LDR W0,[X1]    ;

exists (1:X2=1 /\ 1:X0=0)
Generated assembler
EOF
cat MP+rel+rmw-lrs-acq.t
$KIT_WRAP ./MP+rel+rmw-lrs-acq.exe -q $LITMUSOPTS || echo "KIT: MP+rel+rmw-lrs-acq.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+rel+swp-acq.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/MP+rel+swp-acq.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+rel+swp-acq

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0           | P1             ;
 MOV W0,#1    | MOV W4,#2      ;
 STR W0,[X1]  | SWP W4,W2,[X3] ;
 MOV W2,#1    | LDAR W6,[X3]   ;
 STLR W2,[X3] | LDR W0,[X1]    ;

locations [1:X6;]
exists (1:X2=1 /\ 1:X0=0)
Generated assembler
EOF
cat MP+rel+swp-acq.t
$KIT_WRAP ./MP+rel+swp-acq.exe -q $LITMUSOPTS || echo "KIT: MP+rel+swp-acq.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/MP.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP
"PodWW Rfe PodRR Fre"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X1] ;
 STR W0,[X1] | LDR W2,[X3] ;
 MOV W2,#1   |             ;
 STR W2,[X3] |             ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP.t
$KIT_WRAP ./MP.exe -q $LITMUSOPTS || echo "KIT: MP.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+CAS+DMBLD.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/R+CAS+DMBLD.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+CAS+DMBLD
"PodWR Amo.Cas Coe DMB.SYdWR Fre"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X3=x;
}
 P0             | P1          ;
 MOV W0,#1      | MOV W0,#2   ;
 STR W0,[X1]    | STR W0,[X1] ;
 MOV W3,#0      | DMB SY      ;
 MOV W4,#1      | LDR W2,[X3] ;
 CAS W3,W4,[X2] |             ;

exists ([y]=2 /\ 0:X3=0 /\ 1:X2=0)
Generated assembler
EOF
cat R+CAS+DMBLD.t
$KIT_WRAP ./R+CAS+DMBLD.exe -q $LITMUSOPTS || echo "KIT: R+CAS+DMBLD.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+CAS-rfi-ctrl+DMBST.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/R+CAS-rfi-ctrl+DMBST.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+CAS-rfi-ctrl+DMBST
"Amo.Cas Rfi DpCtrldW Coe DMB.STdWW Rfe"

{
 0:X0=x; 0:X5=y;
 1:X1=y; 1:X3=x;
}
 P0             | P1          ;
 MOV W1,#1      | MOV W0,#2   ;
 MOV W2,#2      | STR W0,[X1] ;
 CAS W1,W2,[X0] | DMB ST      ;
 LDR W3,[X0]    | MOV W2,#1   ;
 CBNZ W3,LC00   | STR W2,[X3] ;
 LC00:          |             ;
 MOV W4,#1      |             ;
 STR W4,[X5]    |             ;

exists ([x]=2 /\ [y]=2 /\ 0:X1=1 /\ 0:X3=2)
Generated assembler
EOF
cat R+CAS-rfi-ctrl+DMBST.t
$KIT_WRAP ./R+CAS-rfi-ctrl+DMBST.exe -q $LITMUSOPTS || echo "KIT: R+CAS-rfi-ctrl+DMBST.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sy+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/R+dmb.sy+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sy+po
"DMB.SYdWW Wse PodWR Fre"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB SY      | LDR W2,[X3] ;
 MOV W2,#1   |             ;
 STR W2,[X3] |             ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+dmb.sy+po.t
$KIT_WRAP ./R+dmb.sy+po.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sy+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/R+dmb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sys
"DMB.SYdWW Wse DMB.SYdWR Fre"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB SY      | DMB SY      ;
 MOV W2,#1   | LDR W2,[X3] ;
 STR W2,[X3] |             ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+dmb.sys.t
$KIT_WRAP ./R+dmb.sys.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sys.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/R+po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+po+dmb.sy
"PodWW Wse DMB.SYdWR Fre"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 MOV W2,#1   | DMB SY      ;
 STR W2,[X3] | LDR W2,[X3] ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+po+dmb.sy.t
$KIT_WRAP ./R+po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: R+po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/R.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R
"PodWW Wse PodWR Fre"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 MOV W2,#1   | LDR W2,[X3] ;
 STR W2,[X3] |             ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R.t
$KIT_WRAP ./R.exe -q $LITMUSOPTS || echo "KIT: R.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/S+dmb.sy+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+po
"DMB.SYdWW Rfe PodRW Wse"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 STR W0,[X1] | MOV W2,#1   ;
 DMB SY      | STR W2,[X3] ;
 MOV W2,#1   |             ;
 STR W2,[X3] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.sy+po.t
$KIT_WRAP ./S+dmb.sy+po.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/S+dmb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sys
"DMB.SYdWW Rfe DMB.SYdRW Wse"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 STR W0,[X1] | DMB SY      ;
 DMB SY      | MOV W2,#1   ;
 MOV W2,#1   | STR W2,[X3] ;
 STR W2,[X3] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.sys.t
$KIT_WRAP ./S+dmb.sys.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sys.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/S+po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+po+dmb.sy
"PodWW Rfe DMB.SYdRW Wse"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 STR W0,[X1] | DMB SY      ;
 MOV W2,#1   | MOV W2,#1   ;
 STR W2,[X3] | STR W2,[X3] ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+po+dmb.sy.t
$KIT_WRAP ./S+po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/S.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S
"PodWW Rfe PodRW Wse"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X1] ;
 STR W0,[X1] | MOV W2,#1   ;
 MOV W2,#1   | STR W2,[X3] ;
 STR W2,[X3] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S.t
$KIT_WRAP ./S.exe -q $LITMUSOPTS || echo "KIT: S.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+CAS-rfi-addr+DMBSY.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/SB+CAS-rfi-addr+DMBSY.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+CAS-rfi-addr+DMBSY
"PodWR Amo.Cas Rfi DpAddrdR Fre DMB.SYdWR Fre"

{
 0:X1=x; 0:X2=y; 0:X8=z;
 1:X1=z; 1:X3=x;
}
 P0                  | P1          ;
 MOV W0,#1           | MOV W0,#1   ;
 STR W0,[X1]         | STR W0,[X1] ;
 MOV W3,#0           | DMB SY      ;
 MOV W4,#1           | LDR W2,[X3] ;
 CAS W3,W4,[X2]      |             ;
 LDR W5,[X2]         |             ;
 EOR W6,W5,W5        |             ;
 LDR W7,[X8,W6,SXTW] |             ;

exists (0:X3=0 /\ 0:X5=1 /\ 0:X7=0 /\ 1:X2=0)
Generated assembler
EOF
cat SB+CAS-rfi-addr+DMBSY.t
$KIT_WRAP ./SB+CAS-rfi-addr+DMBSY.exe -q $LITMUSOPTS || echo "KIT: SB+CAS-rfi-addr+DMBSY.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+SWP-rfi-addr+DMBSY.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/SB+SWP-rfi-addr+DMBSY.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+SWP-rfi-addr+DMBSY
"PodWR Amo.Swp Rfi DpAddrdR Fre DMB.SYdWR Fre"

{
 0:X1=x; 0:X2=y; 0:X8=z;
 1:X1=z; 1:X3=x;
}
 P0                  | P1          ;
 MOV W0,#1           | MOV W0,#1   ;
 STR W0,[X1]         | STR W0,[X1] ;
 MOV W4,#1           | DMB SY      ;
 SWP W4,W3,[X2]      | LDR W2,[X3] ;
 LDR W5,[X2]         |             ;
 EOR W6,W5,W5        |             ;
 LDR W7,[X8,W6,SXTW] |             ;

exists (0:X3=0 /\ 0:X5=1 /\ 0:X7=0 /\ 1:X2=0)
Generated assembler
EOF
cat SB+SWP-rfi-addr+DMBSY.t
$KIT_WRAP ./SB+SWP-rfi-addr+DMBSY.exe -q $LITMUSOPTS || echo "KIT: SB+SWP-rfi-addr+DMBSY.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.sy+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/SB+dmb.sy+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.sy+po
"DMB.SYdWR Fre PodWR Fre"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB SY      | LDR W2,[X3] ;
 LDR W2,[X3] |             ;

exists (0:X2=0 /\ 1:X2=0)
Generated assembler
EOF
cat SB+dmb.sy+po.t
$KIT_WRAP ./SB+dmb.sy+po.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.sy+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.sy+rel-acq.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/SB+dmb.sy+rel-acq.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.sy+rel-acq

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#1   | MOV W2,#1    ;
 STR W0,[X1] | STLR W2,[X3] ;
 DMB SY      |              ;
 LDR W2,[X3] | LDAR W0,[X1] ;

exists (0:X2=0 /\ 1:X0=0)
Generated assembler
EOF
cat SB+dmb.sy+rel-acq.t
$KIT_WRAP ./SB+dmb.sy+rel-acq.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.sy+rel-acq.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/SB+dmb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.sys
"DMB.SYdWR Fre DMB.SYdWR Fre"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB SY      | DMB SY      ;
 LDR W2,[X3] | LDR W2,[X3] ;

exists (0:X2=0 /\ 1:X2=0)
Generated assembler
EOF
cat SB+dmb.sys.t
$KIT_WRAP ./SB+dmb.sys.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.sys.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/SB.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB
"PodWR Fre PodWR Fre"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 LDR W2,[X3] | LDR W2,[X3] ;

exists (0:X2=0 /\ 1:X2=0)
Generated assembler
EOF
cat SB.t
$KIT_WRAP ./SB.exe -q $LITMUSOPTS || echo "KIT: SB.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f STABLE.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/aarch64/STABLE.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 STABLE
Stable=X2

{
}
 P0        | P1        ;
 MOV W0,W2 | MOV W2,#1 ;
           | MOV W0,W2 ;

forall (0:X0=0 /\ 1:X0=1)
Generated assembler
EOF
cat STABLE.t
$KIT_WRAP ./STABLE.exe -q $LITMUSOPTS || echo "KIT: STABLE.exe exit status $?"
fi
sleep $SLEEP

cat <<'EOF'
Revision exported, version 7.58
Command line: litmus7 -mach ../stress/cfg/arm64-second.cfg -o ../stress/arm64-second/src/corpus_aarch64 corpus/aarch64/2+2W+dmb.sy+po.litmus corpus/aarch64/2+2W+dmb.sys.litmus corpus/aarch64/2+2W.litmus corpus/aarch64/CAS+data1.litmus corpus/aarch64/CAS+data2.litmus corpus/aarch64/LB+BEQ4.litmus corpus/aarch64/LB+CAS-rfi-ctrl+DMBSY.litmus corpus/aarch64/LB+CSEL4.litmus corpus/aarch64/LB+dmb.sy+data-amo.swp.litmus corpus/aarch64/LB+dmb.sy+po.litmus corpus/aarch64/LB+dmb.sys.litmus corpus/aarch64/LB+rel+BEQ.litmus corpus/aarch64/LB+rel+BEQ2.litmus corpus/aarch64/LB+rel+BEQ3.litmus corpus/aarch64/LB+rel+CAS.litmus corpus/aarch64/LB+rel+CSEL.litmus corpus/aarch64/LB+rel+CSEL2.litmus corpus/aarch64/LB+rel+CSEL3.litmus corpus/aarch64/LB.litmus corpus/aarch64/MP+CAS-rfi-ctrl+acq.litmus corpus/aarch64/MP+dmb.sy+po.litmus corpus/aarch64/MP+dmb.sys.litmus corpus/aarch64/MP+po+dmb.sy.litmus corpus/aarch64/MP+rel+CAS-addr.litmus corpus/aarch64/MP+rel+CAS-ok-MRs-addr.litmus corpus/aarch64/MP+rel+CAS-ok-RsRs-addr.litmus corpus/aarch64/MP+rel+CAS-ok-bothRs-addr.litmus corpus/aarch64/MP+rel+acq.litmus corpus/aarch64/MP+rel+addr-lrs-acq.litmus corpus/aarch64/MP+rel+addr-po-loc-addr.litmus corpus/aarch64/MP+rel+ctrl-lrs-acq.litmus corpus/aarch64/MP+rel+data-lrs-acq.litmus corpus/aarch64/MP+rel+rmw-lrs-acq.litmus corpus/aarch64/MP+rel+swp-acq.litmus corpus/aarch64/MP.litmus corpus/aarch64/R+CAS+DMBLD.litmus corpus/aarch64/R+CAS-rfi-ctrl+DMBST.litmus corpus/aarch64/R+dmb.sy+po.litmus corpus/aarch64/R+dmb.sys.litmus corpus/aarch64/R+po+dmb.sy.litmus corpus/aarch64/R.litmus corpus/aarch64/S+dmb.sy+po.litmus corpus/aarch64/S+dmb.sys.litmus corpus/aarch64/S+po+dmb.sy.litmus corpus/aarch64/S.litmus corpus/aarch64/SB+CAS-rfi-addr+DMBSY.litmus corpus/aarch64/SB+SWP-rfi-addr+DMBSY.litmus corpus/aarch64/SB+dmb.sy+po.litmus corpus/aarch64/SB+dmb.sy+rel-acq.litmus corpus/aarch64/SB+dmb.sys.litmus corpus/aarch64/SB.litmus corpus/aarch64/STABLE.litmus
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
