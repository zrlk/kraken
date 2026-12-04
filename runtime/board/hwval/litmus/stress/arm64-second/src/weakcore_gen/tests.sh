#!/bin/sh

date
LITMUSOPTS="${@:-$LITMUSOPTS}"
SLEEP=0
if [ ! -f 2+2W+dmb.st+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/2+2W+dmb.st+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.st+dmb.sy
"DMB.STdWW Coe DMB.SYdWW Coe"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1          ;
 MOV W0,#2   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB ST      | DMB SY      ;
 MOV W2,#1   | MOV W2,#1   ;
 STR W2,[X3] | STR W2,[X3] ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+dmb.st+dmb.sy.t
$KIT_WRAP ./2+2W+dmb.st+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.st+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dmb.st+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/2+2W+dmb.st+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.st+po
"DMB.STdWW Coe PodWW Coe"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1          ;
 MOV W0,#2   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB ST      | MOV W2,#1   ;
 MOV W2,#1   | STR W2,[X3] ;
 STR W2,[X3] |             ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+dmb.st+po.t
$KIT_WRAP ./2+2W+dmb.st+po.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.st+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dmb.sts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/2+2W+dmb.sts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.sts
"DMB.STdWW Coe DMB.STdWW Coe"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X3=x;
}
 P0          | P1          ;
 MOV W0,#2   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB ST      | DMB ST      ;
 MOV W2,#1   | MOV W2,#1   ;
 STR W2,[X3] | STR W2,[X3] ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+dmb.sts.t
$KIT_WRAP ./2+2W+dmb.sts.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.sts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dmb.sy+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/2+2W+dmb.sy+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.sy+po
"DMB.SYdWW Coe PodWW Coe"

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
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/2+2W+dmb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.sys
"DMB.SYdWW Coe DMB.SYdWW Coe"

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
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/2+2W.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W
"PodWW Coe PodWW Coe"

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

if [ ! -f Cas+amo.cas-dmb.sy+amo.cas-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/Cas+amo.cas-dmb.sy+amo.cas-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 Cas+amo.cas-dmb.sy+amo.cas-po
"Amo.Cas DMB.SYdWW Rfe Amo.Cas PodWW Rfe"

{
 0:X0=x; 0:X4=y;
 1:X0=y; 1:X4=x;
}
 P0             | P1             ;
 MOV W1,#1      | MOV W1,#1      ;
 MOV W2,#2      | MOV W2,#2      ;
 CAS W1,W2,[X0] | CAS W1,W2,[X0] ;
 DMB SY         | MOV W3,#1      ;
 MOV W3,#1      | STR W3,[X4]    ;
 STR W3,[X4]    |                ;

exists ([x]=2 /\ [y]=2 /\ 0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat Cas+amo.cas-dmb.sy+amo.cas-po.t
$KIT_WRAP ./Cas+amo.cas-dmb.sy+amo.cas-po.exe -q $LITMUSOPTS || echo "KIT: Cas+amo.cas-dmb.sy+amo.cas-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f Cas+amo.cas-dmb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/Cas+amo.cas-dmb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 Cas+amo.cas-dmb.sys
"Amo.Cas DMB.SYdWW Rfe Amo.Cas DMB.SYdWW Rfe"

{
 0:X0=x; 0:X4=y;
 1:X0=y; 1:X4=x;
}
 P0             | P1             ;
 MOV W1,#1      | MOV W1,#1      ;
 MOV W2,#2      | MOV W2,#2      ;
 CAS W1,W2,[X0] | CAS W1,W2,[X0] ;
 DMB SY         | DMB SY         ;
 MOV W3,#1      | MOV W3,#1      ;
 STR W3,[X4]    | STR W3,[X4]    ;

exists ([x]=2 /\ [y]=2 /\ 0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat Cas+amo.cas-dmb.sys.t
$KIT_WRAP ./Cas+amo.cas-dmb.sys.exe -q $LITMUSOPTS || echo "KIT: Cas+amo.cas-dmb.sys.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f Cas+amo.cas-pos.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/Cas+amo.cas-pos.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 Cas+amo.cas-pos
"Amo.Cas PodWW Rfe Amo.Cas PodWW Rfe"

{
 0:X0=x; 0:X4=y;
 1:X0=y; 1:X4=x;
}
 P0             | P1             ;
 MOV W1,#1      | MOV W1,#1      ;
 MOV W2,#2      | MOV W2,#2      ;
 CAS W1,W2,[X0] | CAS W1,W2,[X0] ;
 MOV W3,#1      | MOV W3,#1      ;
 STR W3,[X4]    | STR W3,[X4]    ;

exists ([x]=2 /\ [y]=2 /\ 0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat Cas+amo.cas-pos.t
$KIT_WRAP ./Cas+amo.cas-pos.exe -q $LITMUSOPTS || echo "KIT: Cas+amo.cas-pos.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CasMP+amo.cas-dmb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/CasMP+amo.cas-dmb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CasMP+amo.cas-dmb.sy+dmb.sy
"Rfe Amo.Cas DMB.SYdWW Rfe DMB.SYdRR Fre"

{
 0:X1=x;
 1:X0=x; 1:X4=y;
 2:X0=y; 2:X2=x;
}
 P0          | P1             | P2          ;
 MOV W0,#1   | MOV W1,#1      | LDR W1,[X0] ;
 STR W0,[X1] | MOV W2,#2      | DMB SY      ;
             | CAS W1,W2,[X0] | LDR W3,[X2] ;
             | DMB SY         |             ;
             | MOV W3,#1      |             ;
             | STR W3,[X4]    |             ;

exists ([x]=2 /\ 1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat CasMP+amo.cas-dmb.sy+dmb.sy.t
$KIT_WRAP ./CasMP+amo.cas-dmb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: CasMP+amo.cas-dmb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CasMP+amo.cas-dmb.sy+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/CasMP+amo.cas-dmb.sy+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CasMP+amo.cas-dmb.sy+po
"Rfe Amo.Cas DMB.SYdWW Rfe PodRR Fre"

{
 0:X1=x;
 1:X0=x; 1:X4=y;
 2:X0=y; 2:X2=x;
}
 P0          | P1             | P2          ;
 MOV W0,#1   | MOV W1,#1      | LDR W1,[X0] ;
 STR W0,[X1] | MOV W2,#2      | LDR W3,[X2] ;
             | CAS W1,W2,[X0] |             ;
             | DMB SY         |             ;
             | MOV W3,#1      |             ;
             | STR W3,[X4]    |             ;

exists ([x]=2 /\ 1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat CasMP+amo.cas-dmb.sy+po.t
$KIT_WRAP ./CasMP+amo.cas-dmb.sy+po.exe -q $LITMUSOPTS || echo "KIT: CasMP+amo.cas-dmb.sy+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CasMP+amo.cas-po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/CasMP+amo.cas-po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CasMP+amo.cas-po+dmb.sy
"Rfe Amo.Cas PodWW Rfe DMB.SYdRR Fre"

{
 0:X1=x;
 1:X0=x; 1:X4=y;
 2:X0=y; 2:X2=x;
}
 P0          | P1             | P2          ;
 MOV W0,#1   | MOV W1,#1      | LDR W1,[X0] ;
 STR W0,[X1] | MOV W2,#2      | DMB SY      ;
             | CAS W1,W2,[X0] | LDR W3,[X2] ;
             | MOV W3,#1      |             ;
             | STR W3,[X4]    |             ;

exists ([x]=2 /\ 1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat CasMP+amo.cas-po+dmb.sy.t
$KIT_WRAP ./CasMP+amo.cas-po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: CasMP+amo.cas-po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CasMP+amo.cas-po+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/CasMP+amo.cas-po+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CasMP+amo.cas-po+po
"Rfe Amo.Cas PodWW Rfe PodRR Fre"

{
 0:X1=x;
 1:X0=x; 1:X4=y;
 2:X0=y; 2:X2=x;
}
 P0          | P1             | P2          ;
 MOV W0,#1   | MOV W1,#1      | LDR W1,[X0] ;
 STR W0,[X1] | MOV W2,#2      | LDR W3,[X2] ;
             | CAS W1,W2,[X0] |             ;
             | MOV W3,#1      |             ;
             | STR W3,[X4]    |             ;

exists ([x]=2 /\ 1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat CasMP+amo.cas-po+po.t
$KIT_WRAP ./CasMP+amo.cas-po+po.exe -q $LITMUSOPTS || echo "KIT: CasMP+amo.cas-po+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CoRR+addrs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/CoRR+addrs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CoRR+addrs
"Rfe DpAddrsR Fre"

{
 0:X1=x;
 1:X0=x;
}
 P0          | P1                  ;
 MOV W0,#1   | LDR W1,[X0]         ;
 STR W0,[X1] | EOR W2,W1,W1        ;
             | LDR W3,[X0,W2,SXTW] ;

exists (1:X1=1 /\ 1:X3=0)
Generated assembler
EOF
cat CoRR+addrs.t
$KIT_WRAP ./CoRR+addrs.exe -q $LITMUSOPTS || echo "KIT: CoRR+addrs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CoRR+dmb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/CoRR+dmb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CoRR+dmb.sys
"Rfe DMB.SYsRR Fre"

{
 0:X1=x;
 1:X0=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W1,[X0] ;
 STR W0,[X1] | DMB SY      ;
             | LDR W2,[X0] ;

exists (1:X1=1 /\ 1:X2=0)
Generated assembler
EOF
cat CoRR+dmb.sys.t
$KIT_WRAP ./CoRR+dmb.sys.exe -q $LITMUSOPTS || echo "KIT: CoRR+dmb.sys.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CoRR.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/CoRR.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CoRR
"Rfe PosRR Fre"

{
 0:X1=x;
 1:X0=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W1,[X0] ;
 STR W0,[X1] | LDR W2,[X0] ;

exists (1:X1=1 /\ 1:X2=0)
Generated assembler
EOF
cat CoRR.t
$KIT_WRAP ./CoRR.exe -q $LITMUSOPTS || echo "KIT: CoRR.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CoRW1+addrs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/CoRW1+addrs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CoRW1+addrs
"Rfe DpAddrsW Coe"

{
 0:X1=x;
 1:X0=x;
}
 P0          | P1                  ;
 MOV W0,#2   | LDR W1,[X0]         ;
 STR W0,[X1] | EOR W2,W1,W1        ;
             | MOV W3,#1           ;
             | STR W3,[X0,W2,SXTW] ;

exists ([x]=1 /\ 1:X1=2)
Generated assembler
EOF
cat CoRW1+addrs.t
$KIT_WRAP ./CoRW1+addrs.exe -q $LITMUSOPTS || echo "KIT: CoRW1+addrs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CoRW1+dmb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/CoRW1+dmb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CoRW1+dmb.sys
"Rfe DMB.SYsRW Coe"

{
 0:X1=x;
 1:X0=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W1,[X0] ;
 STR W0,[X1] | DMB SY      ;
             | MOV W2,#1   ;
             | STR W2,[X0] ;

exists ([x]=1 /\ 1:X1=2)
Generated assembler
EOF
cat CoRW1+dmb.sys.t
$KIT_WRAP ./CoRW1+dmb.sys.exe -q $LITMUSOPTS || echo "KIT: CoRW1+dmb.sys.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CoRW1.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/CoRW1.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CoRW1
"Rfe PosRW Coe"

{
 0:X1=x;
 1:X0=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W1,[X0] ;
 STR W0,[X1] | MOV W2,#1   ;
             | STR W2,[X0] ;

exists ([x]=1 /\ 1:X1=2)
Generated assembler
EOF
cat CoRW1.t
$KIT_WRAP ./CoRW1.exe -q $LITMUSOPTS || echo "KIT: CoRW1.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CoRW2+dmb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/CoRW2+dmb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CoRW2+dmb.sys
"DMB.SYsWW Rfe Fre"

{
 0:X1=x;
 1:X0=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W1,[X0] ;
 STR W0,[X1] |             ;
 DMB SY      |             ;
 MOV W2,#1   |             ;
 STR W2,[X1] |             ;

exists ([x]=1 /\ 1:X1=1)
Generated assembler
EOF
cat CoRW2+dmb.sys.t
$KIT_WRAP ./CoRW2+dmb.sys.exe -q $LITMUSOPTS || echo "KIT: CoRW2+dmb.sys.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CoRW2.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/CoRW2.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CoRW2
"PosWW Rfe Fre"

{
 0:X1=x;
 1:X0=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W1,[X0] ;
 STR W0,[X1] |             ;
 MOV W2,#1   |             ;
 STR W2,[X1] |             ;

exists ([x]=1 /\ 1:X1=1)
Generated assembler
EOF
cat CoRW2.t
$KIT_WRAP ./CoRW2.exe -q $LITMUSOPTS || echo "KIT: CoRW2.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CoWR+dmb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/CoWR+dmb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CoWR+dmb.sys
"Coe DMB.SYsWR Fre"

{
 0:X1=x;
 1:X1=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
             | DMB SY      ;
             | LDR W2,[X1] ;

exists ([x]=2 /\ 1:X2=0)
Generated assembler
EOF
cat CoWR+dmb.sys.t
$KIT_WRAP ./CoWR+dmb.sys.exe -q $LITMUSOPTS || echo "KIT: CoWR+dmb.sys.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CoWR.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/CoWR.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CoWR
"Coe PosWR Fre"

{
 0:X1=x;
 1:X1=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
             | LDR W2,[X1] ;

exists ([x]=2 /\ 1:X2=0)
Generated assembler
EOF
cat CoWR.t
$KIT_WRAP ./CoWR.exe -q $LITMUSOPTS || echo "KIT: CoWR.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CoWW+dmb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/CoWW+dmb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CoWW+dmb.sys
"DMB.SYsWW Coe"

{
 0:X1=x;
}
 P0          ;
 MOV W0,#2   ;
 STR W0,[X1] ;
 DMB SY      ;
 MOV W2,#1   ;
 STR W2,[X1] ;

exists ([x]=1)
Generated assembler
EOF
cat CoWW+dmb.sys.t
$KIT_WRAP ./CoWW+dmb.sys.exe -q $LITMUSOPTS || echo "KIT: CoWW+dmb.sys.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CoWW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/CoWW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CoWW
"PosWW Coe"

{
 0:X1=x;
}
 P0          ;
 MOV W0,#2   ;
 STR W0,[X1] ;
 MOV W2,#1   ;
 STR W2,[X1] ;

exists ([x]=1)
Generated assembler
EOF
cat CoWW.t
$KIT_WRAP ./CoWW.exe -q $LITMUSOPTS || echo "KIT: CoWW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f IRIW+addr+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/IRIW+addr+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 IRIW+addr+po
"Rfe DpAddrdR Fre Rfe PodRR Fre"

{
 0:X1=x;
 1:X0=x; 1:X4=y;
 2:X1=y;
 3:X0=y; 3:X2=x;
}
 P0          | P1                  | P2          | P3          ;
 MOV W0,#1   | LDR W1,[X0]         | MOV W0,#1   | LDR W1,[X0] ;
 STR W0,[X1] | EOR W2,W1,W1        | STR W0,[X1] | LDR W3,[X2] ;
             | LDR W3,[X4,W2,SXTW] |             |             ;

exists (1:X1=1 /\ 1:X3=0 /\ 3:X1=1 /\ 3:X3=0)
Generated assembler
EOF
cat IRIW+addr+po.t
$KIT_WRAP ./IRIW+addr+po.exe -q $LITMUSOPTS || echo "KIT: IRIW+addr+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f IRIW+addrs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/IRIW+addrs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 IRIW+addrs
"Rfe DpAddrdR Fre Rfe DpAddrdR Fre"

{
 0:X1=x;
 1:X0=x; 1:X4=y;
 2:X1=y;
 3:X0=y; 3:X4=x;
}
 P0          | P1                  | P2          | P3                  ;
 MOV W0,#1   | LDR W1,[X0]         | MOV W0,#1   | LDR W1,[X0]         ;
 STR W0,[X1] | EOR W2,W1,W1        | STR W0,[X1] | EOR W2,W1,W1        ;
             | LDR W3,[X4,W2,SXTW] |             | LDR W3,[X4,W2,SXTW] ;

exists (1:X1=1 /\ 1:X3=0 /\ 3:X1=1 /\ 3:X3=0)
Generated assembler
EOF
cat IRIW+addrs.t
$KIT_WRAP ./IRIW+addrs.exe -q $LITMUSOPTS || echo "KIT: IRIW+addrs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f IRIW+dmb.sy+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/IRIW+dmb.sy+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 IRIW+dmb.sy+addr
"Rfe DMB.SYdRR Fre Rfe DpAddrdR Fre"

{
 0:X1=x;
 1:X0=x; 1:X2=y;
 2:X1=y;
 3:X0=y; 3:X4=x;
}
 P0          | P1          | P2          | P3                  ;
 MOV W0,#1   | LDR W1,[X0] | MOV W0,#1   | LDR W1,[X0]         ;
 STR W0,[X1] | DMB SY      | STR W0,[X1] | EOR W2,W1,W1        ;
             | LDR W3,[X2] |             | LDR W3,[X4,W2,SXTW] ;

exists (1:X1=1 /\ 1:X3=0 /\ 3:X1=1 /\ 3:X3=0)
Generated assembler
EOF
cat IRIW+dmb.sy+addr.t
$KIT_WRAP ./IRIW+dmb.sy+addr.exe -q $LITMUSOPTS || echo "KIT: IRIW+dmb.sy+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f IRIW+dmb.sy+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/IRIW+dmb.sy+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 IRIW+dmb.sy+po
"Rfe DMB.SYdRR Fre Rfe PodRR Fre"

{
 0:X1=x;
 1:X0=x; 1:X2=y;
 2:X1=y;
 3:X0=y; 3:X2=x;
}
 P0          | P1          | P2          | P3          ;
 MOV W0,#1   | LDR W1,[X0] | MOV W0,#1   | LDR W1,[X0] ;
 STR W0,[X1] | DMB SY      | STR W0,[X1] | LDR W3,[X2] ;
             | LDR W3,[X2] |             |             ;

exists (1:X1=1 /\ 1:X3=0 /\ 3:X1=1 /\ 3:X3=0)
Generated assembler
EOF
cat IRIW+dmb.sy+po.t
$KIT_WRAP ./IRIW+dmb.sy+po.exe -q $LITMUSOPTS || echo "KIT: IRIW+dmb.sy+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f IRIW+dmb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/IRIW+dmb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 IRIW+dmb.sys
"Rfe DMB.SYdRR Fre Rfe DMB.SYdRR Fre"

{
 0:X1=x;
 1:X0=x; 1:X2=y;
 2:X1=y;
 3:X0=y; 3:X2=x;
}
 P0          | P1          | P2          | P3          ;
 MOV W0,#1   | LDR W1,[X0] | MOV W0,#1   | LDR W1,[X0] ;
 STR W0,[X1] | DMB SY      | STR W0,[X1] | DMB SY      ;
             | LDR W3,[X2] |             | LDR W3,[X2] ;

exists (1:X1=1 /\ 1:X3=0 /\ 3:X1=1 /\ 3:X3=0)
Generated assembler
EOF
cat IRIW+dmb.sys.t
$KIT_WRAP ./IRIW+dmb.sys.exe -q $LITMUSOPTS || echo "KIT: IRIW+dmb.sys.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f IRIW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/IRIW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 IRIW
"Rfe PodRR Fre Rfe PodRR Fre"

{
 0:X1=x;
 1:X0=x; 1:X2=y;
 2:X1=y;
 3:X0=y; 3:X2=x;
}
 P0          | P1          | P2          | P3          ;
 MOV W0,#1   | LDR W1,[X0] | MOV W0,#1   | LDR W1,[X0] ;
 STR W0,[X1] | LDR W3,[X2] | STR W0,[X1] | LDR W3,[X2] ;

exists (1:X1=1 /\ 1:X3=0 /\ 3:X1=1 /\ 3:X3=0)
Generated assembler
EOF
cat IRIW.t
$KIT_WRAP ./IRIW.exe -q $LITMUSOPTS || echo "KIT: IRIW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+dmb.st+data+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/ISA2+dmb.st+data+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+dmb.st+data+addr
"DMB.STdWW Rfe DpDatadW Rfe DpAddrdR Fre"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X3=z;
 2:X0=z; 2:X4=x;
}
 P0          | P1           | P2                  ;
 MOV W0,#1   | LDR W1,[X0]  | LDR W1,[X0]         ;
 STR W0,[X1] | EOR W2,W1,W1 | EOR W2,W1,W1        ;
 DMB ST      | ADD W2,W2,#1 | LDR W3,[X4,W2,SXTW] ;
 MOV W2,#1   | STR W2,[X3]  |                     ;
 STR W2,[X3] |              |                     ;

exists (1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat ISA2+dmb.st+data+addr.t
$KIT_WRAP ./ISA2+dmb.st+data+addr.exe -q $LITMUSOPTS || echo "KIT: ISA2+dmb.st+data+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+dmb.st+data+dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/ISA2+dmb.st+data+dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+dmb.st+data+dmb.ld
"DMB.STdWW Rfe DpDatadW Rfe DMB.LDdRR Fre"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X3=z;
 2:X0=z; 2:X2=x;
}
 P0          | P1           | P2          ;
 MOV W0,#1   | LDR W1,[X0]  | LDR W1,[X0] ;
 STR W0,[X1] | EOR W2,W1,W1 | DMB LD      ;
 DMB ST      | ADD W2,W2,#1 | LDR W3,[X2] ;
 MOV W2,#1   | STR W2,[X3]  |             ;
 STR W2,[X3] |              |             ;

exists (1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat ISA2+dmb.st+data+dmb.ld.t
$KIT_WRAP ./ISA2+dmb.st+data+dmb.ld.exe -q $LITMUSOPTS || echo "KIT: ISA2+dmb.st+data+dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+dmb.st+data+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/ISA2+dmb.st+data+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+dmb.st+data+po
"DMB.STdWW Rfe DpDatadW Rfe PodRR Fre"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X3=z;
 2:X0=z; 2:X2=x;
}
 P0          | P1           | P2          ;
 MOV W0,#1   | LDR W1,[X0]  | LDR W1,[X0] ;
 STR W0,[X1] | EOR W2,W1,W1 | LDR W3,[X2] ;
 DMB ST      | ADD W2,W2,#1 |             ;
 MOV W2,#1   | STR W2,[X3]  |             ;
 STR W2,[X3] |              |             ;

exists (1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat ISA2+dmb.st+data+po.t
$KIT_WRAP ./ISA2+dmb.st+data+po.exe -q $LITMUSOPTS || echo "KIT: ISA2+dmb.st+data+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+dmb.st+dmb.sy+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/ISA2+dmb.st+dmb.sy+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+dmb.st+dmb.sy+addr
"DMB.STdWW Rfe DMB.SYdRW Rfe DpAddrdR Fre"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X3=z;
 2:X0=z; 2:X4=x;
}
 P0          | P1          | P2                  ;
 MOV W0,#1   | LDR W1,[X0] | LDR W1,[X0]         ;
 STR W0,[X1] | DMB SY      | EOR W2,W1,W1        ;
 DMB ST      | MOV W2,#1   | LDR W3,[X4,W2,SXTW] ;
 MOV W2,#1   | STR W2,[X3] |                     ;
 STR W2,[X3] |             |                     ;

exists (1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat ISA2+dmb.st+dmb.sy+addr.t
$KIT_WRAP ./ISA2+dmb.st+dmb.sy+addr.exe -q $LITMUSOPTS || echo "KIT: ISA2+dmb.st+dmb.sy+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+dmb.st+dmb.sy+dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/ISA2+dmb.st+dmb.sy+dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+dmb.st+dmb.sy+dmb.ld
"DMB.STdWW Rfe DMB.SYdRW Rfe DMB.LDdRR Fre"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X3=z;
 2:X0=z; 2:X2=x;
}
 P0          | P1          | P2          ;
 MOV W0,#1   | LDR W1,[X0] | LDR W1,[X0] ;
 STR W0,[X1] | DMB SY      | DMB LD      ;
 DMB ST      | MOV W2,#1   | LDR W3,[X2] ;
 MOV W2,#1   | STR W2,[X3] |             ;
 STR W2,[X3] |             |             ;

exists (1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat ISA2+dmb.st+dmb.sy+dmb.ld.t
$KIT_WRAP ./ISA2+dmb.st+dmb.sy+dmb.ld.exe -q $LITMUSOPTS || echo "KIT: ISA2+dmb.st+dmb.sy+dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+dmb.st+dmb.sy+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/ISA2+dmb.st+dmb.sy+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+dmb.st+dmb.sy+po
"DMB.STdWW Rfe DMB.SYdRW Rfe PodRR Fre"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X3=z;
 2:X0=z; 2:X2=x;
}
 P0          | P1          | P2          ;
 MOV W0,#1   | LDR W1,[X0] | LDR W1,[X0] ;
 STR W0,[X1] | DMB SY      | LDR W3,[X2] ;
 DMB ST      | MOV W2,#1   |             ;
 MOV W2,#1   | STR W2,[X3] |             ;
 STR W2,[X3] |             |             ;

exists (1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat ISA2+dmb.st+dmb.sy+po.t
$KIT_WRAP ./ISA2+dmb.st+dmb.sy+po.exe -q $LITMUSOPTS || echo "KIT: ISA2+dmb.st+dmb.sy+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+dmb.st+po+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/ISA2+dmb.st+po+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+dmb.st+po+addr
"DMB.STdWW Rfe PodRW Rfe DpAddrdR Fre"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X3=z;
 2:X0=z; 2:X4=x;
}
 P0          | P1          | P2                  ;
 MOV W0,#1   | LDR W1,[X0] | LDR W1,[X0]         ;
 STR W0,[X1] | MOV W2,#1   | EOR W2,W1,W1        ;
 DMB ST      | STR W2,[X3] | LDR W3,[X4,W2,SXTW] ;
 MOV W2,#1   |             |                     ;
 STR W2,[X3] |             |                     ;

exists (1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat ISA2+dmb.st+po+addr.t
$KIT_WRAP ./ISA2+dmb.st+po+addr.exe -q $LITMUSOPTS || echo "KIT: ISA2+dmb.st+po+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+dmb.st+po+dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/ISA2+dmb.st+po+dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+dmb.st+po+dmb.ld
"DMB.STdWW Rfe PodRW Rfe DMB.LDdRR Fre"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X3=z;
 2:X0=z; 2:X2=x;
}
 P0          | P1          | P2          ;
 MOV W0,#1   | LDR W1,[X0] | LDR W1,[X0] ;
 STR W0,[X1] | MOV W2,#1   | DMB LD      ;
 DMB ST      | STR W2,[X3] | LDR W3,[X2] ;
 MOV W2,#1   |             |             ;
 STR W2,[X3] |             |             ;

exists (1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat ISA2+dmb.st+po+dmb.ld.t
$KIT_WRAP ./ISA2+dmb.st+po+dmb.ld.exe -q $LITMUSOPTS || echo "KIT: ISA2+dmb.st+po+dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+dmb.st+po+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/ISA2+dmb.st+po+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+dmb.st+po+po
"DMB.STdWW Rfe PodRW Rfe PodRR Fre"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X3=z;
 2:X0=z; 2:X2=x;
}
 P0          | P1          | P2          ;
 MOV W0,#1   | LDR W1,[X0] | LDR W1,[X0] ;
 STR W0,[X1] | MOV W2,#1   | LDR W3,[X2] ;
 DMB ST      | STR W2,[X3] |             ;
 MOV W2,#1   |             |             ;
 STR W2,[X3] |             |             ;

exists (1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat ISA2+dmb.st+po+po.t
$KIT_WRAP ./ISA2+dmb.st+po+po.exe -q $LITMUSOPTS || echo "KIT: ISA2+dmb.st+po+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+po+data+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/ISA2+po+data+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+po+data+addr
"PodWW Rfe DpDatadW Rfe DpAddrdR Fre"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X3=z;
 2:X0=z; 2:X4=x;
}
 P0          | P1           | P2                  ;
 MOV W0,#1   | LDR W1,[X0]  | LDR W1,[X0]         ;
 STR W0,[X1] | EOR W2,W1,W1 | EOR W2,W1,W1        ;
 MOV W2,#1   | ADD W2,W2,#1 | LDR W3,[X4,W2,SXTW] ;
 STR W2,[X3] | STR W2,[X3]  |                     ;

exists (1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat ISA2+po+data+addr.t
$KIT_WRAP ./ISA2+po+data+addr.exe -q $LITMUSOPTS || echo "KIT: ISA2+po+data+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+po+data+dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/ISA2+po+data+dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+po+data+dmb.ld
"PodWW Rfe DpDatadW Rfe DMB.LDdRR Fre"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X3=z;
 2:X0=z; 2:X2=x;
}
 P0          | P1           | P2          ;
 MOV W0,#1   | LDR W1,[X0]  | LDR W1,[X0] ;
 STR W0,[X1] | EOR W2,W1,W1 | DMB LD      ;
 MOV W2,#1   | ADD W2,W2,#1 | LDR W3,[X2] ;
 STR W2,[X3] | STR W2,[X3]  |             ;

exists (1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat ISA2+po+data+dmb.ld.t
$KIT_WRAP ./ISA2+po+data+dmb.ld.exe -q $LITMUSOPTS || echo "KIT: ISA2+po+data+dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+po+data+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/ISA2+po+data+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+po+data+po
"PodWW Rfe DpDatadW Rfe PodRR Fre"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X3=z;
 2:X0=z; 2:X2=x;
}
 P0          | P1           | P2          ;
 MOV W0,#1   | LDR W1,[X0]  | LDR W1,[X0] ;
 STR W0,[X1] | EOR W2,W1,W1 | LDR W3,[X2] ;
 MOV W2,#1   | ADD W2,W2,#1 |             ;
 STR W2,[X3] | STR W2,[X3]  |             ;

exists (1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat ISA2+po+data+po.t
$KIT_WRAP ./ISA2+po+data+po.exe -q $LITMUSOPTS || echo "KIT: ISA2+po+data+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+po+dmb.sy+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/ISA2+po+dmb.sy+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+po+dmb.sy+addr
"PodWW Rfe DMB.SYdRW Rfe DpAddrdR Fre"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X3=z;
 2:X0=z; 2:X4=x;
}
 P0          | P1          | P2                  ;
 MOV W0,#1   | LDR W1,[X0] | LDR W1,[X0]         ;
 STR W0,[X1] | DMB SY      | EOR W2,W1,W1        ;
 MOV W2,#1   | MOV W2,#1   | LDR W3,[X4,W2,SXTW] ;
 STR W2,[X3] | STR W2,[X3] |                     ;

exists (1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat ISA2+po+dmb.sy+addr.t
$KIT_WRAP ./ISA2+po+dmb.sy+addr.exe -q $LITMUSOPTS || echo "KIT: ISA2+po+dmb.sy+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+po+dmb.sy+dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/ISA2+po+dmb.sy+dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+po+dmb.sy+dmb.ld
"PodWW Rfe DMB.SYdRW Rfe DMB.LDdRR Fre"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X3=z;
 2:X0=z; 2:X2=x;
}
 P0          | P1          | P2          ;
 MOV W0,#1   | LDR W1,[X0] | LDR W1,[X0] ;
 STR W0,[X1] | DMB SY      | DMB LD      ;
 MOV W2,#1   | MOV W2,#1   | LDR W3,[X2] ;
 STR W2,[X3] | STR W2,[X3] |             ;

exists (1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat ISA2+po+dmb.sy+dmb.ld.t
$KIT_WRAP ./ISA2+po+dmb.sy+dmb.ld.exe -q $LITMUSOPTS || echo "KIT: ISA2+po+dmb.sy+dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+po+dmb.sy+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/ISA2+po+dmb.sy+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+po+dmb.sy+po
"PodWW Rfe DMB.SYdRW Rfe PodRR Fre"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X3=z;
 2:X0=z; 2:X2=x;
}
 P0          | P1          | P2          ;
 MOV W0,#1   | LDR W1,[X0] | LDR W1,[X0] ;
 STR W0,[X1] | DMB SY      | LDR W3,[X2] ;
 MOV W2,#1   | MOV W2,#1   |             ;
 STR W2,[X3] | STR W2,[X3] |             ;

exists (1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat ISA2+po+dmb.sy+po.t
$KIT_WRAP ./ISA2+po+dmb.sy+po.exe -q $LITMUSOPTS || echo "KIT: ISA2+po+dmb.sy+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+po+po+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/ISA2+po+po+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+po+po+addr
"PodWW Rfe PodRW Rfe DpAddrdR Fre"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X3=z;
 2:X0=z; 2:X4=x;
}
 P0          | P1          | P2                  ;
 MOV W0,#1   | LDR W1,[X0] | LDR W1,[X0]         ;
 STR W0,[X1] | MOV W2,#1   | EOR W2,W1,W1        ;
 MOV W2,#1   | STR W2,[X3] | LDR W3,[X4,W2,SXTW] ;
 STR W2,[X3] |             |                     ;

exists (1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat ISA2+po+po+addr.t
$KIT_WRAP ./ISA2+po+po+addr.exe -q $LITMUSOPTS || echo "KIT: ISA2+po+po+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+po+po+dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/ISA2+po+po+dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+po+po+dmb.ld
"PodWW Rfe PodRW Rfe DMB.LDdRR Fre"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X3=z;
 2:X0=z; 2:X2=x;
}
 P0          | P1          | P2          ;
 MOV W0,#1   | LDR W1,[X0] | LDR W1,[X0] ;
 STR W0,[X1] | MOV W2,#1   | DMB LD      ;
 MOV W2,#1   | STR W2,[X3] | LDR W3,[X2] ;
 STR W2,[X3] |             |             ;

exists (1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat ISA2+po+po+dmb.ld.t
$KIT_WRAP ./ISA2+po+po+dmb.ld.exe -q $LITMUSOPTS || echo "KIT: ISA2+po+po+dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/ISA2.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2
"PodWW Rfe PodRW Rfe PodRR Fre"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X3=z;
 2:X0=z; 2:X2=x;
}
 P0          | P1          | P2          ;
 MOV W0,#1   | LDR W1,[X0] | LDR W1,[X0] ;
 STR W0,[X1] | MOV W2,#1   | LDR W3,[X2] ;
 MOV W2,#1   | STR W2,[X3] |             ;
 STR W2,[X3] |             |             ;

exists (1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat ISA2.t
$KIT_WRAP ./ISA2.exe -q $LITMUSOPTS || echo "KIT: ISA2.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr+ctrl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/LB+addr+ctrl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr+ctrl
"DpAddrdW Rfe DpCtrldW Rfe"

{
 0:X0=x; 0:X4=y;
 1:X0=y; 1:X3=x;
}
 P0                  | P1           ;
 LDR W1,[X0]         | LDR W1,[X0]  ;
 EOR W2,W1,W1        | CBNZ W1,LC00 ;
 MOV W3,#1           | LC00:        ;
 STR W3,[X4,W2,SXTW] | MOV W2,#1    ;
                     | STR W2,[X3]  ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+addr+ctrl.t
$KIT_WRAP ./LB+addr+ctrl.exe -q $LITMUSOPTS || echo "KIT: LB+addr+ctrl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr+data.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/LB+addr+data.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr+data
"DpAddrdW Rfe DpDatadW Rfe"

{
 0:X0=x; 0:X4=y;
 1:X0=y; 1:X3=x;
}
 P0                  | P1           ;
 LDR W1,[X0]         | LDR W1,[X0]  ;
 EOR W2,W1,W1        | EOR W2,W1,W1 ;
 MOV W3,#1           | ADD W2,W2,#1 ;
 STR W3,[X4,W2,SXTW] | STR W2,[X3]  ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+addr+data.t
$KIT_WRAP ./LB+addr+data.exe -q $LITMUSOPTS || echo "KIT: LB+addr+data.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addr+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/LB+addr+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addr+po
"DpAddrdW Rfe PodRW Rfe"

{
 0:X0=x; 0:X4=y;
 1:X0=y; 1:X3=x;
}
 P0                  | P1          ;
 LDR W1,[X0]         | LDR W1,[X0] ;
 EOR W2,W1,W1        | MOV W2,#1   ;
 MOV W3,#1           | STR W2,[X3] ;
 STR W3,[X4,W2,SXTW] |             ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+addr+po.t
$KIT_WRAP ./LB+addr+po.exe -q $LITMUSOPTS || echo "KIT: LB+addr+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+addrs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/LB+addrs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+addrs
"DpAddrdW Rfe DpAddrdW Rfe"

{
 0:X0=x; 0:X4=y;
 1:X0=y; 1:X4=x;
}
 P0                  | P1                  ;
 LDR W1,[X0]         | LDR W1,[X0]         ;
 EOR W2,W1,W1        | EOR W2,W1,W1        ;
 MOV W3,#1           | MOV W3,#1           ;
 STR W3,[X4,W2,SXTW] | STR W3,[X4,W2,SXTW] ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+addrs.t
$KIT_WRAP ./LB+addrs.exe -q $LITMUSOPTS || echo "KIT: LB+addrs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ctrl+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/LB+ctrl+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ctrl+po
"DpCtrldW Rfe PodRW Rfe"

{
 0:X0=x; 0:X3=y;
 1:X0=y; 1:X3=x;
}
 P0           | P1          ;
 LDR W1,[X0]  | LDR W1,[X0] ;
 CBNZ W1,LC00 | MOV W2,#1   ;
 LC00:        | STR W2,[X3] ;
 MOV W2,#1    |             ;
 STR W2,[X3]  |             ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+ctrl+po.t
$KIT_WRAP ./LB+ctrl+po.exe -q $LITMUSOPTS || echo "KIT: LB+ctrl+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ctrls.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/LB+ctrls.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ctrls
"DpCtrldW Rfe DpCtrldW Rfe"

{
 0:X0=x; 0:X3=y;
 1:X0=y; 1:X3=x;
}
 P0           | P1           ;
 LDR W1,[X0]  | LDR W1,[X0]  ;
 CBNZ W1,LC00 | CBNZ W1,LC01 ;
 LC00:        | LC01:        ;
 MOV W2,#1    | MOV W2,#1    ;
 STR W2,[X3]  | STR W2,[X3]  ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+ctrls.t
$KIT_WRAP ./LB+ctrls.exe -q $LITMUSOPTS || echo "KIT: LB+ctrls.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data+ctrl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/LB+data+ctrl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data+ctrl
"DpDatadW Rfe DpCtrldW Rfe"

{
 0:X0=x; 0:X3=y;
 1:X0=y; 1:X3=x;
}
 P0           | P1           ;
 LDR W1,[X0]  | LDR W1,[X0]  ;
 EOR W2,W1,W1 | CBNZ W1,LC00 ;
 ADD W2,W2,#1 | LC00:        ;
 STR W2,[X3]  | MOV W2,#1    ;
              | STR W2,[X3]  ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+data+ctrl.t
$KIT_WRAP ./LB+data+ctrl.exe -q $LITMUSOPTS || echo "KIT: LB+data+ctrl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/LB+data+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data+po
"DpDatadW Rfe PodRW Rfe"

{
 0:X0=x; 0:X3=y;
 1:X0=y; 1:X3=x;
}
 P0           | P1          ;
 LDR W1,[X0]  | LDR W1,[X0] ;
 EOR W2,W1,W1 | MOV W2,#1   ;
 ADD W2,W2,#1 | STR W2,[X3] ;
 STR W2,[X3]  |             ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+data+po.t
$KIT_WRAP ./LB+data+po.exe -q $LITMUSOPTS || echo "KIT: LB+data+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+datas.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/LB+datas.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+datas
"DpDatadW Rfe DpDatadW Rfe"

{
 0:X0=x; 0:X3=y;
 1:X0=y; 1:X3=x;
}
 P0           | P1           ;
 LDR W1,[X0]  | LDR W1,[X0]  ;
 EOR W2,W1,W1 | EOR W2,W1,W1 ;
 ADD W2,W2,#1 | ADD W2,W2,#1 ;
 STR W2,[X3]  | STR W2,[X3]  ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+datas.t
$KIT_WRAP ./LB+datas.exe -q $LITMUSOPTS || echo "KIT: LB+datas.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.sy+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/LB+dmb.sy+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.sy+addr
"DMB.SYdRW Rfe DpAddrdW Rfe"

{
 0:X0=x; 0:X3=y;
 1:X0=y; 1:X4=x;
}
 P0          | P1                  ;
 LDR W1,[X0] | LDR W1,[X0]         ;
 DMB SY      | EOR W2,W1,W1        ;
 MOV W2,#1   | MOV W3,#1           ;
 STR W2,[X3] | STR W3,[X4,W2,SXTW] ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+dmb.sy+addr.t
$KIT_WRAP ./LB+dmb.sy+addr.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.sy+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.sy+ctrl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/LB+dmb.sy+ctrl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.sy+ctrl
"DMB.SYdRW Rfe DpCtrldW Rfe"

{
 0:X0=x; 0:X3=y;
 1:X0=y; 1:X3=x;
}
 P0          | P1           ;
 LDR W1,[X0] | LDR W1,[X0]  ;
 DMB SY      | CBNZ W1,LC00 ;
 MOV W2,#1   | LC00:        ;
 STR W2,[X3] | MOV W2,#1    ;
             | STR W2,[X3]  ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+dmb.sy+ctrl.t
$KIT_WRAP ./LB+dmb.sy+ctrl.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.sy+ctrl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.sy+data.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/LB+dmb.sy+data.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.sy+data
"DMB.SYdRW Rfe DpDatadW Rfe"

{
 0:X0=x; 0:X3=y;
 1:X0=y; 1:X3=x;
}
 P0          | P1           ;
 LDR W1,[X0] | LDR W1,[X0]  ;
 DMB SY      | EOR W2,W1,W1 ;
 MOV W2,#1   | ADD W2,W2,#1 ;
 STR W2,[X3] | STR W2,[X3]  ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+dmb.sy+data.t
$KIT_WRAP ./LB+dmb.sy+data.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.sy+data.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.sy+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/LB+dmb.sy+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.sy+po
"DMB.SYdRW Rfe PodRW Rfe"

{
 0:X0=x; 0:X3=y;
 1:X0=y; 1:X3=x;
}
 P0          | P1          ;
 LDR W1,[X0] | LDR W1,[X0] ;
 DMB SY      | MOV W2,#1   ;
 MOV W2,#1   | STR W2,[X3] ;
 STR W2,[X3] |             ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+dmb.sy+po.t
$KIT_WRAP ./LB+dmb.sy+po.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.sy+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/LB+dmb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.sys
"DMB.SYdRW Rfe DMB.SYdRW Rfe"

{
 0:X0=x; 0:X3=y;
 1:X0=y; 1:X3=x;
}
 P0          | P1          ;
 LDR W1,[X0] | LDR W1,[X0] ;
 DMB SY      | DMB SY      ;
 MOV W2,#1   | MOV W2,#1   ;
 STR W2,[X3] | STR W2,[X3] ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+dmb.sys.t
$KIT_WRAP ./LB+dmb.sys.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.sys.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/LB.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB
"PodRW Rfe PodRW Rfe"

{
 0:X0=x; 0:X3=y;
 1:X0=y; 1:X3=x;
}
 P0          | P1          ;
 LDR W1,[X0] | LDR W1,[X0] ;
 MOV W2,#1   | MOV W2,#1   ;
 STR W2,[X3] | STR W2,[X3] ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB.t
$KIT_WRAP ./LB.exe -q $LITMUSOPTS || echo "KIT: LB.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.st+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/MP+dmb.st+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.st+addr
"DMB.STdWW Rfe DpAddrdR Fre"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X4=x;
}
 P0          | P1                  ;
 MOV W0,#1   | LDR W1,[X0]         ;
 STR W0,[X1] | EOR W2,W1,W1        ;
 DMB ST      | LDR W3,[X4,W2,SXTW] ;
 MOV W2,#1   |                     ;
 STR W2,[X3] |                     ;

exists (1:X1=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.st+addr.t
$KIT_WRAP ./MP+dmb.st+addr.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.st+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.st+ctrl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/MP+dmb.st+ctrl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.st+ctrl
"DMB.STdWW Rfe DpCtrldR Fre"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X2=x;
}
 P0          | P1           ;
 MOV W0,#1   | LDR W1,[X0]  ;
 STR W0,[X1] | CBNZ W1,LC00 ;
 DMB ST      | LC00:        ;
 MOV W2,#1   | LDR W3,[X2]  ;
 STR W2,[X3] |              ;

exists (1:X1=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.st+ctrl.t
$KIT_WRAP ./MP+dmb.st+ctrl.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.st+ctrl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.st+ctrlisb.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/MP+dmb.st+ctrlisb.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.st+ctrlisb
"DMB.STdWW Rfe DpCtrlIsbdR Fre"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X2=x;
}
 P0          | P1           ;
 MOV W0,#1   | LDR W1,[X0]  ;
 STR W0,[X1] | CBNZ W1,LC00 ;
 DMB ST      | LC00:        ;
 MOV W2,#1   | ISB          ;
 STR W2,[X3] | LDR W3,[X2]  ;

exists (1:X1=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.st+ctrlisb.t
$KIT_WRAP ./MP+dmb.st+ctrlisb.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.st+ctrlisb.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.st+dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/MP+dmb.st+dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.st+dmb.ld
"DMB.STdWW Rfe DMB.LDdRR Fre"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W1,[X0] ;
 STR W0,[X1] | DMB LD      ;
 DMB ST      | LDR W3,[X2] ;
 MOV W2,#1   |             ;
 STR W2,[X3] |             ;

exists (1:X1=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.st+dmb.ld.t
$KIT_WRAP ./MP+dmb.st+dmb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.st+dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.st+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/MP+dmb.st+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.st+dmb.sy
"DMB.STdWW Rfe DMB.SYdRR Fre"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W1,[X0] ;
 STR W0,[X1] | DMB SY      ;
 DMB ST      | LDR W3,[X2] ;
 MOV W2,#1   |             ;
 STR W2,[X3] |             ;

exists (1:X1=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.st+dmb.sy.t
$KIT_WRAP ./MP+dmb.st+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.st+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.st+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/MP+dmb.st+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.st+po
"DMB.STdWW Rfe PodRR Fre"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W1,[X0] ;
 STR W0,[X1] | LDR W3,[X2] ;
 DMB ST      |             ;
 MOV W2,#1   |             ;
 STR W2,[X3] |             ;

exists (1:X1=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.st+po.t
$KIT_WRAP ./MP+dmb.st+po.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.st+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/MP+dmb.sy+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+addr
"DMB.SYdWW Rfe DpAddrdR Fre"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X4=x;
}
 P0          | P1                  ;
 MOV W0,#1   | LDR W1,[X0]         ;
 STR W0,[X1] | EOR W2,W1,W1        ;
 DMB SY      | LDR W3,[X4,W2,SXTW] ;
 MOV W2,#1   |                     ;
 STR W2,[X3] |                     ;

exists (1:X1=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.sy+addr.t
$KIT_WRAP ./MP+dmb.sy+addr.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+ctrl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/MP+dmb.sy+ctrl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+ctrl
"DMB.SYdWW Rfe DpCtrldR Fre"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X2=x;
}
 P0          | P1           ;
 MOV W0,#1   | LDR W1,[X0]  ;
 STR W0,[X1] | CBNZ W1,LC00 ;
 DMB SY      | LC00:        ;
 MOV W2,#1   | LDR W3,[X2]  ;
 STR W2,[X3] |              ;

exists (1:X1=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.sy+ctrl.t
$KIT_WRAP ./MP+dmb.sy+ctrl.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+ctrl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+ctrlisb.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/MP+dmb.sy+ctrlisb.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+ctrlisb
"DMB.SYdWW Rfe DpCtrlIsbdR Fre"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X2=x;
}
 P0          | P1           ;
 MOV W0,#1   | LDR W1,[X0]  ;
 STR W0,[X1] | CBNZ W1,LC00 ;
 DMB SY      | LC00:        ;
 MOV W2,#1   | ISB          ;
 STR W2,[X3] | LDR W3,[X2]  ;

exists (1:X1=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.sy+ctrlisb.t
$KIT_WRAP ./MP+dmb.sy+ctrlisb.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+ctrlisb.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/MP+dmb.sy+dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+dmb.ld
"DMB.SYdWW Rfe DMB.LDdRR Fre"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W1,[X0] ;
 STR W0,[X1] | DMB LD      ;
 DMB SY      | LDR W3,[X2] ;
 MOV W2,#1   |             ;
 STR W2,[X3] |             ;

exists (1:X1=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.sy+dmb.ld.t
$KIT_WRAP ./MP+dmb.sy+dmb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/MP+dmb.sy+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+po
"DMB.SYdWW Rfe PodRR Fre"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W1,[X0] ;
 STR W0,[X1] | LDR W3,[X2] ;
 DMB SY      |             ;
 MOV W2,#1   |             ;
 STR W2,[X3] |             ;

exists (1:X1=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.sy+po.t
$KIT_WRAP ./MP+dmb.sy+po.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/MP+dmb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sys
"DMB.SYdWW Rfe DMB.SYdRR Fre"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W1,[X0] ;
 STR W0,[X1] | DMB SY      ;
 DMB SY      | LDR W3,[X2] ;
 MOV W2,#1   |             ;
 STR W2,[X3] |             ;

exists (1:X1=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+dmb.sys.t
$KIT_WRAP ./MP+dmb.sys.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sys.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+po+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/MP+po+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+po+addr
"PodWW Rfe DpAddrdR Fre"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X4=x;
}
 P0          | P1                  ;
 MOV W0,#1   | LDR W1,[X0]         ;
 STR W0,[X1] | EOR W2,W1,W1        ;
 MOV W2,#1   | LDR W3,[X4,W2,SXTW] ;
 STR W2,[X3] |                     ;

exists (1:X1=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+po+addr.t
$KIT_WRAP ./MP+po+addr.exe -q $LITMUSOPTS || echo "KIT: MP+po+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+po+ctrl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/MP+po+ctrl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+po+ctrl
"PodWW Rfe DpCtrldR Fre"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X2=x;
}
 P0          | P1           ;
 MOV W0,#1   | LDR W1,[X0]  ;
 STR W0,[X1] | CBNZ W1,LC00 ;
 MOV W2,#1   | LC00:        ;
 STR W2,[X3] | LDR W3,[X2]  ;

exists (1:X1=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+po+ctrl.t
$KIT_WRAP ./MP+po+ctrl.exe -q $LITMUSOPTS || echo "KIT: MP+po+ctrl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+po+ctrlisb.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/MP+po+ctrlisb.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+po+ctrlisb
"PodWW Rfe DpCtrlIsbdR Fre"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X2=x;
}
 P0          | P1           ;
 MOV W0,#1   | LDR W1,[X0]  ;
 STR W0,[X1] | CBNZ W1,LC00 ;
 MOV W2,#1   | LC00:        ;
 STR W2,[X3] | ISB          ;
             | LDR W3,[X2]  ;

exists (1:X1=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+po+ctrlisb.t
$KIT_WRAP ./MP+po+ctrlisb.exe -q $LITMUSOPTS || echo "KIT: MP+po+ctrlisb.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+po+dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/MP+po+dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+po+dmb.ld
"PodWW Rfe DMB.LDdRR Fre"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W1,[X0] ;
 STR W0,[X1] | DMB LD      ;
 MOV W2,#1   | LDR W3,[X2] ;
 STR W2,[X3] |             ;

exists (1:X1=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+po+dmb.ld.t
$KIT_WRAP ./MP+po+dmb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+po+dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/MP+po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+po+dmb.sy
"PodWW Rfe DMB.SYdRR Fre"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W1,[X0] ;
 STR W0,[X1] | DMB SY      ;
 MOV W2,#1   | LDR W3,[X2] ;
 STR W2,[X3] |             ;

exists (1:X1=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP+po+dmb.sy.t
$KIT_WRAP ./MP+po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: MP+po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/MP.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP
"PodWW Rfe PodRR Fre"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W1,[X0] ;
 STR W0,[X1] | LDR W3,[X2] ;
 MOV W2,#1   |             ;
 STR W2,[X3] |             ;

exists (1:X1=1 /\ 1:X3=0)
Generated assembler
EOF
cat MP.t
$KIT_WRAP ./MP.exe -q $LITMUSOPTS || echo "KIT: MP.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.st+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/R+dmb.st+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.st+dmb.sy
"DMB.STdWW Coe DMB.SYdWR Fre"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB ST      | DMB SY      ;
 MOV W2,#1   | LDR W3,[X2] ;
 STR W2,[X3] |             ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.st+dmb.sy.t
$KIT_WRAP ./R+dmb.st+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: R+dmb.st+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.st+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/R+dmb.st+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.st+po
"DMB.STdWW Coe PodWR Fre"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB ST      | LDR W3,[X2] ;
 MOV W2,#1   |             ;
 STR W2,[X3] |             ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.st+po.t
$KIT_WRAP ./R+dmb.st+po.exe -q $LITMUSOPTS || echo "KIT: R+dmb.st+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sy+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/R+dmb.sy+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sy+po
"DMB.SYdWW Coe PodWR Fre"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB SY      | LDR W3,[X2] ;
 MOV W2,#1   |             ;
 STR W2,[X3] |             ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.sy+po.t
$KIT_WRAP ./R+dmb.sy+po.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sy+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/R+dmb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sys
"DMB.SYdWW Coe DMB.SYdWR Fre"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB SY      | DMB SY      ;
 MOV W2,#1   | LDR W3,[X2] ;
 STR W2,[X3] |             ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+dmb.sys.t
$KIT_WRAP ./R+dmb.sys.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sys.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/R+po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+po+dmb.sy
"PodWW Coe DMB.SYdWR Fre"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 MOV W2,#1   | DMB SY      ;
 STR W2,[X3] | LDR W3,[X2] ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R+po+dmb.sy.t
$KIT_WRAP ./R+po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: R+po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/R.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R
"PodWW Coe PodWR Fre"

{
 0:X1=x; 0:X3=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X1] ;
 MOV W2,#1   | LDR W3,[X2] ;
 STR W2,[X3] |             ;

exists ([y]=2 /\ 1:X3=0)
Generated assembler
EOF
cat R.t
$KIT_WRAP ./R.exe -q $LITMUSOPTS || echo "KIT: R.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.st+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/S+dmb.st+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.st+addr
"DMB.STdWW Rfe DpAddrdW Coe"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X4=x;
}
 P0          | P1                  ;
 MOV W0,#2   | LDR W1,[X0]         ;
 STR W0,[X1] | EOR W2,W1,W1        ;
 DMB ST      | MOV W3,#1           ;
 MOV W2,#1   | STR W3,[X4,W2,SXTW] ;
 STR W2,[X3] |                     ;

exists ([x]=2 /\ 1:X1=1)
Generated assembler
EOF
cat S+dmb.st+addr.t
$KIT_WRAP ./S+dmb.st+addr.exe -q $LITMUSOPTS || echo "KIT: S+dmb.st+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.st+data.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/S+dmb.st+data.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.st+data
"DMB.STdWW Rfe DpDatadW Coe"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X3=x;
}
 P0          | P1           ;
 MOV W0,#2   | LDR W1,[X0]  ;
 STR W0,[X1] | EOR W2,W1,W1 ;
 DMB ST      | ADD W2,W2,#1 ;
 MOV W2,#1   | STR W2,[X3]  ;
 STR W2,[X3] |              ;

exists ([x]=2 /\ 1:X1=1)
Generated assembler
EOF
cat S+dmb.st+data.t
$KIT_WRAP ./S+dmb.st+data.exe -q $LITMUSOPTS || echo "KIT: S+dmb.st+data.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.st+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/S+dmb.st+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.st+dmb.sy
"DMB.STdWW Rfe DMB.SYdRW Coe"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X3=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W1,[X0] ;
 STR W0,[X1] | DMB SY      ;
 DMB ST      | MOV W2,#1   ;
 MOV W2,#1   | STR W2,[X3] ;
 STR W2,[X3] |             ;

exists ([x]=2 /\ 1:X1=1)
Generated assembler
EOF
cat S+dmb.st+dmb.sy.t
$KIT_WRAP ./S+dmb.st+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+dmb.st+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.st+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/S+dmb.st+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.st+po
"DMB.STdWW Rfe PodRW Coe"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X3=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W1,[X0] ;
 STR W0,[X1] | MOV W2,#1   ;
 DMB ST      | STR W2,[X3] ;
 MOV W2,#1   |             ;
 STR W2,[X3] |             ;

exists ([x]=2 /\ 1:X1=1)
Generated assembler
EOF
cat S+dmb.st+po.t
$KIT_WRAP ./S+dmb.st+po.exe -q $LITMUSOPTS || echo "KIT: S+dmb.st+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/S+dmb.sy+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+addr
"DMB.SYdWW Rfe DpAddrdW Coe"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X4=x;
}
 P0          | P1                  ;
 MOV W0,#2   | LDR W1,[X0]         ;
 STR W0,[X1] | EOR W2,W1,W1        ;
 DMB SY      | MOV W3,#1           ;
 MOV W2,#1   | STR W3,[X4,W2,SXTW] ;
 STR W2,[X3] |                     ;

exists ([x]=2 /\ 1:X1=1)
Generated assembler
EOF
cat S+dmb.sy+addr.t
$KIT_WRAP ./S+dmb.sy+addr.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+data.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/S+dmb.sy+data.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+data
"DMB.SYdWW Rfe DpDatadW Coe"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X3=x;
}
 P0          | P1           ;
 MOV W0,#2   | LDR W1,[X0]  ;
 STR W0,[X1] | EOR W2,W1,W1 ;
 DMB SY      | ADD W2,W2,#1 ;
 MOV W2,#1   | STR W2,[X3]  ;
 STR W2,[X3] |              ;

exists ([x]=2 /\ 1:X1=1)
Generated assembler
EOF
cat S+dmb.sy+data.t
$KIT_WRAP ./S+dmb.sy+data.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+data.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/S+dmb.sy+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+po
"DMB.SYdWW Rfe PodRW Coe"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X3=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W1,[X0] ;
 STR W0,[X1] | MOV W2,#1   ;
 DMB SY      | STR W2,[X3] ;
 MOV W2,#1   |             ;
 STR W2,[X3] |             ;

exists ([x]=2 /\ 1:X1=1)
Generated assembler
EOF
cat S+dmb.sy+po.t
$KIT_WRAP ./S+dmb.sy+po.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/S+dmb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sys
"DMB.SYdWW Rfe DMB.SYdRW Coe"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X3=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W1,[X0] ;
 STR W0,[X1] | DMB SY      ;
 DMB SY      | MOV W2,#1   ;
 MOV W2,#1   | STR W2,[X3] ;
 STR W2,[X3] |             ;

exists ([x]=2 /\ 1:X1=1)
Generated assembler
EOF
cat S+dmb.sys.t
$KIT_WRAP ./S+dmb.sys.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sys.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+po+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/S+po+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+po+addr
"PodWW Rfe DpAddrdW Coe"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X4=x;
}
 P0          | P1                  ;
 MOV W0,#2   | LDR W1,[X0]         ;
 STR W0,[X1] | EOR W2,W1,W1        ;
 MOV W2,#1   | MOV W3,#1           ;
 STR W2,[X3] | STR W3,[X4,W2,SXTW] ;

exists ([x]=2 /\ 1:X1=1)
Generated assembler
EOF
cat S+po+addr.t
$KIT_WRAP ./S+po+addr.exe -q $LITMUSOPTS || echo "KIT: S+po+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+po+data.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/S+po+data.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+po+data
"PodWW Rfe DpDatadW Coe"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X3=x;
}
 P0          | P1           ;
 MOV W0,#2   | LDR W1,[X0]  ;
 STR W0,[X1] | EOR W2,W1,W1 ;
 MOV W2,#1   | ADD W2,W2,#1 ;
 STR W2,[X3] | STR W2,[X3]  ;

exists ([x]=2 /\ 1:X1=1)
Generated assembler
EOF
cat S+po+data.t
$KIT_WRAP ./S+po+data.exe -q $LITMUSOPTS || echo "KIT: S+po+data.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/S+po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+po+dmb.sy
"PodWW Rfe DMB.SYdRW Coe"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X3=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W1,[X0] ;
 STR W0,[X1] | DMB SY      ;
 MOV W2,#1   | MOV W2,#1   ;
 STR W2,[X3] | STR W2,[X3] ;

exists ([x]=2 /\ 1:X1=1)
Generated assembler
EOF
cat S+po+dmb.sy.t
$KIT_WRAP ./S+po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: S+po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/S.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S
"PodWW Rfe PodRW Coe"

{
 0:X1=x; 0:X3=y;
 1:X0=y; 1:X3=x;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W1,[X0] ;
 STR W0,[X1] | MOV W2,#1   ;
 MOV W2,#1   | STR W2,[X3] ;
 STR W2,[X3] |             ;

exists ([x]=2 /\ 1:X1=1)
Generated assembler
EOF
cat S.t
$KIT_WRAP ./S.exe -q $LITMUSOPTS || echo "KIT: S.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.sy+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/SB+dmb.sy+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.sy+po
"DMB.SYdWR Fre PodWR Fre"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB SY      | LDR W3,[X2] ;
 LDR W3,[X2] |             ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.sy+po.t
$KIT_WRAP ./SB+dmb.sy+po.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.sy+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/SB+dmb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.sys
"DMB.SYdWR Fre DMB.SYdWR Fre"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 DMB SY      | DMB SY      ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.sys.t
$KIT_WRAP ./SB+dmb.sys.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.sys.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/SB.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB
"PodWR Fre PodWR Fre"

{
 0:X1=x; 0:X2=y;
 1:X1=y; 1:X2=x;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X1] ;
 LDR W3,[X2] | LDR W3,[X2] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB.t
$KIT_WRAP ./SB.exe -q $LITMUSOPTS || echo "KIT: SB.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f Swp+amo.swp-dmb.sy+amo.swp-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/Swp+amo.swp-dmb.sy+amo.swp-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 Swp+amo.swp-dmb.sy+amo.swp-po
"Amo.Swp DMB.SYdWW Rfe Amo.Swp PodWW Rfe"

{
 0:X0=x; 0:X4=y;
 1:X0=y; 1:X4=x;
}
 P0             | P1             ;
 MOV W2,#2      | MOV W2,#2      ;
 SWP W2,W1,[X0] | SWP W2,W1,[X0] ;
 DMB SY         | MOV W3,#1      ;
 MOV W3,#1      | STR W3,[X4]    ;
 STR W3,[X4]    |                ;

exists ([x]=2 /\ [y]=2 /\ 0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat Swp+amo.swp-dmb.sy+amo.swp-po.t
$KIT_WRAP ./Swp+amo.swp-dmb.sy+amo.swp-po.exe -q $LITMUSOPTS || echo "KIT: Swp+amo.swp-dmb.sy+amo.swp-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f Swp+amo.swp-dmb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/Swp+amo.swp-dmb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 Swp+amo.swp-dmb.sys
"Amo.Swp DMB.SYdWW Rfe Amo.Swp DMB.SYdWW Rfe"

{
 0:X0=x; 0:X4=y;
 1:X0=y; 1:X4=x;
}
 P0             | P1             ;
 MOV W2,#2      | MOV W2,#2      ;
 SWP W2,W1,[X0] | SWP W2,W1,[X0] ;
 DMB SY         | DMB SY         ;
 MOV W3,#1      | MOV W3,#1      ;
 STR W3,[X4]    | STR W3,[X4]    ;

exists ([x]=2 /\ [y]=2 /\ 0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat Swp+amo.swp-dmb.sys.t
$KIT_WRAP ./Swp+amo.swp-dmb.sys.exe -q $LITMUSOPTS || echo "KIT: Swp+amo.swp-dmb.sys.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f Swp+amo.swp-pos.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/Swp+amo.swp-pos.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 Swp+amo.swp-pos
"Amo.Swp PodWW Rfe Amo.Swp PodWW Rfe"

{
 0:X0=x; 0:X4=y;
 1:X0=y; 1:X4=x;
}
 P0             | P1             ;
 MOV W2,#2      | MOV W2,#2      ;
 SWP W2,W1,[X0] | SWP W2,W1,[X0] ;
 MOV W3,#1      | MOV W3,#1      ;
 STR W3,[X4]    | STR W3,[X4]    ;

exists ([x]=2 /\ [y]=2 /\ 0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat Swp+amo.swp-pos.t
$KIT_WRAP ./Swp+amo.swp-pos.exe -q $LITMUSOPTS || echo "KIT: Swp+amo.swp-pos.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SwpMP+amo.swp-dmb.sy+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/SwpMP+amo.swp-dmb.sy+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SwpMP+amo.swp-dmb.sy+dmb.sy
"Rfe Amo.Swp DMB.SYdWW Rfe DMB.SYdRR Fre"

{
 0:X1=x;
 1:X0=x; 1:X4=y;
 2:X0=y; 2:X2=x;
}
 P0          | P1             | P2          ;
 MOV W0,#1   | MOV W2,#2      | LDR W1,[X0] ;
 STR W0,[X1] | SWP W2,W1,[X0] | DMB SY      ;
             | DMB SY         | LDR W3,[X2] ;
             | MOV W3,#1      |             ;
             | STR W3,[X4]    |             ;

exists ([x]=2 /\ 1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat SwpMP+amo.swp-dmb.sy+dmb.sy.t
$KIT_WRAP ./SwpMP+amo.swp-dmb.sy+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: SwpMP+amo.swp-dmb.sy+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SwpMP+amo.swp-dmb.sy+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/SwpMP+amo.swp-dmb.sy+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SwpMP+amo.swp-dmb.sy+po
"Rfe Amo.Swp DMB.SYdWW Rfe PodRR Fre"

{
 0:X1=x;
 1:X0=x; 1:X4=y;
 2:X0=y; 2:X2=x;
}
 P0          | P1             | P2          ;
 MOV W0,#1   | MOV W2,#2      | LDR W1,[X0] ;
 STR W0,[X1] | SWP W2,W1,[X0] | LDR W3,[X2] ;
             | DMB SY         |             ;
             | MOV W3,#1      |             ;
             | STR W3,[X4]    |             ;

exists ([x]=2 /\ 1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat SwpMP+amo.swp-dmb.sy+po.t
$KIT_WRAP ./SwpMP+amo.swp-dmb.sy+po.exe -q $LITMUSOPTS || echo "KIT: SwpMP+amo.swp-dmb.sy+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SwpMP+amo.swp-po+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/SwpMP+amo.swp-po+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SwpMP+amo.swp-po+dmb.sy
"Rfe Amo.Swp PodWW Rfe DMB.SYdRR Fre"

{
 0:X1=x;
 1:X0=x; 1:X4=y;
 2:X0=y; 2:X2=x;
}
 P0          | P1             | P2          ;
 MOV W0,#1   | MOV W2,#2      | LDR W1,[X0] ;
 STR W0,[X1] | SWP W2,W1,[X0] | DMB SY      ;
             | MOV W3,#1      | LDR W3,[X2] ;
             | STR W3,[X4]    |             ;

exists ([x]=2 /\ 1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat SwpMP+amo.swp-po+dmb.sy.t
$KIT_WRAP ./SwpMP+amo.swp-po+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: SwpMP+amo.swp-po+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SwpMP+amo.swp-po+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/SwpMP+amo.swp-po+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SwpMP+amo.swp-po+po
"Rfe Amo.Swp PodWW Rfe PodRR Fre"

{
 0:X1=x;
 1:X0=x; 1:X4=y;
 2:X0=y; 2:X2=x;
}
 P0          | P1             | P2          ;
 MOV W0,#1   | MOV W2,#2      | LDR W1,[X0] ;
 STR W0,[X1] | SWP W2,W1,[X0] | LDR W3,[X2] ;
             | MOV W3,#1      |             ;
             | STR W3,[X4]    |             ;

exists ([x]=2 /\ 1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat SwpMP+amo.swp-po+po.t
$KIT_WRAP ./SwpMP+amo.swp-po+po.exe -q $LITMUSOPTS || echo "KIT: SwpMP+amo.swp-po+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+addr+ctrlisb.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/WRC+addr+ctrlisb.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+addr+ctrlisb
"Rfe DpAddrdW Rfe DpCtrlIsbdR Fre"

{
 0:X1=x;
 1:X0=x; 1:X4=y;
 2:X0=y; 2:X2=x;
}
 P0          | P1                  | P2           ;
 MOV W0,#1   | LDR W1,[X0]         | LDR W1,[X0]  ;
 STR W0,[X1] | EOR W2,W1,W1        | CBNZ W1,LC00 ;
             | MOV W3,#1           | LC00:        ;
             | STR W3,[X4,W2,SXTW] | ISB          ;
             |                     | LDR W3,[X2]  ;

exists (1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat WRC+addr+ctrlisb.t
$KIT_WRAP ./WRC+addr+ctrlisb.exe -q $LITMUSOPTS || echo "KIT: WRC+addr+ctrlisb.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+addr+dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/WRC+addr+dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+addr+dmb.ld
"Rfe DpAddrdW Rfe DMB.LDdRR Fre"

{
 0:X1=x;
 1:X0=x; 1:X4=y;
 2:X0=y; 2:X2=x;
}
 P0          | P1                  | P2          ;
 MOV W0,#1   | LDR W1,[X0]         | LDR W1,[X0] ;
 STR W0,[X1] | EOR W2,W1,W1        | DMB LD      ;
             | MOV W3,#1           | LDR W3,[X2] ;
             | STR W3,[X4,W2,SXTW] |             ;

exists (1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat WRC+addr+dmb.ld.t
$KIT_WRAP ./WRC+addr+dmb.ld.exe -q $LITMUSOPTS || echo "KIT: WRC+addr+dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+addr+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/WRC+addr+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+addr+po
"Rfe DpAddrdW Rfe PodRR Fre"

{
 0:X1=x;
 1:X0=x; 1:X4=y;
 2:X0=y; 2:X2=x;
}
 P0          | P1                  | P2          ;
 MOV W0,#1   | LDR W1,[X0]         | LDR W1,[X0] ;
 STR W0,[X1] | EOR W2,W1,W1        | LDR W3,[X2] ;
             | MOV W3,#1           |             ;
             | STR W3,[X4,W2,SXTW] |             ;

exists (1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat WRC+addr+po.t
$KIT_WRAP ./WRC+addr+po.exe -q $LITMUSOPTS || echo "KIT: WRC+addr+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+addrs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/WRC+addrs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+addrs
"Rfe DpAddrdW Rfe DpAddrdR Fre"

{
 0:X1=x;
 1:X0=x; 1:X4=y;
 2:X0=y; 2:X4=x;
}
 P0          | P1                  | P2                  ;
 MOV W0,#1   | LDR W1,[X0]         | LDR W1,[X0]         ;
 STR W0,[X1] | EOR W2,W1,W1        | EOR W2,W1,W1        ;
             | MOV W3,#1           | LDR W3,[X4,W2,SXTW] ;
             | STR W3,[X4,W2,SXTW] |                     ;

exists (1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat WRC+addrs.t
$KIT_WRAP ./WRC+addrs.exe -q $LITMUSOPTS || echo "KIT: WRC+addrs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+ctrl+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/WRC+ctrl+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+ctrl+addr
"Rfe DpCtrldW Rfe DpAddrdR Fre"

{
 0:X1=x;
 1:X0=x; 1:X3=y;
 2:X0=y; 2:X4=x;
}
 P0          | P1           | P2                  ;
 MOV W0,#1   | LDR W1,[X0]  | LDR W1,[X0]         ;
 STR W0,[X1] | CBNZ W1,LC00 | EOR W2,W1,W1        ;
             | LC00:        | LDR W3,[X4,W2,SXTW] ;
             | MOV W2,#1    |                     ;
             | STR W2,[X3]  |                     ;

exists (1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat WRC+ctrl+addr.t
$KIT_WRAP ./WRC+ctrl+addr.exe -q $LITMUSOPTS || echo "KIT: WRC+ctrl+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+ctrl+ctrlisb.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/WRC+ctrl+ctrlisb.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+ctrl+ctrlisb
"Rfe DpCtrldW Rfe DpCtrlIsbdR Fre"

{
 0:X1=x;
 1:X0=x; 1:X3=y;
 2:X0=y; 2:X2=x;
}
 P0          | P1           | P2           ;
 MOV W0,#1   | LDR W1,[X0]  | LDR W1,[X0]  ;
 STR W0,[X1] | CBNZ W1,LC00 | CBNZ W1,LC01 ;
             | LC00:        | LC01:        ;
             | MOV W2,#1    | ISB          ;
             | STR W2,[X3]  | LDR W3,[X2]  ;

exists (1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat WRC+ctrl+ctrlisb.t
$KIT_WRAP ./WRC+ctrl+ctrlisb.exe -q $LITMUSOPTS || echo "KIT: WRC+ctrl+ctrlisb.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+ctrl+dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/WRC+ctrl+dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+ctrl+dmb.ld
"Rfe DpCtrldW Rfe DMB.LDdRR Fre"

{
 0:X1=x;
 1:X0=x; 1:X3=y;
 2:X0=y; 2:X2=x;
}
 P0          | P1           | P2          ;
 MOV W0,#1   | LDR W1,[X0]  | LDR W1,[X0] ;
 STR W0,[X1] | CBNZ W1,LC00 | DMB LD      ;
             | LC00:        | LDR W3,[X2] ;
             | MOV W2,#1    |             ;
             | STR W2,[X3]  |             ;

exists (1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat WRC+ctrl+dmb.ld.t
$KIT_WRAP ./WRC+ctrl+dmb.ld.exe -q $LITMUSOPTS || echo "KIT: WRC+ctrl+dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+ctrl+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/WRC+ctrl+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+ctrl+po
"Rfe DpCtrldW Rfe PodRR Fre"

{
 0:X1=x;
 1:X0=x; 1:X3=y;
 2:X0=y; 2:X2=x;
}
 P0          | P1           | P2          ;
 MOV W0,#1   | LDR W1,[X0]  | LDR W1,[X0] ;
 STR W0,[X1] | CBNZ W1,LC00 | LDR W3,[X2] ;
             | LC00:        |             ;
             | MOV W2,#1    |             ;
             | STR W2,[X3]  |             ;

exists (1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat WRC+ctrl+po.t
$KIT_WRAP ./WRC+ctrl+po.exe -q $LITMUSOPTS || echo "KIT: WRC+ctrl+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+data+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/WRC+data+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+data+addr
"Rfe DpDatadW Rfe DpAddrdR Fre"

{
 0:X1=x;
 1:X0=x; 1:X3=y;
 2:X0=y; 2:X4=x;
}
 P0          | P1           | P2                  ;
 MOV W0,#1   | LDR W1,[X0]  | LDR W1,[X0]         ;
 STR W0,[X1] | EOR W2,W1,W1 | EOR W2,W1,W1        ;
             | ADD W2,W2,#1 | LDR W3,[X4,W2,SXTW] ;
             | STR W2,[X3]  |                     ;

exists (1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat WRC+data+addr.t
$KIT_WRAP ./WRC+data+addr.exe -q $LITMUSOPTS || echo "KIT: WRC+data+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+data+ctrlisb.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/WRC+data+ctrlisb.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+data+ctrlisb
"Rfe DpDatadW Rfe DpCtrlIsbdR Fre"

{
 0:X1=x;
 1:X0=x; 1:X3=y;
 2:X0=y; 2:X2=x;
}
 P0          | P1           | P2           ;
 MOV W0,#1   | LDR W1,[X0]  | LDR W1,[X0]  ;
 STR W0,[X1] | EOR W2,W1,W1 | CBNZ W1,LC00 ;
             | ADD W2,W2,#1 | LC00:        ;
             | STR W2,[X3]  | ISB          ;
             |              | LDR W3,[X2]  ;

exists (1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat WRC+data+ctrlisb.t
$KIT_WRAP ./WRC+data+ctrlisb.exe -q $LITMUSOPTS || echo "KIT: WRC+data+ctrlisb.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+data+dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/WRC+data+dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+data+dmb.ld
"Rfe DpDatadW Rfe DMB.LDdRR Fre"

{
 0:X1=x;
 1:X0=x; 1:X3=y;
 2:X0=y; 2:X2=x;
}
 P0          | P1           | P2          ;
 MOV W0,#1   | LDR W1,[X0]  | LDR W1,[X0] ;
 STR W0,[X1] | EOR W2,W1,W1 | DMB LD      ;
             | ADD W2,W2,#1 | LDR W3,[X2] ;
             | STR W2,[X3]  |             ;

exists (1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat WRC+data+dmb.ld.t
$KIT_WRAP ./WRC+data+dmb.ld.exe -q $LITMUSOPTS || echo "KIT: WRC+data+dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+data+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/WRC+data+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+data+po
"Rfe DpDatadW Rfe PodRR Fre"

{
 0:X1=x;
 1:X0=x; 1:X3=y;
 2:X0=y; 2:X2=x;
}
 P0          | P1           | P2          ;
 MOV W0,#1   | LDR W1,[X0]  | LDR W1,[X0] ;
 STR W0,[X1] | EOR W2,W1,W1 | LDR W3,[X2] ;
             | ADD W2,W2,#1 |             ;
             | STR W2,[X3]  |             ;

exists (1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat WRC+data+po.t
$KIT_WRAP ./WRC+data+po.exe -q $LITMUSOPTS || echo "KIT: WRC+data+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+dmb.sy+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/WRC+dmb.sy+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+dmb.sy+addr
"Rfe DMB.SYdRW Rfe DpAddrdR Fre"

{
 0:X1=x;
 1:X0=x; 1:X3=y;
 2:X0=y; 2:X4=x;
}
 P0          | P1          | P2                  ;
 MOV W0,#1   | LDR W1,[X0] | LDR W1,[X0]         ;
 STR W0,[X1] | DMB SY      | EOR W2,W1,W1        ;
             | MOV W2,#1   | LDR W3,[X4,W2,SXTW] ;
             | STR W2,[X3] |                     ;

exists (1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat WRC+dmb.sy+addr.t
$KIT_WRAP ./WRC+dmb.sy+addr.exe -q $LITMUSOPTS || echo "KIT: WRC+dmb.sy+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+dmb.sy+ctrlisb.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/WRC+dmb.sy+ctrlisb.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+dmb.sy+ctrlisb
"Rfe DMB.SYdRW Rfe DpCtrlIsbdR Fre"

{
 0:X1=x;
 1:X0=x; 1:X3=y;
 2:X0=y; 2:X2=x;
}
 P0          | P1          | P2           ;
 MOV W0,#1   | LDR W1,[X0] | LDR W1,[X0]  ;
 STR W0,[X1] | DMB SY      | CBNZ W1,LC00 ;
             | MOV W2,#1   | LC00:        ;
             | STR W2,[X3] | ISB          ;
             |             | LDR W3,[X2]  ;

exists (1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat WRC+dmb.sy+ctrlisb.t
$KIT_WRAP ./WRC+dmb.sy+ctrlisb.exe -q $LITMUSOPTS || echo "KIT: WRC+dmb.sy+ctrlisb.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+dmb.sy+dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/WRC+dmb.sy+dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+dmb.sy+dmb.ld
"Rfe DMB.SYdRW Rfe DMB.LDdRR Fre"

{
 0:X1=x;
 1:X0=x; 1:X3=y;
 2:X0=y; 2:X2=x;
}
 P0          | P1          | P2          ;
 MOV W0,#1   | LDR W1,[X0] | LDR W1,[X0] ;
 STR W0,[X1] | DMB SY      | DMB LD      ;
             | MOV W2,#1   | LDR W3,[X2] ;
             | STR W2,[X3] |             ;

exists (1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat WRC+dmb.sy+dmb.ld.t
$KIT_WRAP ./WRC+dmb.sy+dmb.ld.exe -q $LITMUSOPTS || echo "KIT: WRC+dmb.sy+dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+dmb.sy+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/WRC+dmb.sy+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+dmb.sy+po
"Rfe DMB.SYdRW Rfe PodRR Fre"

{
 0:X1=x;
 1:X0=x; 1:X3=y;
 2:X0=y; 2:X2=x;
}
 P0          | P1          | P2          ;
 MOV W0,#1   | LDR W1,[X0] | LDR W1,[X0] ;
 STR W0,[X1] | DMB SY      | LDR W3,[X2] ;
             | MOV W2,#1   |             ;
             | STR W2,[X3] |             ;

exists (1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat WRC+dmb.sy+po.t
$KIT_WRAP ./WRC+dmb.sy+po.exe -q $LITMUSOPTS || echo "KIT: WRC+dmb.sy+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+po+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/WRC+po+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+po+addr
"Rfe PodRW Rfe DpAddrdR Fre"

{
 0:X1=x;
 1:X0=x; 1:X3=y;
 2:X0=y; 2:X4=x;
}
 P0          | P1          | P2                  ;
 MOV W0,#1   | LDR W1,[X0] | LDR W1,[X0]         ;
 STR W0,[X1] | MOV W2,#1   | EOR W2,W1,W1        ;
             | STR W2,[X3] | LDR W3,[X4,W2,SXTW] ;

exists (1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat WRC+po+addr.t
$KIT_WRAP ./WRC+po+addr.exe -q $LITMUSOPTS || echo "KIT: WRC+po+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+po+ctrlisb.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/WRC+po+ctrlisb.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+po+ctrlisb
"Rfe PodRW Rfe DpCtrlIsbdR Fre"

{
 0:X1=x;
 1:X0=x; 1:X3=y;
 2:X0=y; 2:X2=x;
}
 P0          | P1          | P2           ;
 MOV W0,#1   | LDR W1,[X0] | LDR W1,[X0]  ;
 STR W0,[X1] | MOV W2,#1   | CBNZ W1,LC00 ;
             | STR W2,[X3] | LC00:        ;
             |             | ISB          ;
             |             | LDR W3,[X2]  ;

exists (1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat WRC+po+ctrlisb.t
$KIT_WRAP ./WRC+po+ctrlisb.exe -q $LITMUSOPTS || echo "KIT: WRC+po+ctrlisb.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+po+dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/WRC+po+dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+po+dmb.ld
"Rfe PodRW Rfe DMB.LDdRR Fre"

{
 0:X1=x;
 1:X0=x; 1:X3=y;
 2:X0=y; 2:X2=x;
}
 P0          | P1          | P2          ;
 MOV W0,#1   | LDR W1,[X0] | LDR W1,[X0] ;
 STR W0,[X1] | MOV W2,#1   | DMB LD      ;
             | STR W2,[X3] | LDR W3,[X2] ;

exists (1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat WRC+po+dmb.ld.t
$KIT_WRAP ./WRC+po+dmb.ld.exe -q $LITMUSOPTS || echo "KIT: WRC+po+dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/gen/WRC.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC
"Rfe PodRW Rfe PodRR Fre"

{
 0:X1=x;
 1:X0=x; 1:X3=y;
 2:X0=y; 2:X2=x;
}
 P0          | P1          | P2          ;
 MOV W0,#1   | LDR W1,[X0] | LDR W1,[X0] ;
 STR W0,[X1] | MOV W2,#1   | LDR W3,[X2] ;
             | STR W2,[X3] |             ;

exists (1:X1=1 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat WRC.t
$KIT_WRAP ./WRC.exe -q $LITMUSOPTS || echo "KIT: WRC.exe exit status $?"
fi
sleep $SLEEP

cat <<'EOF'
Revision exported, version 7.58
Command line: litmus7 -mach ../stress/cfg/arm64-second.cfg -o ../stress/arm64-second/src/weakcore_gen weakcore/gen/2+2W+dmb.st+dmb.sy.litmus weakcore/gen/2+2W+dmb.st+po.litmus weakcore/gen/2+2W+dmb.sts.litmus weakcore/gen/2+2W+dmb.sy+po.litmus weakcore/gen/2+2W+dmb.sys.litmus weakcore/gen/2+2W.litmus weakcore/gen/Cas+amo.cas-dmb.sy+amo.cas-po.litmus weakcore/gen/Cas+amo.cas-dmb.sys.litmus weakcore/gen/Cas+amo.cas-pos.litmus weakcore/gen/CasMP+amo.cas-dmb.sy+dmb.sy.litmus weakcore/gen/CasMP+amo.cas-dmb.sy+po.litmus weakcore/gen/CasMP+amo.cas-po+dmb.sy.litmus weakcore/gen/CasMP+amo.cas-po+po.litmus weakcore/gen/CoRR+addrs.litmus weakcore/gen/CoRR+dmb.sys.litmus weakcore/gen/CoRR.litmus weakcore/gen/CoRW1+addrs.litmus weakcore/gen/CoRW1+dmb.sys.litmus weakcore/gen/CoRW1.litmus weakcore/gen/CoRW2+dmb.sys.litmus weakcore/gen/CoRW2.litmus weakcore/gen/CoWR+dmb.sys.litmus weakcore/gen/CoWR.litmus weakcore/gen/CoWW+dmb.sys.litmus weakcore/gen/CoWW.litmus weakcore/gen/IRIW+addr+po.litmus weakcore/gen/IRIW+addrs.litmus weakcore/gen/IRIW+dmb.sy+addr.litmus weakcore/gen/IRIW+dmb.sy+po.litmus weakcore/gen/IRIW+dmb.sys.litmus weakcore/gen/IRIW.litmus weakcore/gen/ISA2+dmb.st+data+addr.litmus weakcore/gen/ISA2+dmb.st+data+dmb.ld.litmus weakcore/gen/ISA2+dmb.st+data+po.litmus weakcore/gen/ISA2+dmb.st+dmb.sy+addr.litmus weakcore/gen/ISA2+dmb.st+dmb.sy+dmb.ld.litmus weakcore/gen/ISA2+dmb.st+dmb.sy+po.litmus weakcore/gen/ISA2+dmb.st+po+addr.litmus weakcore/gen/ISA2+dmb.st+po+dmb.ld.litmus weakcore/gen/ISA2+dmb.st+po+po.litmus weakcore/gen/ISA2+po+data+addr.litmus weakcore/gen/ISA2+po+data+dmb.ld.litmus weakcore/gen/ISA2+po+data+po.litmus weakcore/gen/ISA2+po+dmb.sy+addr.litmus weakcore/gen/ISA2+po+dmb.sy+dmb.ld.litmus weakcore/gen/ISA2+po+dmb.sy+po.litmus weakcore/gen/ISA2+po+po+addr.litmus weakcore/gen/ISA2+po+po+dmb.ld.litmus weakcore/gen/ISA2.litmus weakcore/gen/LB+addr+ctrl.litmus weakcore/gen/LB+addr+data.litmus weakcore/gen/LB+addr+po.litmus weakcore/gen/LB+addrs.litmus weakcore/gen/LB+ctrl+po.litmus weakcore/gen/LB+ctrls.litmus weakcore/gen/LB+data+ctrl.litmus weakcore/gen/LB+data+po.litmus weakcore/gen/LB+datas.litmus weakcore/gen/LB+dmb.sy+addr.litmus weakcore/gen/LB+dmb.sy+ctrl.litmus weakcore/gen/LB+dmb.sy+data.litmus weakcore/gen/LB+dmb.sy+po.litmus weakcore/gen/LB+dmb.sys.litmus weakcore/gen/LB.litmus weakcore/gen/MP+dmb.st+addr.litmus weakcore/gen/MP+dmb.st+ctrl.litmus weakcore/gen/MP+dmb.st+ctrlisb.litmus weakcore/gen/MP+dmb.st+dmb.ld.litmus weakcore/gen/MP+dmb.st+dmb.sy.litmus weakcore/gen/MP+dmb.st+po.litmus weakcore/gen/MP+dmb.sy+addr.litmus weakcore/gen/MP+dmb.sy+ctrl.litmus weakcore/gen/MP+dmb.sy+ctrlisb.litmus weakcore/gen/MP+dmb.sy+dmb.ld.litmus weakcore/gen/MP+dmb.sy+po.litmus weakcore/gen/MP+dmb.sys.litmus weakcore/gen/MP+po+addr.litmus weakcore/gen/MP+po+ctrl.litmus weakcore/gen/MP+po+ctrlisb.litmus weakcore/gen/MP+po+dmb.ld.litmus weakcore/gen/MP+po+dmb.sy.litmus weakcore/gen/MP.litmus weakcore/gen/R+dmb.st+dmb.sy.litmus weakcore/gen/R+dmb.st+po.litmus weakcore/gen/R+dmb.sy+po.litmus weakcore/gen/R+dmb.sys.litmus weakcore/gen/R+po+dmb.sy.litmus weakcore/gen/R.litmus weakcore/gen/S+dmb.st+addr.litmus weakcore/gen/S+dmb.st+data.litmus weakcore/gen/S+dmb.st+dmb.sy.litmus weakcore/gen/S+dmb.st+po.litmus weakcore/gen/S+dmb.sy+addr.litmus weakcore/gen/S+dmb.sy+data.litmus weakcore/gen/S+dmb.sy+po.litmus weakcore/gen/S+dmb.sys.litmus weakcore/gen/S+po+addr.litmus weakcore/gen/S+po+data.litmus weakcore/gen/S+po+dmb.sy.litmus weakcore/gen/S.litmus weakcore/gen/SB+dmb.sy+po.litmus weakcore/gen/SB+dmb.sys.litmus weakcore/gen/SB.litmus weakcore/gen/Swp+amo.swp-dmb.sy+amo.swp-po.litmus weakcore/gen/Swp+amo.swp-dmb.sys.litmus weakcore/gen/Swp+amo.swp-pos.litmus weakcore/gen/SwpMP+amo.swp-dmb.sy+dmb.sy.litmus weakcore/gen/SwpMP+amo.swp-dmb.sy+po.litmus weakcore/gen/SwpMP+amo.swp-po+dmb.sy.litmus weakcore/gen/SwpMP+amo.swp-po+po.litmus weakcore/gen/WRC+addr+ctrlisb.litmus weakcore/gen/WRC+addr+dmb.ld.litmus weakcore/gen/WRC+addr+po.litmus weakcore/gen/WRC+addrs.litmus weakcore/gen/WRC+ctrl+addr.litmus weakcore/gen/WRC+ctrl+ctrlisb.litmus weakcore/gen/WRC+ctrl+dmb.ld.litmus weakcore/gen/WRC+ctrl+po.litmus weakcore/gen/WRC+data+addr.litmus weakcore/gen/WRC+data+ctrlisb.litmus weakcore/gen/WRC+data+dmb.ld.litmus weakcore/gen/WRC+data+po.litmus weakcore/gen/WRC+dmb.sy+addr.litmus weakcore/gen/WRC+dmb.sy+ctrlisb.litmus weakcore/gen/WRC+dmb.sy+dmb.ld.litmus weakcore/gen/WRC+dmb.sy+po.litmus weakcore/gen/WRC+po+addr.litmus weakcore/gen/WRC+po+ctrlisb.litmus weakcore/gen/WRC+po+dmb.ld.litmus weakcore/gen/WRC.litmus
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
