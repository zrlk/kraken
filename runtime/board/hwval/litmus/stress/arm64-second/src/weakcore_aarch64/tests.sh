#!/bin/sh

date
LITMUSOPTS="${@:-$LITMUSOPTS}"
SLEEP=0
if [ ! -f BitOpsValue.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/BitOpsValue.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 BitOpsValue

{
 0:X14=x;
 1:X14=x;
}
 P0                 | P1                 ;
 MOV W11,#6         | MOV W11,#3         ;
 LDSET W11,W0,[X14] | MVN W11,W11        ;
                    | LDCLR W11,W0,[X14] ;

exists ([x]=2)
Generated assembler
EOF
cat BitOpsValue.t
$KIT_WRAP ./BitOpsValue.exe -q $LITMUSOPTS || echo "KIT: BitOpsValue.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CASAtomic.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/CASAtomic.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CASAtomic

{
 0:X14=x;
 1:X14=x;
}
 P0               | P1               ;
 MOV W0,#0        | MOV W0,#0        ;
 MOV W11,#1       | MOV W11,#2       ;
 CAS W0,W11,[X14] | CAS W0,W11,[X14] ;

exists (0:X0=0 /\ 1:X0=0)
Generated assembler
EOF
cat CASAtomic.t
$KIT_WRAP ./CASAtomic.exe -q $LITMUSOPTS || echo "KIT: CASAtomic.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CoRR.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/CoRR.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CoRR

{
 0:X14=x;
 1:X14=x;
}
 P0           | P1           ;
 MOV W8,#1    | LDR W0,[X14] ;
 STR W8,[X14] | LDR W1,[X14] ;

exists (1:X0=1 /\ 1:X1=0)
Generated assembler
EOF
cat CoRR.t
$KIT_WRAP ./CoRR.exe -q $LITMUSOPTS || echo "KIT: CoRR.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CoRW1.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/CoRW1.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CoRW1

{
 0:X14=x;
}
 P0           ;
 LDR W0,[X14] ;
 MOV W8,#1    ;
 STR W8,[X14] ;

exists (0:X0=1)
Generated assembler
EOF
cat CoRW1.t
$KIT_WRAP ./CoRW1.exe -q $LITMUSOPTS || echo "KIT: CoRW1.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CoRW1b.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/CoRW1b.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CoRW1b

{
 0:X14=x;
 1:X14=x;
}
 P0           | P1           ;
 LDR W0,[X14] | MOV W8,#2    ;
 MOV W8,#1    | STR W8,[X14] ;
 STR W8,[X14] |              ;

exists (0:X0=1 /\ [x]=1)
Generated assembler
EOF
cat CoRW1b.t
$KIT_WRAP ./CoRW1b.exe -q $LITMUSOPTS || echo "KIT: CoRW1b.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f IRIW+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/IRIW+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 IRIW+dmb.sy

{
 0:X14=x;
 1:X14=y;
 2:X14=x; 2:X15=y;
 3:X14=y; 3:X15=x;
}
 P0           | P1           | P2           | P3           ;
 MOV W8,#1    | MOV W8,#1    | LDR W0,[X14] | LDR W0,[X14] ;
 STR W8,[X14] | STR W8,[X14] | DMB SY       | DMB SY       ;
              |              | LDR W1,[X15] | LDR W1,[X15] ;

exists (2:X0=1 /\ 2:X1=0 /\ 3:X0=1 /\ 3:X1=0)
Generated assembler
EOF
cat IRIW+dmb.sy.t
$KIT_WRAP ./IRIW+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: IRIW+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f IRIW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/IRIW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 IRIW

{
 0:X14=x;
 1:X14=y;
 2:X14=x; 2:X15=y;
 3:X14=y; 3:X15=x;
}
 P0           | P1           | P2           | P3           ;
 MOV W8,#1    | MOV W8,#1    | LDR W0,[X14] | LDR W0,[X14] ;
 STR W8,[X14] | STR W8,[X14] | LDR W1,[X15] | LDR W1,[X15] ;

exists (2:X0=1 /\ 2:X1=0 /\ 3:X0=1 /\ 3:X1=0)
Generated assembler
EOF
cat IRIW.t
$KIT_WRAP ./IRIW.exe -q $LITMUSOPTS || echo "KIT: IRIW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+cas.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/LB+cas.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+cas

{
 0:X14=x; 0:X15=y;
 1:X14=y; 1:X15=x;
}
 P0               | P1               ;
 LDR W4,[X14]     | LDR W4,[X14]     ;
 MOV W0,#0        | MOV W0,#0        ;
 MOV W11,#1       | MOV W11,#1       ;
 CAS W0,W11,[X15] | CAS W0,W11,[X15] ;

exists (0:X4=1 /\ 1:X4=1)
Generated assembler
EOF
cat LB+cas.t
$KIT_WRAP ./LB+cas.exe -q $LITMUSOPTS || echo "KIT: LB+cas.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+ctrl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/LB+ctrl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+ctrl

{
 0:X14=y; 0:X15=x;
 1:X14=x; 1:X15=y;
}
 P0           | P1           ;
 LDR W0,[X14] | LDR W0,[X14] ;
 CBNZ W0,L00  | CBNZ W0,L10  ;
 L00:         | L10:         ;
 MOV W8,#1    | MOV W8,#1    ;
 STR W8,[X15] | STR W8,[X15] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+ctrl.t
$KIT_WRAP ./LB+ctrl.exe -q $LITMUSOPTS || echo "KIT: LB+ctrl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+data.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/LB+data.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+data

{
 0:X14=y; 0:X15=x;
 1:X14=x; 1:X15=y;
}
 P0           | P1           ;
 LDR W0,[X14] | LDR W0,[X14] ;
 EOR W8,W0,W0 | EOR W8,W0,W0 ;
 ADD W8,W8,#1 | ADD W8,W8,#1 ;
 STR W8,[X15] | STR W8,[X15] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+data.t
$KIT_WRAP ./LB+data.exe -q $LITMUSOPTS || echo "KIT: LB+data.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+xadd.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/LB+xadd.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+xadd

{
 0:X14=x; 0:X15=y;
 1:X14=y; 1:X15=x;
}
 P0                 | P1                 ;
 LDR W4,[X14]       | LDR W4,[X14]       ;
 MOV W11,#1         | MOV W11,#1         ;
 LDADD W11,W0,[X15] | LDADD W11,W0,[X15] ;

exists (0:X4=1 /\ 1:X4=1)
Generated assembler
EOF
cat LB+xadd.t
$KIT_WRAP ./LB+xadd.exe -q $LITMUSOPTS || echo "KIT: LB+xadd.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/LB.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB

{
 0:X14=y; 0:X15=x;
 1:X14=x; 1:X15=y;
}
 P0           | P1           ;
 LDR W0,[X14] | LDR W0,[X14] ;
 MOV W8,#1    | MOV W8,#1    ;
 STR W8,[X15] | STR W8,[X15] ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB.t
$KIT_WRAP ./LB.exe -q $LITMUSOPTS || echo "KIT: LB.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+cas+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/MP+cas+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+cas+po

{
 0:X14=x; 0:X15=y;
 1:X14=y; 1:X15=x;
}
 P0               | P1           ;
 MOV W8,#1        | LDR W0,[X14] ;
 STR W8,[X14]     | LDR W4,[X15] ;
 MOV W0,#0        |              ;
 MOV W11,#1       |              ;
 CAS W0,W11,[X15] |              ;

exists (1:X0=1 /\ 1:X4=0)
Generated assembler
EOF
cat MP+cas+po.t
$KIT_WRAP ./MP+cas+po.exe -q $LITMUSOPTS || echo "KIT: MP+cas+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+casl+ldar.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/MP+casl+ldar.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+casl+ldar

{
 0:X14=x; 0:X15=y;
 1:X14=y; 1:X15=x;
}
 P0                | P1            ;
 MOV W8,#1         | LDAR W0,[X14] ;
 STR W8,[X14]      | LDR W4,[X15]  ;
 MOV W0,#0         |               ;
 MOV W11,#1        |               ;
 CASL W0,W11,[X15] |               ;

exists (1:X0=1 /\ 1:X4=0)
Generated assembler
EOF
cat MP+casl+ldar.t
$KIT_WRAP ./MP+casl+ldar.exe -q $LITMUSOPTS || echo "KIT: MP+casl+ldar.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.st+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/MP+dmb.st+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.st+addr

{
 0:X14=x; 0:X15=y;
 1:X14=y; 1:X15=x;
}
 P0           | P1                  ;
 MOV W8,#1    | LDR W0,[X14]        ;
 STR W8,[X14] | EOR W8,W0,W0        ;
 DMB ST       | ADD X10,X15,W8,SXTW ;
 MOV W8,#1    | LDR W1,[X10]        ;
 STR W8,[X15] |                     ;

exists (1:X0=1 /\ 1:X1=0)
Generated assembler
EOF
cat MP+dmb.st+addr.t
$KIT_WRAP ./MP+dmb.st+addr.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.st+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.st+ctrl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/MP+dmb.st+ctrl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.st+ctrl

{
 0:X14=x; 0:X15=y;
 1:X14=y; 1:X15=x;
}
 P0           | P1           ;
 MOV W8,#1    | LDR W0,[X14] ;
 STR W8,[X14] | CBNZ W0,L10  ;
 DMB ST       | L10:         ;
 MOV W8,#1    | LDR W1,[X15] ;
 STR W8,[X15] |              ;

exists (1:X0=1 /\ 1:X1=0)
Generated assembler
EOF
cat MP+dmb.st+ctrl.t
$KIT_WRAP ./MP+dmb.st+ctrl.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.st+ctrl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.st+ctrlisb.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/MP+dmb.st+ctrlisb.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.st+ctrlisb

{
 0:X14=x; 0:X15=y;
 1:X14=y; 1:X15=x;
}
 P0           | P1           ;
 MOV W8,#1    | LDR W0,[X14] ;
 STR W8,[X14] | CBNZ W0,L10  ;
 DMB ST       | L10:         ;
 MOV W8,#1    | ISB          ;
 STR W8,[X15] | LDR W1,[X15] ;

exists (1:X0=1 /\ 1:X1=0)
Generated assembler
EOF
cat MP+dmb.st+ctrlisb.t
$KIT_WRAP ./MP+dmb.st+ctrlisb.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.st+ctrlisb.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.st+dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/MP+dmb.st+dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.st+dmb.ld

{
 0:X14=x; 0:X15=y;
 1:X14=y; 1:X15=x;
}
 P0           | P1           ;
 MOV W8,#1    | LDR W0,[X14] ;
 STR W8,[X14] | DMB LD       ;
 DMB ST       | LDR W1,[X15] ;
 MOV W8,#1    |              ;
 STR W8,[X15] |              ;

exists (1:X0=1 /\ 1:X1=0)
Generated assembler
EOF
cat MP+dmb.st+dmb.ld.t
$KIT_WRAP ./MP+dmb.st+dmb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.st+dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.st+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/MP+dmb.st+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.st+po

{
 0:X14=x; 0:X15=y;
 1:X14=y; 1:X15=x;
}
 P0           | P1           ;
 MOV W8,#1    | LDR W0,[X14] ;
 STR W8,[X14] | LDR W1,[X15] ;
 DMB ST       |              ;
 MOV W8,#1    |              ;
 STR W8,[X15] |              ;

exists (1:X0=1 /\ 1:X1=0)
Generated assembler
EOF
cat MP+dmb.st+po.t
$KIT_WRAP ./MP+dmb.st+po.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.st+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+cas-addrRs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/MP+dmb.sy+cas-addrRs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+cas-addrRs

{
 0:X14=x; 0:X15=y;
 1:X14=y; 1:X15=x;
}
 P0           | P1                  ;
 MOV W8,#1    | MOV W0,#1           ;
 STR W8,[X14] | MOV W11,#2          ;
 DMB SY       | CAS W0,W11,[X14]    ;
 MOV W8,#1    | EOR W8,W0,W0        ;
 STR W8,[X15] | ADD X10,X15,W8,SXTW ;
              | LDR W5,[X10]        ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+dmb.sy+cas-addrRs.t
$KIT_WRAP ./MP+dmb.sy+cas-addrRs.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+cas-addrRs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+casa-addrRs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/MP+dmb.sy+casa-addrRs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+casa-addrRs

{
 0:X14=x; 0:X15=y;
 1:X14=y; 1:X15=x;
}
 P0           | P1                  ;
 MOV W8,#1    | MOV W0,#1           ;
 STR W8,[X14] | MOV W11,#2          ;
 DMB SY       | CASA W0,W11,[X14]   ;
 MOV W8,#1    | EOR W8,W0,W0        ;
 STR W8,[X15] | ADD X10,X15,W8,SXTW ;
              | LDR W5,[X10]        ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+dmb.sy+casa-addrRs.t
$KIT_WRAP ./MP+dmb.sy+casa-addrRs.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+casa-addrRs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+casal-addrRs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/MP+dmb.sy+casal-addrRs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+casal-addrRs

{
 0:X14=x; 0:X15=y;
 1:X14=y; 1:X15=x;
}
 P0           | P1                  ;
 MOV W8,#1    | MOV W0,#1           ;
 STR W8,[X14] | MOV W11,#2          ;
 DMB SY       | CASAL W0,W11,[X14]  ;
 MOV W8,#1    | EOR W8,W0,W0        ;
 STR W8,[X15] | ADD X10,X15,W8,SXTW ;
              | LDR W5,[X10]        ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+dmb.sy+casal-addrRs.t
$KIT_WRAP ./MP+dmb.sy+casal-addrRs.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+casal-addrRs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+casl-addrRs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/MP+dmb.sy+casl-addrRs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+casl-addrRs

{
 0:X14=x; 0:X15=y;
 1:X14=y; 1:X15=x;
}
 P0           | P1                  ;
 MOV W8,#1    | MOV W0,#1           ;
 STR W8,[X14] | MOV W11,#2          ;
 DMB SY       | CASL W0,W11,[X14]   ;
 MOV W8,#1    | EOR W8,W0,W0        ;
 STR W8,[X15] | ADD X10,X15,W8,SXTW ;
              | LDR W5,[X10]        ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+dmb.sy+casl-addrRs.t
$KIT_WRAP ./MP+dmb.sy+casl-addrRs.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+casl-addrRs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+data-rfi-ldar.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/MP+dmb.sy+data-rfi-ldar.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+data-rfi-ldar

{
 0:X14=x; 0:X15=y;
 1:X14=y; 1:X15=z; 1:X16=x;
}
 P0           | P1            ;
 MOV W8,#1    | LDR W0,[X14]  ;
 STR W8,[X14] | EOR W8,W0,W0  ;
 DMB SY       | ADD W8,W8,#1  ;
 MOV W8,#1    | STR W8,[X15]  ;
 STR W8,[X15] | LDAR W7,[X15] ;
              | LDR W5,[X16]  ;

exists (1:X0=1 /\ 1:X7=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+dmb.sy+data-rfi-ldar.t
$KIT_WRAP ./MP+dmb.sy+data-rfi-ldar.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+data-rfi-ldar.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+data-rfi-ldr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/MP+dmb.sy+data-rfi-ldr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+data-rfi-ldr

{
 0:X14=x; 0:X15=y;
 1:X14=y; 1:X15=z; 1:X16=x;
}
 P0           | P1           ;
 MOV W8,#1    | LDR W0,[X14] ;
 STR W8,[X14] | EOR W8,W0,W0 ;
 DMB SY       | ADD W8,W8,#1 ;
 MOV W8,#1    | STR W8,[X15] ;
 STR W8,[X15] | LDR W7,[X15] ;
              | DMB LD       ;
              | LDR W5,[X16] ;

exists (1:X0=1 /\ 1:X7=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+dmb.sy+data-rfi-ldr.t
$KIT_WRAP ./MP+dmb.sy+data-rfi-ldr.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+data-rfi-ldr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+ldr-addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/MP+dmb.sy+ldr-addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+ldr-addr

{
 0:X14=x; 0:X15=y;
 1:X14=y; 1:X15=x;
}
 P0           | P1                  ;
 MOV W8,#1    | LDR W0,[X14]        ;
 STR W8,[X14] | EOR W8,W0,W0        ;
 DMB SY       | ADD X10,X15,W8,SXTW ;
 MOV W8,#1    | LDR W5,[X10]        ;
 STR W8,[X15] |                     ;

exists (1:X0=1 /\ 1:X5=0)
Generated assembler
EOF
cat MP+dmb.sy+ldr-addr.t
$KIT_WRAP ./MP+dmb.sy+ldr-addr.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+ldr-addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+po+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/MP+po+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+po+addr

{
 0:X14=x; 0:X15=y;
 1:X14=y; 1:X15=x;
}
 P0           | P1                  ;
 MOV W8,#1    | LDR W0,[X14]        ;
 STR W8,[X14] | EOR W8,W0,W0        ;
 MOV W8,#1    | ADD X10,X15,W8,SXTW ;
 STR W8,[X15] | LDR W1,[X10]        ;

exists (1:X0=1 /\ 1:X1=0)
Generated assembler
EOF
cat MP+po+addr.t
$KIT_WRAP ./MP+po+addr.exe -q $LITMUSOPTS || echo "KIT: MP+po+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+po+dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/MP+po+dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+po+dmb.ld

{
 0:X14=x; 0:X15=y;
 1:X14=y; 1:X15=x;
}
 P0           | P1           ;
 MOV W8,#1    | LDR W0,[X14] ;
 STR W8,[X14] | DMB LD       ;
 MOV W8,#1    | LDR W1,[X15] ;
 STR W8,[X15] |              ;

exists (1:X0=1 /\ 1:X1=0)
Generated assembler
EOF
cat MP+po+dmb.ld.t
$KIT_WRAP ./MP+po+dmb.ld.exe -q $LITMUSOPTS || echo "KIT: MP+po+dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+stlr+ldar.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/MP+stlr+ldar.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+stlr+ldar

{
 0:X14=x; 0:X15=y;
 1:X14=y; 1:X15=x;
}
 P0            | P1            ;
 MOV W8,#1     | LDAR W0,[X14] ;
 STR W8,[X14]  | LDR W1,[X15]  ;
 MOV W8,#1     |               ;
 STLR W8,[X15] |               ;

exists (1:X0=1 /\ 1:X1=0)
Generated assembler
EOF
cat MP+stlr+ldar.t
$KIT_WRAP ./MP+stlr+ldar.exe -q $LITMUSOPTS || echo "KIT: MP+stlr+ldar.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+stlr+ldr-str-rfi-ldar.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/MP+stlr+ldr-str-rfi-ldar.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+stlr+ldr-str-rfi-ldar

{
 0:X14=y; 0:X15=x;
 1:X14=x; 1:X15=y;
}
 P0            | P1            ;
 MOV W8,#1     | LDR W0,[X14]  ;
 STR W8,[X14]  | MOV W8,#2     ;
 MOV W8,#1     | STR W8,[X14]  ;
 STLR W8,[X15] | LDAR W1,[X14] ;
               | LDR W2,[X15]  ;

exists (1:X0=1 /\ 1:X1=2 /\ 1:X2=0)
Generated assembler
EOF
cat MP+stlr+ldr-str-rfi-ldar.t
$KIT_WRAP ./MP+stlr+ldr-str-rfi-ldar.exe -q $LITMUSOPTS || echo "KIT: MP+stlr+ldr-str-rfi-ldar.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+stlr+swp-rfi-ldar.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/MP+stlr+swp-rfi-ldar.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+stlr+swp-rfi-ldar

{
 0:X14=y; 0:X15=x;
 1:X14=x; 1:X15=y;
}
 P0            | P1               ;
 MOV W8,#1     | MOV W11,#2       ;
 STR W8,[X14]  | SWP W11,W0,[X14] ;
 MOV W8,#1     | LDAR W1,[X14]    ;
 STLR W8,[X15] | LDR W2,[X15]     ;

exists (1:X0=1 /\ 1:X1=2 /\ 1:X2=0)
Generated assembler
EOF
cat MP+stlr+swp-rfi-ldar.t
$KIT_WRAP ./MP+stlr+swp-rfi-ldar.exe -q $LITMUSOPTS || echo "KIT: MP+stlr+swp-rfi-ldar.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+xadd+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/MP+xadd+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+xadd+po

{
 0:X14=x; 0:X15=y;
 1:X14=y; 1:X15=x;
}
 P0                 | P1           ;
 MOV W8,#1          | LDR W0,[X14] ;
 STR W8,[X14]       | LDR W4,[X15] ;
 MOV W11,#1         |              ;
 LDADD W11,W0,[X15] |              ;

exists (1:X0=1 /\ 1:X4=0)
Generated assembler
EOF
cat MP+xadd+po.t
$KIT_WRAP ./MP+xadd+po.exe -q $LITMUSOPTS || echo "KIT: MP+xadd+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+xaddl+ldar.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/MP+xaddl+ldar.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+xaddl+ldar

{
 0:X14=x; 0:X15=y;
 1:X14=y; 1:X15=x;
}
 P0                  | P1            ;
 MOV W8,#1           | LDAR W0,[X14] ;
 STR W8,[X14]        | LDR W4,[X15]  ;
 MOV W11,#1          |               ;
 LDADDL W11,W0,[X15] |               ;

exists (1:X0=1 /\ 1:X4=0)
Generated assembler
EOF
cat MP+xaddl+ldar.t
$KIT_WRAP ./MP+xaddl+ldar.exe -q $LITMUSOPTS || echo "KIT: MP+xaddl+ldar.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+cas.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/SB+cas.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+cas

{
 0:X14=x; 0:X15=y;
 1:X14=y; 1:X15=x;
}
 P0               | P1               ;
 MOV W0,#0        | MOV W0,#0        ;
 MOV W11,#1       | MOV W11,#1       ;
 CAS W0,W11,[X14] | CAS W0,W11,[X14] ;
 LDR W4,[X15]     | LDR W4,[X15]     ;

exists (0:X4=0 /\ 1:X4=0)
Generated assembler
EOF
cat SB+cas.t
$KIT_WRAP ./SB+cas.exe -q $LITMUSOPTS || echo "KIT: SB+cas.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.st-rfi-ldar+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/SB+dmb.st-rfi-ldar+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.st-rfi-ldar+dmb.sy

{
 0:X14=x; 0:X15=y; 0:X16=z;
 1:X14=z; 1:X15=x;
}
 P0            | P1           ;
 MOV W8,#1     | MOV W8,#1    ;
 STR W8,[X14]  | STR W8,[X14] ;
 DMB ST        | DMB SY       ;
 MOV W8,#1     | LDR W2,[X15] ;
 STR W8,[X15]  |              ;
 LDAR W2,[X15] |              ;
 LDR W4,[X16]  |              ;

exists (0:X2=1 /\ 0:X4=0 /\ 1:X2=0)
Generated assembler
EOF
cat SB+dmb.st-rfi-ldar+dmb.sy.t
$KIT_WRAP ./SB+dmb.st-rfi-ldar+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.st-rfi-ldar+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/SB+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.sy

{
 0:X14=x; 0:X15=y;
 1:X14=y; 1:X15=x;
}
 P0           | P1           ;
 MOV W8,#1    | MOV W8,#1    ;
 STR W8,[X14] | STR W8,[X14] ;
 DMB SY       | DMB SY       ;
 LDR W0,[X15] | LDR W0,[X15] ;

exists (0:X0=0 /\ 1:X0=0)
Generated assembler
EOF
cat SB+dmb.sy.t
$KIT_WRAP ./SB+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+rfi-dmb.ld.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/SB+rfi-dmb.ld.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+rfi-dmb.ld

{
 0:X14=x; 0:X15=y;
 1:X14=y; 1:X15=x;
}
 P0           | P1           ;
 MOV W8,#1    | MOV W8,#1    ;
 STR W8,[X14] | STR W8,[X14] ;
 LDR W2,[X14] | LDR W2,[X14] ;
 DMB LD       | DMB LD       ;
 LDR W4,[X15] | LDR W4,[X15] ;

exists (0:X2=1 /\ 0:X4=0 /\ 1:X2=1 /\ 1:X4=0)
Generated assembler
EOF
cat SB+rfi-dmb.ld.t
$KIT_WRAP ./SB+rfi-dmb.ld.exe -q $LITMUSOPTS || echo "KIT: SB+rfi-dmb.ld.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+swp-rfi-ldar+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/SB+swp-rfi-ldar+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+swp-rfi-ldar+dmb.sy

{
 0:X14=x; 0:X15=y;
 1:X14=y; 1:X15=x;
}
 P0               | P1           ;
 MOV W11,#1       | MOV W8,#1    ;
 SWP W11,W0,[X14] | STR W8,[X14] ;
 LDAR W1,[X14]    | DMB SY       ;
 LDR W2,[X15]     | LDR W0,[X15] ;

exists (0:X1=1 /\ 0:X2=0 /\ 1:X0=0)
Generated assembler
EOF
cat SB+swp-rfi-ldar+dmb.sy.t
$KIT_WRAP ./SB+swp-rfi-ldar+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: SB+swp-rfi-ldar+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+xadd.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/SB+xadd.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+xadd

{
 0:X14=x; 0:X15=y;
 1:X14=y; 1:X15=x;
}
 P0                 | P1                 ;
 MOV W11,#1         | MOV W11,#1         ;
 LDADD W11,W0,[X14] | LDADD W11,W0,[X14] ;
 LDR W4,[X15]       | LDR W4,[X15]       ;

exists (0:X4=0 /\ 1:X4=0)
Generated assembler
EOF
cat SB+xadd.t
$KIT_WRAP ./SB+xadd.exe -q $LITMUSOPTS || echo "KIT: SB+xadd.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/SB.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB

{
 0:X14=x; 0:X15=y;
 1:X14=y; 1:X15=x;
}
 P0           | P1           ;
 MOV W8,#1    | MOV W8,#1    ;
 STR W8,[X14] | STR W8,[X14] ;
 LDR W0,[X15] | LDR W0,[X15] ;

exists (0:X0=0 /\ 1:X0=0)
Generated assembler
EOF
cat SB.t
$KIT_WRAP ./SB.exe -q $LITMUSOPTS || echo "KIT: SB.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SWPAtomic.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/SWPAtomic.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SWPAtomic

{
 0:X14=x;
 1:X14=x;
}
 P0               | P1               ;
 MOV W11,#1       | MOV W11,#2       ;
 SWP W11,W0,[X14] | SWP W11,W0,[X14] ;

exists (0:X0=0 /\ 1:X0=0)
Generated assembler
EOF
cat SWPAtomic.t
$KIT_WRAP ./SWPAtomic.exe -q $LITMUSOPTS || echo "KIT: SWPAtomic.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+casdata+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/WRC+casdata+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+casdata+addr

{
 0:X14=x;
 1:X14=x; 1:X15=y;
 2:X14=y; 2:X15=x;
}
 P0           | P1              | P2                  ;
 MOV W8,#1    | LDR W0,[X14]    | LDR W0,[X14]        ;
 STR W8,[X14] | MOV W1,#0       | EOR W8,W0,W0        ;
              | CAS W1,W0,[X15] | ADD X10,X15,W8,SXTW ;
              |                 | LDR W1,[X10]        ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X1=0)
Generated assembler
EOF
cat WRC+casdata+addr.t
$KIT_WRAP ./WRC+casdata+addr.exe -q $LITMUSOPTS || echo "KIT: WRC+casdata+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+ctrl+ctrlisb.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/WRC+ctrl+ctrlisb.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+ctrl+ctrlisb

{
 0:X14=x;
 1:X14=x; 1:X15=y;
 2:X14=y; 2:X15=x;
}
 P0           | P1           | P2           ;
 MOV W8,#1    | LDR W0,[X14] | LDR W0,[X14] ;
 STR W8,[X14] | CBNZ W0,L10  | CBNZ W0,L20  ;
              | L10:         | L20:         ;
              | MOV W8,#1    | ISB          ;
              | STR W8,[X15] | LDR W1,[X15] ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X1=0)
Generated assembler
EOF
cat WRC+ctrl+ctrlisb.t
$KIT_WRAP ./WRC+ctrl+ctrlisb.exe -q $LITMUSOPTS || echo "KIT: WRC+ctrl+ctrlisb.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+ctrl+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/WRC+ctrl+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+ctrl+po

{
 0:X14=x;
 1:X14=x; 1:X15=y;
 2:X14=y; 2:X15=x;
}
 P0           | P1           | P2           ;
 MOV W8,#1    | LDR W0,[X14] | LDR W0,[X14] ;
 STR W8,[X14] | CBNZ W0,L10  | LDR W1,[X15] ;
              | L10:         |              ;
              | MOV W8,#1    |              ;
              | STR W8,[X15] |              ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X1=0)
Generated assembler
EOF
cat WRC+ctrl+po.t
$KIT_WRAP ./WRC+ctrl+po.exe -q $LITMUSOPTS || echo "KIT: WRC+ctrl+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+data+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/WRC+data+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+data+addr

{
 0:X14=x;
 1:X14=x; 1:X15=y;
 2:X14=y; 2:X15=x;
}
 P0           | P1           | P2                  ;
 MOV W8,#1    | LDR W0,[X14] | LDR W0,[X14]        ;
 STR W8,[X14] | EOR W8,W0,W0 | EOR W8,W0,W0        ;
              | ADD W8,W8,#1 | ADD X10,X15,W8,SXTW ;
              | STR W8,[X15] | LDR W1,[X10]        ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X1=0)
Generated assembler
EOF
cat WRC+data+addr.t
$KIT_WRAP ./WRC+data+addr.exe -q $LITMUSOPTS || echo "KIT: WRC+data+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+stlr+swp+ldar.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/WRC+stlr+swp+ldar.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+stlr+swp+ldar

{
 0:X14=y; 0:X15=x;
 1:X14=x;
 2:X14=x; 2:X15=y;
}
 P0            | P1               | P2            ;
 MOV W8,#1     | MOV W11,#2       | LDAR W0,[X14] ;
 STR W8,[X14]  | SWP W11,W0,[X14] | LDR W1,[X15]  ;
 MOV W8,#1     |                  |               ;
 STLR W8,[X15] |                  |               ;

exists (1:X0=1 /\ 2:X0=2 /\ 2:X1=0)
Generated assembler
EOF
cat WRC+stlr+swp+ldar.t
$KIT_WRAP ./WRC+stlr+swp+ldar.exe -q $LITMUSOPTS || echo "KIT: WRC+stlr+swp+ldar.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+swpdata+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/WRC+swpdata+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+swpdata+addr

{
 0:X14=x;
 1:X14=x; 1:X15=y;
 2:X14=y; 2:X15=x;
}
 P0           | P1              | P2                  ;
 MOV W8,#1    | LDR W0,[X14]    | LDR W0,[X14]        ;
 STR W8,[X14] | SWP W0,W1,[X15] | EOR W8,W0,W0        ;
              |                 | ADD X10,X15,W8,SXTW ;
              |                 | LDR W1,[X10]        ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X1=0)
Generated assembler
EOF
cat WRC+swpdata+addr.t
$KIT_WRAP ./WRC+swpdata+addr.exe -q $LITMUSOPTS || echo "KIT: WRC+swpdata+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+swpdata+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/WRC+swpdata+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+swpdata+po

{
 0:X14=x;
 1:X14=x; 1:X15=y;
 2:X14=y; 2:X15=x;
}
 P0           | P1              | P2           ;
 MOV W8,#1    | LDR W0,[X14]    | LDR W0,[X14] ;
 STR W8,[X14] | SWP W0,W1,[X15] | LDR W1,[X15] ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X1=0)
Generated assembler
EOF
cat WRC+swpdata+po.t
$KIT_WRAP ./WRC+swpdata+po.exe -q $LITMUSOPTS || echo "KIT: WRC+swpdata+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+xadddata+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/WRC+xadddata+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+xadddata+addr

{
 0:X14=x;
 1:X14=x; 1:X15=y;
 2:X14=y; 2:X15=x;
}
 P0           | P1                | P2                  ;
 MOV W8,#1    | LDR W4,[X14]      | LDR W0,[X14]        ;
 STR W8,[X14] | LDADD W4,W2,[X15] | EOR W8,W0,W0        ;
              |                   | ADD X10,X15,W8,SXTW ;
              |                   | LDR W1,[X10]        ;

exists (1:X4=1 /\ 2:X0=1 /\ 2:X1=0)
Generated assembler
EOF
cat WRC+xadddata+addr.t
$KIT_WRAP ./WRC+xadddata+addr.exe -q $LITMUSOPTS || echo "KIT: WRC+xadddata+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f XADDAtomic.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/XADDAtomic.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 XADDAtomic

{
 0:X14=x;
 1:X14=x;
}
 P0                 | P1                 ;
 MOV W11,#1         | MOV W11,#1         ;
 LDADD W11,W0,[X14] | LDADD W11,W0,[X14] ;

exists (0:X0=0 /\ 1:X0=0)
Generated assembler
EOF
cat XADDAtomic.t
$KIT_WRAP ./XADDAtomic.exe -q $LITMUSOPTS || echo "KIT: XADDAtomic.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f XADDValue.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for weakcore/aarch64/XADDValue.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 XADDValue

{
 0:X14=x;
 1:X14=x;
}
 P0                 | P1                 ;
 MOV W11,#1         | MOV W11,#2         ;
 LDADD W11,W0,[X14] | LDADD W11,W0,[X14] ;

exists ([x]=1)
Generated assembler
EOF
cat XADDValue.t
$KIT_WRAP ./XADDValue.exe -q $LITMUSOPTS || echo "KIT: XADDValue.exe exit status $?"
fi
sleep $SLEEP

cat <<'EOF'
Revision exported, version 7.58
Command line: litmus7 -mach ../stress/cfg/arm64-second.cfg -o ../stress/arm64-second/src/weakcore_aarch64 weakcore/aarch64/BitOpsValue.litmus weakcore/aarch64/CASAtomic.litmus weakcore/aarch64/CoRR.litmus weakcore/aarch64/CoRW1.litmus weakcore/aarch64/CoRW1b.litmus weakcore/aarch64/IRIW+dmb.sy.litmus weakcore/aarch64/IRIW.litmus weakcore/aarch64/LB+cas.litmus weakcore/aarch64/LB+ctrl.litmus weakcore/aarch64/LB+data.litmus weakcore/aarch64/LB+xadd.litmus weakcore/aarch64/LB.litmus weakcore/aarch64/MP+cas+po.litmus weakcore/aarch64/MP+casl+ldar.litmus weakcore/aarch64/MP+dmb.st+addr.litmus weakcore/aarch64/MP+dmb.st+ctrl.litmus weakcore/aarch64/MP+dmb.st+ctrlisb.litmus weakcore/aarch64/MP+dmb.st+dmb.ld.litmus weakcore/aarch64/MP+dmb.st+po.litmus weakcore/aarch64/MP+dmb.sy+cas-addrRs.litmus weakcore/aarch64/MP+dmb.sy+casa-addrRs.litmus weakcore/aarch64/MP+dmb.sy+casal-addrRs.litmus weakcore/aarch64/MP+dmb.sy+casl-addrRs.litmus weakcore/aarch64/MP+dmb.sy+data-rfi-ldar.litmus weakcore/aarch64/MP+dmb.sy+data-rfi-ldr.litmus weakcore/aarch64/MP+dmb.sy+ldr-addr.litmus weakcore/aarch64/MP+po+addr.litmus weakcore/aarch64/MP+po+dmb.ld.litmus weakcore/aarch64/MP+stlr+ldar.litmus weakcore/aarch64/MP+stlr+ldr-str-rfi-ldar.litmus weakcore/aarch64/MP+stlr+swp-rfi-ldar.litmus weakcore/aarch64/MP+xadd+po.litmus weakcore/aarch64/MP+xaddl+ldar.litmus weakcore/aarch64/SB+cas.litmus weakcore/aarch64/SB+dmb.st-rfi-ldar+dmb.sy.litmus weakcore/aarch64/SB+dmb.sy.litmus weakcore/aarch64/SB+rfi-dmb.ld.litmus weakcore/aarch64/SB+swp-rfi-ldar+dmb.sy.litmus weakcore/aarch64/SB+xadd.litmus weakcore/aarch64/SB.litmus weakcore/aarch64/SWPAtomic.litmus weakcore/aarch64/WRC+casdata+addr.litmus weakcore/aarch64/WRC+ctrl+ctrlisb.litmus weakcore/aarch64/WRC+ctrl+po.litmus weakcore/aarch64/WRC+data+addr.litmus weakcore/aarch64/WRC+stlr+swp+ldar.litmus weakcore/aarch64/WRC+swpdata+addr.litmus weakcore/aarch64/WRC+swpdata+po.litmus weakcore/aarch64/WRC+xadddata+addr.litmus weakcore/aarch64/XADDAtomic.litmus weakcore/aarch64/XADDValue.litmus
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
