#!/bin/sh

date
LITMUSOPTS="${@:-$LITMUSOPTS}"
SLEEP=0
if [ ! -f 2+2W+dmb.st+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/2+2W+dmb.st+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.st+dmb.sy

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#2   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X3] ;
 DMB ST      | DMB SY      ;
 MOV W2,#1   | MOV W2,#1   ;
 STR W2,[X3] | STR W2,[X1] ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+dmb.st+dmb.sy.t
$KIT_WRAP ./2+2W+dmb.st+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.st+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dmb.st+popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/2+2W+dmb.st+popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.st+popl

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#2   | MOV W0,#2    ;
 STR W0,[X1] | STR W0,[X3]  ;
 DMB ST      | MOV W2,#1    ;
 MOV W2,#1   | STLR W2,[X1] ;
 STR W2,[X3] |              ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+dmb.st+popl.t
$KIT_WRAP ./2+2W+dmb.st+popl.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.st+popl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dmb.sts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/2+2W+dmb.sts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.sts

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#2   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X3] ;
 DMB ST      | DMB ST      ;
 MOV W2,#1   | MOV W2,#1   ;
 STR W2,[X3] | STR W2,[X1] ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+dmb.sts.t
$KIT_WRAP ./2+2W+dmb.sts.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.sts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dmb.sy+popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/2+2W+dmb.sy+popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.sy+popl

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#2   | MOV W0,#2    ;
 STR W0,[X1] | STR W0,[X3]  ;
 DMB SY      | MOV W2,#1    ;
 MOV W2,#1   | STLR W2,[X1] ;
 STR W2,[X3] |              ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+dmb.sy+popl.t
$KIT_WRAP ./2+2W+dmb.sy+popl.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.sy+popl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+dmb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/2+2W+dmb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+dmb.sys

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#2   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X3] ;
 DMB SY      | DMB SY      ;
 MOV W2,#1   | MOV W2,#1   ;
 STR W2,[X3] | STR W2,[X1] ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+dmb.sys.t
$KIT_WRAP ./2+2W+dmb.sys.exe -q $LITMUSOPTS || echo "KIT: 2+2W+dmb.sys.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f 2+2W+popls.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/2+2W+popls.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 2+2W+popls

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0           | P1           ;
 MOV W0,#2    | MOV W0,#2    ;
 STR W0,[X1]  | STR W0,[X3]  ;
 MOV W2,#1    | MOV W2,#1    ;
 STLR W2,[X3] | STLR W2,[X1] ;

exists ([x]=2 /\ [y]=2)
Generated assembler
EOF
cat 2+2W+popls.t
$KIT_WRAP ./2+2W+popls.exe -q $LITMUSOPTS || echo "KIT: 2+2W+popls.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CoRR+ldapr+ldapr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/CoRR+ldapr+ldapr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CoRR+ldapr+ldapr
"CoRR: LDAPR then LDAPR of x see writes in coherence order"

{
 0:X1=x;
 1:X1=x;
}
 P0          | P1            ;
 MOV W0,#1   | LDAPR W2,[X1] ;
 STR W0,[X1] | LDAPR W3,[X1] ;
 MOV W0,#2   |               ;
 STR W0,[X1] |               ;

exists (1:X2=2 /\ 1:X3=1)
Generated assembler
EOF
cat CoRR+ldapr+ldapr.t
$KIT_WRAP ./CoRR+ldapr+ldapr.exe -q $LITMUSOPTS || echo "KIT: CoRR+ldapr+ldapr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CoRR+ldapr+ldr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/CoRR+ldapr+ldr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CoRR+ldapr+ldr
"CoRR: LDAPR then LDR of x see writes in coherence order"

{
 0:X1=x;
 1:X1=x;
}
 P0          | P1            ;
 MOV W0,#1   | LDAPR W2,[X1] ;
 STR W0,[X1] | LDR W3,[X1]   ;
 MOV W0,#2   |               ;
 STR W0,[X1] |               ;

exists (1:X2=2 /\ 1:X3=1)
Generated assembler
EOF
cat CoRR+ldapr+ldr.t
$KIT_WRAP ./CoRR+ldapr+ldr.exe -q $LITMUSOPTS || echo "KIT: CoRR+ldapr+ldr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CoRR+ldr+ldapr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/CoRR+ldr+ldapr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CoRR+ldr+ldapr
"CoRR: LDR then LDAPR of x see writes in coherence order"

{
 0:X1=x;
 1:X1=x;
}
 P0          | P1            ;
 MOV W0,#1   | LDR W2,[X1]   ;
 STR W0,[X1] | LDAPR W3,[X1] ;
 MOV W0,#2   |               ;
 STR W0,[X1] |               ;

exists (1:X2=2 /\ 1:X3=1)
Generated assembler
EOF
cat CoRR+ldr+ldapr.t
$KIT_WRAP ./CoRR+ldr+ldapr.exe -q $LITMUSOPTS || echo "KIT: CoRR+ldr+ldapr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f CoWR+stlr-ldapr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/CoWR+stlr-ldapr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 CoWR+stlr-ldapr
"CoWR: STLR x then LDAPR x (same location: no relaxation)"

{
 0:X1=x;
 1:X1=x;
}
 P0            | P1          ;
 MOV W0,#1     | MOV W0,#2   ;
 STLR W0,[X1]  | STR W0,[X1] ;
 LDAPR W2,[X1] |             ;

exists (0:X2=0 \/ [x]=1 /\ 0:X2=2)
Generated assembler
EOF
cat CoWR+stlr-ldapr.t
$KIT_WRAP ./CoWR+stlr-ldapr.exe -q $LITMUSOPTS || echo "KIT: CoWR+stlr-ldapr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f IRIW+dmb.sy+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/IRIW+dmb.sy+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 IRIW+dmb.sy+po

{
 0:X0=x; 0:X2=y;
 1:X2=y;
 2:X0=x; 2:X2=y;
 3:X0=x;
}
 P0          | P1          | P2          | P3          ;
 LDR W1,[X0] | MOV W1,#1   | LDR W1,[X2] | MOV W1,#1   ;
 DMB SY      | STR W1,[X2] | LDR W3,[X0] | STR W1,[X0] ;
 LDR W3,[X2] |             |             |             ;

exists (0:X1=1 /\ 0:X3=0 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat IRIW+dmb.sy+po.t
$KIT_WRAP ./IRIW+dmb.sy+po.exe -q $LITMUSOPTS || echo "KIT: IRIW+dmb.sy+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f IRIW+dmb.sy+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/IRIW+dmb.sy+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 IRIW+dmb.sy+poap

{
 0:X0=x; 0:X2=y;
 1:X2=y;
 2:X0=x; 2:X2=y;
 3:X0=x;
}
 P0          | P1          | P2           | P3          ;
 LDR W1,[X0] | MOV W1,#1   | LDAR W1,[X2] | MOV W1,#1   ;
 DMB SY      | STR W1,[X2] | LDR W3,[X0]  | STR W1,[X0] ;
 LDR W3,[X2] |             |              |             ;

exists (0:X1=1 /\ 0:X3=0 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat IRIW+dmb.sy+poap.t
$KIT_WRAP ./IRIW+dmb.sy+poap.exe -q $LITMUSOPTS || echo "KIT: IRIW+dmb.sy+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f IRIW+dmb.sy+poqp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/IRIW+dmb.sy+poqp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 IRIW+dmb.sy+poqp

{
 0:X0=x; 0:X2=y;
 1:X2=y;
 2:X0=x; 2:X2=y;
 3:X0=x;
}
 P0          | P1          | P2            | P3          ;
 LDR W1,[X0] | MOV W1,#1   | LDAPR W1,[X2] | MOV W1,#1   ;
 DMB SY      | STR W1,[X2] | LDR W3,[X0]   | STR W1,[X0] ;
 LDR W3,[X2] |             |               |             ;

exists (0:X1=1 /\ 0:X3=0 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat IRIW+dmb.sy+poqp.t
$KIT_WRAP ./IRIW+dmb.sy+poqp.exe -q $LITMUSOPTS || echo "KIT: IRIW+dmb.sy+poqp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f IRIW+dmb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/IRIW+dmb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 IRIW+dmb.sys

{
 0:X0=x; 0:X2=y;
 1:X2=y;
 2:X0=x; 2:X2=y;
 3:X0=x;
}
 P0          | P1          | P2          | P3          ;
 LDR W1,[X0] | MOV W1,#1   | LDR W1,[X2] | MOV W1,#1   ;
 DMB SY      | STR W1,[X2] | DMB SY      | STR W1,[X0] ;
 LDR W3,[X2] |             | LDR W3,[X0] |             ;

exists (0:X1=1 /\ 0:X3=0 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat IRIW+dmb.sys.t
$KIT_WRAP ./IRIW+dmb.sys.exe -q $LITMUSOPTS || echo "KIT: IRIW+dmb.sys.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f IRIW+po+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/IRIW+po+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 IRIW+po+poap

{
 0:X0=x; 0:X2=y;
 1:X2=y;
 2:X0=x; 2:X2=y;
 3:X0=x;
}
 P0          | P1          | P2           | P3          ;
 LDR W1,[X0] | MOV W1,#1   | LDAR W1,[X2] | MOV W1,#1   ;
 LDR W3,[X2] | STR W1,[X2] | LDR W3,[X0]  | STR W1,[X0] ;

exists (0:X1=1 /\ 0:X3=0 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat IRIW+po+poap.t
$KIT_WRAP ./IRIW+po+poap.exe -q $LITMUSOPTS || echo "KIT: IRIW+po+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f IRIW+po+poqp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/IRIW+po+poqp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 IRIW+po+poqp

{
 0:X0=x; 0:X2=y;
 1:X2=y;
 2:X0=x; 2:X2=y;
 3:X0=x;
}
 P0          | P1          | P2            | P3          ;
 LDR W1,[X0] | MOV W1,#1   | LDAPR W1,[X2] | MOV W1,#1   ;
 LDR W3,[X2] | STR W1,[X2] | LDR W3,[X0]   | STR W1,[X0] ;

exists (0:X1=1 /\ 0:X3=0 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat IRIW+po+poqp.t
$KIT_WRAP ./IRIW+po+poqp.exe -q $LITMUSOPTS || echo "KIT: IRIW+po+poqp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f IRIW+poap+poqp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/IRIW+poap+poqp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 IRIW+poap+poqp

{
 0:X0=x; 0:X2=y;
 1:X2=y;
 2:X0=x; 2:X2=y;
 3:X0=x;
}
 P0           | P1          | P2            | P3          ;
 LDAR W1,[X0] | MOV W1,#1   | LDAPR W1,[X2] | MOV W1,#1   ;
 LDR W3,[X2]  | STR W1,[X2] | LDR W3,[X0]   | STR W1,[X0] ;

exists (0:X1=1 /\ 0:X3=0 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat IRIW+poap+poqp.t
$KIT_WRAP ./IRIW+poap+poqp.exe -q $LITMUSOPTS || echo "KIT: IRIW+poap+poqp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f IRIW+poaps.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/IRIW+poaps.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 IRIW+poaps

{
 0:X0=x; 0:X2=y;
 1:X2=y;
 2:X0=x; 2:X2=y;
 3:X0=x;
}
 P0           | P1          | P2           | P3          ;
 LDAR W1,[X0] | MOV W1,#1   | LDAR W1,[X2] | MOV W1,#1   ;
 LDR W3,[X2]  | STR W1,[X2] | LDR W3,[X0]  | STR W1,[X0] ;

exists (0:X1=1 /\ 0:X3=0 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat IRIW+poaps.t
$KIT_WRAP ./IRIW+poaps.exe -q $LITMUSOPTS || echo "KIT: IRIW+poaps.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f IRIW+poqps.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/IRIW+poqps.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 IRIW+poqps

{
 0:X0=x; 0:X2=y;
 1:X2=y;
 2:X0=x; 2:X2=y;
 3:X0=x;
}
 P0            | P1          | P2            | P3          ;
 LDAPR W1,[X0] | MOV W1,#1   | LDAPR W1,[X2] | MOV W1,#1   ;
 LDR W3,[X2]   | STR W1,[X2] | LDR W3,[X0]   | STR W1,[X0] ;

exists (0:X1=1 /\ 0:X3=0 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat IRIW+poqps.t
$KIT_WRAP ./IRIW+poqps.exe -q $LITMUSOPTS || echo "KIT: IRIW+poqps.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f IRIW.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/IRIW.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 IRIW

{
 0:X0=x; 0:X2=y;
 1:X2=y;
 2:X0=x; 2:X2=y;
 3:X0=x;
}
 P0          | P1          | P2          | P3          ;
 LDR W1,[X0] | MOV W1,#1   | LDR W1,[X2] | MOV W1,#1   ;
 LDR W3,[X2] | STR W1,[X2] | LDR W3,[X0] | STR W1,[X0] ;

exists (0:X1=1 /\ 0:X3=0 /\ 2:X1=1 /\ 2:X3=0)
Generated assembler
EOF
cat IRIW.t
$KIT_WRAP ./IRIW.exe -q $LITMUSOPTS || echo "KIT: IRIW.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+dmb.st+poal+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/ISA2+dmb.st+poal+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+dmb.st+poal+addr

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X4=z;
 2:X1=x; 2:X4=z;
}
 P0          | P1           | P2                  ;
 MOV W0,#1   | LDAR W0,[X3] | LDR W0,[X4]         ;
 STR W0,[X1] | MOV W2,#1    | EOR W2,W0,W0        ;
 DMB ST      | STLR W2,[X4] | LDR W5,[X1,W2,SXTW] ;
 MOV W2,#1   |              |                     ;
 STR W2,[X3] |              |                     ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X5=0)
Generated assembler
EOF
cat ISA2+dmb.st+poal+addr.t
$KIT_WRAP ./ISA2+dmb.st+poal+addr.exe -q $LITMUSOPTS || echo "KIT: ISA2+dmb.st+poal+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+dmb.st+poal+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/ISA2+dmb.st+poal+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+dmb.st+poal+poap

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X4=z;
 2:X1=x; 2:X4=z;
}
 P0          | P1           | P2           ;
 MOV W0,#1   | LDAR W0,[X3] | LDAR W0,[X4] ;
 STR W0,[X1] | MOV W2,#1    | LDR W2,[X1]  ;
 DMB ST      | STLR W2,[X4] |              ;
 MOV W2,#1   |              |              ;
 STR W2,[X3] |              |              ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat ISA2+dmb.st+poal+poap.t
$KIT_WRAP ./ISA2+dmb.st+poal+poap.exe -q $LITMUSOPTS || echo "KIT: ISA2+dmb.st+poal+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+dmb.st+poal+poqp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/ISA2+dmb.st+poal+poqp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+dmb.st+poal+poqp

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X4=z;
 2:X1=x; 2:X4=z;
}
 P0          | P1           | P2            ;
 MOV W0,#1   | LDAR W0,[X3] | LDAPR W0,[X4] ;
 STR W0,[X1] | MOV W2,#1    | LDR W2,[X1]   ;
 DMB ST      | STLR W2,[X4] |               ;
 MOV W2,#1   |              |               ;
 STR W2,[X3] |              |               ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat ISA2+dmb.st+poal+poqp.t
$KIT_WRAP ./ISA2+dmb.st+poal+poqp.exe -q $LITMUSOPTS || echo "KIT: ISA2+dmb.st+poal+poqp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+dmb.st+poql+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/ISA2+dmb.st+poql+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+dmb.st+poql+addr

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X4=z;
 2:X1=x; 2:X4=z;
}
 P0          | P1            | P2                  ;
 MOV W0,#1   | LDAPR W0,[X3] | LDR W0,[X4]         ;
 STR W0,[X1] | MOV W2,#1     | EOR W2,W0,W0        ;
 DMB ST      | STLR W2,[X4]  | LDR W5,[X1,W2,SXTW] ;
 MOV W2,#1   |               |                     ;
 STR W2,[X3] |               |                     ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X5=0)
Generated assembler
EOF
cat ISA2+dmb.st+poql+addr.t
$KIT_WRAP ./ISA2+dmb.st+poql+addr.exe -q $LITMUSOPTS || echo "KIT: ISA2+dmb.st+poql+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+dmb.st+poql+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/ISA2+dmb.st+poql+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+dmb.st+poql+poap

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X4=z;
 2:X1=x; 2:X4=z;
}
 P0          | P1            | P2           ;
 MOV W0,#1   | LDAPR W0,[X3] | LDAR W0,[X4] ;
 STR W0,[X1] | MOV W2,#1     | LDR W2,[X1]  ;
 DMB ST      | STLR W2,[X4]  |              ;
 MOV W2,#1   |               |              ;
 STR W2,[X3] |               |              ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat ISA2+dmb.st+poql+poap.t
$KIT_WRAP ./ISA2+dmb.st+poql+poap.exe -q $LITMUSOPTS || echo "KIT: ISA2+dmb.st+poql+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+dmb.st+poql+poqp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/ISA2+dmb.st+poql+poqp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+dmb.st+poql+poqp

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X4=z;
 2:X1=x; 2:X4=z;
}
 P0          | P1            | P2            ;
 MOV W0,#1   | LDAPR W0,[X3] | LDAPR W0,[X4] ;
 STR W0,[X1] | MOV W2,#1     | LDR W2,[X1]   ;
 DMB ST      | STLR W2,[X4]  |               ;
 MOV W2,#1   |               |               ;
 STR W2,[X3] |               |               ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat ISA2+dmb.st+poql+poqp.t
$KIT_WRAP ./ISA2+dmb.st+poql+poqp.exe -q $LITMUSOPTS || echo "KIT: ISA2+dmb.st+poql+poqp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+popl+poal+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/ISA2+popl+poal+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+popl+poal+addr

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X4=z;
 2:X1=x; 2:X4=z;
}
 P0           | P1           | P2                  ;
 MOV W0,#1    | LDAR W0,[X3] | LDR W0,[X4]         ;
 STR W0,[X1]  | MOV W2,#1    | EOR W2,W0,W0        ;
 MOV W2,#1    | STLR W2,[X4] | LDR W5,[X1,W2,SXTW] ;
 STLR W2,[X3] |              |                     ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X5=0)
Generated assembler
EOF
cat ISA2+popl+poal+addr.t
$KIT_WRAP ./ISA2+popl+poal+addr.exe -q $LITMUSOPTS || echo "KIT: ISA2+popl+poal+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+popl+poal+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/ISA2+popl+poal+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+popl+poal+poap

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X4=z;
 2:X1=x; 2:X4=z;
}
 P0           | P1           | P2           ;
 MOV W0,#1    | LDAR W0,[X3] | LDAR W0,[X4] ;
 STR W0,[X1]  | MOV W2,#1    | LDR W2,[X1]  ;
 MOV W2,#1    | STLR W2,[X4] |              ;
 STLR W2,[X3] |              |              ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat ISA2+popl+poal+poap.t
$KIT_WRAP ./ISA2+popl+poal+poap.exe -q $LITMUSOPTS || echo "KIT: ISA2+popl+poal+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+popl+poal+poqp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/ISA2+popl+poal+poqp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+popl+poal+poqp

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X4=z;
 2:X1=x; 2:X4=z;
}
 P0           | P1           | P2            ;
 MOV W0,#1    | LDAR W0,[X3] | LDAPR W0,[X4] ;
 STR W0,[X1]  | MOV W2,#1    | LDR W2,[X1]   ;
 MOV W2,#1    | STLR W2,[X4] |               ;
 STLR W2,[X3] |              |               ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat ISA2+popl+poal+poqp.t
$KIT_WRAP ./ISA2+popl+poal+poqp.exe -q $LITMUSOPTS || echo "KIT: ISA2+popl+poal+poqp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+popl+poql+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/ISA2+popl+poql+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+popl+poql+addr

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X4=z;
 2:X1=x; 2:X4=z;
}
 P0           | P1            | P2                  ;
 MOV W0,#1    | LDAPR W0,[X3] | LDR W0,[X4]         ;
 STR W0,[X1]  | MOV W2,#1     | EOR W2,W0,W0        ;
 MOV W2,#1    | STLR W2,[X4]  | LDR W5,[X1,W2,SXTW] ;
 STLR W2,[X3] |               |                     ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X5=0)
Generated assembler
EOF
cat ISA2+popl+poql+addr.t
$KIT_WRAP ./ISA2+popl+poql+addr.exe -q $LITMUSOPTS || echo "KIT: ISA2+popl+poql+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+popl+poql+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/ISA2+popl+poql+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+popl+poql+poap

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X4=z;
 2:X1=x; 2:X4=z;
}
 P0           | P1            | P2           ;
 MOV W0,#1    | LDAPR W0,[X3] | LDAR W0,[X4] ;
 STR W0,[X1]  | MOV W2,#1     | LDR W2,[X1]  ;
 MOV W2,#1    | STLR W2,[X4]  |              ;
 STLR W2,[X3] |               |              ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat ISA2+popl+poql+poap.t
$KIT_WRAP ./ISA2+popl+poql+poap.exe -q $LITMUSOPTS || echo "KIT: ISA2+popl+poql+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f ISA2+popl+poql+poqp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/ISA2+popl+poql+poqp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 ISA2+popl+poql+poqp

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X4=z;
 2:X1=x; 2:X4=z;
}
 P0           | P1            | P2            ;
 MOV W0,#1    | LDAPR W0,[X3] | LDAPR W0,[X4] ;
 STR W0,[X1]  | MOV W2,#1     | LDR W2,[X1]   ;
 MOV W2,#1    | STLR W2,[X4]  |               ;
 STLR W2,[X3] |               |               ;

exists (1:X0=1 /\ 2:X0=1 /\ 2:X2=0)
Generated assembler
EOF
cat ISA2+popl+poql+poqp.t
$KIT_WRAP ./ISA2+popl+poql+poqp.exe -q $LITMUSOPTS || echo "KIT: ISA2+popl+poql+poqp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+cas-fail-po+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/LB+cas-fail-po+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+cas-fail-po+poap
"LB: failing CAS reads x (comparand 2) then STR y; P1 LDAR y then STR x. A failing CASA still acquires"

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0             | P1           ;
 MOV W0,#2      | LDAR W0,[X3] ;
 MOV W2,#3      | MOV W4,#1    ;
 CAS W0,W2,[X1] | STR W4,[X1]  ;
 MOV W4,#1      |              ;
 STR W4,[X3]    |              ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+cas-fail-po+poap.t
$KIT_WRAP ./LB+cas-fail-po+poap.exe -q $LITMUSOPTS || echo "KIT: LB+cas-fail-po+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+casa-fail-po+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/LB+casa-fail-po+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+casa-fail-po+poap
"LB: failing CASA reads x (comparand 2) then STR y; P1 LDAR y then STR x. A failing CASA still acquires"

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0              | P1           ;
 MOV W0,#2       | LDAR W0,[X3] ;
 MOV W2,#3       | MOV W4,#1    ;
 CASA W0,W2,[X1] | STR W4,[X1]  ;
 MOV W4,#1       |              ;
 STR W4,[X3]     |              ;

exists (0:X0=1 /\ 1:X0=1)
Generated assembler
EOF
cat LB+casa-fail-po+poap.t
$KIT_WRAP ./LB+casa-fail-po+poap.exe -q $LITMUSOPTS || echo "KIT: LB+casa-fail-po+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.st+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/LB+dmb.st+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.st+po

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1          ;
 LDR W1,[X0] | LDR W1,[X3] ;
 DMB ST      | MOV W2,#1   ;
 MOV W2,#1   | STR W2,[X0] ;
 STR W2,[X3] |             ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+dmb.st+po.t
$KIT_WRAP ./LB+dmb.st+po.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.st+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.st+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/LB+dmb.st+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.st+poap

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1           ;
 LDR W1,[X0] | LDAR W1,[X3] ;
 DMB ST      | MOV W2,#1    ;
 MOV W2,#1   | STR W2,[X0]  ;
 STR W2,[X3] |              ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+dmb.st+poap.t
$KIT_WRAP ./LB+dmb.st+poap.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.st+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.st+popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/LB+dmb.st+popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.st+popl

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1           ;
 LDR W1,[X0] | LDR W1,[X3]  ;
 DMB ST      | MOV W2,#1    ;
 MOV W2,#1   | STLR W2,[X0] ;
 STR W2,[X3] |              ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+dmb.st+popl.t
$KIT_WRAP ./LB+dmb.st+popl.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.st+popl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.st+poqp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/LB+dmb.st+poqp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.st+poqp

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1            ;
 LDR W1,[X0] | LDAPR W1,[X3] ;
 DMB ST      | MOV W2,#1     ;
 MOV W2,#1   | STR W2,[X0]   ;
 STR W2,[X3] |               ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+dmb.st+poqp.t
$KIT_WRAP ./LB+dmb.st+poqp.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.st+poqp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+dmb.sts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/LB+dmb.sts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+dmb.sts

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1          ;
 LDR W1,[X0] | LDR W1,[X3] ;
 DMB ST      | DMB ST      ;
 MOV W2,#1   | MOV W2,#1   ;
 STR W2,[X3] | STR W2,[X0] ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+dmb.sts.t
$KIT_WRAP ./LB+dmb.sts.exe -q $LITMUSOPTS || echo "KIT: LB+dmb.sts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+po+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/LB+po+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+po+poap

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1           ;
 LDR W1,[X0] | LDAR W1,[X3] ;
 MOV W2,#1   | MOV W2,#1    ;
 STR W2,[X3] | STR W2,[X0]  ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+po+poap.t
$KIT_WRAP ./LB+po+poap.exe -q $LITMUSOPTS || echo "KIT: LB+po+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+po+popl.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/LB+po+popl.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+po+popl

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1           ;
 LDR W1,[X0] | LDR W1,[X3]  ;
 MOV W2,#1   | MOV W2,#1    ;
 STR W2,[X3] | STLR W2,[X0] ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+po+popl.t
$KIT_WRAP ./LB+po+popl.exe -q $LITMUSOPTS || echo "KIT: LB+po+popl.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+po+poqp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/LB+po+poqp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+po+poqp

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1            ;
 LDR W1,[X0] | LDAPR W1,[X3] ;
 MOV W2,#1   | MOV W2,#1     ;
 STR W2,[X3] | STR W2,[X0]   ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+po+poqp.t
$KIT_WRAP ./LB+po+poqp.exe -q $LITMUSOPTS || echo "KIT: LB+po+poqp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+poap+poqp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/LB+poap+poqp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+poap+poqp

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0           | P1            ;
 LDAR W1,[X0] | LDAPR W1,[X3] ;
 MOV W2,#1    | MOV W2,#1     ;
 STR W2,[X3]  | STR W2,[X0]   ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+poap+poqp.t
$KIT_WRAP ./LB+poap+poqp.exe -q $LITMUSOPTS || echo "KIT: LB+poap+poqp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+poaps.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/LB+poaps.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+poaps

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0           | P1           ;
 LDAR W1,[X0] | LDAR W1,[X3] ;
 MOV W2,#1    | MOV W2,#1    ;
 STR W2,[X3]  | STR W2,[X0]  ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+poaps.t
$KIT_WRAP ./LB+poaps.exe -q $LITMUSOPTS || echo "KIT: LB+poaps.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+popl+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/LB+popl+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+popl+poap

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0           | P1           ;
 LDR W1,[X0]  | LDAR W1,[X3] ;
 MOV W2,#1    | MOV W2,#1    ;
 STLR W2,[X3] | STR W2,[X0]  ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+popl+poap.t
$KIT_WRAP ./LB+popl+poap.exe -q $LITMUSOPTS || echo "KIT: LB+popl+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+popl+poqp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/LB+popl+poqp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+popl+poqp

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0           | P1            ;
 LDR W1,[X0]  | LDAPR W1,[X3] ;
 MOV W2,#1    | MOV W2,#1     ;
 STLR W2,[X3] | STR W2,[X0]   ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+popl+poqp.t
$KIT_WRAP ./LB+popl+poqp.exe -q $LITMUSOPTS || echo "KIT: LB+popl+poqp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+popls.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/LB+popls.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+popls

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0           | P1           ;
 LDR W1,[X0]  | LDR W1,[X3]  ;
 MOV W2,#1    | MOV W2,#1    ;
 STLR W2,[X3] | STLR W2,[X0] ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+popls.t
$KIT_WRAP ./LB+popls.exe -q $LITMUSOPTS || echo "KIT: LB+popls.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB+poqps.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/LB+poqps.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB+poqps

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0            | P1            ;
 LDAPR W1,[X0] | LDAPR W1,[X3] ;
 MOV W2,#1     | MOV W2,#1     ;
 STR W2,[X3]   | STR W2,[X0]   ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB+poqps.t
$KIT_WRAP ./LB+poqps.exe -q $LITMUSOPTS || echo "KIT: LB+poqps.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f LB.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/LB.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 LB

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
}
 P0          | P1          ;
 LDR W1,[X0] | LDR W1,[X3] ;
 MOV W2,#1   | MOV W2,#1   ;
 STR W2,[X3] | STR W2,[X0] ;

exists (0:X1=1 /\ 1:X1=1)
Generated assembler
EOF
cat LB.t
$KIT_WRAP ./LB.exe -q $LITMUSOPTS || echo "KIT: LB.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+casal-fail+ldar.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/MP+casal-fail+ldar.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+casal-fail+ldar
"MP: STR x; failing CASAL on z (comparand 2); STR y. A failing CASAL writes nothing and orders neither store"

{
 0:X1=x; 0:X3=y; 0:X5=z;
 1:X3=y; 1:X1=x;
}
 P0               | P1           ;
 MOV W0,#1        | LDAR W2,[X3] ;
 STR W0,[X1]      | LDR W4,[X1]  ;
 MOV W6,#2        |              ;
 MOV W7,#3        |              ;
 CASAL W6,W7,[X5] |              ;
 STR W0,[X3]      |              ;

exists (1:X2=1 /\ 1:X4=0)
Generated assembler
EOF
cat MP+casal-fail+ldar.t
$KIT_WRAP ./MP+casal-fail+ldar.exe -q $LITMUSOPTS || echo "KIT: MP+casal-fail+ldar.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+casl-fail+ldar.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/MP+casl-fail+ldar.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+casl-fail+ldar
"MP: STR x; failing CASL on z (comparand 2); STR y. A failing CASL writes nothing and orders neither store"

{
 0:X1=x; 0:X3=y; 0:X5=z;
 1:X3=y; 1:X1=x;
}
 P0              | P1           ;
 MOV W0,#1       | LDAR W2,[X3] ;
 STR W0,[X1]     | LDR W4,[X1]  ;
 MOV W6,#2       |              ;
 MOV W7,#3       |              ;
 CASL W6,W7,[X5] |              ;
 STR W0,[X3]     |              ;

exists (1:X2=1 /\ 1:X4=0)
Generated assembler
EOF
cat MP+casl-fail+ldar.t
$KIT_WRAP ./MP+casl-fail+ldar.exe -q $LITMUSOPTS || echo "KIT: MP+casl-fail+ldar.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.st+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/MP+dmb.st+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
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

if [ ! -f MP+dmb.st+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/MP+dmb.st+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.st+po

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X3] ;
 STR W0,[X1] | LDR W2,[X1] ;
 DMB ST      |             ;
 MOV W2,#1   |             ;
 STR W2,[X3] |             ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.st+po.t
$KIT_WRAP ./MP+dmb.st+po.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.st+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.st+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/MP+dmb.st+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.st+poap

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#1   | LDAR W0,[X3] ;
 STR W0,[X1] | LDR W2,[X1]  ;
 DMB ST      |              ;
 MOV W2,#1   |              ;
 STR W2,[X3] |              ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.st+poap.t
$KIT_WRAP ./MP+dmb.st+poap.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.st+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.st+poqp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/MP+dmb.st+poqp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.st+poqp

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#1   | LDAPR W0,[X3] ;
 STR W0,[X1] | LDR W2,[X1]   ;
 DMB ST      |               ;
 MOV W2,#1   |               ;
 STR W2,[X3] |               ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.st+poqp.t
$KIT_WRAP ./MP+dmb.st+poqp.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.st+poqp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/MP+dmb.sy+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+addr

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1                  ;
 MOV W0,#1   | LDR W0,[X3]         ;
 STR W0,[X1] | EOR W2,W0,W0        ;
 DMB SY      | LDR W4,[X1,W2,SXTW] ;
 MOV W2,#1   |                     ;
 STR W2,[X3] |                     ;

exists (1:X0=1 /\ 1:X4=0)
Generated assembler
EOF
cat MP+dmb.sy+addr.t
$KIT_WRAP ./MP+dmb.sy+addr.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/MP+dmb.sy+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+po

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X3] ;
 STR W0,[X1] | LDR W2,[X1] ;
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

if [ ! -f MP+dmb.sy+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/MP+dmb.sy+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+poap

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#1   | LDAR W0,[X3] ;
 STR W0,[X1] | LDR W2,[X1]  ;
 DMB SY      |              ;
 MOV W2,#1   |              ;
 STR W2,[X3] |              ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.sy+poap.t
$KIT_WRAP ./MP+dmb.sy+poap.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+dmb.sy+poqp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/MP+dmb.sy+poqp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+dmb.sy+poqp

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#1   | LDAPR W0,[X3] ;
 STR W0,[X1] | LDR W2,[X1]   ;
 DMB SY      |               ;
 MOV W2,#1   |               ;
 STR W2,[X3] |               ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+dmb.sy+poqp.t
$KIT_WRAP ./MP+dmb.sy+poqp.exe -q $LITMUSOPTS || echo "KIT: MP+dmb.sy+poqp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+po+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/MP+po+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+po+addr

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1                  ;
 MOV W0,#1   | LDR W0,[X3]         ;
 STR W0,[X1] | EOR W2,W0,W0        ;
 MOV W2,#1   | LDR W4,[X1,W2,SXTW] ;
 STR W2,[X3] |                     ;

exists (1:X0=1 /\ 1:X4=0)
Generated assembler
EOF
cat MP+po+addr.t
$KIT_WRAP ./MP+po+addr.exe -q $LITMUSOPTS || echo "KIT: MP+po+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+po+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/MP+po+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+po+poap

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#1   | LDAR W0,[X3] ;
 STR W0,[X1] | LDR W2,[X1]  ;
 MOV W2,#1   |              ;
 STR W2,[X3] |              ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+po+poap.t
$KIT_WRAP ./MP+po+poap.exe -q $LITMUSOPTS || echo "KIT: MP+po+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+po+poqp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/MP+po+poqp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+po+poqp

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#1   | LDAPR W0,[X3] ;
 STR W0,[X1] | LDR W2,[X1]   ;
 MOV W2,#1   |               ;
 STR W2,[X3] |               ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+po+poqp.t
$KIT_WRAP ./MP+po+poqp.exe -q $LITMUSOPTS || echo "KIT: MP+po+poqp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+popl+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/MP+popl+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+popl+addr

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0           | P1                  ;
 MOV W0,#1    | LDR W0,[X3]         ;
 STR W0,[X1]  | EOR W2,W0,W0        ;
 MOV W2,#1    | LDR W4,[X1,W2,SXTW] ;
 STLR W2,[X3] |                     ;

exists (1:X0=1 /\ 1:X4=0)
Generated assembler
EOF
cat MP+popl+addr.t
$KIT_WRAP ./MP+popl+addr.exe -q $LITMUSOPTS || echo "KIT: MP+popl+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+popl+cas-fail-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/MP+popl+cas-fail-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+popl+cas-fail-po
"MP: STR; STLR flag. Reader: failing CAS on the flag (comparand 2), then LDR. A failing CASA/CASAL still reads with acquire"

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X5=x;
}
 P0           | P1             ;
 MOV W0,#1    | MOV W1,#2      ;
 STR W0,[X1]  | MOV W2,#3      ;
 STLR W0,[X3] | CAS W1,W2,[X3] ;
              | LDR W4,[X5]    ;

exists (1:X1=1 /\ 1:X4=0)
Generated assembler
EOF
cat MP+popl+cas-fail-po.t
$KIT_WRAP ./MP+popl+cas-fail-po.exe -q $LITMUSOPTS || echo "KIT: MP+popl+cas-fail-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+popl+casa-fail-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/MP+popl+casa-fail-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+popl+casa-fail-po
"MP: STR; STLR flag. Reader: failing CASA on the flag (comparand 2), then LDR. A failing CASA/CASAL still reads with acquire"

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X5=x;
}
 P0           | P1              ;
 MOV W0,#1    | MOV W1,#2       ;
 STR W0,[X1]  | MOV W2,#3       ;
 STLR W0,[X3] | CASA W1,W2,[X3] ;
              | LDR W4,[X5]     ;

exists (1:X1=1 /\ 1:X4=0)
Generated assembler
EOF
cat MP+popl+casa-fail-po.t
$KIT_WRAP ./MP+popl+casa-fail-po.exe -q $LITMUSOPTS || echo "KIT: MP+popl+casa-fail-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+popl+casal-fail-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/MP+popl+casal-fail-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+popl+casal-fail-po
"MP: STR; STLR flag. Reader: failing CASAL on the flag (comparand 2), then LDR. A failing CASA/CASAL still reads with acquire"

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X5=x;
}
 P0           | P1               ;
 MOV W0,#1    | MOV W1,#2        ;
 STR W0,[X1]  | MOV W2,#3        ;
 STLR W0,[X3] | CASAL W1,W2,[X3] ;
              | LDR W4,[X5]      ;

exists (1:X1=1 /\ 1:X4=0)
Generated assembler
EOF
cat MP+popl+casal-fail-po.t
$KIT_WRAP ./MP+popl+casal-fail-po.exe -q $LITMUSOPTS || echo "KIT: MP+popl+casal-fail-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+popl+casl-fail-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/MP+popl+casl-fail-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+popl+casl-fail-po
"MP: STR; STLR flag. Reader: failing CASL on the flag (comparand 2), then LDR. A failing CASA/CASAL still reads with acquire"

{
 0:X1=x; 0:X3=y;
 1:X3=y; 1:X5=x;
}
 P0           | P1              ;
 MOV W0,#1    | MOV W1,#2       ;
 STR W0,[X1]  | MOV W2,#3       ;
 STLR W0,[X3] | CASL W1,W2,[X3] ;
              | LDR W4,[X5]     ;

exists (1:X1=1 /\ 1:X4=0)
Generated assembler
EOF
cat MP+popl+casl-fail-po.t
$KIT_WRAP ./MP+popl+casl-fail-po.exe -q $LITMUSOPTS || echo "KIT: MP+popl+casl-fail-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+popl+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/MP+popl+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+popl+po

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0           | P1          ;
 MOV W0,#1    | LDR W0,[X3] ;
 STR W0,[X1]  | LDR W2,[X1] ;
 MOV W2,#1    |             ;
 STLR W2,[X3] |             ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+popl+po.t
$KIT_WRAP ./MP+popl+po.exe -q $LITMUSOPTS || echo "KIT: MP+popl+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+popl+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/MP+popl+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+popl+poap

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0           | P1           ;
 MOV W0,#1    | LDAR W0,[X3] ;
 STR W0,[X1]  | LDR W2,[X1]  ;
 MOV W2,#1    |              ;
 STLR W2,[X3] |              ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+popl+poap.t
$KIT_WRAP ./MP+popl+poap.exe -q $LITMUSOPTS || echo "KIT: MP+popl+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP+popl+poqp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/MP+popl+poqp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP+popl+poqp

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0           | P1            ;
 MOV W0,#1    | LDAPR W0,[X3] ;
 STR W0,[X1]  | LDR W2,[X1]   ;
 MOV W2,#1    |               ;
 STLR W2,[X3] |               ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP+popl+poqp.t
$KIT_WRAP ./MP+popl+poqp.exe -q $LITMUSOPTS || echo "KIT: MP+popl+poqp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MP.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/MP.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MP

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | LDR W0,[X3] ;
 STR W0,[X1] | LDR W2,[X1] ;
 MOV W2,#1   |             ;
 STR W2,[X3] |             ;

exists (1:X0=1 /\ 1:X2=0)
Generated assembler
EOF
cat MP.t
$KIT_WRAP ./MP.exe -q $LITMUSOPTS || echo "KIT: MP.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MPcr+dmb.st+amo.cas-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/MPcr+dmb.st+amo.cas-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MPcr+dmb.st+amo.cas-po

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1             ;
 MOV W0,#1   | MOV W0,#1      ;
 STR W0,[X1] | MOV W2,#2      ;
 DMB ST      | CAS W0,W2,[X3] ;
 MOV W2,#1   | LDR W4,[X1]    ;
 STR W2,[X3] |                ;

exists (1:X0=1 /\ 1:X4=0)
Generated assembler
EOF
cat MPcr+dmb.st+amo.cas-po.t
$KIT_WRAP ./MPcr+dmb.st+amo.cas-po.exe -q $LITMUSOPTS || echo "KIT: MPcr+dmb.st+amo.cas-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MPcr+dmb.st+amo.casal-polp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/MPcr+dmb.st+amo.casal-polp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MPcr+dmb.st+amo.casal-polp

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1               ;
 MOV W0,#1   | MOV W0,#1        ;
 STR W0,[X1] | MOV W2,#2        ;
 DMB ST      | CASAL W0,W2,[X3] ;
 MOV W2,#1   | LDR W4,[X1]      ;
 STR W2,[X3] |                  ;

exists (1:X0=1 /\ 1:X4=0)
Generated assembler
EOF
cat MPcr+dmb.st+amo.casal-polp.t
$KIT_WRAP ./MPcr+dmb.st+amo.casal-polp.exe -q $LITMUSOPTS || echo "KIT: MPcr+dmb.st+amo.casal-polp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MPcr+dmb.st+amo.casap-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/MPcr+dmb.st+amo.casap-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MPcr+dmb.st+amo.casap-po

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1              ;
 MOV W0,#1   | MOV W0,#1       ;
 STR W0,[X1] | MOV W2,#2       ;
 DMB ST      | CASA W0,W2,[X3] ;
 MOV W2,#1   | LDR W4,[X1]     ;
 STR W2,[X3] |                 ;

exists (1:X0=1 /\ 1:X4=0)
Generated assembler
EOF
cat MPcr+dmb.st+amo.casap-po.t
$KIT_WRAP ./MPcr+dmb.st+amo.casap-po.exe -q $LITMUSOPTS || echo "KIT: MPcr+dmb.st+amo.casap-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MPcr+popl+amo.cas-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/MPcr+popl+amo.cas-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MPcr+popl+amo.cas-po

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0           | P1             ;
 MOV W0,#1    | MOV W0,#1      ;
 STR W0,[X1]  | MOV W2,#2      ;
 MOV W2,#1    | CAS W0,W2,[X3] ;
 STLR W2,[X3] | LDR W4,[X1]    ;

exists (1:X0=1 /\ 1:X4=0)
Generated assembler
EOF
cat MPcr+popl+amo.cas-po.t
$KIT_WRAP ./MPcr+popl+amo.cas-po.exe -q $LITMUSOPTS || echo "KIT: MPcr+popl+amo.cas-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MPcr+popl+amo.casal-polp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/MPcr+popl+amo.casal-polp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MPcr+popl+amo.casal-polp

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0           | P1               ;
 MOV W0,#1    | MOV W0,#1        ;
 STR W0,[X1]  | MOV W2,#2        ;
 MOV W2,#1    | CASAL W0,W2,[X3] ;
 STLR W2,[X3] | LDR W4,[X1]      ;

exists (1:X0=1 /\ 1:X4=0)
Generated assembler
EOF
cat MPcr+popl+amo.casal-polp.t
$KIT_WRAP ./MPcr+popl+amo.casal-polp.exe -q $LITMUSOPTS || echo "KIT: MPcr+popl+amo.casal-polp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MPcr+popl+amo.casap-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/MPcr+popl+amo.casap-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MPcr+popl+amo.casap-po

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0           | P1              ;
 MOV W0,#1    | MOV W0,#1       ;
 STR W0,[X1]  | MOV W2,#2       ;
 MOV W2,#1    | CASA W0,W2,[X3] ;
 STLR W2,[X3] | LDR W4,[X1]     ;

exists (1:X0=1 /\ 1:X4=0)
Generated assembler
EOF
cat MPcr+popl+amo.casap-po.t
$KIT_WRAP ./MPcr+popl+amo.casap-po.exe -q $LITMUSOPTS || echo "KIT: MPcr+popl+amo.casap-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MPcw+po-amo.cas+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/MPcw+po-amo.cas+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MPcw+po-amo.cas+addr

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0             | P1                  ;
 MOV W0,#1      | LDR W0,[X2]         ;
 STR W0,[X1]    | EOR W3,W0,W0        ;
 MOV W3,#0      | LDR W4,[X1,W3,SXTW] ;
 MOV W4,#1      |                     ;
 CAS W3,W4,[X2] |                     ;

exists (0:X3=0 /\ 1:X0=1 /\ 1:X4=0)
Generated assembler
EOF
cat MPcw+po-amo.cas+addr.t
$KIT_WRAP ./MPcw+po-amo.cas+addr.exe -q $LITMUSOPTS || echo "KIT: MPcw+po-amo.cas+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MPcw+po-amo.cas+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/MPcw+po-amo.cas+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MPcw+po-amo.cas+po

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0             | P1          ;
 MOV W0,#1      | LDR W0,[X2] ;
 STR W0,[X1]    | LDR W3,[X1] ;
 MOV W3,#0      |             ;
 MOV W4,#1      |             ;
 CAS W3,W4,[X2] |             ;

exists (0:X3=0 /\ 1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MPcw+po-amo.cas+po.t
$KIT_WRAP ./MPcw+po-amo.cas+po.exe -q $LITMUSOPTS || echo "KIT: MPcw+po-amo.cas+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MPcw+po-amo.cas+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/MPcw+po-amo.cas+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MPcw+po-amo.cas+poap

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0             | P1           ;
 MOV W0,#1      | LDAR W0,[X2] ;
 STR W0,[X1]    | LDR W3,[X1]  ;
 MOV W3,#0      |              ;
 MOV W4,#1      |              ;
 CAS W3,W4,[X2] |              ;

exists (0:X3=0 /\ 1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MPcw+po-amo.cas+poap.t
$KIT_WRAP ./MPcw+po-amo.cas+poap.exe -q $LITMUSOPTS || echo "KIT: MPcw+po-amo.cas+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MPcw+po-amo.cas+poqp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/MPcw+po-amo.cas+poqp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MPcw+po-amo.cas+poqp

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0             | P1            ;
 MOV W0,#1      | LDAPR W0,[X2] ;
 STR W0,[X1]    | LDR W3,[X1]   ;
 MOV W3,#0      |               ;
 MOV W4,#1      |               ;
 CAS W3,W4,[X2] |               ;

exists (0:X3=0 /\ 1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MPcw+po-amo.cas+poqp.t
$KIT_WRAP ./MPcw+po-amo.cas+poqp.exe -q $LITMUSOPTS || echo "KIT: MPcw+po-amo.cas+poqp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MPcw+po-amo.caspl+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/MPcw+po-amo.caspl+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MPcw+po-amo.caspl+addr

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0              | P1                  ;
 MOV W0,#1       | LDR W0,[X2]         ;
 STR W0,[X1]     | EOR W3,W0,W0        ;
 MOV W3,#0       | LDR W4,[X1,W3,SXTW] ;
 MOV W4,#1       |                     ;
 CASL W3,W4,[X2] |                     ;

exists (0:X3=0 /\ 1:X0=1 /\ 1:X4=0)
Generated assembler
EOF
cat MPcw+po-amo.caspl+addr.t
$KIT_WRAP ./MPcw+po-amo.caspl+addr.exe -q $LITMUSOPTS || echo "KIT: MPcw+po-amo.caspl+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MPcw+po-amo.caspl+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/MPcw+po-amo.caspl+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MPcw+po-amo.caspl+po

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0              | P1          ;
 MOV W0,#1       | LDR W0,[X2] ;
 STR W0,[X1]     | LDR W3,[X1] ;
 MOV W3,#0       |             ;
 MOV W4,#1       |             ;
 CASL W3,W4,[X2] |             ;

exists (0:X3=0 /\ 1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MPcw+po-amo.caspl+po.t
$KIT_WRAP ./MPcw+po-amo.caspl+po.exe -q $LITMUSOPTS || echo "KIT: MPcw+po-amo.caspl+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MPcw+po-amo.caspl+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/MPcw+po-amo.caspl+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MPcw+po-amo.caspl+poap

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0              | P1           ;
 MOV W0,#1       | LDAR W0,[X2] ;
 STR W0,[X1]     | LDR W3,[X1]  ;
 MOV W3,#0       |              ;
 MOV W4,#1       |              ;
 CASL W3,W4,[X2] |              ;

exists (0:X3=0 /\ 1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MPcw+po-amo.caspl+poap.t
$KIT_WRAP ./MPcw+po-amo.caspl+poap.exe -q $LITMUSOPTS || echo "KIT: MPcw+po-amo.caspl+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MPcw+po-amo.caspl+poqp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/MPcw+po-amo.caspl+poqp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MPcw+po-amo.caspl+poqp

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0              | P1            ;
 MOV W0,#1       | LDAPR W0,[X2] ;
 STR W0,[X1]     | LDR W3,[X1]   ;
 MOV W3,#0       |               ;
 MOV W4,#1       |               ;
 CASL W3,W4,[X2] |               ;

exists (0:X3=0 /\ 1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MPcw+po-amo.caspl+poqp.t
$KIT_WRAP ./MPcw+po-amo.caspl+poqp.exe -q $LITMUSOPTS || echo "KIT: MPcw+po-amo.caspl+poqp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MPcw+popa-amo.casal+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/MPcw+popa-amo.casal+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MPcw+popa-amo.casal+addr

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0               | P1                  ;
 MOV W0,#1        | LDR W0,[X2]         ;
 STR W0,[X1]      | EOR W3,W0,W0        ;
 MOV W3,#0        | LDR W4,[X1,W3,SXTW] ;
 MOV W4,#1        |                     ;
 CASAL W3,W4,[X2] |                     ;

exists (0:X3=0 /\ 1:X0=1 /\ 1:X4=0)
Generated assembler
EOF
cat MPcw+popa-amo.casal+addr.t
$KIT_WRAP ./MPcw+popa-amo.casal+addr.exe -q $LITMUSOPTS || echo "KIT: MPcw+popa-amo.casal+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MPcw+popa-amo.casal+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/MPcw+popa-amo.casal+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MPcw+popa-amo.casal+po

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0               | P1          ;
 MOV W0,#1        | LDR W0,[X2] ;
 STR W0,[X1]      | LDR W3,[X1] ;
 MOV W3,#0        |             ;
 MOV W4,#1        |             ;
 CASAL W3,W4,[X2] |             ;

exists (0:X3=0 /\ 1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MPcw+popa-amo.casal+po.t
$KIT_WRAP ./MPcw+popa-amo.casal+po.exe -q $LITMUSOPTS || echo "KIT: MPcw+popa-amo.casal+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MPcw+popa-amo.casal+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/MPcw+popa-amo.casal+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MPcw+popa-amo.casal+poap

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0               | P1           ;
 MOV W0,#1        | LDAR W0,[X2] ;
 STR W0,[X1]      | LDR W3,[X1]  ;
 MOV W3,#0        |              ;
 MOV W4,#1        |              ;
 CASAL W3,W4,[X2] |              ;

exists (0:X3=0 /\ 1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MPcw+popa-amo.casal+poap.t
$KIT_WRAP ./MPcw+popa-amo.casal+poap.exe -q $LITMUSOPTS || echo "KIT: MPcw+popa-amo.casal+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f MPcw+popa-amo.casal+poqp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/MPcw+popa-amo.casal+poqp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 MPcw+popa-amo.casal+poqp

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0               | P1            ;
 MOV W0,#1        | LDAPR W0,[X2] ;
 STR W0,[X1]      | LDR W3,[X1]   ;
 MOV W3,#0        |               ;
 MOV W4,#1        |               ;
 CASAL W3,W4,[X2] |               ;

exists (0:X3=0 /\ 1:X0=1 /\ 1:X3=0)
Generated assembler
EOF
cat MPcw+popa-amo.casal+poqp.t
$KIT_WRAP ./MPcw+popa-amo.casal+poqp.exe -q $LITMUSOPTS || echo "KIT: MPcw+popa-amo.casal+poqp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.st+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/R+dmb.st+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.st+dmb.sy

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X3] ;
 DMB ST      | DMB SY      ;
 MOV W2,#1   | LDR W2,[X1] ;
 STR W2,[X3] |             ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+dmb.st+dmb.sy.t
$KIT_WRAP ./R+dmb.st+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: R+dmb.st+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.st+pola.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/R+dmb.st+pola.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.st+pola

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#1   | MOV W0,#2    ;
 STR W0,[X1] | STLR W0,[X3] ;
 DMB ST      | LDAR W2,[X1] ;
 MOV W2,#1   |              ;
 STR W2,[X3] |              ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+dmb.st+pola.t
$KIT_WRAP ./R+dmb.st+pola.exe -q $LITMUSOPTS || echo "KIT: R+dmb.st+pola.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.st+polq.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/R+dmb.st+polq.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.st+polq

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#2     ;
 STR W0,[X1] | STLR W0,[X3]  ;
 DMB ST      | LDAPR W2,[X1] ;
 MOV W2,#1   |               ;
 STR W2,[X3] |               ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+dmb.st+polq.t
$KIT_WRAP ./R+dmb.st+polq.exe -q $LITMUSOPTS || echo "KIT: R+dmb.st+polq.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/R+dmb.sts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sts

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X3] ;
 DMB ST      | DMB ST      ;
 MOV W2,#1   | LDR W2,[X1] ;
 STR W2,[X3] |             ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+dmb.sts.t
$KIT_WRAP ./R+dmb.sts.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sy+dmb.st.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/R+dmb.sy+dmb.st.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sy+dmb.st

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X3] ;
 DMB SY      | DMB ST      ;
 MOV W2,#1   | LDR W2,[X1] ;
 STR W2,[X3] |             ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+dmb.sy+dmb.st.t
$KIT_WRAP ./R+dmb.sy+dmb.st.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sy+dmb.st.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sy+pola.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/R+dmb.sy+pola.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sy+pola

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#1   | MOV W0,#2    ;
 STR W0,[X1] | STLR W0,[X3] ;
 DMB SY      | LDAR W2,[X1] ;
 MOV W2,#1   |              ;
 STR W2,[X3] |              ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+dmb.sy+pola.t
$KIT_WRAP ./R+dmb.sy+pola.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sy+pola.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sy+polq.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/R+dmb.sy+polq.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sy+polq

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#2     ;
 STR W0,[X1] | STLR W0,[X3]  ;
 DMB SY      | LDAPR W2,[X1] ;
 MOV W2,#1   |               ;
 STR W2,[X3] |               ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+dmb.sy+polq.t
$KIT_WRAP ./R+dmb.sy+polq.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sy+polq.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+dmb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/R+dmb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+dmb.sys

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#2   ;
 STR W0,[X1] | STR W0,[X3] ;
 DMB SY      | DMB SY      ;
 MOV W2,#1   | LDR W2,[X1] ;
 STR W2,[X3] |             ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+dmb.sys.t
$KIT_WRAP ./R+dmb.sys.exe -q $LITMUSOPTS || echo "KIT: R+dmb.sys.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+popl+dmb.st.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/R+popl+dmb.st.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+popl+dmb.st

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0           | P1          ;
 MOV W0,#1    | MOV W0,#2   ;
 STR W0,[X1]  | STR W0,[X3] ;
 MOV W2,#1    | DMB ST      ;
 STLR W2,[X3] | LDR W2,[X1] ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+popl+dmb.st.t
$KIT_WRAP ./R+popl+dmb.st.exe -q $LITMUSOPTS || echo "KIT: R+popl+dmb.st.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+popl+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/R+popl+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+popl+dmb.sy

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0           | P1          ;
 MOV W0,#1    | MOV W0,#2   ;
 STR W0,[X1]  | STR W0,[X3] ;
 MOV W2,#1    | DMB SY      ;
 STLR W2,[X3] | LDR W2,[X1] ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+popl+dmb.sy.t
$KIT_WRAP ./R+popl+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: R+popl+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+popl+pola.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/R+popl+pola.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+popl+pola

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0           | P1           ;
 MOV W0,#1    | MOV W0,#2    ;
 STR W0,[X1]  | STLR W0,[X3] ;
 MOV W2,#1    | LDAR W2,[X1] ;
 STLR W2,[X3] |              ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+popl+pola.t
$KIT_WRAP ./R+popl+pola.exe -q $LITMUSOPTS || echo "KIT: R+popl+pola.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f R+popl+polq.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/R+popl+polq.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 R+popl+polq

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0           | P1            ;
 MOV W0,#1    | MOV W0,#2     ;
 STR W0,[X1]  | STLR W0,[X3]  ;
 MOV W2,#1    | LDAPR W2,[X1] ;
 STLR W2,[X3] |               ;

exists ([y]=2 /\ 1:X2=0)
Generated assembler
EOF
cat R+popl+polq.t
$KIT_WRAP ./R+popl+polq.exe -q $LITMUSOPTS || echo "KIT: R+popl+polq.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.st+data.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/S+dmb.st+data.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.st+data

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#2   | LDR W0,[X3]  ;
 STR W0,[X1] | EOR W2,W0,W0 ;
 DMB ST      | ADD W2,W2,#1 ;
 MOV W2,#1   | STR W2,[X1]  ;
 STR W2,[X3] |              ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.st+data.t
$KIT_WRAP ./S+dmb.st+data.exe -q $LITMUSOPTS || echo "KIT: S+dmb.st+data.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.st+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/S+dmb.st+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.st+po

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X3] ;
 STR W0,[X1] | MOV W2,#1   ;
 DMB ST      | STR W2,[X1] ;
 MOV W2,#1   |             ;
 STR W2,[X3] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.st+po.t
$KIT_WRAP ./S+dmb.st+po.exe -q $LITMUSOPTS || echo "KIT: S+dmb.st+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.st+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/S+dmb.st+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.st+poap

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#2   | LDAR W0,[X3] ;
 STR W0,[X1] | MOV W2,#1    ;
 DMB ST      | STR W2,[X1]  ;
 MOV W2,#1   |              ;
 STR W2,[X3] |              ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.st+poap.t
$KIT_WRAP ./S+dmb.st+poap.exe -q $LITMUSOPTS || echo "KIT: S+dmb.st+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.st+poqp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/S+dmb.st+poqp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.st+poqp

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#2   | LDAPR W0,[X3] ;
 STR W0,[X1] | MOV W2,#1     ;
 DMB ST      | STR W2,[X1]   ;
 MOV W2,#1   |               ;
 STR W2,[X3] |               ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.st+poqp.t
$KIT_WRAP ./S+dmb.st+poqp.exe -q $LITMUSOPTS || echo "KIT: S+dmb.st+poqp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+data.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/S+dmb.sy+data.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+data

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#2   | LDR W0,[X3]  ;
 STR W0,[X1] | EOR W2,W0,W0 ;
 DMB SY      | ADD W2,W2,#1 ;
 MOV W2,#1   | STR W2,[X1]  ;
 STR W2,[X3] |              ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.sy+data.t
$KIT_WRAP ./S+dmb.sy+data.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+data.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/S+dmb.sy+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+po

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1          ;
 MOV W0,#2   | LDR W0,[X3] ;
 STR W0,[X1] | MOV W2,#1   ;
 DMB SY      | STR W2,[X1] ;
 MOV W2,#1   |             ;
 STR W2,[X3] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.sy+po.t
$KIT_WRAP ./S+dmb.sy+po.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/S+dmb.sy+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+poap

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1           ;
 MOV W0,#2   | LDAR W0,[X3] ;
 STR W0,[X1] | MOV W2,#1    ;
 DMB SY      | STR W2,[X1]  ;
 MOV W2,#1   |              ;
 STR W2,[X3] |              ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.sy+poap.t
$KIT_WRAP ./S+dmb.sy+poap.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+dmb.sy+poqp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/S+dmb.sy+poqp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+dmb.sy+poqp

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0          | P1            ;
 MOV W0,#2   | LDAPR W0,[X3] ;
 STR W0,[X1] | MOV W2,#1     ;
 DMB SY      | STR W2,[X1]   ;
 MOV W2,#1   |               ;
 STR W2,[X3] |               ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+dmb.sy+poqp.t
$KIT_WRAP ./S+dmb.sy+poqp.exe -q $LITMUSOPTS || echo "KIT: S+dmb.sy+poqp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+popl+data.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/S+popl+data.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+popl+data

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0           | P1           ;
 MOV W0,#2    | LDR W0,[X3]  ;
 STR W0,[X1]  | EOR W2,W0,W0 ;
 MOV W2,#1    | ADD W2,W2,#1 ;
 STLR W2,[X3] | STR W2,[X1]  ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+popl+data.t
$KIT_WRAP ./S+popl+data.exe -q $LITMUSOPTS || echo "KIT: S+popl+data.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+popl+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/S+popl+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+popl+po

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0           | P1          ;
 MOV W0,#2    | LDR W0,[X3] ;
 STR W0,[X1]  | MOV W2,#1   ;
 MOV W2,#1    | STR W2,[X1] ;
 STLR W2,[X3] |             ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+popl+po.t
$KIT_WRAP ./S+popl+po.exe -q $LITMUSOPTS || echo "KIT: S+popl+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+popl+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/S+popl+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+popl+poap

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0           | P1           ;
 MOV W0,#2    | LDAR W0,[X3] ;
 STR W0,[X1]  | MOV W2,#1    ;
 MOV W2,#1    | STR W2,[X1]  ;
 STLR W2,[X3] |              ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+popl+poap.t
$KIT_WRAP ./S+popl+poap.exe -q $LITMUSOPTS || echo "KIT: S+popl+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f S+popl+poqp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/S+popl+poqp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 S+popl+poqp

{
 0:X1=x; 0:X3=y;
 1:X1=x; 1:X3=y;
}
 P0           | P1            ;
 MOV W0,#2    | LDAPR W0,[X3] ;
 STR W0,[X1]  | MOV W2,#1     ;
 MOV W2,#1    | STR W2,[X1]   ;
 STLR W2,[X3] |               ;

exists ([x]=2 /\ 1:X0=1)
Generated assembler
EOF
cat S+popl+poqp.t
$KIT_WRAP ./S+popl+poqp.exe -q $LITMUSOPTS || echo "KIT: S+popl+poqp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+casal+polq.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/SB+casal+polq.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+casal+polq
"SB: CASAL then LDR vs STLR then LDAPR (the RCpc relaxation on one side)"

{
 0:X2=x; 0:X4=y;
 1:X2=y; 1:X4=x;
}
 P0               | P1            ;
 MOV W0,#0        | MOV W0,#1     ;
 MOV W1,#1        | STLR W0,[X2]  ;
 CASAL W0,W1,[X2] | LDAPR W3,[X4] ;
 LDR W3,[X4]      |               ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+casal+polq.t
$KIT_WRAP ./SB+casal+polq.exe -q $LITMUSOPTS || echo "KIT: SB+casal+polq.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+casal-fail+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/SB+casal-fail+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+casal-fail+dmb.sy
"SB: STR x; failing CASAL on z; LDR y. A failing CASAL is an acquire read only: it does not order the earlier store"

{
 0:X1=x; 0:X3=y; 0:X5=z;
 1:X1=x; 1:X3=y;
}
 P0               | P1          ;
 MOV W0,#1        | MOV W0,#1   ;
 STR W0,[X1]      | STR W0,[X3] ;
 MOV W6,#2        | DMB SY      ;
 MOV W7,#3        | LDR W2,[X1] ;
 CASAL W6,W7,[X5] |             ;
 LDR W2,[X3]      |             ;

exists (0:X2=0 /\ 1:X2=0)
Generated assembler
EOF
cat SB+casal-fail+dmb.sy.t
$KIT_WRAP ./SB+casal-fail+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: SB+casal-fail+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+casals.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/SB+casals.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+casals
"SB: each thread CASAL 0->1 on its own location, then LDR of the other"

{
 0:X2=x; 0:X4=y;
 1:X2=y; 1:X4=x;
}
 P0               | P1               ;
 MOV W0,#0        | MOV W0,#0        ;
 MOV W1,#1        | MOV W1,#1        ;
 CASAL W0,W1,[X2] | CASAL W0,W1,[X2] ;
 LDR W3,[X4]      | LDR W3,[X4]      ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+casals.t
$KIT_WRAP ./SB+casals.exe -q $LITMUSOPTS || echo "KIT: SB+casals.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+casas.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/SB+casas.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+casas
"SB: each thread CASA 0->1 on its own location, then LDR of the other"

{
 0:X2=x; 0:X4=y;
 1:X2=y; 1:X4=x;
}
 P0              | P1              ;
 MOV W0,#0       | MOV W0,#0       ;
 MOV W1,#1       | MOV W1,#1       ;
 CASA W0,W1,[X2] | CASA W0,W1,[X2] ;
 LDR W3,[X4]     | LDR W3,[X4]     ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+casas.t
$KIT_WRAP ./SB+casas.exe -q $LITMUSOPTS || echo "KIT: SB+casas.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+casls.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/SB+casls.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+casls
"SB: each thread CASL 0->1 on its own location, then LDR of the other"

{
 0:X2=x; 0:X4=y;
 1:X2=y; 1:X4=x;
}
 P0              | P1              ;
 MOV W0,#0       | MOV W0,#0       ;
 MOV W1,#1       | MOV W1,#1       ;
 CASL W0,W1,[X2] | CASL W0,W1,[X2] ;
 LDR W3,[X4]     | LDR W3,[X4]     ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+casls.t
$KIT_WRAP ./SB+casls.exe -q $LITMUSOPTS || echo "KIT: SB+casls.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+cass.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/SB+cass.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+cass
"SB: each thread CAS 0->1 on its own location, then LDR of the other"

{
 0:X2=x; 0:X4=y;
 1:X2=y; 1:X4=x;
}
 P0             | P1             ;
 MOV W0,#0      | MOV W0,#0      ;
 MOV W1,#1      | MOV W1,#1      ;
 CAS W0,W1,[X2] | CAS W0,W1,[X2] ;
 LDR W3,[X4]    | LDR W3,[X4]    ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+cass.t
$KIT_WRAP ./SB+cass.exe -q $LITMUSOPTS || echo "KIT: SB+cass.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.st+dmb.sy.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/SB+dmb.st+dmb.sy.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.st+dmb.sy

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X2] ;
 DMB ST      | DMB SY      ;
 LDR W3,[X2] | LDR W3,[X1] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.st+dmb.sy.t
$KIT_WRAP ./SB+dmb.st+dmb.sy.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.st+dmb.sy.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.st+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/SB+dmb.st+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.st+po

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X2] ;
 DMB ST      | LDR W3,[X1] ;
 LDR W3,[X2] |             ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.st+po.t
$KIT_WRAP ./SB+dmb.st+po.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.st+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.st+pola.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/SB+dmb.st+pola.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.st+pola

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0          | P1           ;
 MOV W0,#1   | MOV W0,#1    ;
 STR W0,[X1] | STLR W0,[X2] ;
 DMB ST      | LDAR W3,[X1] ;
 LDR W3,[X2] |              ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.st+pola.t
$KIT_WRAP ./SB+dmb.st+pola.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.st+pola.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.st+polq.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/SB+dmb.st+polq.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.st+polq

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#1     ;
 STR W0,[X1] | STLR W0,[X2]  ;
 DMB ST      | LDAPR W3,[X1] ;
 LDR W3,[X2] |               ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.st+polq.t
$KIT_WRAP ./SB+dmb.st+polq.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.st+polq.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.sts.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/SB+dmb.sts.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.sts

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X2] ;
 DMB ST      | DMB ST      ;
 LDR W3,[X2] | LDR W3,[X1] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.sts.t
$KIT_WRAP ./SB+dmb.sts.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.sts.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.sy+po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/SB+dmb.sy+po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.sy+po

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X2] ;
 DMB SY      | LDR W3,[X1] ;
 LDR W3,[X2] |             ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.sy+po.t
$KIT_WRAP ./SB+dmb.sy+po.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.sy+po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.sy+pola.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/SB+dmb.sy+pola.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.sy+pola

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0          | P1           ;
 MOV W0,#1   | MOV W0,#1    ;
 STR W0,[X1] | STLR W0,[X2] ;
 DMB SY      | LDAR W3,[X1] ;
 LDR W3,[X2] |              ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.sy+pola.t
$KIT_WRAP ./SB+dmb.sy+pola.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.sy+pola.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.sy+polq.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/SB+dmb.sy+polq.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.sy+polq

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#1     ;
 STR W0,[X1] | STLR W0,[X2]  ;
 DMB SY      | LDAPR W3,[X1] ;
 LDR W3,[X2] |               ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.sy+polq.t
$KIT_WRAP ./SB+dmb.sy+polq.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.sy+polq.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+dmb.sys.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/SB+dmb.sys.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+dmb.sys

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X2] ;
 DMB SY      | DMB SY      ;
 LDR W3,[X2] | LDR W3,[X1] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+dmb.sys.t
$KIT_WRAP ./SB+dmb.sys.exe -q $LITMUSOPTS || echo "KIT: SB+dmb.sys.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+po+pola.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/SB+po+pola.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+po+pola

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0          | P1           ;
 MOV W0,#1   | MOV W0,#1    ;
 STR W0,[X1] | STLR W0,[X2] ;
 LDR W3,[X2] | LDAR W3,[X1] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+po+pola.t
$KIT_WRAP ./SB+po+pola.exe -q $LITMUSOPTS || echo "KIT: SB+po+pola.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+po+polq.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/SB+po+polq.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+po+polq

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0          | P1            ;
 MOV W0,#1   | MOV W0,#1     ;
 STR W0,[X1] | STLR W0,[X2]  ;
 LDR W3,[X2] | LDAPR W3,[X1] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+po+polq.t
$KIT_WRAP ./SB+po+polq.exe -q $LITMUSOPTS || echo "KIT: SB+po+polq.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+pola+polq.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/SB+pola+polq.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+pola+polq

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0           | P1            ;
 MOV W0,#1    | MOV W0,#1     ;
 STLR W0,[X1] | STLR W0,[X2]  ;
 LDAR W3,[X2] | LDAPR W3,[X1] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+pola+polq.t
$KIT_WRAP ./SB+pola+polq.exe -q $LITMUSOPTS || echo "KIT: SB+pola+polq.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+polas.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/SB+polas.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+polas

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0           | P1           ;
 MOV W0,#1    | MOV W0,#1    ;
 STLR W0,[X1] | STLR W0,[X2] ;
 LDAR W3,[X2] | LDAR W3,[X1] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+polas.t
$KIT_WRAP ./SB+polas.exe -q $LITMUSOPTS || echo "KIT: SB+polas.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB+polqs.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/SB+polqs.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB+polqs

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0            | P1            ;
 MOV W0,#1     | MOV W0,#1     ;
 STLR W0,[X1]  | STLR W0,[X2]  ;
 LDAPR W3,[X2] | LDAPR W3,[X1] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB+polqs.t
$KIT_WRAP ./SB+polqs.exe -q $LITMUSOPTS || echo "KIT: SB+polqs.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f SB.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/SB.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 SB

{
 0:X1=x; 0:X2=y;
 1:X1=x; 1:X2=y;
}
 P0          | P1          ;
 MOV W0,#1   | MOV W0,#1   ;
 STR W0,[X1] | STR W0,[X2] ;
 LDR W3,[X2] | LDR W3,[X1] ;

exists (0:X3=0 /\ 1:X3=0)
Generated assembler
EOF
cat SB.t
$KIT_WRAP ./SB.exe -q $LITMUSOPTS || echo "KIT: SB.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f Treiber+cas+ldapr-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/Treiber+cas+ldapr-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 Treiber+cas+ldapr-po
"Treiber push: STR then plain CAS (control: the link does not order the init); reader LDAPR top, independent LDR of the node"

{
 uint64_t top=d;
 uint64_t n=0;
 uint64_t d=2;
 0:X1=n; 0:X3=top; 0:X4=d;
 1:X3=top; 1:X7=n;
}
 P0             | P1            ;
 MOV X0,#1      | LDAPR X5,[X3] ;
 STR X0,[X1]    | LDR X6,[X7]   ;
 CAS X4,X1,[X3] |               ;

exists (1:X5=n /\ 1:X6=0)
Generated assembler
EOF
cat Treiber+cas+ldapr-po.t
$KIT_WRAP ./Treiber+cas+ldapr-po.exe -q $LITMUSOPTS || echo "KIT: Treiber+cas+ldapr-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f Treiber+cas+ldar-addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/Treiber+cas+ldar-addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 Treiber+cas+ldar-addr
"Treiber push: STR then plain CAS (control: the link does not order the init); reader LDAR top, address-dependent LDR"

{
 uint64_t top=d;
 uint64_t n=0;
 uint64_t d=2;
 0:X1=n; 0:X3=top; 0:X4=d;
 1:X3=top; 1:X7=n;
}
 P0             | P1           ;
 MOV X0,#1      | LDAR X5,[X3] ;
 STR X0,[X1]    | LDR X6,[X5]  ;
 CAS X4,X1,[X3] |              ;

exists (1:X5=n /\ 1:X6=0)
Generated assembler
EOF
cat Treiber+cas+ldar-addr.t
$KIT_WRAP ./Treiber+cas+ldar-addr.exe -q $LITMUSOPTS || echo "KIT: Treiber+cas+ldar-addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f Treiber+casal+ldapr-addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/Treiber+casal+ldapr-addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 Treiber+casal+ldapr-addr
"Treiber push: STR then CASAL; reader LDAPR top, address-dependent LDR"

{
 uint64_t top=d;
 uint64_t n=0;
 uint64_t d=2;
 0:X1=n; 0:X3=top; 0:X4=d;
 1:X3=top; 1:X7=n;
}
 P0               | P1            ;
 MOV X0,#1        | LDAPR X5,[X3] ;
 STR X0,[X1]      | LDR X6,[X5]   ;
 CASAL X4,X1,[X3] |               ;

exists (1:X5=n /\ 1:X6=0)
Generated assembler
EOF
cat Treiber+casal+ldapr-addr.t
$KIT_WRAP ./Treiber+casal+ldapr-addr.exe -q $LITMUSOPTS || echo "KIT: Treiber+casal+ldapr-addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f Treiber+casal+ldapr-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/Treiber+casal+ldapr-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 Treiber+casal+ldapr-po
"Treiber push: STR then CASAL; reader LDAPR top, independent LDR of the node"

{
 uint64_t top=d;
 uint64_t n=0;
 uint64_t d=2;
 0:X1=n; 0:X3=top; 0:X4=d;
 1:X3=top; 1:X7=n;
}
 P0               | P1            ;
 MOV X0,#1        | LDAPR X5,[X3] ;
 STR X0,[X1]      | LDR X6,[X7]   ;
 CASAL X4,X1,[X3] |               ;

exists (1:X5=n /\ 1:X6=0)
Generated assembler
EOF
cat Treiber+casal+ldapr-po.t
$KIT_WRAP ./Treiber+casal+ldapr-po.exe -q $LITMUSOPTS || echo "KIT: Treiber+casal+ldapr-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f Treiber+casl+ldapr-addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/Treiber+casl+ldapr-addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 Treiber+casl+ldapr-addr
"Treiber push: STR then CASL; reader LDAPR top, address-dependent LDR"

{
 uint64_t top=d;
 uint64_t n=0;
 uint64_t d=2;
 0:X1=n; 0:X3=top; 0:X4=d;
 1:X3=top; 1:X7=n;
}
 P0              | P1            ;
 MOV X0,#1       | LDAPR X5,[X3] ;
 STR X0,[X1]     | LDR X6,[X5]   ;
 CASL X4,X1,[X3] |               ;

exists (1:X5=n /\ 1:X6=0)
Generated assembler
EOF
cat Treiber+casl+ldapr-addr.t
$KIT_WRAP ./Treiber+casl+ldapr-addr.exe -q $LITMUSOPTS || echo "KIT: Treiber+casl+ldapr-addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f Treiber+casl+ldapr-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/Treiber+casl+ldapr-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 Treiber+casl+ldapr-po
"Treiber push: STR then CASL; reader LDAPR top, independent LDR of the node"

{
 uint64_t top=d;
 uint64_t n=0;
 uint64_t d=2;
 0:X1=n; 0:X3=top; 0:X4=d;
 1:X3=top; 1:X7=n;
}
 P0              | P1            ;
 MOV X0,#1       | LDAPR X5,[X3] ;
 STR X0,[X1]     | LDR X6,[X7]   ;
 CASL X4,X1,[X3] |               ;

exists (1:X5=n /\ 1:X6=0)
Generated assembler
EOF
cat Treiber+casl+ldapr-po.t
$KIT_WRAP ./Treiber+casl+ldapr-po.exe -q $LITMUSOPTS || echo "KIT: Treiber+casl+ldapr-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f Treiber+casl+ldar-addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/Treiber+casl+ldar-addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 Treiber+casl+ldar-addr
"Treiber push: STR then CASL; reader LDAR top, address-dependent LDR"

{
 uint64_t top=d;
 uint64_t n=0;
 uint64_t d=2;
 0:X1=n; 0:X3=top; 0:X4=d;
 1:X3=top; 1:X7=n;
}
 P0              | P1           ;
 MOV X0,#1       | LDAR X5,[X3] ;
 STR X0,[X1]     | LDR X6,[X5]  ;
 CASL X4,X1,[X3] |              ;

exists (1:X5=n /\ 1:X6=0)
Generated assembler
EOF
cat Treiber+casl+ldar-addr.t
$KIT_WRAP ./Treiber+casl+ldar-addr.exe -q $LITMUSOPTS || echo "KIT: Treiber+casl+ldar-addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f Treiber+casl+ldar-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/Treiber+casl+ldar-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 Treiber+casl+ldar-po
"Treiber push: STR then CASL; reader LDAR top, independent LDR of the node"

{
 uint64_t top=d;
 uint64_t n=0;
 uint64_t d=2;
 0:X1=n; 0:X3=top; 0:X4=d;
 1:X3=top; 1:X7=n;
}
 P0              | P1           ;
 MOV X0,#1       | LDAR X5,[X3] ;
 STR X0,[X1]     | LDR X6,[X7]  ;
 CASL X4,X1,[X3] |              ;

exists (1:X5=n /\ 1:X6=0)
Generated assembler
EOF
cat Treiber+casl+ldar-po.t
$KIT_WRAP ./Treiber+casl+ldar-po.exe -q $LITMUSOPTS || echo "KIT: Treiber+casl+ldar-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f Treiber+casl+ldr-addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/Treiber+casl+ldr-addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 Treiber+casl+ldr-addr
"Treiber push: STR then CASL; reader LDR top, address-dependent LDR"

{
 uint64_t top=d;
 uint64_t n=0;
 uint64_t d=2;
 0:X1=n; 0:X3=top; 0:X4=d;
 1:X3=top; 1:X7=n;
}
 P0              | P1          ;
 MOV X0,#1       | LDR X5,[X3] ;
 STR X0,[X1]     | LDR X6,[X5] ;
 CASL X4,X1,[X3] |             ;

exists (1:X5=n /\ 1:X6=0)
Generated assembler
EOF
cat Treiber+casl+ldr-addr.t
$KIT_WRAP ./Treiber+casl+ldr-addr.exe -q $LITMUSOPTS || echo "KIT: Treiber+casl+ldr-addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f Treiber+casl+ldr-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/Treiber+casl+ldr-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 Treiber+casl+ldr-po
"Treiber push: STR then CASL; reader LDR top, independent LDR of the node (control)"

{
 uint64_t top=d;
 uint64_t n=0;
 uint64_t d=2;
 0:X1=n; 0:X3=top; 0:X4=d;
 1:X3=top; 1:X7=n;
}
 P0              | P1          ;
 MOV X0,#1       | LDR X5,[X3] ;
 STR X0,[X1]     | LDR X6,[X7] ;
 CASL X4,X1,[X3] |             ;

exists (1:X5=n /\ 1:X6=0)
Generated assembler
EOF
cat Treiber+casl+ldr-po.t
$KIT_WRAP ./Treiber+casl+ldr-po.exe -q $LITMUSOPTS || echo "KIT: Treiber+casl+ldr-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f Treiber+dmb.st-cas+ldapr-po.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/Treiber+dmb.st-cas+ldapr-po.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 Treiber+dmb.st-cas+ldapr-po
"Treiber push: STR, DMB ST, plain CAS (fence st then cas); reader LDAPR top, independent LDR of the node"

{
 uint64_t top=d;
 uint64_t n=0;
 uint64_t d=2;
 0:X1=n; 0:X3=top; 0:X4=d;
 1:X3=top; 1:X7=n;
}
 P0             | P1            ;
 MOV X0,#1      | LDAPR X5,[X3] ;
 STR X0,[X1]    | LDR X6,[X7]   ;
 DMB ST         |               ;
 CAS X4,X1,[X3] |               ;

exists (1:X5=n /\ 1:X6=0)
Generated assembler
EOF
cat Treiber+dmb.st-cas+ldapr-po.t
$KIT_WRAP ./Treiber+dmb.st-cas+ldapr-po.exe -q $LITMUSOPTS || echo "KIT: Treiber+dmb.st-cas+ldapr-po.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f Treiber+dmb.st-cas+ldr-addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/Treiber+dmb.st-cas+ldr-addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 Treiber+dmb.st-cas+ldr-addr
"Treiber push: STR, DMB ST, plain CAS (fence st then cas); reader LDR top, address-dependent LDR"

{
 uint64_t top=d;
 uint64_t n=0;
 uint64_t d=2;
 0:X1=n; 0:X3=top; 0:X4=d;
 1:X3=top; 1:X7=n;
}
 P0             | P1          ;
 MOV X0,#1      | LDR X5,[X3] ;
 STR X0,[X1]    | LDR X6,[X5] ;
 DMB ST         |             ;
 CAS X4,X1,[X3] |             ;

exists (1:X5=n /\ 1:X6=0)
Generated assembler
EOF
cat Treiber+dmb.st-cas+ldr-addr.t
$KIT_WRAP ./Treiber+dmb.st-cas+ldr-addr.exe -q $LITMUSOPTS || echo "KIT: Treiber+dmb.st-cas+ldr-addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f Treiber+stlr-cas+ldar-addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/Treiber+stlr-cas+ldar-addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 Treiber+stlr-cas+ldar-addr
"Treiber push: STLR init then plain CAS (a release init does not order the later link); reader LDAR top, address-dependent LDR"

{
 uint64_t top=d;
 uint64_t n=0;
 uint64_t d=2;
 0:X1=n; 0:X3=top; 0:X4=d;
 1:X3=top; 1:X7=n;
}
 P0             | P1           ;
 MOV X0,#1      | LDAR X5,[X3] ;
 STLR X0,[X1]   | LDR X6,[X5]  ;
 CAS X4,X1,[X3] |              ;

exists (1:X5=n /\ 1:X6=0)
Generated assembler
EOF
cat Treiber+stlr-cas+ldar-addr.t
$KIT_WRAP ./Treiber+stlr-cas+ldar-addr.exe -q $LITMUSOPTS || echo "KIT: Treiber+stlr-cas+ldar-addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f TreiberPop+casl+ldapr-addr-casal.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/TreiberPop+casl+ldapr-addr-casal.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 TreiberPop+casl+ldapr-addr-casal
"Treiber pop vs push: push writes n.next then CASL top; pop LDAPR top, address-dependent LDR of next, CASAL top"

{
 uint64_t *top=d;
 uint64_t n[2]={0,0};
 uint64_t d[2]={0,0};
 0:X1=n; 0:X3=top; 0:X4=d;
 1:X3=top; uint64_t *1:X5=0; uint64_t *1:X6=0;
}
 P0              | P1               ;
 STR X4,[X1,#8]  | LDAPR X5,[X3]    ;
 CASL X4,X1,[X3] | LDR X6,[X5,#8]   ;
                 | MOV X8,X5        ;
                 | CASAL X8,X6,[X3] ;

locations [top;]
exists (1:X5=n /\ 1:X6=0)
Generated assembler
EOF
cat TreiberPop+casl+ldapr-addr-casal.t
$KIT_WRAP ./TreiberPop+casl+ldapr-addr-casal.exe -q $LITMUSOPTS || echo "KIT: TreiberPop+casl+ldapr-addr-casal.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f TreiberPop+casl+ldar-addr-casal.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/TreiberPop+casl+ldar-addr-casal.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 TreiberPop+casl+ldar-addr-casal
"Treiber pop vs push: push writes n.next then CASL top; pop LDAR top, address-dependent LDR of next, CASAL top"

{
 uint64_t *top=d;
 uint64_t n[2]={0,0};
 uint64_t d[2]={0,0};
 0:X1=n; 0:X3=top; 0:X4=d;
 1:X3=top; uint64_t *1:X5=0; uint64_t *1:X6=0;
}
 P0              | P1               ;
 STR X4,[X1,#8]  | LDAR X5,[X3]     ;
 CASL X4,X1,[X3] | LDR X6,[X5,#8]   ;
                 | MOV X8,X5        ;
                 | CASAL X8,X6,[X3] ;

locations [top;]
exists (1:X5=n /\ 1:X6=0)
Generated assembler
EOF
cat TreiberPop+casl+ldar-addr-casal.t
$KIT_WRAP ./TreiberPop+casl+ldar-addr-casal.exe -q $LITMUSOPTS || echo "KIT: TreiberPop+casl+ldar-addr-casal.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f TreiberPop+casl+ldr-addr-casal.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/TreiberPop+casl+ldr-addr-casal.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 TreiberPop+casl+ldr-addr-casal
"Treiber pop vs push: push writes n.next then CASL top; pop LDR top, address-dependent LDR of next, CASAL top"

{
 uint64_t *top=d;
 uint64_t n[2]={0,0};
 uint64_t d[2]={0,0};
 0:X1=n; 0:X3=top; 0:X4=d;
 1:X3=top; uint64_t *1:X5=0; uint64_t *1:X6=0;
}
 P0              | P1               ;
 STR X4,[X1,#8]  | LDR X5,[X3]      ;
 CASL X4,X1,[X3] | LDR X6,[X5,#8]   ;
                 | MOV X8,X5        ;
                 | CASAL X8,X6,[X3] ;

locations [top;]
exists (1:X5=n /\ 1:X6=0)
Generated assembler
EOF
cat TreiberPop+casl+ldr-addr-casal.t
$KIT_WRAP ./TreiberPop+casl+ldr-addr-casal.exe -q $LITMUSOPTS || echo "KIT: TreiberPop+casl+ldr-addr-casal.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+data+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/WRC+data+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+data+addr

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
 2:X0=x;
}
 P0           | P1                  | P2          ;
 LDR W1,[X0]  | LDR W1,[X3]         | MOV W1,#1   ;
 EOR W2,W1,W1 | EOR W2,W1,W1        | STR W1,[X0] ;
 ADD W2,W2,#1 | LDR W4,[X0,W2,SXTW] |             ;
 STR W2,[X3]  |                     |             ;

exists (0:X1=1 /\ 1:X1=1 /\ 1:X4=0)
Generated assembler
EOF
cat WRC+data+addr.t
$KIT_WRAP ./WRC+data+addr.exe -q $LITMUSOPTS || echo "KIT: WRC+data+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+data+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/WRC+data+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+data+poap

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
 2:X0=x;
}
 P0           | P1           | P2          ;
 LDR W1,[X0]  | LDAR W1,[X3] | MOV W1,#1   ;
 EOR W2,W1,W1 | LDR W2,[X0]  | STR W1,[X0] ;
 ADD W2,W2,#1 |              |             ;
 STR W2,[X3]  |              |             ;

exists (0:X1=1 /\ 1:X1=1 /\ 1:X2=0)
Generated assembler
EOF
cat WRC+data+poap.t
$KIT_WRAP ./WRC+data+poap.exe -q $LITMUSOPTS || echo "KIT: WRC+data+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+data+poqp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/WRC+data+poqp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+data+poqp

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
 2:X0=x;
}
 P0           | P1            | P2          ;
 LDR W1,[X0]  | LDAPR W1,[X3] | MOV W1,#1   ;
 EOR W2,W1,W1 | LDR W2,[X0]   | STR W1,[X0] ;
 ADD W2,W2,#1 |               |             ;
 STR W2,[X3]  |               |             ;

exists (0:X1=1 /\ 1:X1=1 /\ 1:X2=0)
Generated assembler
EOF
cat WRC+data+poqp.t
$KIT_WRAP ./WRC+data+poqp.exe -q $LITMUSOPTS || echo "KIT: WRC+data+poqp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+popl+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/WRC+popl+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+popl+addr

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
 2:X0=x;
}
 P0           | P1                  | P2          ;
 LDR W1,[X0]  | LDR W1,[X3]         | MOV W1,#1   ;
 MOV W2,#1    | EOR W2,W1,W1        | STR W1,[X0] ;
 STLR W2,[X3] | LDR W4,[X0,W2,SXTW] |             ;

exists (0:X1=1 /\ 1:X1=1 /\ 1:X4=0)
Generated assembler
EOF
cat WRC+popl+addr.t
$KIT_WRAP ./WRC+popl+addr.exe -q $LITMUSOPTS || echo "KIT: WRC+popl+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+popl+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/WRC+popl+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+popl+poap

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
 2:X0=x;
}
 P0           | P1           | P2          ;
 LDR W1,[X0]  | LDAR W1,[X3] | MOV W1,#1   ;
 MOV W2,#1    | LDR W2,[X0]  | STR W1,[X0] ;
 STLR W2,[X3] |              |             ;

exists (0:X1=1 /\ 1:X1=1 /\ 1:X2=0)
Generated assembler
EOF
cat WRC+popl+poap.t
$KIT_WRAP ./WRC+popl+poap.exe -q $LITMUSOPTS || echo "KIT: WRC+popl+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+popl+poqp.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/WRC+popl+poqp.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+popl+poqp

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
 2:X0=x;
}
 P0           | P1            | P2          ;
 LDR W1,[X0]  | LDAPR W1,[X3] | MOV W1,#1   ;
 MOV W2,#1    | LDR W2,[X0]   | STR W1,[X0] ;
 STLR W2,[X3] |               |             ;

exists (0:X1=1 /\ 1:X1=1 /\ 1:X2=0)
Generated assembler
EOF
cat WRC+popl+poqp.t
$KIT_WRAP ./WRC+popl+poqp.exe -q $LITMUSOPTS || echo "KIT: WRC+popl+poqp.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+poqp+addr.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/WRC+poqp+addr.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+poqp+addr

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
 2:X0=x;
}
 P0            | P1                  | P2          ;
 LDAPR W1,[X0] | LDR W1,[X3]         | MOV W1,#1   ;
 MOV W2,#1     | EOR W2,W1,W1        | STR W1,[X0] ;
 STR W2,[X3]   | LDR W4,[X0,W2,SXTW] |             ;

exists (0:X1=1 /\ 1:X1=1 /\ 1:X4=0)
Generated assembler
EOF
cat WRC+poqp+addr.t
$KIT_WRAP ./WRC+poqp+addr.exe -q $LITMUSOPTS || echo "KIT: WRC+poqp+addr.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+poqp+poap.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/WRC+poqp+poap.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+poqp+poap

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
 2:X0=x;
}
 P0            | P1           | P2          ;
 LDAPR W1,[X0] | LDAR W1,[X3] | MOV W1,#1   ;
 MOV W2,#1     | LDR W2,[X0]  | STR W1,[X0] ;
 STR W2,[X3]   |              |             ;

exists (0:X1=1 /\ 1:X1=1 /\ 1:X2=0)
Generated assembler
EOF
cat WRC+poqp+poap.t
$KIT_WRAP ./WRC+poqp+poap.exe -q $LITMUSOPTS || echo "KIT: WRC+poqp+poap.exe exit status $?"
fi
sleep $SLEEP

if [ ! -f WRC+poqps.no ]; then
cat <<'EOF'
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
% Results for corpus/lowering/aarch64/WRC+poqps.litmus %
%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%
AArch64 WRC+poqps

{
 0:X0=x; 0:X3=y;
 1:X0=x; 1:X3=y;
 2:X0=x;
}
 P0            | P1            | P2          ;
 LDAPR W1,[X0] | LDAPR W1,[X3] | MOV W1,#1   ;
 MOV W2,#1     | LDR W2,[X0]   | STR W1,[X0] ;
 STR W2,[X3]   |               |             ;

exists (0:X1=1 /\ 1:X1=1 /\ 1:X2=0)
Generated assembler
EOF
cat WRC+poqps.t
$KIT_WRAP ./WRC+poqps.exe -q $LITMUSOPTS || echo "KIT: WRC+poqps.exe exit status $?"
fi
sleep $SLEEP

cat <<'EOF'
Revision exported, version 7.58
Command line: litmus7 -mach ../stress/cfg/arm64-second.cfg -o ../stress/arm64-second/src/corpus_lowering_aarch64 corpus/lowering/aarch64/2+2W+dmb.st+dmb.sy.litmus corpus/lowering/aarch64/2+2W+dmb.st+popl.litmus corpus/lowering/aarch64/2+2W+dmb.sts.litmus corpus/lowering/aarch64/2+2W+dmb.sy+popl.litmus corpus/lowering/aarch64/2+2W+dmb.sys.litmus corpus/lowering/aarch64/2+2W+popls.litmus corpus/lowering/aarch64/CoRR+ldapr+ldapr.litmus corpus/lowering/aarch64/CoRR+ldapr+ldr.litmus corpus/lowering/aarch64/CoRR+ldr+ldapr.litmus corpus/lowering/aarch64/CoWR+stlr-ldapr.litmus corpus/lowering/aarch64/IRIW+dmb.sy+po.litmus corpus/lowering/aarch64/IRIW+dmb.sy+poap.litmus corpus/lowering/aarch64/IRIW+dmb.sy+poqp.litmus corpus/lowering/aarch64/IRIW+dmb.sys.litmus corpus/lowering/aarch64/IRIW+po+poap.litmus corpus/lowering/aarch64/IRIW+po+poqp.litmus corpus/lowering/aarch64/IRIW+poap+poqp.litmus corpus/lowering/aarch64/IRIW+poaps.litmus corpus/lowering/aarch64/IRIW+poqps.litmus corpus/lowering/aarch64/IRIW.litmus corpus/lowering/aarch64/ISA2+dmb.st+poal+addr.litmus corpus/lowering/aarch64/ISA2+dmb.st+poal+poap.litmus corpus/lowering/aarch64/ISA2+dmb.st+poal+poqp.litmus corpus/lowering/aarch64/ISA2+dmb.st+poql+addr.litmus corpus/lowering/aarch64/ISA2+dmb.st+poql+poap.litmus corpus/lowering/aarch64/ISA2+dmb.st+poql+poqp.litmus corpus/lowering/aarch64/ISA2+popl+poal+addr.litmus corpus/lowering/aarch64/ISA2+popl+poal+poap.litmus corpus/lowering/aarch64/ISA2+popl+poal+poqp.litmus corpus/lowering/aarch64/ISA2+popl+poql+addr.litmus corpus/lowering/aarch64/ISA2+popl+poql+poap.litmus corpus/lowering/aarch64/ISA2+popl+poql+poqp.litmus corpus/lowering/aarch64/LB+cas-fail-po+poap.litmus corpus/lowering/aarch64/LB+casa-fail-po+poap.litmus corpus/lowering/aarch64/LB+dmb.st+po.litmus corpus/lowering/aarch64/LB+dmb.st+poap.litmus corpus/lowering/aarch64/LB+dmb.st+popl.litmus corpus/lowering/aarch64/LB+dmb.st+poqp.litmus corpus/lowering/aarch64/LB+dmb.sts.litmus corpus/lowering/aarch64/LB+po+poap.litmus corpus/lowering/aarch64/LB+po+popl.litmus corpus/lowering/aarch64/LB+po+poqp.litmus corpus/lowering/aarch64/LB+poap+poqp.litmus corpus/lowering/aarch64/LB+poaps.litmus corpus/lowering/aarch64/LB+popl+poap.litmus corpus/lowering/aarch64/LB+popl+poqp.litmus corpus/lowering/aarch64/LB+popls.litmus corpus/lowering/aarch64/LB+poqps.litmus corpus/lowering/aarch64/LB.litmus corpus/lowering/aarch64/MP+casal-fail+ldar.litmus corpus/lowering/aarch64/MP+casl-fail+ldar.litmus corpus/lowering/aarch64/MP+dmb.st+addr.litmus corpus/lowering/aarch64/MP+dmb.st+po.litmus corpus/lowering/aarch64/MP+dmb.st+poap.litmus corpus/lowering/aarch64/MP+dmb.st+poqp.litmus corpus/lowering/aarch64/MP+dmb.sy+addr.litmus corpus/lowering/aarch64/MP+dmb.sy+po.litmus corpus/lowering/aarch64/MP+dmb.sy+poap.litmus corpus/lowering/aarch64/MP+dmb.sy+poqp.litmus corpus/lowering/aarch64/MP+po+addr.litmus corpus/lowering/aarch64/MP+po+poap.litmus corpus/lowering/aarch64/MP+po+poqp.litmus corpus/lowering/aarch64/MP+popl+addr.litmus corpus/lowering/aarch64/MP+popl+cas-fail-po.litmus corpus/lowering/aarch64/MP+popl+casa-fail-po.litmus corpus/lowering/aarch64/MP+popl+casal-fail-po.litmus corpus/lowering/aarch64/MP+popl+casl-fail-po.litmus corpus/lowering/aarch64/MP+popl+po.litmus corpus/lowering/aarch64/MP+popl+poap.litmus corpus/lowering/aarch64/MP+popl+poqp.litmus corpus/lowering/aarch64/MP.litmus corpus/lowering/aarch64/MPcr+dmb.st+amo.cas-po.litmus corpus/lowering/aarch64/MPcr+dmb.st+amo.casal-polp.litmus corpus/lowering/aarch64/MPcr+dmb.st+amo.casap-po.litmus corpus/lowering/aarch64/MPcr+popl+amo.cas-po.litmus corpus/lowering/aarch64/MPcr+popl+amo.casal-polp.litmus corpus/lowering/aarch64/MPcr+popl+amo.casap-po.litmus corpus/lowering/aarch64/MPcw+po-amo.cas+addr.litmus corpus/lowering/aarch64/MPcw+po-amo.cas+po.litmus corpus/lowering/aarch64/MPcw+po-amo.cas+poap.litmus corpus/lowering/aarch64/MPcw+po-amo.cas+poqp.litmus corpus/lowering/aarch64/MPcw+po-amo.caspl+addr.litmus corpus/lowering/aarch64/MPcw+po-amo.caspl+po.litmus corpus/lowering/aarch64/MPcw+po-amo.caspl+poap.litmus corpus/lowering/aarch64/MPcw+po-amo.caspl+poqp.litmus corpus/lowering/aarch64/MPcw+popa-amo.casal+addr.litmus corpus/lowering/aarch64/MPcw+popa-amo.casal+po.litmus corpus/lowering/aarch64/MPcw+popa-amo.casal+poap.litmus corpus/lowering/aarch64/MPcw+popa-amo.casal+poqp.litmus corpus/lowering/aarch64/R+dmb.st+dmb.sy.litmus corpus/lowering/aarch64/R+dmb.st+pola.litmus corpus/lowering/aarch64/R+dmb.st+polq.litmus corpus/lowering/aarch64/R+dmb.sts.litmus corpus/lowering/aarch64/R+dmb.sy+dmb.st.litmus corpus/lowering/aarch64/R+dmb.sy+pola.litmus corpus/lowering/aarch64/R+dmb.sy+polq.litmus corpus/lowering/aarch64/R+dmb.sys.litmus corpus/lowering/aarch64/R+popl+dmb.st.litmus corpus/lowering/aarch64/R+popl+dmb.sy.litmus corpus/lowering/aarch64/R+popl+pola.litmus corpus/lowering/aarch64/R+popl+polq.litmus corpus/lowering/aarch64/S+dmb.st+data.litmus corpus/lowering/aarch64/S+dmb.st+po.litmus corpus/lowering/aarch64/S+dmb.st+poap.litmus corpus/lowering/aarch64/S+dmb.st+poqp.litmus corpus/lowering/aarch64/S+dmb.sy+data.litmus corpus/lowering/aarch64/S+dmb.sy+po.litmus corpus/lowering/aarch64/S+dmb.sy+poap.litmus corpus/lowering/aarch64/S+dmb.sy+poqp.litmus corpus/lowering/aarch64/S+popl+data.litmus corpus/lowering/aarch64/S+popl+po.litmus corpus/lowering/aarch64/S+popl+poap.litmus corpus/lowering/aarch64/S+popl+poqp.litmus corpus/lowering/aarch64/SB+casal+polq.litmus corpus/lowering/aarch64/SB+casal-fail+dmb.sy.litmus corpus/lowering/aarch64/SB+casals.litmus corpus/lowering/aarch64/SB+casas.litmus corpus/lowering/aarch64/SB+casls.litmus corpus/lowering/aarch64/SB+cass.litmus corpus/lowering/aarch64/SB+dmb.st+dmb.sy.litmus corpus/lowering/aarch64/SB+dmb.st+po.litmus corpus/lowering/aarch64/SB+dmb.st+pola.litmus corpus/lowering/aarch64/SB+dmb.st+polq.litmus corpus/lowering/aarch64/SB+dmb.sts.litmus corpus/lowering/aarch64/SB+dmb.sy+po.litmus corpus/lowering/aarch64/SB+dmb.sy+pola.litmus corpus/lowering/aarch64/SB+dmb.sy+polq.litmus corpus/lowering/aarch64/SB+dmb.sys.litmus corpus/lowering/aarch64/SB+po+pola.litmus corpus/lowering/aarch64/SB+po+polq.litmus corpus/lowering/aarch64/SB+pola+polq.litmus corpus/lowering/aarch64/SB+polas.litmus corpus/lowering/aarch64/SB+polqs.litmus corpus/lowering/aarch64/SB.litmus corpus/lowering/aarch64/Treiber+cas+ldapr-po.litmus corpus/lowering/aarch64/Treiber+cas+ldar-addr.litmus corpus/lowering/aarch64/Treiber+casal+ldapr-addr.litmus corpus/lowering/aarch64/Treiber+casal+ldapr-po.litmus corpus/lowering/aarch64/Treiber+casl+ldapr-addr.litmus corpus/lowering/aarch64/Treiber+casl+ldapr-po.litmus corpus/lowering/aarch64/Treiber+casl+ldar-addr.litmus corpus/lowering/aarch64/Treiber+casl+ldar-po.litmus corpus/lowering/aarch64/Treiber+casl+ldr-addr.litmus corpus/lowering/aarch64/Treiber+casl+ldr-po.litmus corpus/lowering/aarch64/Treiber+dmb.st-cas+ldapr-po.litmus corpus/lowering/aarch64/Treiber+dmb.st-cas+ldr-addr.litmus corpus/lowering/aarch64/Treiber+stlr-cas+ldar-addr.litmus corpus/lowering/aarch64/TreiberPop+casl+ldapr-addr-casal.litmus corpus/lowering/aarch64/TreiberPop+casl+ldar-addr-casal.litmus corpus/lowering/aarch64/TreiberPop+casl+ldr-addr-casal.litmus corpus/lowering/aarch64/WRC+data+addr.litmus corpus/lowering/aarch64/WRC+data+poap.litmus corpus/lowering/aarch64/WRC+data+poqp.litmus corpus/lowering/aarch64/WRC+popl+addr.litmus corpus/lowering/aarch64/WRC+popl+poap.litmus corpus/lowering/aarch64/WRC+popl+poqp.litmus corpus/lowering/aarch64/WRC+poqp+addr.litmus corpus/lowering/aarch64/WRC+poqp+poap.litmus corpus/lowering/aarch64/WRC+poqps.litmus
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
